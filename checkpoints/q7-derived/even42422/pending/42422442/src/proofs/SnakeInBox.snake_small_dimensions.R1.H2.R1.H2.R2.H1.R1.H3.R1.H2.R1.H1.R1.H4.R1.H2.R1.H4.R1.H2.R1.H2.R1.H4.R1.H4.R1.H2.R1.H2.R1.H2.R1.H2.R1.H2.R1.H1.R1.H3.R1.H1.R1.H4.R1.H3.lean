import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R1_H4_R1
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
private def s31992 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3375485) (lf 1153052362329145452) (lf 57349)) (node (lf 10551960965571011592206) (lf 702645109048705048) (lf 10551960965571011592206) (lf 10551960965571011592206)) (node (lf 15503909063) (lf 1080981565829988428) (lf 15503909063) (lf 15503909063)) (node (lf 16577781959) (lf 8707502788712033533960) (lf 16577781959) (lf 16577781959))) (node (node (lf 40133852274697) (lf 900827138327379996) (lf 40133852274697) (lf 40133852274697)) (node (lf 7046766601) (lf 6641602571436743295004) (lf 7046766601) (lf 7046766601)) (node (lf 1974473) (lf 1130485979371716622) (lf 1974473) (lf 1974473)) (node (lf 16175194349) (lf 78074720927756) (lf 16175194349) (lf 16175194349))) (node (node (lf 96216999387275) (lf 900827139937992756) (lf 96216999387275) (lf 96216999387275)) (node (lf 7583670313) (lf 1008893184392560670) (lf 7583670313) (lf 7583670313)) (node (lf 5973401625) (lf 14496784472) (lf 5973401625) (lf 5973401625)) (node (lf 3187075) (lf 101166076067876) (lf 3187075) (lf 3187075))) (node (node (lf 5838725143) (lf 702640711002193936) (lf 5838725143) (lf 5838725143)) (node (lf 1414163271698956314) (lf 1080958476085723180) (lf 1414163271698956314) (lf 1414163271698956314)) (node (lf 1585320401457348696) (lf 972885282054144068) (lf 1585320401457348696) (lf 1585320401457348696)) (node (lf 3350935) (lf 1153030367264423972) (lf 3350935) (lf 3350935)))) (node (node (node (lf 7158066364012550996100) (lf 878285499884830736) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 1466531) (lf 8264898033328603856920) (lf 1466531) (lf 1466531)) (node (lf 119310502125765) (lf 747682759421771784) (lf 119310502125765) (lf 119310502125765)) (node (lf 1049465172316979368) (lf 91268592222216) (lf 1049465172316979368) (lf 1049465172316979368))) (node (node (lf 110511187370117) (lf 1080950779504255006) (lf 110511187370117) (lf 110511187370117)) (node (lf 1044936279962452104) (lf 7379508363183486566428) (lf 1044936279962452104) (lf 1044936279962452104)) (node (lf 14430134419) (lf 1062934733740933134) (lf 14430134419) (lf 14430134419)) (node (lf 8389566517) (lf 8707836057283482812428) (lf 8389566517) (lf 8389566517))) (node (node (lf 1187857) (lf 131948912050211) (lf 1187857) (lf 1187857)) (node (lf 16308920467) (lf 6641602578033813061672) (lf 16308920467) (lf 16308920467)) (node (lf 761939) (lf 882795697320525860) (lf 761939) (lf 761939)) (node (lf 3244301) (lf 17181229094) (lf 3244301) (lf 3244301))) (node (node (lf 13745439023113) (lf 6420223621556246741008) (lf 13745439023113) (lf 13745439023113)) (node (lf 9224227824150015983770) (lf 8265042160611307880494) (lf 9224227824150015983770) (lf 9224227824150015983770)) (node (lf 1925349) (lf 1044943975603830854) (lf 1925349) (lf 1925349)) (node (lf 3293511) (lf 1153040263003439142) (lf 3293511) (lf 3293511)))) (node (node (node (lf 10000375941) (lf 1008913528579162128) (lf 10000375941) (lf 10000375941)) (node (lf 8412490009117514285188) (lf 810731500911099928) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 14564270217) (lf 1098963530357309448) (lf 14564270217) (lf 14564270217)) (node (lf 110016824881924623630630956) (lf 1153011673687425032) (lf 110016824881924623630630956) (lf 110016824881924623630630956))) (node (node (lf 11476787339) (lf 878297596391964716) (lf 11476787339) (lf 11476787339)) (node (lf 846771849111306380) (lf 1008892084881031196) (lf 846771849111306380) (lf 846771849111306380)) (node (lf 1098999269854691524) (lf 1130522263658627092) (lf 1098999269854691524) (lf 1098999269854691524)) (node (lf 7852466233) (lf 17181032462) (lf 7852466233) (lf 7852466233))) (node (node (lf 14161207443) (lf 123158389325900) (lf 14161207443) (lf 14161207443)) (node (lf 9002857885867424759956) (lf 7896107275837910876200) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 1728667) (lf 1130511269750145062) (lf 1728667) (lf 1728667)) (node (lf 3408159) (lf 16510386244) (lf 3408159) (lf 3408159))) (node (node (lf 119307280507017) (lf 6641611572038928285712) (lf 119307280507017) (lf 119307280507017)) (node (lf 16980091053) (lf 1008905279020564532) (lf 16980091053) (lf 16980091053)) (node (lf 7852597349) (lf 1130537661385048152) (lf 7852597349) (lf 7852597349)) (node (lf 3490139) (lf 8560181070686570725444) (lf 3490139) (lf 3490139)))) (node (node (node (lf 4764917767) (lf 963853888912908312) (lf 4764917767) (lf 4764917767)) (node (lf 31338833174565) (lf 8855401009271242670104) (lf 31338833174565) (lf 31338833174565)) (node (lf 100344827939107644646129676) (lf 1130511268005314572) (lf 100344827939107644646129676) (lf 100344827939107644646129676)) (node (lf 13503521126143666995246) (lf 8781541966586139164680) (lf 13503521126143666995246) (lf 13503521126143666995246))) (node (node (lf 86321394720901) (lf 1135014320024813612) (lf 86321394720901) (lf 86321394720901)) (node (lf 1071961176664260774) (lf 774706002426953758) (lf 1071961176664260774) (lf 1071961176664260774)) (node (lf 135804250415255) (lf 1130531059885998102) (lf 135804250415255) (lf 135804250415255)) (node (lf 9445872513900345000124) (lf 118757188632596) (lf 9445872513900345000124) (lf 9445872513900345000124))) (node (node (lf 10537345173) (lf 5829855753602429288464) (lf 10537345173) (lf 10537345173)) (node (lf 466969) (lf 810742495222071340) (lf 466969) (lf 466969)) (node (lf 16980353181) (lf 1130511270958104632) (lf 16980353181) (lf 16980353181)) (node (lf 3162411) (lf 17181769832) (lf 3162411) (lf 3162411))) (node (node (lf 1302683) (lf 1080943082922835984) (lf 1302683) (lf 1302683)) (node (lf 97926681079912863791333380) (lf 138546787221568) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 16443547813) (lf 1099009161364930670) (lf 16443547813) (lf 16443547813)) (node (lf 3195245) (lf 8781713137456840015942) (lf 3195245) (lf 3195245))))) (node (node (node (node (lf 1106053) (lf 3506557) (lf 1106053) (lf 1106053)) (node (lf 855771350710796430) (lf 8855139800492854706200) (lf 855771350710796430) (lf 855771350710796430)) (node (lf 1646665) (lf 9298167937122211463254) (lf 1646665) (lf 1646665)) (node (lf 1908841) (lf 81372987424776) (lf 1908841) (lf 1908841))) (node (node (lf 79791760605869319544422404) (lf 1008895937198424092) (lf 79791760605869319544422404) (lf 79791760605869319544422404)) (node (lf 128104447402149) (lf 7895981168451274506268) (lf 128104447402149) (lf 128104447402149)) (node (lf 1974417) (lf 747682759824424974) (lf 1974417) (lf 1974417)) (node (lf 141303419347177) (lf 91268860657676) (lf 141303419347177) (lf 141303419347177))) (node (node (lf 9731956871) (lf 1008905279020490804) (lf 9731956871) (lf 9731956871)) (node (lf 4362412049) (lf 8265042151815214858270) (lf 4362412049) (lf 4362412049)) (node (lf 12691792317210438467608) (lf 15838961772) (lf 12691792317210438467608) (lf 12691792317210438467608)) (node (lf 3260675) (lf 127554355527716) (lf 3260675) (lf 3260675))) (node (node (lf 87421443301511) (lf 8855139796094808195088) (lf 87421443301511) (lf 87421443301511)) (node (lf 1548443) (lf 9298167914032467279916) (lf 1548443) (lf 1548443)) (node (lf 15101321433) (lf 1062957274601717828) (lf 15101321433) (lf 15101321433)) (node (lf 3506497) (lf 1153051257985663012) (lf 3506497) (lf 3506497)))) (node (node (node (lf 2483101701) (lf 878294295977984016) (lf 2483101701) (lf 2483101701)) (node (lf 88255274378863047984037892) (lf 774702703892070424) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 15638012103) (lf 882790748243132424) (lf 15638012103) (lf 15638012103)) (node (lf 7449976939) (lf 118756383326216) (lf 7449976939) (lf 7449976939))) (node (node (lf 110512261177481) (lf 783718705078321192) (lf 110512261177481) (lf 110512261177481)) (node (lf 11745468587) (lf 900805692213428252) (lf 11745468587) (lf 11745468587)) (node (lf 14564352149) (lf 138005219229710) (lf 14564352149) (lf 14564352149)) (node (lf 139104664461493) (lf 7305586271203111387150) (lf 139104664461493) (lf 139104664461493))) (node (node (lf 1140957193) (lf 109964249628744) (lf 1140957193) (lf 1140957193)) (node (lf 64325255864357) (lf 8264916056523206393896) (lf 64325255864357) (lf 64325255864357)) (node (lf 12765570287955020955674) (lf 972867689868099620) (lf 12765570287955020955674) (lf 12765570287955020955674)) (node (lf 3326223) (lf 127555697705016) (lf 3326223) (lf 3326223))) (node (node (lf 48929945346057) (lf 7895963147455695224848) (lf 48929945346057) (lf 48929945346057)) (node (lf 4362575901) (lf 1080959575597350958) (lf 4362575901) (lf 4362575901)) (node (lf 1925351) (lf 1071965573368102982) (lf 1925351) (lf 1925351)) (node (lf 3457357) (lf 1153051258119880742) (lf 3457357) (lf 3457357)))) (node (node (node (lf 13221666949) (lf 702645109250031640) (lf 13221666949) (lf 13221666949)) (node (lf 56627600613383) (lf 83567984508952) (lf 56627600613383) (lf 56627600613383)) (node (lf 1663051) (lf 140747891343368) (lf 1663051) (lf 1663051)) (node (lf 132507057823917) (lf 8707610875103090622472) (lf 132507057823917) (lf 132507057823917))) (node (node (lf 15944059559947) (lf 107213926957100) (lf 15944059559947) (lf 15944059559947)) (node (lf 8707709974640019669132) (lf 8855401011470265925660) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 1098999269451923604) (lf 1071941933398343700) (lf 1098999269451923604) (lf 1098999269451923604)) (node (lf 2072827) (lf 1153029266276384782) (lf 2072827) (lf 2072827))) (node (node (lf 29139004465171) (lf 1008923970718318659) (lf 29139004465171) (lf 29139004465171)) (node (lf 3825524759) (lf 1008898681950797864) (lf 3825524759) (lf 3825524759)) (node (lf 1810525) (lf 1130522264866586662) (lf 1810525) (lf 1810525)) (node (lf 3178789) (lf 129755660517446) (lf 3178789) (lf 3178789))) (node (node (lf 119309428007061) (lf 7895990169053459496976) (lf 119309428007061) (lf 119309428007061)) (node (lf 175926223011896) (lf 8855401024664405458996) (lf 175926223011896) (lf 175926223011896)) (node (lf 7315693605) (lf 1071984265065775208) (lf 7315693605) (lf 7315693605)) (node (lf 3408225) (lf 1153040265016705092) (lf 3408225) (lf 3408225)))) (node (node (node (lf 11208302727) (lf 1134990677303123992) (lf 11208302727) (lf 11208302727)) (node (lf 2751782921) (lf 6346391615862070296604) (lf 2751782921) (lf 2751782921)) (node (lf 1663119) (lf 1130522263121756172) (lf 1663119) (lf 1663119)) (node (lf 132507192058031) (lf 8560262102494514708488) (lf 132507192058031) (lf 132507192058031))) (node (node (lf 6346382602072256233604) (lf 95662612267043) (lf 6346382602072256233604) (lf 6346382602072256233604)) (node (lf 3154485289) (lf 6641611579735509680158) (lf 3154485289) (lf 3154485289)) (node (lf 135804653068487) (lf 11007123492) (lf 135804653068487) (lf 135804653068487)) (node (lf 3129454) (lf 16509992980) (lf 3129454) (lf 3129454))) (node (node (lf 99516339626117) (lf 6641512492847125954576) (lf 99516339626117) (lf 99516339626117)) (node (lf 4362543145) (lf 9297969755648862617644) (lf 4362543145) (lf 4362543145)) (node (lf 6510338079) (lf 1044936279022436408) (lf 6510338079) (lf 6510338079)) (node (lf 3244337) (lf 16510730350) (lf 3244337) (lf 3244337))) (node (node (lf 10478020865789331144716) (lf 8265042144118633463824) (lf 10478020865789331144716) (lf 10478020865789331144716)) (node (lf 13490495621) (lf 1080987063388209216) (lf 13490495621) (lf 13490495621)) (node (lf 7047274567) (lf 140754334629998) (lf 7047274567) (lf 7047274567)) (node (lf 3162479) (lf 8707908156658962727000) (lf 3162479) (lf 3162479))))) (node (node (node (node (lf 1597573) (lf 3408255) (lf 1597573) (lf 1597573)) (node (lf 8191210140077751713934) (lf 6641539518842936737816) (lf 8191210140077751713934) (lf 8191210140077751713934)) (node (lf 57730333745223) (lf 698134917183275016) (lf 57730333745223) (lf 57730333745223)) (node (lf 108807456308923179341512744) (lf 8707529810309797806088) (lf 108807456308923179341512744) (lf 108807456308923179341512744))) (node (node (lf 92918464454791) (lf 1134992876326379548) (lf 92918464454791) (lf 92918464454791)) (node (lf 101716168319113) (lf 6641611578635998052380) (lf 101716168319113) (lf 101716168319113)) (node (lf 16175079569) (lf 882790748645785614) (lf 16175079569) (lf 16175079569)) (node (lf 1990771) (lf 118756651761676) (lf 1990771) (lf 1990771))) (node (node (lf 96217938911371) (lf 109964249595968) (lf 96217938911371) (lf 96217938911371)) (node (lf 11215908652483279650832) (lf 1080950779504328734) (lf 11215908652483279650832) (lf 11215908652483279650832)) (node (lf 123709622509721) (lf 16846323828) (lf 123709622509721) (lf 123709622509721)) (node (lf 3514795) (lf 17181212708) (lf 3514795) (lf 3514795))) (node (node (lf 118208171532423) (lf 6641539514444890226704) (lf 118208171532423) (lf 118208171532423)) (node (lf 1564827) (lf 8264952088618760306734) (lf 1564827) (lf 1564827)) (node (lf 17248821465) (lf 1098986071620747332) (lf 17248821465) (lf 17248821465)) (node (lf 3195205) (lf 8707745999584586399782) (lf 3195205) (lf 3195205)))) (node (node (node (lf 4630618117) (lf 79169334018064) (lf 4630618117) (lf 4630618117)) (node (lf 95119098552453) (lf 6641611576436974796824) (lf 95119098552453) (lf 95119098552453)) (node (lf 128106595147913) (lf 972862740790706184) (lf 128106595147913) (lf 128106595147913)) (node (lf 9224444023324234301610) (lf 16509894664) (lf 9224444023324234301610) (lf 9224444023324234301610))) (node (node (lf 7379454313395251101828) (lf 107213658619944) (lf 7379454313395251101828) (lf 7379454313395251101828)) (node (lf 15772016811) (lf 1080949679992602652) (lf 15772016811) (lf 15772016811)) (node (lf 16443482329) (lf 10403086356) (lf 16443482329) (lf 16443482329)) (node (lf 135805928259798) (lf 107761669537806) (lf 135805928259798) (lf 135805928259798))) (node (node (lf 9731940489) (lf 1080973869248479299) (lf 9731940489) (lf 9731940489)) (node (lf 93091568025198314593337380) (lf 7379481348182792060968) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 2056413) (lf 1130533259848810532) (lf 2056413) (lf 2056413)) (node (lf 3424537) (lf 16510287928) (lf 3424537) (lf 3424537))) (node (node (lf 48932092846101) (lf 6420241635954756255760) (lf 48932092846101) (lf 48932092846101)) (node (lf 8389107765) (lf 98961147297844) (lf 8389107765) (lf 8389107765)) (node (lf 1990891) (lf 135253219041350) (lf 1990891) (lf 1990891)) (node (lf 3408215) (lf 1108004267937693752) (lf 3408215) (lf 3408215)))) (node (node (node (lf 1006706695) (lf 878296495538143256) (lf 1006706695) (lf 1006706695)) (node (lf 127004935774343) (lf 1134990677303099416) (lf 127004935774343) (lf 127004935774343)) (node (lf 59928551710733) (lf 698140415009931276) (lf 59928551710733) (lf 59928551710733)) (node (lf 9298240007368016167084) (lf 7305793433487435923464) (lf 9298240007368016167084) (lf 9298240007368016167084))) (node (node (lf 42334217707533) (lf 107213927055404) (lf 42334217707533) (lf 42334217707533)) (node (lf 3154436111) (lf 9298239962830412316700) (lf 3154436111) (lf 3154436111)) (node (lf 12617996333166656897094) (lf 1130504671606538262) (lf 12617996333166656897094) (lf 12617996333166656897094)) (node (lf 1711436585663037532) (lf 8707908115977032499214) (lf 1711436585663037532) (lf 1711436585663037532))) (node (node (lf 86321931657363) (lf 1080987066810892384) (lf 86321931657363) (lf 86321931657363)) (node (lf 1515577) (lf 9298167911833444024360) (lf 1515577) (lf 1515577)) (node (lf 8389369933) (lf 1130533259983028262) (lf 8389369933) (lf 8389369933)) (node (lf 3309861) (lf 127557845188696) (lf 3309861) (lf 3309861))) (node (node (lf 972878684850667668) (lf 810727102059282448) (lf 972878684850667668) (lf 972878684850667668)) (node (lf 614467) (lf 109956263641152) (lf 614467) (lf 614467)) (node (lf 15906709733) (lf 135255500742760) (lf 15906709733) (lf 15906709733)) (node (lf 3539297) (lf 1153052359644790852) (lf 3539297) (lf 3539297)))) (node (node (node (lf 13355835527) (lf 774708756574732316) (lf 13355835527) (lf 13355835527)) (node (lf 3825541157) (lf 711654508132024348) (lf 3825541157) (lf 3825541157)) (node (lf 1958111) (lf 1130533258238197772) (lf 1958111) (lf 1958111)) (node (lf 1080995317913796782) (lf 8707908112678497615880) (lf 1080995317913796782) (lf 1080995317913796782))) (node (node (lf 774704907278172292) (lf 1008901980485435427) (lf 774704907278172292) (lf 774704907278172292)) (node (lf 4362461225) (lf 810734798640676894) (lf 4362461225) (lf 4362461225)) (node (lf 9076798002144061571222) (lf 12349300792) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 141304224686305) (lf 140753998348308) (lf 141304224686305) (lf 141304224686305))) (node (node (lf 6641530511650192507012) (lf 8264825971336519286800) (lf 6641530511650192507012) (lf 6641530511650192507012)) (node (lf 12416614568) (lf 1008900880973955116) (lf 12416614568) (lf 12416614568)) (node (lf 15101321431) (lf 1130534360702631992) (lf 15101321431) (lf 15101321431)) (node (lf 3359031) (lf 2097398) (lf 3359031) (lf 3359031))) (node (node (lf 85837127663780156267462668) (lf 1080943082922934288) (lf 85837127663780156267462668) (lf 85837127663780156267462668)) (node (lf 12027736550504451858498) (lf 1080973869248512072) (lf 12027736550504451858498) (lf 12027736550504451858498)) (node (lf 6912794663) (lf 76974940848136) (lf 6912794663) (lf 6912794663)) (node (lf 3309935) (lf 1153052360986968152) (lf 3309935) (lf 3309935))))) (node (node (node (node (lf 1597575) (lf 109964249595939) (lf 1597575) (lf 1597575)) (node (lf 417827) (lf 8855148807692109463576) (lf 417827) (lf 417827)) (node (lf 48933166948361) (lf 1130484879457419272) (lf 48933166948361) (lf 48933166948361)) (node (lf 132506789159081) (lf 7305586267904576503816) (lf 132506789159081) (lf 132506789159081))) (node (node (lf 110512261111943) (lf 86866519416862) (lf 110512261111943) (lf 110512261111943)) (node (lf 828755251310133384) (lf 8264925057125391384604) (lf 828755251310133384) (lf 828755251310133384)) (node (lf 1761491) (lf 972862741193359374) (lf 1761491) (lf 1761491)) (node (lf 16577880275) (lf 16509927436) (lf 16577880275) (lf 16577880275))) (node (node (lf 10671480967) (lf 117660831105088) (lf 10671480967) (lf 10671480967)) (node (lf 434227) (lf 8855446048566051340318) (lf 434227) (lf 434227)) (node (lf 14564270233) (lf 2097307) (lf 14564270233) (lf 14564270233)) (node (lf 3227913) (lf 118758396592166) (lf 3227913) (lf 3227913))) (node (node (lf 963853893275631750) (lf 8264852992934283558928) (lf 963853893275631750) (lf 963853893275631750)) (node (lf 2056371) (lf 95662612414510) (lf 2056371) (lf 2056371)) (node (lf 843843) (lf 140750642962500) (lf 843843) (lf 843843)) (node (lf 3342661) (lf 7969885243834116915238) (lf 3342661) (lf 3342661)))) (node (node (node (lf 9463472261) (lf 79169938022416) (lf 9463472261) (lf 9463472261)) (node (lf 99517413499013) (lf 8264925054926368129048) (lf 99517413499013) (lf 99517413499013)) (node (lf 128107668906181) (lf 1062934733338279944) (lf 128107668906181) (lf 128107668906181)) (node (lf 68727060930605) (lf 7969732104954111623176) (lf 68727060930605) (lf 68727060930605))) (node (node (lf 1138699) (lf 1080971124227833896) (lf 1138699) (lf 1138699)) (node (lf 7315234853) (lf 8265042150715703230492) (lf 7315234853) (lf 7315234853)) (node (lf 16443449493) (lf 882790749048438804) (lf 16443449493) (lf 16443449493)) (node (lf 16577773782) (lf 129751902421006) (lf 16577773782) (lf 16577773782))) (node (node (lf 5570207763) (lf 117653516156995) (lf 5570207763) (lf 5570207763)) (node (lf 134702591025301) (lf 8855247895680004816936) (lf 134702591025301) (lf 134702591025301)) (node (lf 2056415) (lf 140748495478820) (lf 2056415) (lf 2056415)) (node (lf 3473693) (lf 127556503011396) (lf 3473693) (lf 3473693))) (node (node (lf 84122774184073) (lf 774698305845559312) (lf 84122774184073) (lf 84122774184073)) (node (lf 12685058221) (lf 900818886621462580) (lf 12685058221) (lf 12685058221)) (node (lf 1990819) (lf 1130531064315183192) (lf 1990819) (lf 1990819)) (node (lf 3211609) (lf 1153052358839484472) (lf 3211609) (lf 3211609)))) (node (node (node (lf 1543626759) (lf 900803493190197272) (lf 1543626759) (lf 1543626759)) (node (lf 1035920284480454790) (lf 1008889885857775640) (lf 1035920284480454790) (lf 1035920284480454790)) (node (lf 12249124504285601153092) (lf 1130494775330652172) (lf 12249124504285601153092) (lf 12249124504285601153092)) (node (lf 1135039063399366828) (lf 1153029265873731592) (lf 1135039063399366828) (lf 1135039063399366828))) (node (node (lf 81000834017446539126980612) (lf 1008913530458210348) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 61026049777679) (lf 8264898036627138740254) (lf 61026049777679) (lf 61026049777679)) (node (lf 122610110881991) (lf 1130512368188047382) (lf 122610110881991) (lf 122610110881991)) (node (lf 14020088509751603462204) (lf 91269397528596) (lf 14020088509751603462204) (lf 14020088509751603462204))) (node (node (lf 10537312403) (lf 1135030259721961539) (lf 10537312403) (lf 10537312403)) (node (lf 4362543145) (lf 783720898263105580) (lf 4362543145) (lf 4362543145)) (node (lf 16980386013) (lf 1130537658029604902) (lf 16980386013) (lf 16980386013)) (node (lf 3227943) (lf 17181638744) (lf 3227943) (lf 3227943))) (node (node (lf 1269787) (lf 8855247882485865283600) (lf 1269787) (lf 1269787)) (node (lf 1663171) (lf 1135017065582231616) (lf 1663171) (lf 1663171)) (node (lf 16443613413) (lf 1071986464089030764) (lf 16443613413) (lf 16443613413)) (node (lf 3211625) (lf 1108004268877217862) (lf 3211625) (lf 3211625)))) (node (node (node (lf 7305658333200028598407) (lf 878297595318222876) (lf 7305658333200028598407) (lf 7305658333200028598407)) (node (lf 57728185999397) (lf 7379454319987958022172) (lf 57728185999397) (lf 57728185999397)) (node (lf 14966907023) (lf 135250333237260) (lf 14966907023) (lf 14966907023)) (node (lf 7584211049) (lf 1153051256106614792) (lf 7584211049) (lf 7584211049))) (node (node (lf 81604190059559036492267526) (lf 1080971124630487086) (lf 81604190059559036492267526) (lf 81604190059559036492267526)) (node (lf 7583834159) (lf 8855247890182446678046) (lf 7583834159) (lf 7583834159)) (node (lf 1777753) (lf 16845930564) (lf 1777753) (lf 1777753)) (node (lf 141304157569248) (lf 129752439291926) (lf 141304157569248) (lf 141304157569248))) (node (node (lf 47830433718279) (lf 6198808649475800924176) (lf 47830433718279) (lf 47830433718279)) (node (lf 499763) (lf 8265042159511796252716) (lf 499763) (lf 499763)) (node (lf 14967038111) (lf 140754334187576) (lf 14967038111) (lf 14967038111)) (node (lf 3391803) (lf 1153029267752779812) (lf 3391803) (lf 3391803))) (node (node (lf 990895282651873428) (lf 9298239956233342550032) (lf 990895282651873428) (lf 990895282651873428)) (node (lf 12027736550504384708614) (lf 8855446071655795523656) (lf 12027736550504384708614) (lf 12027736550504384708614)) (node (lf 15638257831) (lf 78074452492296) (lf 15638257831) (lf 15638257831)) (node (lf 3424633) (lf 9003074085033454960744) (lf 3424633) (lf 3424633)))))) (node (node (node (node (node (lf 90117) (lf 3391869) (lf 1153055660864077932) (lf 90117)) (node (lf 1288081172555055126) (lf 7379400274593406222360) (lf 1288081172555055126) (lf 1288081172555055126)) (node (lf 14430036103) (lf 1080987063388209228) (lf 14430036103) (lf 14430036103)) (node (lf 16577781927) (lf 8781289765007005958152) (lf 16577781927) (lf 16577781927))) (node (node (lf 79790579942186610048679940) (lf 85767007789084) (lf 79790579942186610048679940) (lf 79790579942186610048679940)) (node (lf 57728185999369) (lf 774704902110019612) (lf 57728185999369) (lf 57728185999369)) (node (lf 1646737) (lf 10403037198) (lf 1646737) (lf 1646737)) (node (lf 141303419363561) (lf 81373255860236) (lf 141303419363561) (lf 141303419363561))) (node (node (lf 9731956875) (lf 98961147322420) (lf 9731956875) (lf 9731956875)) (node (lf 4362444817) (lf 1080950779504230430) (lf 4362444817) (lf 4362444817)) (node (lf 6510288969) (lf 16846094424) (lf 6510288969) (lf 6510288969)) (node (lf 3195139) (lf 107763145932836) (lf 3195139) (lf 3195139))) (node (node (lf 84023517438318590189256710) (lf 7379400270195359711248) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (node (lf 1564861) (lf 1135001672419475500) (lf 1564861) (lf 1564861)) (node (lf 193520556818524) (lf 1130522266879852612) (lf 193520556818524) (lf 193520556818524)) (node (lf 3375425) (lf 8707836070477622345764) (lf 3375425) (lf 3375425)))) (node (node (node (lf 1089541) (lf 702640711203520528) (lf 1089541) (lf 1089541)) (node (lf 1351717) (lf 8855193843688383250456) (lf 1351717) (lf 1351717)) (node (lf 128106595147973) (lf 1130494775062216712) (lf 128106595147973) (lf 128106595147973)) (node (lf 1080992019110232232) (lf 101164197019656) (lf 1080992019110232232) (lf 1080992019110232232))) (node (node (lf 110512261111941) (lf 1134993975838007326) (lf 110512261111941) (lf 110512261111941)) (node (lf 1400875) (lf 810733699934355484) (lf 1400875) (lf 1400875)) (node (lf 16309182611) (lf 1071941932995690510) (lf 16309182611) (lf 16309182611)) (node (lf 16980549875) (lf 81373390077966) (lf 16980549875) (lf 16980549875))) (node (node (lf 9346855575561) (lf 131948912074816) (lf 9346855575561) (lf 9346855575561)) (node (lf 1089970077883973778) (lf 774711499179786280) (lf 1089970077883973778) (lf 1089970077883973778)) (node (lf 761931) (lf 1130511269615927332) (lf 761931) (lf 761931)) (node (lf 3162383) (lf 107764488110136) (lf 3162383) (lf 3162383))) (node (node (lf 31337759301653) (lf 756683906530738192) (lf 31337759301653) (lf 31337759301653)) (node (lf 1548349) (lf 8855337970971087274030) (lf 1548349) (lf 1548349)) (node (lf 1990885) (lf 1130531063107223622) (lf 1990885) (lf 1990885)) (node (lf 3342663) (lf 8707908129171172032550) (lf 3342663) (lf 3342663)))) (node (node (node (lf 11074117765) (lf 1080943082922860560) (lf 11074117765) (lf 11074117765)) (node (lf 8412526037914533249156) (lf 8264952076524132401176) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 15638012041) (lf 1130537656016338952) (lf 15638012041) (lf 15638012041)) (node (lf 110016382146554406048989228) (lf 7231871349203642138632) (lf 110016382146554406048989228) (lf 110016382146554406048989228))) (node (node (lf 13624270987) (lf 810742494416699427) (lf 13624270987) (lf 13624270987)) (node (lf 1062952877763674276) (lf 1080949679992700956) (lf 1062952877763674276) (lf 1062952877763674276)) (node (lf 990910679371776148) (lf 1044920335634071572) (lf 990910679371776148) (lf 990910679371776148)) (node (lf 7047159865) (lf 1153022669206519822) (lf 7047159865) (lf 7047159865))) (node (node (lf 7748434236364146507923) (lf 131948912148547) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 9002839869819446395028) (lf 8265042157312772997160) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 2056395) (lf 891803996086911014) (lf 2056395) (lf 2056395)) (node (lf 3440927) (lf 17181474884) (lf 3440927) (lf 3440927))) (node (node (lf 119309428007063) (lf 783705504295010320) (lf 119309428007063) (lf 119309428007063)) (node (lf 16980091037) (lf 1080962874132234292) (lf 16980091037) (lf 16980091037)) (node (lf 7047258181) (lf 138005219835992) (lf 7047258181) (lf 7047258181)) (node (lf 3539291) (lf 1153030369411907652) (lf 3539291) (lf 3539291)))) (node (node (node (lf 4765048839) (lf 1008889885857701912) (lf 4765048839) (lf 4765048839)) (node (lf 22542605918217) (lf 8855446045267516456984) (lf 22542605918217) (lf 22542605918217)) (node (lf 12249124504285601103884) (lf 891797947766325260) (lf 12249124504285601103884) (lf 12249124504285601103884)) (node (lf 16175194347) (lf 9002902895471056437256) (lf 16175194347) (lf 16175194347))) (node (node (lf 95117487743109) (lf 95661806960675) (lf 95117487743109) (lf 95117487743109)) (node (lf 1071952929991475342) (lf 8264916051025648255006) (lf 1071952929991475342) (lf 1071952929991475342)) (node (lf 135804116164807) (lf 1130534358420930582) (lf 135804116164807) (lf 135804116164807)) (node (lf 9445872513899808129212) (lf 127553281785876) (lf 9445872513899808129212) (lf 9445872513899808129212))) (node (node (lf 99516071190661) (lf 6198790635077291409424) (lf 99516071190661) (lf 99516071190661)) (node (lf 35737953542169) (lf 810742496027377708) (lf 35737953542169) (lf 35737953542169)) (node (lf 1826911) (lf 891813891691561016) (lf 1826911) (lf 1826911)) (node (lf 3326251) (lf 134156257230956) (lf 3326251) (lf 3326251))) (node (node (lf 1269907) (lf 1134986279256588304) (lf 1269907) (lf 1269907)) (node (lf 11953940559313576148996) (lf 1008923970718318656) (lf 11953940559313576148996) (lf 11953940559313576148996)) (node (lf 15369543845) (lf 1130537662861443182) (lf 15369543845) (lf 15369543845)) (node (lf 3244397) (lf 1153051260267364422) (lf 3244397) (lf 3244397))))) (node (node (node (node (lf 1138821) (lf 3539325) (lf 1138821) (lf 1138821)) (node (lf 999886538786652302) (lf 6198817661073102192664) (lf 999886538786652302) (lf 999886538786652302)) (node (lf 48933166964805) (lf 9298239994716249522262) (lf 48933166964805) (lf 48933166964805)) (node (lf 7584161865) (lf 6051198663690790535176) (lf 7584161865) (lf 7584161865))) (node (node (lf 79791760605869320014209030) (lf 1008892084880957468) (lf 79791760605869320014209030) (lf 79791760605869320014209030)) (node (lf 101716168335497) (lf 8264916049926136627228) (lf 101716168335497) (lf 101716168335497)) (node (lf 16175079625) (lf 1130494775464869902) (lf 16175079625) (lf 16175079625)) (node (lf 16175177961) (lf 101164465455116) (lf 16175177961) (lf 16175177961))) (node (node (lf 96217938927759) (lf 1008913530995081268) (lf 96217938927759) (lf 96217938927759)) (node (lf 7583834153) (lf 8855337962174994251806) (lf 7583834153) (lf 7583834153)) (node (lf 15101272279) (lf 16846258284) (lf 15101272279) (lf 15101272279)) (node (lf 3293443) (lf 129753378816036) (lf 3293443) (lf 3293443))) (node (node (lf 118208171548823) (lf 6198817656675055681552) (lf 118208171548823) (lf 118208171548823)) (node (lf 2056381) (lf 9298239971626505338924) (lf 2056381) (lf 2056381)) (node (lf 17248821471) (lf 1130533261996294212) (lf 17248821471) (lf 17248821471)) (node (lf 3522881) (lf 1153022670817132582) (lf 3522881) (lf 3522881)))) (node (node (node (lf 4630585349) (lf 774708755769425936) (lf 4630585349) (lf 4630585349)) (node (lf 88255274414891845003001860) (lf 8264916047727113371672) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 13490512009) (lf 1130511267736879112) (lf 13490512009) (lf 13490512009)) (node (lf 7315742763) (lf 127552476479496) (lf 7315742763) (lf 7315742763))) (node (node (lf 110512261243017) (lf 107213658521640) (lf 110512261243017) (lf 110512261243017)) (node (lf 11611234443) (lf 85767007764508) (lf 11611234443) (lf 11611234443)) (node (lf 16443400389) (lf 140747891392526) (lf 16443400389) (lf 16443400389)) (node (lf 16980549813) (lf 90169483231246) (lf 16980549813) (lf 16980549813))) (node (node (lf 79724190736521) (lf 963880284506996808) (lf 79724190736521) (lf 79724190736521)) (node (lf 64325255864341) (lf 8855211866882985787432) (lf 64325255864341) (lf 64325255864341)) (node (lf 1827037) (lf 1130522264732368932) (lf 1827037) (lf 1827037)) (node (lf 3178773) (lf 129754720993336) (lf 3178773) (lf 3178773))) (node (node (lf 48932092846103) (lf 8264898028930557345808) (lf 48932092846103) (lf 48932092846103)) (node (lf 8389140541) (lf 1135002771931103278) (lf 8389140541) (lf 8389140541)) (node (lf 1990887) (lf 1130534361642156102) (lf 1990887) (lf 1990887)) (node (lf 3490125) (lf 1153029269094957112) (lf 3490125) (lf 3490125)))) (node (node (node (lf 13221798021) (lf 878287699444989976) (lf 13221798021) (lf 13221798021)) (node (lf 88859811084653856798556166) (lf 963853888912883736) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 1925323) (lf 140754333794312) (lf 1925323) (lf 1925323)) (node (lf 139104396091565) (lf 9002758780282980319240) (lf 139104396091565) (lf 139104396091565))) (node (node (lf 42333143932939) (lf 900827139401121836) (lf 42333143932939) (lf 42333143932939)) (node (lf 1062952877763625100) (lf 9298122869240100470812) (lf 1062952877763625100) (lf 1062952877763625100)) (node (lf 1098999269854576788) (lf 138005219278868) (lf 1098999269854576788) (lf 1098999269854576788)) (node (lf 2056435) (lf 7969885230639977381902) (lf 2056435) (lf 2056435))) (node (node (lf 29139004497941) (lf 1008923977362178134) (lf 29139004497941) (lf 29139004497941)) (node (lf 1396146674166186006) (lf 1134999473396219944) (lf 1396146674166186006) (lf 1396146674166186006)) (node (lf 6510321741) (lf 1044926383417786406) (lf 6510321741) (lf 6510321741)) (node (lf 3195173) (lf 134153707094086) (lf 3195173) (lf 3195173))) (node (node (lf 119309428007049) (lf 8264925050528321617936) (lf 119309428007049) (lf 119309428007049)) (node (lf 1597507) (lf 8855446060660679245876) (lf 1597507) (lf 1597507)) (node (lf 7852564549) (lf 1130534363923857512) (lf 7852564549) (lf 7852564549)) (node (lf 3440993) (lf 8707908145663846449220) (lf 3440993) (lf 3440993)))) (node (node (node (lf 13355786375) (lf 1135014318682636312) (lf 13355786375) (lf 13355786375)) (node (lf 7046766631) (lf 6420178592157042720796) (lf 7046766631) (lf 7046766631)) (node (lf 1827015) (lf 1044920335097200652) (lf 1827015) (lf 1827015)) (node (lf 16175194287) (lf 8707836055084459556872) (lf 16175194287) (lf 16175194287))) (node (node (lf 702640716170477700) (lf 95668450983982) (lf 702640716170477700) (lf 702640716170477700)) (node (lf 4362461229) (lf 783713200876404766) (lf 4362461229) (lf 4362461229)) (node (lf 135804116066455) (lf 16845668388) (lf 135804116066455) (lf 135804116066455)) (node (lf 3129438) (lf 17181081620) (lf 3129438) (lf 3129438))) (node (node (lf 10537312389) (lf 684626312492679184) (lf 10537312389) (lf 10537312389)) (node (lf 4362543129) (lf 900814488306450476) (lf 4362543129) (lf 4362543129)) (node (lf 778327) (lf 1130531062167699512) (lf 778327) (lf 778327)) (node (lf 3309873) (lf 17181818990) (lf 3309873) (lf 3309873))) (node (node (lf 10478164980977407000588) (lf 8855337954478412857360) (lf 10478164980977407000588) (lf 10478164980977407000588)) (node (lf 15369543813) (lf 1135030259721961536) (lf 15369543813) (lf 15369543813)) (node (lf 7047274535) (lf 138005220065396) (lf 7047274535) (lf 7047274535)) (node (lf 3211631) (lf 1108013066178330712) (lf 3211631) (lf 3211631))))) (node (node (node (node (lf 1138823) (lf 3441023) (lf 1138823) (lf 1138823)) (node (lf 303139) (lf 711652308303462424) (lf 303139) (lf 303139)) (node (lf 48933166964745) (lf 1130480481410842632) (lf 48933166964745) (lf 48933166964745)) (node (lf 132506789404841) (lf 8781316786604770230280) (lf 132506789404841) (lf 132506789404841))) (node (node (lf 110510650499207) (lf 774706001822973982) (lf 110510650499207) (lf 110510650499207)) (node (lf 128105521160357) (lf 783712101364776988) (lf 128105521160357) (lf 128105521160357)) (node (lf 131956429357200) (lf 1130511268139532302) (lf 131956429357200) (lf 131956429357200)) (node (lf 7852679251) (lf 127552744914956) (lf 7852679251) (lf 7852679251))) (node (node (lf 10671480971) (lf 5100797987) (lf 10671480971) (lf 10671480971)) (node (lf 11216124835161132335144) (lf 1134993975838081054) (lf 11216124835161132335144) (lf 11216124835161132335144)) (node (lf 119311441666201) (lf 2015387) (lf 119311441666201) (lf 119311441666201)) (node (lf 3547567) (lf 101166210285606) (lf 3547567) (lf 3547567))) (node (node (lf 711652314142883974) (lf 711647910256951312) (lf 711652314142883974) (lf 711652314142883974)) (node (lf 2056383) (lf 8855247898978539700270) (lf 2056383) (lf 2056383)) (node (lf 1153045214564942040) (lf 1130537660042870852) (lf 1153045214564942040) (lf 1153045214564942040)) (node (lf 3227973) (lf 8781532975879558823974) (lf 3227973) (lf 3227973)))) (node (node (node (lf 2483200005) (lf 107212047908880) (lf 2483200005) (lf 2483200005)) (node (lf 125905692598437) (lf 783709902341521432) (lf 125905692598437) (lf 125905692598437)) (node (lf 14564270277) (lf 1130522262853320712) (lf 14564270277) (lf 14564270277)) (node (lf 1941613) (lf 17180983304) (lf 1941613) (lf 1941613))) (node (node (lf 7379454317793297612932) (lf 1008898686447255592) (lf 7379454317793297612932) (lf 7379454317793297612932)) (node (lf 1417261) (lf 1134992876326354972) (lf 1417261) (lf 1417261)) (node (lf 14832836757) (lf 738675560972320788) (lf 14832836757) (lf 14832836757)) (node (lf 16577872102) (lf 108861181181966) (lf 16577872102) (lf 16577872102))) (node (node (lf 79724123619464) (lf 1080973874818842696) (lf 79724123619464) (lf 79724123619464)) (node (lf 93091568025198314593337364) (lf 8264925063722461151272) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 1810587) (lf 1071946881670430756) (lf 1810587) (lf 1810587)) (node (lf 3375389) (lf 17181376568) (lf 3375389) (lf 3375389))) (node (node (lf 48932092846089) (lf 6641602564839673528336) (lf 48932092846089) (lf 48932092846089)) (node (lf 4094009373) (lf 963869282075672628) (lf 4094009373) (lf 4094009373)) (node (lf 1925315) (lf 138005219688518) (lf 1925315) (lf 1925315)) (node (lf 3424599) (lf 1153040264211398712) (lf 3424599) (lf 3424599)))) (node (node (node (lf 1543577607) (lf 878300893584719896) (lf 1543577607) (lf 1543577607)) (node (lf 783718705347707014) (lf 900803493458673688) (lf 783718705347707014) (lf 783718705347707014)) (node (lf 59929625468997) (lf 10403020812) (lf 59929625468997) (lf 59929625468997)) (node (lf 1080994218402152620) (lf 7969876220142187741192) (lf 1080994218402152620) (lf 1080994218402152620))) (node (node (lf 42333143932933) (lf 963864884029186092) (lf 42333143932933) (lf 42333143932933)) (node (lf 7449468967) (lf 6346436652957855711262) (lf 7449468967) (lf 7449468967)) (node (lf 103366625961301253300994070) (lf 882790749182656534) (lf 103366625961301253300994070) (lf 103366625961301253300994070)) (node (lf 1711436585663037500) (lf 1153051256509267982) (lf 1711436585663037500) (lf 1711436585663037500))) (node (node (lf 99516071190675) (lf 1080987063388209219) (lf 99516071190675) (lf 99516071190675)) (node (lf 4362543157) (lf 9298239969427482083368) (lf 4362543157) (lf 4362543157)) (node (lf 6241755165) (lf 1071947981182058534) (lf 6241755165) (lf 6241755165)) (node (lf 3326245) (lf 129756868477016) (lf 3326245) (lf 3326245))) (node (node (lf 7969822186296669536392) (lf 7379508356586416799760) (lf 7969822186296669536392) (lf 7969822186296669536392)) (node (lf 680003) (lf 963880277192015936) (lf 680003) (lf 680003)) (node (lf 16443580645) (lf 138005219967080) (lf 16443580645) (lf 16443580645)) (node (lf 3162467) (lf 8560262136579375169606) (lf 3162467) (lf 3162467)))) (node (node (node (lf 11208417415) (lf 878296495806578716) (lf 11208417415) (lf 11208417415)) (node (lf 2751766537) (lf 8264852999531353325596) (lf 2751766537) (lf 2751766537)) (node (lf 1958031) (lf 1071941932861472780) (lf 1958031) (lf 1958031)) (node (lf 1974385) (lf 1153049057083326472) (lf 1974385) (lf 1974385))) (node (node (lf 774704907479523460) (lf 1008901980485607470) (lf 774704907479523460) (lf 774704907479523460)) (node (lf 3154452497) (lf 7379508364282998194206) (lf 3154452497) (lf 3154452497)) (node (lf 9076770979996205891734) (lf 16845832248) (lf 9076770979996205891734) (lf 9076770979996205891734)) (node (lf 141304157569248) (lf 101165136543766) (lf 141304157569248) (lf 141304157569248))) (node (node (lf 1237015) (lf 8855121781696298680336) (lf 1237015) (lf 1237015)) (node (lf 12416614552) (lf 1080958476085624876) (lf 12416614552) (lf 12416614552)) (node (lf 1843423) (lf 1130537659237564472) (lf 1843423) (lf 1843423)) (node (lf 3408183) (lf 7305658340891777351716) (lf 3408183) (lf 3408183))) (node (node (lf 103914386137229) (lf 1134986279256686608) (lf 103914386137229) (lf 103914386137229)) (node (lf 12027664485213765386246) (lf 1135017065582264392) (lf 12027664485213765386246) (lf 12027664485213765386246)) (node (lf 16040927463) (lf 8707493781512778776584) (lf 16040927463) (lf 16040927463)) (node (lf 3342703) (lf 1108019663248195672) (lf 3342703) (lf 3342703))))) (node (node (node (node (lf 1204363) (lf 13086851107) (lf 1204363) (lf 1204363)) (node (lf 1351843) (lf 9297870665461944008728) (lf 1351843) (lf 1351843)) (node (lf 57729259970569) (lf 10402988040) (lf 57729259970569) (lf 57729259970569)) (node (lf 1080992019110461640) (lf 7969669054559328321544) (lf 1080992019110461640) (lf 1080992019110461640))) (node (node (lf 84122371432581) (lf 107212987531294) (lf 84122371432581) (lf 84122371432581)) (node (lf 1044936279962468516) (lf 8855220867485170778140) (lf 1044936279962468516) (lf 1044936279962468516)) (node (lf 1990867) (lf 1130522263255973902) (lf 1990867) (lf 1990867)) (node (lf 9224480056519836713138) (lf 17181016076) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 11745222791) (lf 123156241842240) (lf 11745222791) (lf 11745222791)) (node (lf 942131) (lf 9298167906335885885470) (lf 942131) (lf 942131)) (node (lf 123709622395033) (lf 2097403) (lf 123709622395033) (lf 123709622395033)) (node (lf 3293449) (lf 127554489745446) (lf 3293449) (lf 3293449))) (node (node (lf 963857191877664902) (lf 8855148803294062952464) (lf 963857191877664902) (lf 963857191877664902)) (node (lf 1400987) (lf 963865983540789294) (lf 1400987) (lf 1400987)) (node (lf 843811) (lf 140754334285892) (lf 843811) (lf 843811)) (node (lf 3162439) (lf 8707755006783841157158) (lf 3162439) (lf 3162439)))) (node (node (node (lf 10000343173) (lf 107212048007184) (lf 10000343173) (lf 10000343173)) (node (lf 125906229502117) (lf 8855220865286147522584) (lf 125906229502117) (lf 125906229502117)) (node (lf 119310502109321) (lf 1130533257969762312) (lf 119310502109321) (lf 119310502109321)) (node (lf 62129722466349) (lf 8707601867903835865096) (lf 62129722466349) (lf 62129722466349))) (node (node (lf 1006739467) (lf 783720896249823267) (lf 1006739467) (lf 1006739467)) (node (lf 7315234829) (lf 8855337961075482624028) (lf 7315234829) (lf 7315234829)) (node (lf 16443482309) (lf 1130511268542185492) (lf 16443482309) (lf 16443482309)) (node (lf 135805928259798) (lf 130851414065166) (lf 135805928259798) (lf 135805928259798))) (node (node (lf 10134659219) (lf 117660831105100) (lf 10134659219) (lf 10134659219)) (node (lf 134702322458773) (lf 1008898681950699560) (lf 134702322458773) (lf 134702322458773)) (node (lf 1826971) (lf 828753601303609382) (lf 1826971) (lf 1826971)) (node (lf 3490077) (lf 129755526299716) (lf 3490077) (lf 3490077))) (node (node (lf 101715094462613) (lf 8264916043329066860560) (lf 101715094462613) (lf 101715094462613)) (node (lf 12685058205) (lf 8265042163909842763828) (lf 12685058205) (lf 12685058205)) (node (lf 8929278100447367282850) (lf 1130533263338471512) (lf 8929278100447367282850) (lf 8929278100447367282850)) (node (lf 3359067) (lf 1108019661100711992) (lf 3359067) (lf 3359067)))) (node (node (node (lf 2617368583) (lf 900827138058944536) (lf 2617368583) (lf 2617368583)) (node (lf 1035923583015338118) (lf 1080947480969445400) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 12249052438445024641036) (lf 828747552983023628) (lf 12249052438445024641036) (lf 12249052438445024641036)) (node (lf 1957999) (lf 7969885227341442498568) (lf 1957999) (lf 1957999))) (node (node (lf 86321394720907) (lf 1080958479508570156) (lf 86321394720907) (lf 86321394720907)) (node (lf 131404458746023) (lf 6641602572536254922782) (lf 131404458746023) (lf 131404458746023)) (node (lf 135804653084887) (lf 972862741730230294) (lf 135804653084887) (lf 135804653084887)) (node (lf 141304224719085) (lf 101165002326036) (lf 141304224719085) (lf 141304224719085))) (node (node (lf 12147925139) (lf 1135030264486920288) (lf 12147925139) (lf 12147925139)) (node (lf 4362543129) (lf 8264925065921484406828) (lf 4362543129) (lf 4362543129)) (node (lf 15101304989) (lf 138005219426342) (lf 15101304989) (lf 15101304989)) (node (lf 3260711) (lf 129757942218856) (lf 3260711) (lf 3260711))) (node (node (lf 237595) (lf 900799095143661584) (lf 237595) (lf 237595)) (node (lf 1728707) (lf 117653516156992) (lf 1728707) (lf 1728707)) (node (lf 15906676933) (lf 1130534364192292972) (lf 15906676933) (lf 15906676933)) (node (lf 3309929) (lf 1153040265150922822) (lf 3309929) (lf 3309929)))) (node (node (node (lf 1122313) (lf 85766403784732) (lf 1122313) (lf 1122313)) (node (lf 57727112224777) (lf 8264898035527627112476) (lf 57727112224777) (lf 57727112224777)) (node (lf 16040648847) (lf 140747891376140) (lf 16040648847) (lf 16040648847)) (node (lf 7584194665) (lf 9003083039456151584776) (lf 7584194665) (lf 7584194665))) (node (node (lf 9961448974183116652550) (lf 1135002771931029550) (lf 9961448974183116652550) (lf 9961448974183116652550)) (node (lf 7583686673) (lf 900806791725056030) (lf 7583686673) (lf 7583686673)) (node (lf 6510288983) (lf 13288128539) (lf 6510288983) (lf 6510288983)) (node (lf 17248944352) (lf 16510009366) (lf 17248944352) (lf 17248944352))) (node (node (lf 5838675991) (lf 6346382602065745772560) (lf 5838675991) (lf 5838675991)) (node (lf 499739) (lf 8855337969871575646252) (lf 499739) (lf 499739)) (node (lf 1826975) (lf 891820488761327684) (lf 1826975) (lf 1826975)) (node (lf 3440955) (lf 7969885242734605287460) (lf 3440955) (lf 3440955))) (node (node (lf 990895282651873420) (lf 5829873772398985314328) (lf 990895282651873420) (lf 990895282651873420)) (node (lf 14430052551) (lf 9298167929425630068808) (lf 14430052551) (lf 14430052551)) (node (lf 16577847527) (lf 6051171642093026263048) (lf 16577847527) (lf 16577847527)) (node (lf 3449251) (lf 1153051262549065832) (lf 3449251) (lf 3449251)))))) (node (node (node (node (node (lf 90119) (lf 3416479) (lf 90119) (lf 90119)) (node (lf 1288081172555055118) (lf 702645109854011416) (lf 1288081172555055118) (lf 1288081172555055118)) (node (lf 15503777927) (lf 1135030259721961548) (lf 15503777927) (lf 15503777927)) (node (lf 15503777959) (lf 9002650693891923230728) (lf 15503777959) (lf 15503777959))) (node (node (lf 79791760533807327459983364) (lf 107212853313564) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (node (lf 101716168335525) (lf 7379472334386467536924) (lf 101716168335525) (lf 101716168335525)) (node (lf 1974497) (lf 16845488142) (lf 1974497) (lf 1974497)) (node (lf 16175194345) (lf 82472767504396) (lf 16175194345) (lf 16175194345))) (node (node (lf 87420906365063) (lf 107214463926324) (lf 87420906365063) (lf 87420906365063)) (node (lf 7583834157) (lf 1134993975837982750) (lf 7583834157) (lf 7583834157)) (node (lf 6510288921) (lf 15570526312) (lf 6510288921) (lf 6510288921)) (node (lf 3219847) (lf 108862657576996) (lf 3219847) (lf 3219847))) (node (node (lf 87421443301523) (lf 702640711807500304) (lf 87421443301523) (lf 87421443301523)) (node (lf 1548467) (lf 8265105209906579554348) (lf 1548467) (lf 1548467)) (node (lf 193520556818520) (lf 1044942876092203076) (lf 193520556818520) (lf 193520556818520)) (node (lf 3408193) (lf 1153040262869221412) (lf 3408193) (lf 3408193)))) (node (node (node (lf 872488965) (lf 878287698908119056) (lf 872488965) (lf 872488965)) (node (lf 88253503491431971867082756) (lf 6420241640352802766872) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 110514274869385) (lf 828747552714588168) (lf 110514274869385) (lf 110514274869385)) (node (lf 1080992018976014504) (lf 107761266884616) (lf 1080992018976014504) (lf 1080992018976014504))) (node (node (lf 92919001391241) (lf 774711505823563816) (lf 92919001391241) (lf 92919001391241)) (node (lf 3154485291) (lf 8264952078723155656732) (lf 3154485291) (lf 3154485291)) (node (lf 14564352197) (lf 1130534357884059662) (lf 14564352197) (lf 14564352197)) (node (lf 16443662517) (lf 82472901722126) (lf 16443662517) (lf 16443662517))) (node (node (lf 1140973581) (lf 138546787147840) (lf 1140973581) (lf 1140973581)) (node (lf 1482805) (lf 7379472340983537303592) (lf 1482805) (lf 1482805)) (node (lf 778315) (lf 891802896575283236) (lf 778315) (lf 778315)) (node (lf 3211535) (lf 108863999754296) (lf 3211535) (lf 3211535))) (node (node (lf 48929945346069) (lf 7379454313390888255504) (lf 48929945346069) (lf 48929945346069)) (node (lf 4362575925) (lf 9298059828740921819182) (lf 4362575925) (lf 4362575925)) (node (lf 1876163) (lf 1062958374113345606) (lf 1876163) (lf 1876163)) (node (lf 3375437) (lf 1153049059096592422) (lf 3375437) (lf 3375437)))) (node (node (node (lf 13221601413) (lf 1080971122617221136) (lf 13221601413) (lf 13221601413)) (node (lf 8412526040113556504708) (lf 8855247886883911794712) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 128107668906121) (lf 135250333204488) (lf 128107668906121) (lf 128107668906121)) (node (lf 132507057873069) (lf 7305658325498614562824) (lf 132507057873069) (lf 132507057873069))) (node (node (lf 7453250302387237781643) (lf 810742495423397932) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 1062944631225090188) (lf 1134992876326453276) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 1098999269854691476) (lf 1130531059751780372) (lf 1098999269854691476) (lf 1098999269854691476)) (node (lf 206715971502136) (lf 7305793436785970806798) (lf 206715971502136) (lf 206715971502136))) (node (node (lf 1220629) (lf 138546787221571) (lf 1220629) (lf 1220629)) (node (lf 9002857884217955877012) (lf 8855337967672552390696) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 1663131) (lf 1130512369261789222) (lf 1663131) (lf 1663131)) (node (lf 3490079) (lf 118760544075846) (lf 3490079) (lf 3490079))) (node (node (lf 101715094446217) (lf 7379481334988652527632) (lf 101715094446217) (lf 101715094446217)) (node (lf 12819226783) (lf 1135006070465986612) (lf 12819226783) (lf 12819226783)) (node (lf 7047258149) (lf 1062977065811017832) (lf 7047258149) (lf 7047258149)) (node (lf 3318163) (lf 8560262135479863541828) (lf 3318163) (lf 3318163)))) (node (node (node (lf 9597689991) (lf 1008913529116033048) (lf 9597689991) (lf 9597689991)) (node (lf 57727112241189) (lf 9298167903037351002136) (lf 57727112241189) (lf 57727112241189)) (node (lf 1663175) (lf 1130512367516958732) (lf 1663175) (lf 1663175)) (node (lf 132507192090799) (lf 1107994369111670792) (lf 132507192090799) (lf 132507192090799))) (node (node (lf 95118293082253) (lf 95662008434734) (lf 95118293082253) (lf 95118293082253)) (node (lf 1071961176664260750) (lf 8855211861385427648542) (lf 1071961176664260750) (lf 1071961176664260750)) (node (lf 118211661586583) (lf 1130537656955863062) (lf 118211661586583) (lf 118211661586583)) (node (lf 9335178535360133824700) (lf 129752305074196) (lf 9335178535360133824700) (lf 9335178535360133824700))) (node (node (lf 10268876933) (lf 6346364587667236257808) (lf 10268876933) (lf 10268876933)) (node (lf 4362543157) (lf 8264952087519248678956) (lf 4362543157) (lf 4362543157)) (node (lf 6510338135) (lf 1130512370469748792) (lf 6510338135) (lf 6510338135)) (node (lf 3178801) (lf 16510713964) (lf 3178801) (lf 3178801))) (node (node (lf 1269899) (lf 900799095412162576) (lf 1269899) (lf 1269899)) (node (lf 11953940561512599404548) (lf 1080981565829988416) (lf 11953940561512599404548) (lf 11953940561512599404548)) (node (lf 1892455) (lf 138005220016238) (lf 1892455) (lf 1892455)) (node (lf 3309933) (lf 1153052359779008582) (lf 3309933) (lf 3309933))))) (node (node (node (node (lf 1204357) (lf 3359103) (lf 1204357) (lf 1204357)) (node (lf 999903581552459926) (lf 6346391613663047041048) (lf 999903581552459926) (lf 999903581552459926)) (node (lf 57729259987013) (lf 9298240000213807661152) (lf 57729259987013) (lf 57729259987013)) (node (lf 7584161833) (lf 6124985639985762959368) (lf 7584161833) (lf 7584161833))) (node (node (lf 79791760605869320014209028) (lf 1008913529384468508) (lf 79791760605869320014209028) (lf 79791760605869320014209028)) (node (lf 128105521160359) (lf 8855211860285916020764) (lf 128105521160359) (lf 128105521160359)) (node (lf 15101141137) (lf 828747553117241358) (lf 15101141137) (lf 15101141137)) (node (lf 17248952557) (lf 107761535320076) (lf 17248952557) (lf 17248952557))) (node (node (lf 10671497359) (lf 1135006070465912884) (lf 10671497359) (lf 10671497359)) (node (lf 7583637521) (lf 9298059819944828796958) (lf 7583637521) (lf 7583637521)) (node (lf 14564384969) (lf 15973179502) (lf 14564384969) (lf 14564384969)) (node (lf 3350935) (lf 134151425392676) (lf 3350935) (lf 3350935))) (node (node (lf 118207768879239) (lf 6346391609265000529936) (lf 118207768879239) (lf 118207768879239)) (node (lf 1564851) (lf 810743594733699118) (lf 1564851) (lf 1564851)) (node (lf 15101305049) (lf 1071964473856475204) (lf 15101305049) (lf 15101305049)) (node (lf 3547567) (lf 7305793449980110340134) (lf 3547567) (lf 3547567)))) (node (node (node (lf 1409392645) (lf 878296495001272336) (lf 1409392645) (lf 1409392645)) (node (lf 88255274414894044026257412) (lf 8855211858086892765208) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (node (lf 128107668906183) (lf 891797947497889800) (lf 128107668906183) (lf 128107668906183)) (node (lf 16040960235) (lf 129751499767816) (lf 16040960235) (lf 16040960235))) (node (node (lf 6198790635083801870468) (lf 900827139132686376) (lf 6198790635083801870468) (lf 6198790635083801870468)) (node (lf 15772000427) (lf 963856087936139292) (lf 15772000427) (lf 15772000427)) (node (lf 14161584277) (lf 698140415546802196) (lf 14161584277) (lf 14161584277)) (node (lf 16443547829) (lf 91268994875406) (lf 16443547829) (lf 16443547829))) (node (node (lf 9731956877) (lf 1008916274136809539) (lf 9731956877) (lf 9731956877)) (node (lf 64324987297813) (lf 9297933724652820332584) (lf 64324987297813) (lf 64324987297813)) (node (lf 1810643) (lf 1044925283906158628) (lf 1810643) (lf 1810643)) (node (lf 3277077) (lf 130854232637496) (lf 3277077) (lf 3277077))) (node (node (lf 31337759285257) (lf 8855193839290336739344) (lf 31337759285257) (lf 31337759285257)) (node (lf 4094074925) (lf 8855446057362144362542) (lf 4094074925) (lf 4094074925)) (node (lf 1892547) (lf 1098987171132375110) (lf 1892547) (lf 1892547)) (node (lf 3539277) (lf 1153030368606601272) (lf 3539277) (lf 3539277)))) (node (node (node (lf 7231862348606289805445) (lf 711652308504789016) (lf 7231862348606289805445) (lf 7231862348606289805445)) (node (lf 96218610196615) (lf 1008889885857677336) (lf 96218610196615) (lf 96218610196615)) (node (lf 1663115) (lf 698136016963354636) (lf 1663115) (lf 1663115)) (node (lf 139104127590573) (lf 1153012773199069192) (lf 139104127590573) (lf 139104127590573))) (node (node (lf 24740957921293) (lf 94563100622883) (lf 24740957921293) (lf 24740957921293)) (node (lf 1433647) (lf 8855446047466539712540) (lf 1433647) (lf 1433647)) (node (lf 1761367) (lf 738675561106538518) (lf 1761367) (lf 1761367)) (node (lf 2056427) (lf 1107994369514323982) (lf 2056427) (lf 2056427))) (node (node (lf 83417800140907063963435012) (lf 1080981565829988419) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (node (lf 170428060811302) (lf 8265105207707556298792) (lf 170428060811302) (lf 170428060811302)) (node (lf 8389402717) (lf 1130531060959739942) (lf 8389402717) (lf 8389402717)) (node (lf 3227941) (lf 16510402630) (lf 3227941) (lf 3227941))) (node (node (lf 828746454143238280) (lf 8855220860888101011472) (lf 828746454143238280) (lf 828746454143238280)) (node (lf 565315) (lf 9298167918430513791028) (lf 565315) (lf 565315)) (node (lf 7852564517) (lf 1099005862830047336) (lf 7852564517) (lf 7852564517)) (node (lf 3490145) (lf 1153049061109858372) (lf 3490145) (lf 3490145)))) (node (node (node (lf 10134610055) (lf 711654507528044572) (lf 10134610055) (lf 10134610055)) (node (lf 31338833174537) (lf 711654507326717980) (lf 31338833174537) (lf 31338833174537)) (node (lf 1958087) (lf 1130531059214909452) (lf 1958087) (lf 1958087)) (node (lf 16040943791) (lf 8781623031379431981064) (lf 16040943791) (lf 16040943791))) (node (node (lf 774698310208405636) (lf 95662612439086) (lf 774698310208405636) (lf 774698310208405636)) (node (lf 3154485265) (lf 783713201681711134) (lf 3154485265) (lf 3154485265)) (node (lf 9076798002144061571270) (lf 11141341222) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 25636487262) (lf 9002893894868871446548) (lf 25636487262) (lf 25636487262))) (node (node (lf 12147990677) (lf 7379382255796850196496) (lf 12147990677) (lf 12147990677)) (node (lf 3825541145) (lf 94563100786732) (lf 3825541145) (lf 3825541145)) (node (lf 6376054815) (lf 1130533261190987832) (lf 6376054815) (lf 6376054815)) (node (lf 3391797) (lf 16510779508) (lf 3391797) (lf 3391797))) (node (node (lf 10478164998020038606868) (lf 9298059812248247402512) (lf 10478164998020038606868) (lf 10478164998020038606868)) (node (lf 1026930679425286276) (lf 1135039055815114816) (lf 1026930679425286276) (lf 1026930679425286276)) (node (lf 7449927751) (lf 140754334679156) (lf 7449927751) (lf 7449927751)) (node (lf 3244399) (lf 1153049062452035672) (lf 3244399) (lf 3244399))))) (node (node (node (node (lf 1204359) (lf 3506559) (lf 1204359) (lf 1204359)) (node (lf 319523) (lf 711652309108768792) (lf 319523) (lf 319523)) (node (lf 57729259986953) (lf 698136016694919176) (lf 57729259986953) (lf 57729259986953)) (node (lf 132506789388457) (lf 82472499068936) (lf 132506789388457) (lf 132506789388457))) (node (node (lf 92919001325703) (lf 86865915412510) (lf 92919001325703) (lf 92919001325703)) (node (lf 128104447385737) (lf 7379481341585722294300) (lf 128104447385737) (lf 128104447385737)) (node (lf 5839151123) (lf 891797947900542990) (lf 5839151123) (lf 5839151123)) (node (lf 16577896691) (lf 129751768203276) (lf 16577896691) (lf 16577896691))) (node (node (lf 11745222795) (lf 5100822592) (lf 11745222795) (lf 11745222795)) (node (lf 11216124825265393434640) (lf 8265105202209998159902) (lf 11216124825265393434640) (lf 11216124825265393434640)) (node (lf 15101272265) (lf 2056438) (lf 15101272265) (lf 15101272265)) (node (lf 3178761) (lf 107763280150566) (lf 3178761) (lf 3178761))) (node (node (lf 7895918115861830975622) (lf 7379409277394614468624) (lf 7895918115861830975622) (lf 7895918115861830975622)) (node (lf 1466539) (lf 9297969756748374245422) (lf 1466539) (lf 1466539)) (node (lf 843877) (lf 135253084823620) (lf 843877) (lf 843877)) (node (lf 3260741) (lf 1107993271613292582) (lf 3260741) (lf 3260741)))) (node (node (node (lf 4630683653) (lf 900799095143686160) (lf 4630683653) (lf 4630683653)) (node (lf 99517145063557) (lf 783709903146827800) (lf 99517145063557) (lf 99517145063557)) (node (lf 15638012101) (lf 1044920334828765192) (lf 15638012101) (lf 15638012101)) (node (lf 68726792478797) (lf 6125057697579801018376) (lf 68726792478797) (lf 68726792478797))) (node (node (lf 7379454317793767399558) (lf 1008898681950724136) (lf 7379454317793767399558) (lf 7379454317793767399558)) (node (lf 3020251173) (lf 900805692481929244) (lf 3020251173) (lf 3020251173)) (node (lf 16443449541) (lf 1130494775867523092) (lf 16443449541) (lf 16443449541)) (node (lf 16577872086) (lf 118756785979406) (lf 16577872086) (lf 16577872086))) (node (node (lf 1204243) (lf 1135017065582231619) (lf 1204243) (lf 1204243)) (node (lf 101716973625493) (lf 8855220874082240544808) (lf 101716973625493) (lf 101716973625493)) (node (lf 1827027) (lf 1098968479434702884) (lf 1827027) (lf 1827027)) (node (lf 3391773) (lf 108864805060676) (lf 3391773) (lf 3391773))) (node (node (lf 10330573028832560988180) (lf 774698305040252944) (lf 10330573028832560988180) (lf 10330573028832560988180)) (node (lf 8389107757) (lf 1008905279020466228) (lf 8389107757) (lf 8389107757)) (node (lf 1925283) (lf 140754334302278) (lf 1925283) (lf 1925283)) (node (lf 3490135) (lf 1108013064030847032) (lf 3490135) (lf 3490135)))) (node (node (node (lf 2617319431) (lf 83567380529176) (lf 2617319431) (lf 2617319431)) (node (lf 1035923583082487970) (lf 8265042148516679974936) (lf 1035923583082487970) (lf 1035923583082487970)) (node (lf 59928551661581) (lf 738675560435449868) (lf 59928551661581) (lf 59928551661581)) (node (lf 1135039063399415980) (lf 8560172030501967134728) (lf 1135039063399415980) (lf 1135039063399415980))) (node (node (lf 42334217805837) (lf 1008900885470511148) (lf 42334217805837) (lf 42334217805837)) (node (lf 7449468943) (lf 756691603112132638) (lf 7449468943) (lf 7449468943)) (node (lf 12617996333166656897046) (lf 1130511268676403222) (lf 12617996333166656897046) (lf 12617996333166656897046)) (node (lf 1711436585662906428) (lf 140753998299150) (lf 1711436585662906428) (lf 1711436585662906428))) (node (node (lf 10268876947) (lf 1080987068958376032) (lf 10268876947) (lf 10268876947)) (node (lf 3825639449) (lf 6641611587432091074604) (lf 3825639449) (lf 3825639449)) (node (lf 8389369885) (lf 1130534359494672422) (lf 8389369885) (lf 8389369885)) (node (lf 3162407) (lf 130856380121176) (lf 3162407) (lf 3162407))) (node (node (lf 972878684850667656) (lf 810727102864588816) (lf 972878684850667656) (lf 972878684850667656)) (node (lf 1614019) (lf 1008916274136809536) (lf 1614019) (lf 1614019)) (node (lf 15638241477) (lf 140753058881640) (lf 15638241477) (lf 15638241477)) (node (lf 3260771) (lf 8707836089169320017990) (lf 3260771) (lf 3260771)))) (node (node (node (lf 13355901063) (lf 783715955829489692) (lf 13355901063) (lf 13355901063)) (node (lf 7046766629) (lf 8855148809891132719132) (lf 7046766629) (lf 7046766629)) (node (lf 16040681671) (lf 1130534357749841932) (lf 16040681671) (lf 16040681671)) (node (lf 62129856946281) (lf 8781713103371979554824) (lf 62129856946281) (lf 62129856946281))) (node (node (lf 1171471) (lf 1080959575597105187) (lf 1171471) (lf 1171471)) (node (lf 7583686697) (lf 810734799445983262) (lf 7583686697) (lf 7583686697)) (node (lf 9076798002144061472918) (lf 13153894427) (lf 9076798002144061472918) (lf 9076798002144061472918)) (node (lf 17249042672) (lf 118757322850326) (lf 17249042672) (lf 17249042672))) (node (node (lf 2080579607) (lf 9297843639466133225488) (lf 2080579607) (lf 2080579607)) (node (lf 101716906541208) (lf 1135001672419377196) (lf 101716906541208) (lf 101716906541208)) (node (lf 15101321375) (lf 138005219573816) (lf 15101321375) (lf 15101321375)) (node (lf 3424567) (lf 8707610890496253411364) (lf 3424567) (lf 3424567))) (node (node (lf 846763051944411276) (lf 8855446040869469945872) (lf 846763051944411276) (lf 846763051944411276)) (node (lf 12027736542807803314182) (lf 8265105225299742343240) (lf 12027736542807803314182) (lf 12027736542807803314182)) (node (lf 16577798375) (lf 5460875831733246869512) (lf 16577798375) (lf 16577798375)) (node (lf 3482023) (lf 140753998905432) (lf 3482023) (lf 3482023))))) (node (node (node (node (lf 1597579) (lf 123158389325859) (lf 1597579) (lf 1597579)) (node (lf 1368227) (lf 756688304577249304) (lf 1368227) (lf 1368227)) (node (lf 57730333745161) (lf 738675560167014408) (lf 57730333745161) (lf 57730333745161)) (node (lf 1080992019110461608) (lf 8781325793804024987656) (lf 1080992019110461608) (lf 1080992019110461608))) (node (node (lf 92918464454789) (lf 1008893184392585246) (lf 92918464454789) (lf 92918464454789)) (node (lf 1044928033423917192) (lf 9297942725255005323292) (lf 1044928033423917192) (lf 1044928033423917192)) (node (lf 1728659) (lf 1044920335231418382) (lf 1728659) (lf 1728659)) (node (lf 2007157) (lf 7969732107153134878732) (lf 2007157) (lf 2007157))) (node (node (lf 11745353871) (lf 123151745310784) (lf 11745353871) (lf 11745353871)) (node (lf 12148170899) (lf 9298239963929923944478) (lf 12148170899) (lf 12148170899)) (node (lf 1008925627905540248) (lf 747687708499165220) (lf 1008925627905540248) (lf 1008925627905540248)) (node (lf 3326217) (lf 130853024677926) (lf 3326217) (lf 3326217))) (node (node (lf 963857191810515078) (lf 9297870661063897497616) (lf 963857191810515078) (lf 963857191810515078)) (node (lf 2056363) (lf 1008901980485582894) (lf 2056363) (lf 2056363)) (node (lf 106994141370981130044981282) (lf 972886381565771846) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 3211591) (lf 1153030367398641702) (lf 3211591) (lf 3211591)))) (node (node (node (lf 11074084997) (lf 963849490866397200) (lf 11074084997) (lf 11074084997)) (node (lf 6641602578041397330052) (lf 9297942723055982067736) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 128106595131529) (lf 1071941932593037320) (lf 128106595131529) (lf 128106595131529)) (node (lf 68726792429645) (lf 8781388844198808289288) (lf 68726792429645) (lf 68726792429645))) (node (node (lf 9597722763) (lf 783720904101576748) (lf 9597722763) (lf 9597722763)) (node (lf 59926403915789) (lf 9298059818845317169180) (lf 59926403915789) (lf 59926403915789)) (node (lf 14832672917) (lf 891797948303196180) (lf 14832672917) (lf 14832672917)) (node (lf 7852597337) (lf 134149948997646) (lf 7852597337) (lf 7852597337))) (node (node (lf 12013707411) (lf 123156241842252) (lf 12013707411) (lf 12013707411)) (node (lf 6936804533563976614036) (lf 1080956277062369320) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 1728715) (lf 1130504672680280102) (lf 1728715) (lf 1728715)) (node (lf 3522845) (lf 130855037943876) (lf 3522845) (lf 3522845))) (node (node (lf 119307280507029) (lf 8855211853688846254096) (lf 119307280507029) (lf 119307280507029)) (node (lf 16980091061) (lf 8855337974269622157364) (lf 16980091061) (lf 16980091061)) (node (lf 1876069) (lf 1071975468972752984) (lf 1876069) (lf 1876069)) (node (lf 3391835) (lf 140753998643256) (lf 3391835) (lf 3391835)))) (node (node (node (lf 4764852231) (lf 83567984533528) (lf 4764852231) (lf 4764852231)) (node (lf 1384489) (lf 1134990677303197720) (lf 1384489) (lf 1384489)) (node (lf 12249124496039062568972) (lf 1130504670935449612) (lf 12249124496039062568972) (lf 12249124496039062568972)) (node (lf 7584210991) (lf 8560181037701221892104) (lf 7584210991) (lf 7584210991))) (node (node (lf 95117487743115) (lf 1080958476085649452) (lf 95117487743115) (lf 95117487743115)) (node (lf 131403384938639) (lf 774706001621647390) (lf 131403384938639) (lf 131403384938639)) (node (lf 135804250415303) (lf 1130522263792844822) (lf 135804250415303) (lf 135804250415303)) (node (lf 141304224653501) (lf 107762072190996) (lf 141304224653501) (lf 141304224653501))) (node (node (lf 86321931657349) (lf 1135039055815114819) (lf 86321931657349) (lf 86321931657349)) (node (lf 532537) (lf 8855220876281263800364) (lf 532537) (lf 532537)) (node (lf 2072797) (lf 140754334040102) (lf 2072797) (lf 2072797)) (node (lf 3309863) (lf 130857453863016) (lf 3309863) (lf 3309863))) (node (node (lf 253979) (lf 79169937997840) (lf 253979) (lf 253979)) (node (lf 1613893) (lf 123151745384512) (lf 1613893) (lf 1613893)) (node (lf 15906676901) (lf 1099008061853302892) (lf 15906676901) (lf 15906676901)) (node (lf 3342697) (lf 8707908146763358076998) (lf 3342697) (lf 3342697)))) (node (node (node (lf 22541666164743) (lf 107212853215260) (lf 22541666164743) (lf 22541666164743)) (node (lf 3825541129) (lf 8855193845887406506012) (lf 3825541129) (lf 3825541129)) (node (lf 1071978770662473870) (lf 698139315632504846) (lf 1071978770662473870) (lf 1071978770662473870)) (node (lf 132507192107241) (lf 1108016359344553992) (lf 132507192107241) (lf 132507192107241))) (node (node (lf 9961448981879765196806) (lf 98960543318068) (lf 9961448981879765196806) (lf 9961448981879765196806)) (node (lf 4362444841) (lf 86866519392286) (lf 4362444841) (lf 4362444841)) (node (lf 5973401673) (lf 13288824902) (lf 5973401673) (lf 5973401673)) (node (lf 141304157569248) (lf 7305658333195195957270) (lf 141304157569248) (lf 141304157569248))) (node (node (lf 2080563219) (lf 6420169578360718196752) (lf 2080563219) (lf 2080563219)) (node (lf 417835) (lf 9298059827641410191404) (lf 417835) (lf 417835)) (node (lf 1843297) (lf 1130512371275055172) (lf 1843297) (lf 1843297)) (node (lf 3506491) (lf 8781541981979301953572) (lf 3506491) (lf 3506491))) (node (node (lf 8117414155484147122316) (lf 6346382606463792283672) (lf 8117414155484147122316) (lf 8117414155484147122316)) (node (lf 127008023060679) (lf 9298239987019668127816) (lf 127008023060679) (lf 127008023060679)) (node (lf 16040911047) (lf 6124958618387998687240) (lf 16040911047) (lf 16040911047)) (node (lf 3187075) (lf 1108019664321937512) (lf 3187075) (lf 3187075)))))) (node (node (node (node (node (lf 77978150488493595035746308) (lf 3473789) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 105014031999119) (lf 8264843990133075312664) (lf 105014031999119) (lf 105014031999119)) (node (lf 8486466154191170060422) (lf 8855446079352376918102) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 9076870068535266164902) (lf 1107963582785634312) (lf 9076870068535266164902) (lf 9076870068535266164902))) (node (node (lf 79791760605864921497911300) (lf 963856087936163868) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (node (lf 92919941079177) (lf 774704902915325980) (lf 92919941079177) (lf 92919941079177)) (node (lf 1843345) (lf 738675560569667598) (lf 1843345) (lf 1843345)) (node (lf 17248952559) (lf 90169349013516) (lf 17248952559) (lf 17248952559))) (node (node (lf 96216999387271) (lf 1008905279020367907) (lf 96216999387271) (lf 96216999387271)) (node (lf 7583670289) (lf 900806791993557022) (lf 7583670289) (lf 7583670289)) (node (lf 5973286937) (lf 16846225512) (lf 5973286937) (lf 5973286937)) (node (lf 3227907) (lf 118758262374436) (lf 3227907) (lf 3227907))) (node (node (lf 118207768879251) (lf 8264843985735028801552) (lf 118207768879251) (lf 118207768879251)) (node (lf 1548459) (lf 8855446056262632734764) (lf 1548459) (lf 1548459)) (node (lf 193520556802136) (lf 1130531062973005892) (lf 193520556802136) (lf 193520556802136)) (node (lf 3440961) (lf 8707908128071660404772) (lf 3440961) (lf 3440961)))) (node (node (node (lf 1409359877) (lf 711647910458277904) (lf 1409359877) (lf 1409359877)) (node (lf 88255274414894044227608610) (lf 774702703086764056) (lf 88255274414894044227608610) (lf 88255274414894044227608610)) (node (lf 14564270279) (lf 1130504670667014152) (lf 14564270279) (lf 14564270279)) (node (lf 1925227) (lf 108860778528776) (lf 1925227) (lf 1925227))) (node (node (lf 110511187435657) (lf 878296496611885096) (lf 110511187435657) (lf 110511187435657)) (node (lf 90068884478223274941366282) (lf 8855247889082935050268) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 16443449555) (lf 1098963530759962638) (lf 16443449555) (lf 16443449555)) (node (lf 16980549861) (lf 7231799294908138962958) (lf 16980549861) (lf 16980549861))) (node (node (lf 1140973577) (lf 138551552344128) (lf 1140973577) (lf 1140973577)) (node (lf 31339638464533) (lf 774711499985092648) (lf 31339638464533) (lf 31339638464533)) (node (lf 778267) (lf 1130512369127571492) (lf 778267) (lf 778267)) (node (lf 3244303) (lf 118759604551736) (lf 3244303) (lf 3244303))) (node (node (lf 31337759301641) (lf 756683907336044560) (lf 31337759301641) (lf 31337759301641)) (node (lf 4362575917) (lf 1008901980485681198) (lf 4362575917) (lf 4362575917)) (node (lf 1876131) (lf 1130533262130511942) (lf 1876131) (lf 1876131)) (node (lf 3391821) (lf 8781713119864653971494) (lf 3391821) (lf 3391821)))) (node (node (node (lf 11074183301) (lf 1134986279256612880) (lf 11074183301) (lf 11074183301)) (node (lf 1368103) (lf 900803493190172696) (lf 1368103) (lf 1368103)) (node (lf 8560262138234951729288) (lf 138005219180552) (lf 8560262138234951729288) (lf 8560262138234951729288)) (node (lf 139104127639725) (lf 7969741112153366380552) (lf 139104127639725) (lf 139104127639725))) (node (node (lf 1155085) (lf 94562496806956) (lf 1155085) (lf 1155085)) (node (lf 1062952877763674252) (lf 8265105201110486532124) (lf 1062952877763674252) (lf 1062952877763674252)) (node (lf 1098997070428668052) (lf 1130533258775068692) (lf 1098997070428668052) (lf 1098997070428668052)) (node (lf 1693417238545760312) (lf 7969876223440722624526) (lf 1693417238545760312) (lf 1693417238545760312))) (node (node (lf 15944596496403) (lf 138551552344140) (lf 15944596496403) (lf 15944596496403)) (node (lf 9002857885867424645268) (lf 9298059825442386935848) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 9224371956932425629850) (lf 972868789379727398) (lf 9224371956932425629850) (lf 9224371956932425629850)) (node (lf 3522847) (lf 127556637229126) (lf 3522847) (lf 3522847))) (node (node (lf 119307280490633) (lf 783705505100316688) (lf 119307280490633) (lf 119307280490633)) (node (lf 12819218590) (lf 8265105214304626065460) (lf 12819218590) (lf 12819218590)) (node (lf 7315693637) (lf 1130533264412213352) (lf 7315693637) (lf 7315693637)) (node (lf 3375457) (lf 8707836088069808390212) (lf 3375457) (lf 3375457)))) (node (node (node (lf 10134560903) (lf 1080947480969371672) (lf 10134560903) (lf 10134560903)) (node (lf 3825541159) (lf 9298239960631389061144) (lf 3825541159) (lf 3825541159)) (node (lf 1958091) (lf 972862741059141644) (lf 1958091) (lf 1958091)) (node (lf 16175194343) (lf 1153030365385375752) (lf 16175194343) (lf 16175194343))) (node (node (lf 95118293049477) (lf 900827139535339566) (lf 95118293049477) (lf 95118293049477)) (node (lf 1071961176664227982) (lf 9297933719155262193694) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 135804116164759) (lf 138005219295254) (lf 135804116164759) (lf 135804116164759)) (node (lf 25636487262) (lf 130851816718356) (lf 25636487262) (lf 25636487262))) (node (node (lf 12147957909) (lf 6420151563962208682000) (lf 12147957909) (lf 12147957909)) (node (lf 3825639449) (lf 8855247897879028072492) (lf 3825639449) (lf 3825639449)) (node (lf 794719) (lf 1130522266074546232) (lf 794719) (lf 794719)) (node (lf 3211569) (lf 17181802604) (lf 3211569) (lf 3211569))) (node (node (lf 1286173) (lf 7896107262643771342864) (lf 1286173) (lf 1286173)) (node (lf 15369576645) (lf 1135024762163740736) (lf 15369576645) (lf 15369576645)) (node (lf 7449944167) (lf 140753461534830) (lf 7449944167) (lf 7449944167)) (node (lf 3342701) (lf 140753998757958) (lf 3342701) (lf 3342701))))) (node (node (node (node (lf 1335429) (lf 3383707) (lf 1335429) (lf 1335429)) (node (lf 999903581552459918) (lf 6420178589958019465240) (lf 999903581552459918) (lf 999903581552459918)) (node (lf 40136939708425) (lf 2056219) (lf 40136939708425) (lf 40136939708425)) (node (lf 7047028777) (lf 7305577260705321746440) (lf 7047028777) (lf 7047028777))) (node (node (lf 84122371432583) (lf 1080949679992627228) (lf 84122371432583) (lf 84122371432583)) (node (lf 128104447402121) (lf 9297933718055750565916) (lf 128104447402121) (lf 128104447402121)) (node (lf 16174882961) (lf 1130504671069667342) (lf 16174882961) (lf 16174882961)) (node (lf 17248952553) (lf 108861046964236) (lf 17248952553) (lf 17248952553))) (node (node (lf 11745239183) (lf 109955995164736) (lf 11745239183) (lf 11745239183)) (node (lf 7583834129) (lf 1008893184392658974) (lf 7583834129) (lf 7583834129)) (node (lf 14564384921) (lf 16846274670) (lf 14564384921) (lf 14564384921)) (node (lf 3449251) (lf 16510124068) (lf 3449251) (lf 3449251))) (node (node (lf 118208171532435) (lf 6420178585559972954128) (lf 118208171532435) (lf 118208171532435)) (node (lf 1564843) (lf 810743595539005486) (lf 1564843) (lf 1564843)) (node (lf 17248821469) (lf 1130534361507938372) (lf 17248821469) (lf 17248821469)) (node (lf 3178821) (lf 7969876236634862157862) (lf 3178821) (lf 3178821)))) (node (node (node (lf 2483134469) (lf 783705504496336912) (lf 2483134469) (lf 2483134469)) (node (lf 99517413531813) (lf 9297933715856727310360) (lf 99517413531813) (lf 99517413531813)) (node (lf 119310502125705) (lf 1130512367248523272) (lf 119310502125705) (lf 119310502125705)) (node (lf 15906726091) (lf 130851011411976) (lf 15906726091) (lf 15906726091))) (node (node (lf 7379382255801213173892) (lf 92369916100648) (lf 7379382255801213173892) (lf 7379382255801213173892)) (node (lf 11745452171) (lf 1008892084880932892) (lf 11745452171) (lf 11745452171)) (node (lf 16443400341) (lf 1130485979774369812) (lf 16443400341) (lf 16443400341)) (node (lf 1135041812513980596) (lf 101164599672846) (lf 1135041812513980596) (lf 1135041812513980596))) (node (node (lf 9731956873) (lf 1008916280780783688) (lf 9731956873) (lf 9731956873)) (node (lf 93089501971846011145191444) (lf 783718698434543656) (lf 93089501971846011145191444) (lf 93089501971846011145191444)) (node (lf 1810635) (lf 1062939682415673380) (lf 1810635) (lf 1810635)) (node (lf 3162391) (lf 134152767569976) (lf 3162391) (lf 3162391))) (node (node (lf 48929945329673) (lf 9297915697060171284496) (lf 48929945329673) (lf 48929945329673)) (node (lf 4094074909) (lf 9298167915131978907694) (lf 4094074909) (lf 4094074909)) (node (lf 1892515) (lf 1130537660177088582) (lf 1892515) (lf 1892515)) (node (lf 3277139) (lf 8560262128882793775160) (lf 3277139) (lf 3277139)))) (node (node (node (lf 1105927) (lf 774702703288090648) (lf 1105927) (lf 1105927)) (node (lf 127005338443943) (lf 1080947480969347096) (lf 127005338443943) (lf 127005338443943)) (node (lf 15772246155) (lf 698139315498287116) (lf 15772246155) (lf 15772246155)) (node (lf 1135039063399416036) (lf 1153022668803866632) (lf 1135039063399416036) (lf 1135039063399416036))) (node (node (lf 42333143965709) (lf 94568939356204) (lf 42333143965709) (lf 42333143965709)) (node (lf 3154468903) (lf 9298167905236374257692) (lf 3154468903) (lf 3154468903)) (node (lf 48934106488855) (lf 747682760361295894) (lf 48934106488855) (lf 48934106488855)) (node (lf 2072701) (lf 1153040261392826382) (lf 2072701) (lf 2072701))) (node (node (lf 10182836929063844724740) (lf 1135024762163740739) (lf 10182836929063844724740) (lf 10182836929063844724740)) (node (lf 170428060811286) (lf 8855446054063609479208) (lf 170428060811286) (lf 170428060811286)) (node (lf 6510321693) (lf 1062940781927301158) (lf 6510321693) (lf 6510321693)) (node (lf 3260709) (lf 17181491270) (lf 3260709) (lf 3260709))) (node (node (lf 972861642219094152) (lf 9297942718657935556624) (lf 972861642219094152) (lf 972861642219094152)) (node (lf 581699) (lf 9298239976024551850036) (lf 581699) (lf 581699)) (node (lf 6778560549) (lf 1130537662458789992) (lf 6778560549) (lf 6778560549)) (node (lf 3514795) (lf 1153051260133146692) (lf 3514795) (lf 3514795)))) (node (node (node (lf 11208351879) (lf 756694358065217564) (lf 11208351879) (lf 11208351879)) (node (lf 57727112241161) (lf 7379409283991684235292) (lf 57727112241161) (lf 57727112241161)) (node (lf 1630351) (lf 1062934733606715404) (lf 1630351) (lf 1630351)) (node (lf 16040911023) (lf 1153040260990173192) (lf 16040911023) (lf 16040911023))) (node (node (lf 774704907479523466) (lf 107214061273134) (lf 774704907479523466) (lf 774704907479523466)) (node (lf 7583686701) (lf 8264925058224903012382) (lf 7583686701) (lf 7583686701)) (node (lf 8191327264458147414166) (lf 16845684774) (lf 8191327264458147414166) (lf 8191327264458147414166)) (node (lf 25636487262) (lf 8707908119275567382548) (lf 25636487262) (lf 25636487262))) (node (node (lf 12147925125) (lf 684626313297985552) (lf 12147925125) (lf 12147925125)) (node (lf 101716973658265) (lf 963864884029161516) (lf 101716973658265) (lf 101716973658265)) (node (lf 778271) (lf 1071957876786708536) (lf 778271) (lf 778271)) (node (lf 3424565) (lf 17181868148) (lf 3424565) (lf 3424565))) (node (node (lf 10478164998020038606860) (lf 1008885487811264528) (lf 10478164998020038606860) (lf 10478164998020038606860)) (node (lf 1630279) (lf 1008916274136842312) (lf 1630279) (lf 1630279)) (node (lf 7449927719) (lf 17181925622) (lf 7449927719) (lf 7449927719)) (node (lf 3285391) (lf 1153051261475323992) (lf 3285391) (lf 3285391))))) (node (node (node (node (lf 1335431) (lf 3539327) (lf 1335431) (lf 1335431)) (node (lf 352291) (lf 8264852997332330070040) (lf 352291) (lf 352291)) (node (lf 57730333745221) (lf 698139315229851656) (lf 57730333745221) (lf 57730333745221)) (node (lf 128108474212521) (lf 6124994647185017716744) (lf 128108474212521) (lf 128108474212521))) (node (node (lf 110511187370119) (lf 107212987432990) (lf 110511187370119) (lf 110511187370119)) (node (lf 128105521160329) (lf 783712102170083356) (lf 128105521160329) (lf 128105521160329)) (node (lf 12470512451469747699730) (lf 1130512367651176462) (lf 12470512451469747699730) (lf 12470512451469747699730)) (node (lf 16443662515) (lf 134149814779916) (lf 16443662515) (lf 16443662515))) (node (node (lf 96217938911367) (lf 117653516083264) (lf 96217938911367) (lf 96217938911367)) (node (lf 1466419) (lf 8855401012569777553438) (lf 1466419) (lf 1466419)) (node (lf 15101272217) (lf 2097179) (lf 15101272217) (lf 15101272217)) (node (lf 3211529) (lf 108862791794726) (lf 3211529) (lf 3211529))) (node (node (lf 963857191877664914) (lf 711647911062257680) (lf 963857191877664914) (lf 963857191877664914)) (node (lf 1466523) (lf 900815587818078254) (lf 1466523) (lf 1466523)) (node (lf 876645) (lf 138005219672132) (lf 876645) (lf 876645)) (node (lf 3293509) (lf 1153029267886997542) (lf 3293509) (lf 3293509)))) (node (node (node (lf 4630814725) (lf 900827137522073616) (lf 4630814725) (lf 4630814725)) (node (lf 125906229469349) (lf 7895990173451506008088) (lf 125906229469349) (lf 125906229469349)) (node (lf 13490495625) (lf 1130531058946473992) (lf 13490495625) (lf 13490495625)) (node (lf 68727060930637) (lf 7305649318299359805448) (lf 68727060930637) (lf 68727060930637))) (node (node (lf 7379454317793767399556) (lf 1008913530189774888) (lf 7379454317793767399556) (lf 7379454317793767399556)) (node (lf 3020201997) (lf 7896107269240841109532) (lf 3020201997) (lf 3020201997)) (node (lf 14564237461) (lf 1130504671472320532) (lf 14564237461) (lf 14564237461)) (node (lf 135805928259798) (lf 127552879132686) (lf 135805928259798) (lf 135805928259798))) (node (node (lf 1543675923) (lf 1135017070347386952) (lf 1543675923) (lf 1543675923)) (node (lf 134702591025317) (lf 8264952085320225423400) (lf 134702591025317) (lf 134702591025317)) (node (lf 1827019) (lf 135250937339940) (lf 1827019) (lf 1827019)) (node (lf 3440925) (lf 118760409858116) (lf 3440925) (lf 3440925))) (node (node (lf 10330573028832560988168) (lf 7379472327789397770256) (lf 10330573028832560988168) (lf 10330573028832560988168)) (node (lf 8389107741) (lf 1080962874132135988) (lf 8389107741) (lf 8389107741)) (node (lf 1990851) (lf 1044953871208480856) (lf 1990851) (lf 1990851)) (node (lf 3178841) (lf 1153051259327840312) (lf 3178841) (lf 3178841)))) (node (node (node (lf 4764803079) (lf 107212584779800) (lf 4764803079) (lf 4764803079)) (node (lf 8486285992611741450374) (lf 9298059816646293913624) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 59929625468941) (lf 747682759690207244) (lf 59929625468941) (lf 59929625468941)) (node (lf 1135037413930598572) (lf 8707745983091911983112) (lf 1135037413930598572) (lf 1135037413930598572))) (node (node (lf 80999653353768227677749252) (lf 1008900880973979692) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 61026049810471) (lf 7379454321087469649950) (lf 61026049810471) (lf 61026049810471)) (node (lf 119311441748167) (lf 891797948437413910) (lf 119311441748167) (lf 119311441748167)) (node (lf 1711436585126035516) (lf 82473304375316) (lf 1711436585126035516) (lf 1711436585126035516))) (node (node (lf 99516339626131) (lf 1135030262339436640) (lf 99516339626131) (lf 99516339626131)) (node (lf 466997) (lf 783720897457799212) (lf 466997) (lf 466997)) (node (lf 1843421) (lf 1098969578946330662) (lf 1843421) (lf 1843421)) (node (lf 3211559) (lf 16510550104) (lf 3211559) (lf 3211559))) (node (node (lf 972878684850651272) (lf 8264952072126085890064) (lf 972878684850651272) (lf 972878684850651272)) (node (lf 1630403) (lf 1080973869248479296) (lf 1630403) (lf 1630403)) (node (lf 15638241445) (lf 140754334580840) (lf 15638241445) (lf 15638241445)) (node (lf 3178857) (lf 8781623065464292442182) (lf 3178857) (lf 3178857)))) (node (node (node (lf 13356032135) (lf 783712101566103580) (lf 13356032135) (lf 13356032135)) (node (lf 31338833158153) (lf 6346436651858344083484) (lf 31338833158153) (lf 31338833158153)) (node (lf 13624729743) (lf 1098963530625744908) (lf 13624729743) (lf 13624729743)) (node (lf 7584211053) (lf 9003074032256896827400) (lf 7584211053) (lf 7584211053))) (node (node (lf 25840603766799) (lf 1080959575597277230) (lf 25840603766799) (lf 25840603766799)) (node (lf 4362461201) (lf 8264952079822667284510) (lf 4362461201) (lf 4362461201)) (node (lf 9076798001593970114710) (lf 13154607172) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 17249042656) (lf 127553416003606) (lf 17249042656) (lf 17249042656))) (node (node (lf 47830836387863) (lf 5829873768000938803216) (lf 47830836387863) (lf 47830836387863)) (node (lf 12416516248) (lf 900814488574951468) (lf 12416516248) (lf 12416516248)) (node (lf 1827031) (lf 140749837656120) (lf 1827031) (lf 1827031)) (node (lf 3359035) (lf 1153022670682914852) (lf 3359035) (lf 3359035))) (node (node (lf 990878240020267148) (lf 9298167898639304491024) (lf 990878240020267148) (lf 990878240020267148)) (node (lf 98531217821732469624815622) (lf 8855401035659521736776) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 15638257863) (lf 5534662808028219293704) (lf 15638257863) (lf 15638257863)) (node (lf 3252619) (lf 8781713156148537688168) (lf 3252619) (lf 3252619))))) (node (node (node (node (lf 1597587) (lf 684626312694005776) (lf 1597587) (lf 1597587)) (node (lf 1400995) (lf 7379454317788934766616) (lf 1400995) (lf 1400995)) (node (lf 13490512069) (lf 1130493675550572552) (lf 13490512069) (lf 13490512069)) (node (lf 8855486620552901755048) (lf 90169080578056) (lf 8855486620552901755048) (lf 8855486620552901755048))) (node (node (lf 92919001325701) (lf 1008913529518686238) (lf 92919001325701) (lf 92919001325701)) (node (lf 1044936279962468488) (lf 810733699129049116) (lf 1044936279962468488) (lf 1044936279962468488)) (node (lf 16309215443) (lf 1130531059349127182) (lf 16309215443) (lf 16309215443)) (node (lf 8389566565) (lf 7305793435686459179020) (lf 8389566565) (lf 8389566565))) (node (node (lf 6420178585566483398790) (lf 123158389325888) (lf 6420178585566483398790) (lf 6420178585566483398790)) (node (lf 16308936883) (lf 6420241649148895789096) (lf 16308936883) (lf 16308936883)) (node (lf 778333) (lf 828752501791981604) (lf 778333) (lf 778333)) (node (lf 3195149) (lf 16510140454) (lf 3195149) (lf 3195149))) (node (node (lf 1253401) (lf 6346436645261274316816) (lf 1253401) (lf 1253401)) (node (lf 2056347) (lf 1080959575597252654) (lf 2056347) (lf 2056347)) (node (lf 1892581) (lf 1130522267014070342) (lf 1892581) (lf 1892581)) (node (lf 3227975) (lf 8781623047872106397734) (lf 3227975) (lf 3227975)))) (node (node (node (lf 13221568645) (lf 1008885487811190800) (lf 13221568645) (lf 13221568645)) (node (lf 8412526040113757855906) (lf 810731500105793560) (lf 8412526040113757855906) (lf 8412526040113757855906)) (node (lf 15638143177) (lf 1130534357481406472) (lf 15638143177) (lf 15638143177)) (node (lf 68726792233005) (lf 9002749773083725561864) (lf 68726792233005) (lf 68726792233005))) (node (node (lf 13624254603) (lf 783720897659125804) (lf 13624254603) (lf 13624254603)) (node (lf 130303739076749) (lf 963856087936237596) (lf 130303739076749) (lf 130303739076749)) (node (lf 16443285653) (lf 1130512368053829652) (lf 16443285653) (lf 16443285653)) (node (lf 7852597305) (lf 16509943822) (lf 7852597305) (lf 7852597305))) (node (node (lf 14161191059) (lf 123151745384515) (lf 14161191059) (lf 14161191059)) (node (lf 9002857885867424759972) (lf 900812289551695912) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 2056403) (lf 882796796832153638) (lf 2056403) (lf 2056403)) (node (lf 3359007) (lf 134153572876356) (lf 3359007) (lf 3359007))) (node (node (lf 101715094462601) (lf 9297933711458680799248) (lf 101715094462601) (lf 101715094462601)) (node (lf 12684992669) (lf 9298059832039456702516) (lf 12684992669) (lf 12684992669)) (node (lf 7315726437) (lf 1130534362850115672) (lf 7315726437) (lf 7315726437)) (node (lf 3473755) (lf 7969885260326791331908) (lf 3473755) (lf 3473755)))) (node (node (node (lf 2617434119) (lf 107212584878104) (lf 2617434119) (lf 2617434119)) (node (lf 2751782949) (lf 8265105198911463276568) (lf 2751782949) (lf 2751782949)) (node (lf 12249124504285601153036) (lf 882790748511567884) (lf 12249124504285601153036) (lf 12249124504285601153036)) (node (lf 7449927727) (lf 8707754990291166740488) (lf 7449927727) (lf 7449927727))) (node (node (lf 95118293049483) (lf 1080971124496269356) (lf 95118293049483) (lf 95118293049483)) (node (lf 855780147877691534) (lf 7379472335485979164702) (lf 855780147877691534) (lf 855780147877691534)) (node (lf 119311441649815) (lf 1044920335768289302) (lf 119311441649815) (lf 119311441649815)) (node (lf 9445872513900345131196) (lf 108861583835156) (lf 9445872513900345131196) (lf 9445872513900345131196))) (node (node (lf 99516339658901) (lf 5756068777307456864272) (lf 99516339658901) (lf 99516339658901)) (node (lf 466985) (lf 9297942734051098345516) (lf 466985) (lf 466985)) (node (lf 1810589) (lf 882806692436803640) (lf 1810589) (lf 1810589)) (node (lf 3326247) (lf 16510681192) (lf 3326247) (lf 3326247))) (node (node (lf 1286299) (lf 1008885487811166224) (lf 1286299) (lf 1286299)) (node (lf 42336097181701) (lf 131948912148544) (lf 42336097181701) (lf 42336097181701)) (node (lf 16443547845) (lf 1130537662727225452) (lf 16443547845) (lf 16443547845)) (node (lf 3178861) (lf 1153049061244076102) (lf 3178861) (lf 3178861)))) (node (node (node (lf 22541666230281) (lf 900805692213452828) (lf 22541666230281) (lf 22541666230281)) (node (lf 7046897705) (lf 6420241642551826022428) (lf 7046897705) (lf 7046897705)) (node (lf 1843401) (lf 698140415144149006) (lf 1843401) (lf 1843401)) (node (lf 141303419363565) (lf 140753998249992) (lf 141303419363565) (lf 141303419363565))) (node (node (lf 87420906365067) (lf 107214463828020) (lf 87420906365067) (lf 87420906365067)) (node (lf 3020234769) (lf 963857187447767070) (lf 3020234769) (lf 3020234769)) (node (lf 48934106505241) (lf 16845946950) (lf 48934106505241) (lf 48934106505241)) (node (lf 3162371) (lf 91270471270436) (lf 3162371) (lf 3162371))) (node (node (lf 47830836371475) (lf 6641530507245635469328) (lf 47830836371475) (lf 47830836371475)) (node (lf 417819) (lf 1008900880974053420) (lf 417819) (lf 417819)) (node (lf 1585320401457348696) (lf 972885277557686299) (lf 1585320401457348696) (lf 1585320401457348696)) (node (lf 3522875) (lf 9002902910864219226148) (lf 3522875) (lf 3522875))) (node (node (lf 1302559) (lf 6420169582758764707864) (lf 1302559) (lf 1302559)) (node (lf 118210990497927) (lf 1008923970718318668) (lf 118210990497927) (lf 118210990497927)) (node (lf 16040911015) (lf 7969633025762309292040) (lf 16040911015) (lf 16040911015)) (node (lf 3219847) (lf 140753999036520) (lf 3219847) (lf 3219847)))))))
set_option maxRecDepth 524288 in
private def p31992 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x45a62e8862d0cfa194a8b3c71d0f021e8c1f9c3cf07e545960e3803b015d419e10e9066a12306e405944cb843a4242263c4c70a5a132a8b1c683216d45861fa915f81f61c9c3cf51478bea187229bc53d0a6e13b23c8c61d0b760ac433282e48ecb1e443ff8063228d1d563b28754a2bb17c403184f4a29317e4147843d22911cbe3fe872ea2b70f5402283eca26744cc04451598c52190a8abc4cd0d69443e2fb83d7085a443a8aac5ad0b5e0082897d12f0f41450e2ea9142a2a7138c2a3509387ae17d42169092a2a317b4330514f8bda0fd28a6c05707e9452e10e8258a293175431051478f3a3fca046c62d0ca5022e0458001011945161698660a287108c30d51418be242fa89fc3cd227144f639a8740a187430c3c8513b8056449289cc02b07c5426e2fc909aa26f0b4412551358f4244bc12551338e3a1e043d18ff2a26341a43ce44f589ea1d7a897c7c50eb944b62fd904d225716c43385129a1661f5a893c2d3049544961e685cb07c513d63c087a307e913ce279853509e9448e2879094a2431a542ef85baa23f1f6c88ec0890e371f1438d511b8382019c05951198c0201ac2035117807204ac87351158ba61882855c2132155444e0cc8197001a043405751118eb21c9e3fb8726a21f137c203510d801a00240c9510b80120652884c21504da092c8658088a20f0a5c22280b4868f08d40b78343868e0e141a1510583ba159c37590130405440e2bb83fb09d9419e03b9066a203062c2bc84f0a1ff05842af84c4a1fb10d42ea861a8cb30eac1d283a716d1066e0cd8edb035e3c9a0cdc1ad03663b820cbc19b002a065a32ac6590b42195287dc5e3048943e62af81f6895b12b42a350f78c5a19c287ac6950d5d43ce34a85df0d5d43c60898020a1df284c1a98a1083f7077c0fd47dd8f021f72380c7010fad08a6109802f057a08a20fdc55f03f543b634a904ca1d702f408f50e98aee151a873c0bd01d91ae636486f68d6b1ad42d586b8a1bf056486f425b843a180c12d477f902e0e043c6877ea1cb0d3c871c8130eeb1fec3ba50e18946157c0ac84c4a1bf157c80450dd85860b2c15580ea841f0f1410750db83be07ea86cc0bd01d5435e0f281df01d5435610f82ab004142fe02b90be8f371c54380c7010f360fd27f9c5f107eb0f3c1fa4fbb809213127d8cfbb0d7e1af47d84fbb9f761b0c7f950d3879e018c1fb50d180aa018c73150cf87120e6c16050cd843a17fc2dd50cba03e1c52864c28b0bfe01a412b50c780ca0302862c0870e971d2c861c7ff0e2d1da63fb8768a1831844125901f0fad1d963fe8764a17f0f3c1fa8087217b1e6c3fe87148d3316ec36586990a8d42ee36d864ea17310e430d50b78be618723fcc3a907911c3e38787f887c30f341f043f1879e0fc285ac74921671ff43cd50b1842608a2857c067015d129e2538546a15b17cc30d50ab864e1714019822a81830aa4060811e81e71aac37040ef831615e4108400b81de002c07950a983ba05d410150a78d4e1a8c2dd4523876a18fc36b44638f9a1f3c3c4420d83c2083222ec45d0a46118a26ac4d50f661d0a05bc21b007a178419b8291048502d605b800901691c1623784ee8e07001c3828702a14b02fc07650a389ce151a850c583213f1bb484ec80d0f8d1cc63fd8730a13708741468258a1331714114508187ae420284bc46d1d75425624c84f0a127137420344bb895612ec2a350918bf20962847c13b033142361ea821b009600823f4c2a9058113963fe87e888d7119423584e50a8d422e6528ca30a8d422684287d8a10f178c02583ec8f2f1f143cb50858ffe1d2a841c6950d6d420626f8427080d1d4e26e86b68e1b1c343a940c583ca031283bc23100411d1e237846d05c91c4e3a385830e261f4239fd0770e7d41fe3018258a0fb087412d500d8ab6403283dc11d05c941e61df81f8a0ef203c3e3507582d60564010416582aa0594010507384620b02838c11d05520b920fcc55f03f141be8318582841f15ec0f0811d041d41b610e860504b541ae3c987218fee1c823cac14f0f2a1cb63f7872c8fc71fdc3f146e38d921b8a834c7ff0f21419e3028258a0cb1cd43e4506390061f223dac7cf0f691ece38787b2a0b3077c82c50618f2e1f143a8505f8f221ffc3dc505d8ede1fec39b50598ac2416282dc2a9207941661e181faa0af1a841d886d4a0ab0aa417050538bea186a312c59f0d65188e311859f0c4941463888808a09f031c3199044a09b17ec359504b901a2002824c80320870ebc8215047843e08841d0504585520b1a817d02f13d60c0c5bd50438aaa1a8436a5041a05a0f2281fc7850e6b201439a47618e021d84153503d845e0ee4160503b822e083a81cc7850edb20143b6503787b20f6c2a3503587560ea455e503385520ee41d0503183b615540f6502f860a0c3c4db502d90061e12815c3bb2053057c804502786320d3a812c5550da9408e0b381d6a0431d2480fc7fd0ea91e2e389878a8fa71c043e9859ca03b04ec010501b83c2083a80cc4990989200e4028802a02f1e0c80ac80f0e7d404e40a87458f9e1d12406c80f101940461dc82c2a01f20344078782a01b0efc0fd47118e221cea805c3c30ac207e60ef816103f140260ef81f8a00f076c2a783a903d9161e0ee8569040516162c3851f0b094016318839b0a8d) (ReplayFast.packedGroup 6 0x49362e9861aa497173411552498f360222923c5ef04951d6e396875aa48b175421c8620a487021c865824aa48346d4044523f8bae188291ec43f0c4510b62fb842d0c4146d68da8716a47717e4310523988460fb291bc60504ad48ce0289232a46b10243105233a23242f4042523180d202ca857c1c1215d44a689483f4a45f016c913522d805e0adc858522b806a0c9c1155229888a00f414a911aa44f02ec0929110a44b1784121522387724112910c5d7086217dc310521f82ce406290ec1870285486e13582d11661486603381bf0165485e03484caa42b175c12047658b9600d43b25213a10a1f6430850e9893243a2908c0370b9e0f8c193920f8f321c34115520d806e173c8da520b80c617c4893520995ae1d22903c0370b8a48141f1878f20d2407c3ec824b05de1842902c275082e47fa901c49d0285472e2f991caa4031d3c396814ea3ff173c858906107c547f62f1824293cf279c4b68177132947ee1c782c6a3f300fc21b80b0a3ef178c12047658eca0f8a8fac57b041947ce8db9180a3e30acc88b51ef806e0f8a8f6c5eb04de092a8f5c57d0df547a602a826f2311479e2f8806305a644828f2c2dd23c717fc83e510985ba4422254c4b30951420e0309082a2bf017488c82d522bd47863138660a3bf16a4327506b8b8e02ec01882bb01b241ac1f051dd8be6174433e861ca3b71cd480351d9867213028ebc55709852b5e8598ff28f8718b43e14a1f943e2d040bb8ad6a3ab170c3fd51d385a2092a2cbc24b0eb2407c8ba87d70b2e1982383c70701f544461689110a3a300fc1f651cf806a44928e6c31d0285472e341861a8e0f1c9c3835131a2620fda8e4c3ed0bbe13128e3c575041547160359004a38700fc8d94d279a4a349c2a351c18af6082a8dfc70b0eb946f60338198a37700340cc51b9a302170c01a91b78fb246d683483e2a36717541f651a9a02a080a8d1c05b05a217ac12551818b8618428b9c05d226d44868908ff2a2db176c1f6514f81b6008289bcff30be20b4489051358aea406a0fbc55b03ed444607d9111049544863d1875f0495444e3418622a21317fc12b50c1806a0f8a85cc72d000d42662bd901aa077181420350058bee101a394c3d50e51203e30186b2900b10948d440fd80b603f23ffc06d22251ff602a91088ff717ac86047f58b7e45b23f7c5ed22691f5636690048f9f01448c047cd8cee45ca3e2c055226d1f0e1ea91208f83084c84c40f38d9203ca373c56b0dcd1efe2ea90b883db076c0f6420583ba0812113c213044d08b6109822c844b084c112422b842608aa0f7c1db03dd07c60ed81f083d3076c0f441eb83b607aa1f2c3cd07c91ef61a9902684070774101420183ba08021fbc3cf07ed092e10a824a8f770f1481d43f9879e0fe23c6c41723451cf63c6873c8ef71f3c3bd47ab8f9e1f323c0c7cf0f550a9e3c082a68e3b1e0438e470b8f8a1c2a3d0c7c50f411ea63fa87a88edf1fec3b74779900a1de2384c8050e111e9e40287a68efb203c3be4771901e1dc224bc7ef092d1c7e3ff871e8dff1ff437f459d8faa1672294c7c30a511ebe3df85288efb1eec294477b8f8214a23bcc7bd0a51125e3d7849687031df41c047638ef60e02384c77907010a9e3b182a6800f1c2400347078e0e001a37fc6ff000d1c2e3858006a1f3077c87c511980ba453a883c1cb220d43ee1eb9118a193086c87d50ab843a4322114c5c904513fce0318ff281df0784077427984f242aa840c075210140360ef900c8287078c0a1469b8d961a6a12bc21d04ad095610e825483eb077c0fa41f783be07da0fec1df03f9091610d82448487086c121423f843608fa120c21b0481094e10e82528c631b3431846e18d921b8236fc6c90dbd101e1eb840686470884191423d843608f2105c1e1041508460f082108413078410446e58d921b92812c3b720490fb61ea83ec8fdb18043f6509b80e6426a8d8c07720d9421e1ea9086a35f00842d68256a35b126427651ab830a008285dc5d921750b2e2268546858b0b141c382caa35300fc1eb85df07d9469e20b9182a34b02ec07d51a3806a460a860c26b2181468621783d709ba44628cfc62d0c9d46762ed915a8e771cec1c087cf0ef9466e0348259843a17fc12c519980d20a2c83f475f8f021d7a8b6c27f22d9465e2fd86b0a18308541698679218113d62f484f4a32b17a438050a18ace4282894d1290c21464e29e84f6a30b08743018254a0ff087483f5083879e461225ec603210512b625e84aca323085416c824a87c70f341f15139879a170c89c5135842a453c16c9134a31f048c043518d80e6096a8c5c5e907e9165e2cb8610a313009c0d78088a30f04540105185899e0fda893c215224d460e1e685c307c546062f59136a2ff02fc2a3517d8b86179c33c8610a2f704a404351798c5e151a3eec71d0fba18428bbc7dd0e3945b633d8610a2a7430c044510f838a45b23fbd0cb010513a627491528fe701d488744a98952151a23cc4790a8d1fb61eb807509d6101a394c04907d903f616885f1079e45dc3f687f30fee1e043cf872907f2060407e51778c5219dc33047e18ffe1f82391c7fd0e4545d63fb87eca2e70aec2e3845522b145c63aa8314a2df071c8b6c03b016545ae330875f0f021fca3bbc80f0eee0e028a1c5f7228544de10a8269226d)) (q (ReplayFast.packedGroup 6 0x87401083d507ae16944708c6f1b123694018937d1a5e090412e8287051230e46e2812908364dfe2f490bea6fb0f546c480310b4a17fc0ef82b711a221cc067937b1b8a1a14453825d04e6187c2218c38914f0f546c485cf056e00c41eb8da5114e0a3c61c840f26f94dee41683d71b4a0f546c4840d04ea1f0446588a70ea202a438d8c3900ae021a470c3d507ae4de415c85c911a24dec62f8c63006e2384635867b0bd2103413a927fa4261f02470c53307aa0ae4468937b18be00dc1eb8c630b9216942ff83890d0a237c31b8c7b11c21b9493f9163249a316c12e828f081210fc8588c1118ce1d4402b81b322394dee15c85c90b4a0f5c1ea85ff071214cc01784551af64dec6c2868511be18dc6cc88e10dca458c926825d051e1024614937d80ae0c8a9bdc2b907aa19ec46f86871b314de62d283d707aa077c9bc82bb11a221cc22a80cf1a4235ec4168241050e0a246148d85082a19ec465848f11bd4de662f8c6318aa171c120825d050e0a246088c6b0056106c33d85e923e54db61c4839b058e31bc0f181e518e6230410e936d0042097413a85a504823152460cc7318de16fc1c4839b058e078c1c881e518ae0b8416988bd0572315410d908d0042317c1eb8c6300c610343fd48bd83c6079446088bd00414db62f385bf0ce6078c0f2821d00420f541eb8c5f18c6103430887d721664dd49b69377857231529bac21d03c607949ba825d0502304401e80210b4a09029bac1e503c6423462f85e7043a4dcc01083d70b4a318c120840d050e4534608537383ca078c8468c5f007a011c6088c4f083646e29b8c0892536015c626936f88de318a9b6c3d718c6103424088ca81e715741de80f2847f0cdc11f536b81aa07ba9b4c16706de074a9b3c5db0bb2130210fc21f043a0b7a061c55f018602f42a3838b21b54d962a792cca6c741640209332a6c3063c0c88020a6bf159c0ed854f0ef14d7624c850d09854d6e15782e4a6b3159c985909d0b014d5e2bc818b04154d562bc818b04194d4e2a79342a6a3153c9a190650b014d3e2a79343269b41942c1534b840a4d2639f8580a68f143c99c51938aee464c23e5345893215dc1fd850d09de44160b99104a6870ecc06681ee811b1a04046534187861b82371c5610dc54cce2b09332a67f057c1a14f759c763e1c1378f74a66b158499a42e7849a0a62171c2e7071e0b8a99ec16121f14c861dd9320a677121437a5301a6021b5a99cc161098514a63c58528a66f156c815533582be4cce1e19008a663153482b532f8942050a996c03b01614cae28b8592a65301bc12953278cba4c962b786eca6471134062532182be07d296fc14525bd44ae2d5912aa63f154436b531d86721aba3bfc3190efe1baa959c55725654c6e85284a8a633197437453178aba1b8298ac63f0aa21b62371c3c30dc5148e2a88522a6270df415a83308207113408153118c9219142dd530f8ad61baa986c80d2617159c3755309877e03940fa815102ba023c05290d525d54bc61e092f0a607038c98153078bf2186a982c65d0dd94c0e06e80208207040c06253018ef6202297fc56f0dd54bf63c08458a5f3156c97c52fb82e6073a97cd00d2012010406f815100414bde123834ca5eb1dd43a152f18ab24bc2979c5df07d909562ff8254a57f1bac95f86c4a5df0efc97752f18de24b52977c55b25554bae07292eaa5db200482b52eb83ea0b1c160815d0bba090a974c15f06814b9e36d82c2a5cb08bc19f52e3893213ba970c0e520b14b7e34e8340a5bb03940fa52db828a402296cc06f00414b5e2b98592859f0b3c1a652d58c961b8a957c291255d4ade1e292b6a5a713ec2c252d18dd6404c10252cf901a1baa966c14b03d94b2e40892c99006415a963c39505854b16292845ea58705b480452c1a0961b5295fc70f10254af682586eaa5770c643bb52b38ae24aca95cd25508b14ac6958845aa56f042c89a52b58a2e155c2c952b38a16164a958c7a90e714abe01e80b28f6b1ed440a47818f022022956c8070f52117a955c0e521b54aa62ed92a785820ab432752a5898a1304951c04922d93bf62ad90da9c333bf470c806300c2385a70ccefd1c8a017c70c4efd80a6015402b8efca17b015420985f1011242f41fb52a18b9e48b294fc5d7253b00f412051c58862471294dc051024e020a94cc1ad24561d2c04547298baa1ca280ec06d20394a5e2f8824a864748b409490c4827b04f4191529580de4792949c0290252431493852918252022a947c5f30bae4a36342861ea2a700ac0d9915322494a2e2f1843322b544260379108a5131c5480f87cea4f7009c93d5287864e0892942c68521f94a0e13985cd065a020c940c74b0455494e0239252a3df173c8f7527f8ba60a3485b527d8812186a93dc41907c549e6039914aa4ef011c2f0833b048549d62e191b4a4e7049c85f52718b8a48b2937c70924db1e141e4526b8bd2105401492698b8a4972933c025217d49960158088a4c717142f38679242648b28c7c02500a2463a930c28520cd497e26f8421207549763ee808689b3119426bc4d909ae151a900d2010455496e20f915aa4b3175421a915aa4af00ac85f52558f521eba91cc5cd2459132e14484ca88f3175491c447788ee11e2893c5ef224d494e14985d724a30cd4121524f8bde1f12925c3292495) (ReplayFast.packedGroup 6 0x328662f840f26dd31e633b81e503c6423404387170e2a1c6483490b30ed20c5415d8c5f189e171c93d912518ce31dc9ba8c6b051217e421f911498df31cc6c682bb08aa2c9c11a828516c60d5c6b74c3983ca078c846805726de30e42378da8987319dc15d83150ece1f843e68b8188de35ea439c0230a8a14ec2998541226e315469981290cee0c543b3876b0fc21c6c3e68d21009232cc439808300ae11bc693487383c607840cf81a10326333222bc87308ae33a243cc1ad0366069c6598d29199a01243f98d21081e349232fd177010d115e43c887308ae09749c0827304ea095c2fc8c3488af21e460d865f10e6343431491370cee1724114874d0fc6190c22b876911f221e4094913707120e6c16381e503c230e45c08c82987326f409981e115ca120c237848719fa2dec5c38413118b15a49a5465f90f20e241cd82c7084621cc6868677226e14cc29d85450a821f540118c551822172413990b10e92407c61c865f18ae0154893465f8c5219dc62a85c9004609cc85890850fb21d4438d87490426003c0088389072e31bc63585f9051a316c32f8c5f079a23143e986910b76174c30a8c77067e0ca45b348c58bda31e4631909308de319c62681b32535197e62d8c550426003c0088389072e01242ea8c4f067a16ec1938691118a2d5432f87d298df179c30884152362318a61cc38907360b1c0f281e1163e2cac16a8c4d1703122408f487990f2314a46dc1e503c24df243cc423007e0e241cd82c710e6343433b913703ca078443c88db04521d343f187690f9a23e49be8c9091f30b54092831491b700fc0f281e11a4211545ac8b2705aa027408f8c8690f300fc33b88791a42115446d487984ba00fc13a825f11f211546c288791a7d23e633b88db96b2236c5c048ef88aa2c9a46fc1470e15230622a83e490e721cc68648798bf2095a439c1e503c64234211803d07120e6c16386290cee21e44608c1110e6315c12b85e50bf231ac140937290e709a443948c18cee0aec460845516b22e0459388db85e612244dc48c1857619dc6148129118234fc12b86050bf235ec6c2841505022c94595848f133d23061698269163d21e633b8047007a07940f1908d0046097443c82bb118230a465c812911b634fc16985ef00aa0c543aa824a91b709740f281e3211a0a141448d5f1b0a06b42f388cf0fea45dc94848cf882a46c46bd48c188aa171c3e688a78fca1e5c1f2487984ba19dc314803d182221cc62b828918d6179c9b9487385a617bc02a916b0495108e1c4839b058e078c1c881e5084621cc10d8223211a4e0c01083d7114e21e415d937918e6317c6318c5711820b8433b82d318d623e414a86191822103c473487987ae0e6c0ef839118de37646c48da5119e0b846a782d311de035443c48cf8bda00c412e8287051230e46e28129081e015c043867922ee4602453cd0907120e6c16381e503c621cc10d80210446108c1c8937905c2236c9bb487388460e241cd82c703c60e440f29137119e328417282e1043a008443988a718e619dc46f936d18d61a3c63d48a787aa115467b4873a26e077c4398c6f1a5e033c069882d26f6371409788a704e630e2650d13703c607940f088bd26ee236c6ec8d2f05a60b540178d4f1942087408f8021024216b49bd82571b8a097445348db917a233c22a88db0a8a078c29d81e511c2087401083d708f9236e0f181e503c2047c2448483271200842d388db07da4e129c4c3d511be4e1633b8d8ca6ef22f40f181e503c231bc639867705a60b5462b8c4d043a047c010848911bd44de89b937718dd44de15b82bb1a5d238647082d505a2354a470c5450a7614cc2a08c8910e30b4c845442387120e6c16381e307220794470842308e60b7c9c28871043642349c1802107ae4e2462b8c4d18be318c02d9137081a103c635829518214e2615d938b117921c61c8838907360b1c470847305be108c0f181e527120aec43888bd00420f549c5c8cf08aa34fc1688c90a713315c6268c5505a20ae445e487187220e241cd82c711c211cc16f84232712077c15d88710b4e233c22a80cf1056120c24483ed11b619ec6c25389857622f42d785a70d0a236c17d882b270f120c30d538591c2078c0f2825d270a0aec45e82f5270637749c380210d0a236a9c3c68511bd4e0e0f181e527054e1612e8c5704be09ac62a921518d54e0e120821b0b4a0082467c1e303ca233c4688020a7034e0412f827318414e0668e8269183937766ee827504d634726eecd2d04be352a211c38907360b1c47081e303ca31bc6a78ddd0042086c2d38d2f056e097c45293811b12108c6d285f118de086c69782b7114a077c438802f0b4e233c1f680cf081220ac85f80a91871108e1f6842508460a729c0cd4f043634bc12f8c6f25421d2480f938108da36929c0c5f100c64e026eec38907360b1c4708d4f18de0f541eb8d891b4a00c42f880631bba34bc15b85cf04be42c43a4901f2703474c2398ca09bbb353c1eb8da50be20f546c480310b4a0904122825d1bba371414a8c390252103c85f4ddd84ba353c1eb8da500c617c41ea8d89081a37749c087a107e94e0603185f103ca07843ae91a304963284166937d825e047a6eec3d51b120f5c6d2840d0c1209746a78063006230e414f8129066e021c6ee871720d24492470c1e303ca))) (q (q (ReplayFast.packedGroup 6 0x108c22b800502de008c61887d508da30b4348845510e630a42e48049182e08b484287d9047e30d433d82750bd2104430840d98176049406c47d58846115c002816f0faa115434847d5881221cc61485c9086a107c61a8c2d0cf609d42f4921304511a462118457000a0e241cd82c702de0aec2398c15024a04cc4dc45b187120e6c163842308ae00142d88c1a845b172411182bb045208b412e938104ea0cb42ff8c35222a31022d8c16f007e33dc01f803b057611542d88455088211b45bb8cbd081a330c2f98685249a1a422d8c44108da2ddc2d887bf99fa103468245b1807e00ec34885f3222a077c543803b007a0e241cb809f052e28a419e814b16c505be0118c11007e00f401d8c5f226e31540b78c6b0b621a423c8c5330a82130a2d8c5f308861a14926416f8b8e19ec13a87c1210a1f642368c63081a17a4308400598a6115c2118023025200140b785b10ed611cc64e476b80ae19ec2df8281082a17a492e45b180ae0f3c09482bb004602ec2d8876b1b0a012c0248d2d1986084c13982290e921d343a886ff0e421c6c06b814701051dae094840f0fa916c633d85bf050210542f487dd231d05be011846d02520aec6d0867b050205bc3ab8767062a0b342398c952346478c6a1416f8b7e15140f1853b0a6615040f29069210a08a4693908d1af6115420d83e0801f1d4438d9290800b003c13985c9245a1d4438d84570846008c23680050646463c02b8473192900163428389000a09cc2e4922d0e92407c2f982bb07360b1c0b7840f082616c487e8d808b631a142f985b10f7e36422d8c0570d0a09cc2f985b1247a0a343df8d3f0be2474c2398c908b6314cc1c486e504460e5c19f876b065216c45b1476b8f7e357a0b7c2730b9248b43a88797004605bc3df88c11af505be29985411b3a10647dd8d7a800b09cc2e4922d0e9a1c842f981290576008c2e9816f01b2001419184090d0a186a0b7c02302de08fe2f9928482df11542e985c90be61a1430d8273081210a419180571af5003e22b85f30846078c299854103ca003c11f816f211a011c2eb86850c3610fc26146918a66150426445b196ce18dc5b4416f8576008c1c4839b058e14cc68e80550d221b9469a85b10be601ec3428b8321fa1a84026816f16c51a4612e81290ba616c42f9868521fa186c69084090b8e0f8486180868b6317cc22a92851a4108fe00782bb00f6115c1c4839b058e08fc9c085b10ba6458c69c45b1871214cc3728b2d1a721a0c5958637164d08fe22b842307120e6c16381e30a6615040f2908d008e175c2d88691047e1322348c2bb1a76357c13488ee8b630aec13e8690801f115c00785b08d232c9c8b184551b3116c62f9914a801f003c22b85f302520aec211802305124a5464380bb0d0a16c438b871f01b2115487e8d208b63014413e8023010e21e494d400f801e0a241468d1e801f115c2f981290846003c008838907360b1c1c8910904ae1dac2eb86910b621e423eac45520d51dae83f8d368d2344242f9801103c6079484685d7219a1a446468d5f08aa48d48354691872e150483f8c6e88af108c007801107120e6c16385450a760e4429983970a821f5422b82e10ed609743f18273050209f445386911a6637243f28d6e914f0e5c2a08c5518d6316c3f2c5d70bf241fc65046918a661514211853b0a821f541cd839108ae0b843b5825d0fc609cc140827d114e0b94011800f00220e2416381290d221f9422a8b808fcb0aec08789b88d231a446c285c70f9a115420787df8fca1e5c1f046918bda0f3c15d86290bf2353c68f8d5f0bae171c3e684550b761f7c46686910fa5353e2fc83970a8241fc69b85d7194316ec637c23f0d35229e0078011072e15040258c6f1a591f8e3b5825d07360e4422b82e10a6614ec2a285410faa108c0078011072e1f8c45383dd10e609d461a8c6f8bf2175483f85bb0d3610d488a48a78fc6304422b8d0d0cee18a41668c290f9a1f7c272915118dd1f8e1cd839108ae0b940878423007e0e6c1c8845705c21dac68687e310e609c46af91991b291f8e1cd839108ae108c01e91370a66151401d86770c521dac17082cd004614ec2a087e318aa1f343ef84e50cc217b43a38d268fc719dc12e85330a8209d413887e308aa31ac62d84430bf2445488384c48fc7171c31488a70c851dae22b842300461dac3f1887305721724858874909ca328461e803f1b193286166839b072218a433b86610bda31bc01f87471af531be1cd83910e8e30b23f1c39b059a0e4417287e318de18a433b8c7918221f343ef874709ca45446164c79807a33a2637cc3d007a34ca3f1c5c700460ae485887490e9a1d4427287e30f2e31bc4608c7298df18a433b86610f9a17b49b74c39a10a1d9a439c873009600fc60e4873985200f4690476b87360e4422b82e105ca0b3421180230ed644dc43985c921621d243a684e50ed230e418a86730cf619dc6e48c730bf211bc6d480570646104c2078dbd0f7e363261cc39b07220b340948c730e8e18a433b86610bda318a3b5c39b0722115c17082e5059a108c1c482c703c60794846876b025231cc65087470c5219dc63185ed00ae19841fa87f18f421fc23b5c04703ca078c84682cd0046078461c8c6f0cee31e465082bb062a1d9c3b587e10e361f340418cb9033e0684697d10d19a5) (ReplayFast.packedGroup 6 0x30f41cd81d903be0e4461082e127020b4c2f792a1163e29fc3a4874d0532033c06587d30ed20d44188876106360ea493748ed983a17942fc85f718424e0461682d300c64a84810824a917f23b445f92a091db173c01887510f2e49f41f048bb800a22ec8b488ec98a33144209840f1b0131466bd84191b39305e014802518a92e8e13992a091db003c68248bb801e22ec68248bf84ba18723b3c39b07221d9a45dc5f3000a18b4340838907360b042ee83910c3a0a243b3c4730cbf0b7c338419585121872007c0050736078c1c481e5001e0654211908d058241b2211c46d0846106c20a8ca0884730b42068c28832b003c204800507360e2421182c10cbe107420d8415032a319c62a8c5f18c600a4951846f189e12d46ab8c4d18ee0144941819f034231420cac8cf1a1a11bc1408679117606546948767193122ee33c8d210ece32420cac67908de0a041c4839716d2012425a8345032a32cc63e8767856e49c461c88f8832b19e41cd839108de0b9409480250502077c3b382b7190e02ec02882d5117e03545c788bb0296065245fc97d09122a6a45dc0d5029223a447687028ecf19e4094802505021d9c38f908518de321c05d805105aa035c45d88bf16aa052438147678252009438b8767045a23e418a8c7f24be2382467c129004a0a042a2853b0a6615046938d7b1b52367415b927116d2012433c874d0ea232f43b4871b062a08b416682d319ae36c48c68d428cbf0e241cd84230582003c0028397182230f460e8679056e09d4938874d0ed223e460a846f185a10442068c3118522da40248c17096a31041a2832d18921a345b34423801e0e6c0f1839103ca42342118c11187a30a433c840d185a11bc60a82e5024a0b5432f825d04d648dc610465f83ca078c10d83d70042077c32f8b35153608c45ae80d51751197e0f281e304360f5c01081df091226844be89c7046203544d8442383ca078c846839b07220a0420d841518be36346bd81290bce11bc1728c910176014488888cf1a7d065638b8082801f003c60d82811b2a108c01281291b1206549bf8de0832b362460d800f1b2a108c0f281e3211a197c094828107360e442378747032a1c5438d901f0fb636f42138ba319461f3c6a9860521012e8e33c917d17460b54648508199461f3c83e8d529b7b36f48be8d80a0d701440298c99210231fa0cac0252522463c043819f1932014c0ca8c7e9bc300940f281e3211a0a046d48d7b1bb345f42e191b69b13306c0078d95084600940f281e3211a0a046c48ca10b8611cc2368c95236a463a6c4cc1b001e365421181291bb1108e0f281e3211a319c62f8d89084631ca6c4c1e503c6423462f802b0b860a0433c85e722fa36243eb8c6321664532211c02b0845365660d8d950cf2378462a8c730052108e2368c6320d6108a894cc5f20db176c046506b88e6355a6f0cd950cf2306c1408025025241b42368d0c9b2b197c60d8281001e36540128129225241ac89b8de11a5144de1c4839b0582077c2138abb16f603545f851298bd2015c6d680871a521c6c3ed86112302170469084b51a6936561408c6718aa17140148d8918c617a402b91289b130a042368c731b12179c090861122ee3652849c19519a541b69bf906b8502151429d85330a82349c949926300aa01446d48d4323ca32527ddcd7b1b5a34826f0c2812526498c0288dbd08f632626cad371010e067c0298c51832a314232fcc1b1b2a197c6e2c12918a5197e00286810ce60a042a2853b0a66150432f8dc51bb2349c9318da89bb300942114dc598aa318c6d6c05724d5197e00286810502078c0f2908d1b5a317c6398c63005645f402b865e9b5b07940f1908d0ce60a046e28d8d1b5217a46d64dc5804a07940f1908d0ce60a042f38dad217e35ea6d6c0251b4b170c8f94d959836003c68080050d0212246c4c46f084e0e6c1c882e51aae271483688e09aaf049c0948c4c9a9f018c3fd4cad817604948af4ca780ba4582637c27524e1003e002839b03c60e240f28c6f001e304461485db211a0b0460e827524c630f431686bd1882312436d867f0ca132862368d7a801f0a0427c80050736078c1c481e50d861af4650908d0582003c63b8d352526498c02a80511bc2355c8f28ca6801f07940f1908d050212fc6a78c7b1a7232b400792709a9f1b6c3468654995b078c0f0819f035206bc0c98cac994314cc2a08d5f1b2236646508d9498df13e400283dd0d861af46a7828118dd353e2998541184a31046248c451943176434a86db263a130a637c6bd0056353c89c878f20d2407c85987d922fa36948c08dc518de362402b8ca10a0202226c4cd891b59371602a824b05f6021a6d2cd4f227241a43ec917d07ba13e429985410bd217ac2608c6f1b1336c46a18695101d353e01592749943015c1fb4c6f88da11bc639918f194530d631690cc9703130c0f181df0a6615048ec8170832b078c0f084df03292da62ed8b2788660fb2477c6db0981230602b82771181233613688c183660222453c1e303ca455243cc68b247921ce34586228fcb13e426147e38ba21a2c21f861a8fbb174433e861a8fab175421c923a8d231d2c04145b1801e08a222bc9b7150a033c5bb442385024dfa002c0051a1108b602981a10105001621185b1000a1504299816f807e00ec26140058b62)) (q (ReplayFast.packedGroup 6 0x320c6298d0d1a0a486c6568ced117a33f246dc41b083a360245ec077246d22e627f817719b522be682826b19d922ae13482811a9522a633f8d18914b15bc97f9013215120b6637882b98720c52414d1770fe9209613e8d3a8eab0b4c8b891268b6b42e40a7421f8ba2187a054c1a9099e42f2051c68b0c39003e0028c53024a04a4641806518350016002800f0f7e087c2da8409088610ac05180a9050e314c67b8d0519fa33b409285c31a9e320c2398d0c8153028c002800f0f7e087c2da84430812097462988a5024a11cc64140a3800a003c3df821f0b6a02a4051839b03c60e240f287550042086c1608d6910551d5600785b5000a1efc10f80ab0152102412e839b0712077c410882518a620a4160875501aa20b2414c29106c233c23aacce919ee00dc2e790ad254116d600283890736003c2da803d05821d5404687bf043e09741c88c531a1a20a417282e108de0a3c8a688a4905300f467482b711b6320c09282d51b291d56002800f0f7e087c2da803d04ba17443aa8681105222966828c5319d2498c6864829800a1d543408389001e16d401e85d107360b043df821f04ba0e448a6846f0e8e314c6748d0d19060adc09282d51bc11d5600285d10b42167c1c4839b001e16d401e82c10f7e087c629809d007600f412e839b07221d543a388a910521d9a43ac8a510ea103420b8d9c915300ec01e825d07360e441708829851620a2452cd7b1b0a10446c04875a2823682414cd0519d233f46588cf719e21034908475591b607640928c828b6b078c0f285b50b4f16942d380208b6b001400787bf043e0e6c0f1838903ca16d401085b30eaa1a2c14a8c108eab07940f185b5004216cc00287550ca61a3468c475598a607940f185b500420f5c002800f0f7e087c12e854507360e2429d839105660b0414388290eaa35ec69f85e900c643f43df8d3f08e6489c648482987ae352c6d085f100c620a42399227193920a61eb8545073614ec1c890fc8eab0f5c1cd839110520b8446d88e111ce10346a18c951b52468c33c875511f120a61eb839b07221a0423982df105210346a18c950bd648ba437c05b222120a649988e705f224422dac005001e0e6c1c481df0722086c10e85b50582194c046868d05c2236c47088bd10ea23ac06a8c7a8f7f176c01f843707d9087e89b800f07360e241c887bf043608741608ddd114a20a415b821f11b611cc170421f843a315c1c8821f189a0b44454482983be21bc10d8c5501aa22ba3dfc8ab07120e6c0078829007a0b040119139226e31e46298cf7056e31bc3a687510ed21e5c8d38d0108822c943df846d08de3434641867911f122ae0078829007a44e413a8ce8905344e40f281e3004220a413588a7229633b2414c3d7226e003c00288ab105222e4456914d8f7e33da45cc5b30b4a14cc2a08441091e193c4778d189157003c09080b1090222e418788aaa283102c6db51399a0a44de00780050a8a0e6c29d83910ba21a2c221861f0be617e42fb90fd85c2236c23e50ada0c20f82846c03d2705355e63582b71a59317e6ab8c5ea1031a2430e507f99d209c46784d699ad2314a6f0cd95117937162a2853b0a66150463182b71a4d36f667682d31a1936c664e82d11a95366668e82d1190d36564d8809d163d36264f2898301aa26da6b4c2b719d1355e15b8d209a3f0e6c1c881e503c2047c23d82e08d231a449434ca184d2450261ec36f053130c62e8867d215930b614691dc984315bc9684c158cfa18b42e8839b071230461608652939b021c86591268fef01543fb912691db04cc4d048bb83c6077c0238335039205c20cac27d1ad1003e0078d05117600141cd81e307120e440f285d10d160654160821b139a304461e8ca1186230b430e82310512008461082e105a649f465688e711da3052650c1e503c642344538231008e48f43c849cd939a22ec2a2853b194217dc23e4ca1939a0e6c45d8389032a0b04002868b0ba230c43e94c4198ae354c6a18cad191130c610d81e303ca0f5c21480210462187a4e6c3890736065416080050d1617444e684090c4608c4614c8a70c353096012802b18bd273623781e503c60e241cd819505824234002868b0ba222ec67b8cfd18a600ac02b8129139a1e8c38e808704d209f46768cf1174717e461249cd9a1a11bc67e85ed229922fe67b840f19f91f4e2a2853b08f907660ec8627136a0bbc4f0462785d60be44de41d99362273418289c2832b001429981950c4e15043e9843f098106560f281e3000a1a2c2e886530b6616d401080230b52195431381d911760e6c1c886db0fa6102421f8429117e23b41708195184a30a46188ca11b8a2e8c6204ca198aa34cc6928129188b17b485f4c41810e022c02b81b31b392e8e63d8717210a2e8c6cc4c319852316c6b18d5f1a3e015c2e78322985309cc13e8d1e984b0a3430e48ed83ca0784241811e917f1f4c214853b1176151423e47d3800a1a2c3b0c5d10ca616a430d46278d16174432985a921f9076645d8c11000a1a2c0ec86548623408489341d99852076462486db043614cc2a083110637011c26443118d1617440f181e5004216cc32941958bf206520eccc3d0d16174460e88ed117e194c31381d911da0c6c1888c4886370a3483f8c448623309436d8c410fc61b0461841d9983a173c15b8213079a) (q (ReplayFast.packedGroup 6 0x78400581210f361c5c043808b00ae014c0cf910d19ad1e6e0ca8d09210a165c65c8fbb1a4219cc2e2822b0ca60cb42ec8d908b2f41a48c1417f802e05fc090819503be165c02b85e90f36435c005802300860acc69987c1216a0fd23cdc5e9032a077c33c879b21ae002c011804500860acc69085c524fd1e6e2f48057032a1c048be4597832a077c6d490d71b3a002c01180431af60acc692917d21121f020bfc017032a05fc10e85970d3636a42f386791bb2065468481e303ca35ec1ea804500421e6c02792688d3706549bf4597843a065468481e303be07940118003005600a434d86790f36457c2cb806f00420f541cb8fba8f3715140ef853b0a6615040f283971a4d1a6e0ef81e5072e34ca2cbc1df03ca321c1cbc2bf01e105fe0bf8d0d0bd601540ca82d30cf2165a0bfc017032a34240ef81e51a86354c33c8dad1a3a0afc02180f0802f06546848005001e00240278397002e01bc036817f11d61a6c3cd8c571a86333c01285e9010e1c5438d90b30fb6420c4128b691a8d1e6e0ca8005002e01bc0bf8d09072e23ac34d879b184a00940138c6318e6313c6a785c1097e31da3cdc005009e003c0ca80870e2a407c8f682d3032a17ac00790bf1b511a6e002804f001e31ac6a58dc9004a27320bfc473002f0e5c002804f001e065400b817f1b42325463180bb0d36463c38a901f0e46468c6a180fb059a0b546d48d090bba001400c862d219a1a04895469b8812106c8438d7a82ff0014027800f032a05fc20a85e924ce17a420a8195189a1e6c34d417f800a013c004800f032a34246358c9d004a1f4c0438715203e05fc66f80731a9616662f887c482ff342464e8c6b000a00243e98cad1b92003c1cb807b02e601e42ff817f059a1a0487b42518c5a19fc338417f9a1200243e9804f032a009404387150e46469200bc397000a013c00781951a120e6c1c881e1219e305c45480870e2e1c5484290b304a20f3c00b82cd05be0b94039824d0b3234b46358c9d19be084c19182b701761c0c2ca8ad302fe0fda2ccc00f000a013c0ca8c17010e1c5439190b3219e17a41fb8599190e315466680bb030203e22ccc00f000a013c0ca85e91a124a4c92b912884a336846e287c11a49005e2cc800f032a305c684839711524dfc002807b053a0944007804f032a305c68483971152021c38b9085002e34b46358c9d25420c8c6568d850b9a37246e887c31b9922a6867800500121f4c6d08c63083610746bd906d119d1f4e20a8413081e36dc5b48d848b330e5c2cc87d28f23321c88c8d328b3301ec6848681001e065447690cf001e01ec099899f05de26b21cbc07b000a01dc1cb829d072201c41cd82df009e00240ca8d0908da1f3c2cc8d4b1a3a315c3c88d3e8f9f107c8b64599800a013c2cc8dc91a6631cc6c6879188364a4a2cccc17219e0014027800f224e1d7438d80870f220b6458f8c5f0836355a1cbc00500e201dc03a804f001e01ec1cb829f08da1e7c0ca85990f9e328c64e8c8923aa32423e7c69b0e2a1c6c80f87db104a1f3c9278dc8904b352c6a9917d1a7d1e7e20f90868b3306542049087184a1e442cc841b11b634fc66988bb0f9e32e43ae871b045916663c88c2518d6337c6a58db11b0a02ec20c85988f23327420d8c908b3316646db8715117608b4661469ba31e314a2cdd06f0dad0e5e002807100ee06541cb846d11c10e5e1c8800500e20e6c03b82df001e01ec47641959a1209743c8907f115637845c0800500ee09743c8907f1bc22e0400288ab00de41fc2a2853b08fa18b43c8825d072e150445585ff032a49e414082731b42327466f8d2d079e015c09385dd1702001463580190012009405d90cd04860cd419b8cc30d36068409b9185059a03ec39287270e061e7c38c859b1b0202146c28409210d065614081948f2309748ee825d18922e040028791183622a4412806f00ee1f4a454cd3904ba17446248b811152451a69cc25d10f234e42fc8c4904ba17445c080050012090c3c88c1b104a0cdc92985410a661312412c269104934e61cb8541189209745c08005001248542e882430032086c30e86450b761a9434d4b8180862e02624c79104ba4e042fc8d392102312269cc7912702097413985f91a7242062e890809a5334a425f86bd1a6941fe3c88c1a9bc333a413d8d049703177415f82408f23378467680690f2209740028b8120fd37863c8826719e1028e2fc80a290e704ac002479190e6072c0e287bf0f212e0615f908c90e721cc457c009007200122d3c1e303ca169a439cb8102620014049806904ba21cc4574b818f7e09742998541016a11045c04ddda18646226eac5cd065a48026dec2930859367602290d69b2b0e6c1c481df03ca03ac00580430585360620783f49ad3077c0f280f09a7704c401c80b099b7078c0f2821d00ee0082655c5cf006e43148584c7b8bae10b2608c3350989166610a8723203e092c07c859902fa1bfa473c56f040909be2df826f0c2122a647388a9182131e62aa83b70dad30e680b83c898230e6c1c8800500de0b840328c1b00e21a2c45588eb090236f459848eb800a0024682841b083a10546bd8b691b39239e454839b07221a2c34682e50902239c6558489000a003c6088c1b11d63752608c7bf00d602d40e5887491d70a044d082d51bcd239e1cd839105ca) (ReplayFast.packedGroup 6 0x1bca011c32d0455005e2e184170ff5001600b8c1b000a008c032887280473424011808b0ece01ac3df809199ee34042058cfc811700144578023032a16541cd853b072215040f0806b012601a40338091011e0b7c2778b31143e1f0a002c8af0116435c002408b811622bc01181950a76150403580690132025c032806709de095c1c8839b05be07844d08963131626a40bb87c2811706540118545000a003c1c880690736019416f8791011601ac29d854100ce13bc68481e10f361f0c4d2809513cd1f0e66782d118fd1e6e3df88748f2301ac29d854100ce13bc0f089c5134227244c780951172259a045c545000a3424618806b0115151645790d6811b173c01b808c80471514011806b0ecf22bc2cac59500090e5e05780b103960a6a011c017183622bc3c88767004634241cd83910f7e16541cb800500d2019416f879b00ca320a3cdc069229a33b490d82d1012227123c8c0231a091d9e22085448d13018c412465f80c61fba046d125065a483a011c0170046111460d40239a12174401193071a1230c4011819507360e44170808d0a8a0194470865f0d121d9c04886228ecf003c1cd83891362268414a82c08d13003c15986230122076232fc08d001215142cac13121ad151600b8c1a82ff00dc2e790b0811b34243e98d0900461744614408b8a8a14ec032847c80471a2c68440179a12008c045817f002e023445f43978242095e86b800e8117342400b85d10d16095c2fb808a84af33f400b839704ae00940138c4f184a12dc6338c1724a6316c25f86c118ed0e5e12b802919d2342401181df03ca0e5a16ec2891701095e011825721ae015c0ca8121010e1c5c8428d09217e16546b482b3057e42c467442579a12005c00282570c5a19f42f982dd00de1d9a16ec5f30c5a19f41cd83910cbe47741448c1484af015c0ca800f010e1c54859901f1a12005c2e8825705ba17e485f85950bda31cc1918791051218743448de685bb0fbc62088e1252d095e02b800f010e1c5480f800500de34348938cec811b10d48b64023801200140218041008a008c00b81951a120e6c1c8817f0f9e17e404682dd0f360b9412b828d0f86015c45588a9035a22ec04487c50e2a42cc3c848bb9b1a32440939232915300240028041004633244548c44915735bc64687dd8bda49ca3e2c533035a44743a847c39af632f46928c951ac6173c09392988f37077c0048005008a05fc68480170f9e0b74096800b0566010c011819519d247fc67b42dd8bf2002400280450fc63142046c0170f9e17e40bf8009000a011468487dd18a2342400b87cf0bf2002400287c505ba05fc2e887dd011a038c3e182b3185a010c0208045004606544758717210a1e6c65c8d21250e357a3cdcd09002e1f3c2fc8009000a1f1416e817f0022174404680e30f860acc32d8043008a008c0ca879b024e22aa3cdc1950f3632ac69247dd887e1f723cdc1951a12021c85f87170b2a41a484290b10f3634823e7c8bb02fe342400b819511b6002400280451a7e350c20780231aa61f3c2f69273191122ee0bf8009000a011400b81951a12091c02a88bb18a2236c3e788e111d61c5480f9127049617c46d448eb801200140208023010e022409388a9035e326246dc68b0c5a17cc3b348bb848e05fc68487d3002d20962f891208fa700242a2853b0fc617cc23e87cf87360e44170800503ca0784096811e8f8b18b433e867082ff005c2fb817f1a111a6e2e792988a67173c91544238bee05fe2e8868b011710a430d401780f60654684839b0722005c0458409233a341420a841b11b635ec0bf8009004601042118cb91b1a11bc1728c91024e14cc3fb91b11a7d14ce0cf81a1212505fe1eb81951a12077c0f28cdb21ae03c469f812d05660afc2f58c911a421f1401490210f81022e682801700f634240bf83d70116008c0158029004e336c412869a811705fc236801702fe022c1eb81950a66336c02280410086363433c87d3024e11bc6484533802e05fc0458533032a34244128d3f1176015464881270f9e021a412c5db24b51f3e47088248a6734240ca8009009e01dc03890d702421f3c0438d3f25123242045c17f002e065468481df03ca0f7404585330012013c038846d21ae03c409082b3057e021c6558d99104914ce0bf846d0116170c1ee817f002e065445d88e10a66014441288cf824e021a412c7150e36407c3ed91ed104914ce644853300aa1fea45dc12d1a3d022e0bf83d7002e336c020808b024e22ec2378c7c917711b40ca81270a66179c33c91b8915747fc64348a9824e31f2045c01702fe0f5c66d80410b8606548db808b22fa11b4664408b832a05fc2e191b50b8646dc3028087011601440d7906b08f645f4299c5450a7614cc2a0846f21151f4e0f08d21197217146c685e70c221f6c38d808b045a067c697479ba24a34cc69b8d350c5a1a542ec90cc8d37348465c85dd17020afc1228335053d05fe00b817f0d36008c0158029004e34240ef81e501e20afc6908cb316d234a234dc1df03ca1e6c34d812101d51a6e3cd869b032a34240ef81e521ae04b40788c9505660afc0288d25010e1d2c3e0479b9a1218b43cd80430012065415980e30fa642143e08ce88fa71f0c3ce918b19f91f0e0f281e100ae01540288d43192a0b7408f479b80860104022819503be))))) (q (q (q (ReplayFast.packedGroup 6 0xc3c4a88da9159a0ea460185950e6620349878c0711b6361458c495181de0c24090895114f62d2486bc3a9219f165439a878521930d741e450c58aba1b9285cc6fb1e650b5e16b86e8a15b0c0c5c440ef81de42b41b7830916a142b637b835d1e65424e2bb8c30a0df093c1705029845e0b1266fc1851bb10ac61588630990f1bec07946978aba0ef434b42c9871e0b224a8c3bd045e192c86e87d31167058c19e48898752165234bc6ab0dc903be43980ef06a20eac1e4878506de1a5c3f3c3ab0612358c83f8a7a8d2f0dbc6934665808a130a077cc5701dd088666f881683c7404c10140ef83c60c0c0778ae304420a9e46d873281df078c1538303078a1994399880d261e03bc5c2466583c608861818a8b075616545bf41e3854e0eac110866502be0c3c67e895112aa1f9c0f1903b1631199611082a705520eac84940ef823a03ba110c2a702420c24444815f05520ee41d58665045e40f43f3933f05860cf407388010bb21914110838d101a1a5c46d930f113e4d544a54665875622cc45b8b490aa2078c56c903b0daa199434e838d190d19960af8b490aa222cc36b86d50c661a746598c8707320c7c33241e387720f14990902901be039c29585310f76078c010488985520ee41d5906f045e40f416180c70c66191432480051b1a1b5c40088090e221e6c446888911b61f3c1e28a72a0df0eac53d907f10224c3c5a68d8525fe2b626c2c18b117d19963f388b720de19943198d84a1270c3c67e8d1d159a40f4319908d8aaa031c845c6d7210341443cd507f90061cd42aa879b0dae031c3199222a0df1b5c3f38551169141b640487110b29379e401873507721554475879b0dae0e546f342a79b520a9c6ab506b8ade34ca81dc8db100140ce0c491aa854f41e433982f7054d3eee03280b08fcf0ee411787e69bcf031c31982c6854f2a642aa83ab06ba0f243c282a71ba137860c292029bb3046487847e7867a0d0c3e9869d0c661b4a34fc22f0535190e0eb81d100ce02c2315c50f093243fa1bec5550dad0a9e3c288030e6a0ee41598a99204a1e6c2ca837d0d3e032431582a70fce190a1bec7850f06076c47583170eed0b5e1be82d70699374640186d69b9b046c8c341e383c60c748194dc9828a057c5578d9d8aaa0edc6e481ec822f045c6ce4dc9a0a240926e2ca990b2a2e9a6dbc0e7004136c61a18c49098d36b60b383429b530bdc1878bac836b05ec0da4da19ed63d8433a8f66867f0e541c3833e9b3b044401048d982a6008246ac8d511b216ea6ccc95112aa16ea6c8c63916fd36362a88555158118c622586309b0b0aa41dc905505ca488c161821d017a01bc6ca822f0472452c81985ad1b030c740104d7b877240cc823831f0b7535be62b8aae9ad31a741a24d6386120c0c5944d5f85c2354c1724d4ba012352c86d4d5785ee0c0c5ad4d5380de452a6a5c04101d9351e86d90090082439a6a1cb9d1a7f0bcc59d4d3985460b2269bc22f0539030606090eb207934d605e903c9a6703dc1024d2f8b46167c35b46678cce0d12696cb490b2a29ea694c01b0331349e18482f71665349603482529a430c3c1818b869a3f08e41624d1d87720bdc1878cfd175a08bc6564d0d82da07f267ec309061e2d3a4e6c55f139933b61b58f3299d3126c2604cdf8f160f2266dc1450d3a131a66bc5192671334e11787d30679333e1b583c898af0eec62b4ccd830215b41014cc98c6e4c7a661c5552685199e1ca82c88cc7198c33385ba997b0eec8044cb9845e0a82659c3b9047632b615482c28ccb199433485ba864709cc1914ca3915e4c2264ec033250510c620684308fef09a43fb426f8bd609ba061c1df0185233602a88cc9183104c4604c99875a4c4a64ac2752525324601b920480471734011462785ee189a646c0571b01322624c9346845b009c1164c8787764ba2641c3af259931fe1dc92e498fb10748f44c7780664a1a639c27524c531ae13d8dac98d3016c8e9449787a6125a153c217054d30961d98c248f370edc3cd432d80d60cb2128c5fb04a1319e031929698c7106489d4c5f876a4c5262dc3bf2555315e2af92c2897b138425e4c5580ea497a628c26b2345313e33b85ed05aa313631486608f7707843dd48bf8af622fa2a2c5dd0a89312602591f6988b15849a04c41852a4a7a61ac43d238530c603b903a985b012c8644c298a96160a612c55326d5305e2a983c9207e4daa60ac54f075e14142c0906526c9287e843919d0581279e86d936301d9273680490db017a41d24e4c16b03f926a62b78801202a203410288ed85aa4c92475c3b70aaa1cd440181ed25be4092470c3bd02ce1aac1a048db8ade4b3a2cac5530b2922fe1e2811d042122ee2b3858091730efc97c47cf8f9e16ec365831f206522be07293208f9f093c33490548d2f057c1b78343067a1a5c18e85bb0cd21f3a455cc6918ce151a26ac4d5040522a640686e890eb0e0c1614873877607e22dac0bb005a16d2412c57b021a406a3f7d09d0dd51f4e1ca8385045e0b0a3e7c2e105ca02f496c47c387724b1c19f479b8aaa07ba3c8c06f04b51d9e38982048b2b033c0f7454580860afc122453b8bb230d2218c02b0b8649042f4802b0b86140489883e2872301548f6432d885634ea12bc43123850656033813b0372066204cc4dd0d69024e36d808b8b22) (ReplayFast.packedGroup 6 0x461632a8f66a30703bc5b88b01155e0a9c66151778c7e300a8b8c3b7206216d43cd4d219a422dc41838be8a2d729341818a2aa2c7358c8aa8b70a2c3091c8afc65b01ea0b8a8aac2ff16751bb611086eca2a30abc9915147889643a21a5d2f50695450619e903f048144ee51588a515c544e612782e2a26f19b433785baa263203c171411d823a448645f911d8dbe01cc16f46df8dbe0b92888c0c10242002a878c49909921314286919c8f6b1ed4268493d927a2504010503f867a17841a04d579aae40fa816d0f101820bdc81650f18182355c5ce419380da064a16bc80d0ee20b5c3bb50dd80ca02b2866c579042140fe5ce902d85da2dc21b6d02d204906de1b681b6a02718043594dc9901a4c626b7c53f0a62130a693c36b10c903060608d270c96321a6a1d03f079113562b684d499fb43ac00490d88f2333f43c88b3a9a4f03041dc86ab218931fe1078b008fcf43c41af8b3a8fa703dc61046df8cde452c16f46d987720b1419d81fc8d53349c6a142db877208e488e425b87721aa432686de81831f9c06086d9078a2c0463f913101821b643f383c51602096c52690f70e821cd48908d6f12362f7212dc7e701821b6459d83c5160215bc89083b925fe3084408881501ea1cd43a29013040606045f1857704b61f4c55782db20ce11f429790088fa7030436c87e7078a2c043e98c2098ff030436c87e7078a2c041c69121077243341178c7f067a1a746e490dca19b1f9c59d86f7219936de06f80c492370edc2ca47d381ea0b8c3358791861a2fa236cc0c10fa61b641e3913705161bdc7198f71024e1e4476046d9a2720ee4060838d1b6e08bc19e838f207a01041618c7f0d3a1f4c3f3891b123e448436c8aaf02ae037c010806f222144e61e380c0a26f4ca4129911180e6470283fcdd92381404e0a2815f155e337e1db90308fa71f9c5ce82f316761bdc62b87d28c634c4431885ba8183030483f90130cd61f9c83f90130cb62c0466f8be903c605d4526836f061a2cea809c7e71602404c0604cdf8182337c33580c10fce41fc58090138ade0aa417280f525a135ee2a88bdc99bf1f9c83f8b010ade404c48f80c1055244841dc8be90df2346466f82e50cb617fc33681e3264a35ec0ba88110b4608ec526825b05862abc29d933e99bf2c0448d891f01ea01bc08a82050e82200c12d8aaf17ba154431b86d10d3a337c0b481571b99404e3f380c1202644440605013a0262c020f1c56f03c64c92866c35f1e6541fe10780c09af735ec8664d699c9a09ac739425b876e41fa060c7e70182096c58091311a8522a676a81271cfd096e45486f71ee235a412d48a981821f9c4548b011b6e44c61b790dd914a29326dbc7e71a8522a63f38b9d05e61bdc4548d69a11a15e435a8f708fa71f9c5ce91210fa62aba454c7e716761bdc3f381e1173a246c48f912107721f4c68d8f71155e1ad48458db70af20e8410682ab26c11f4e1db822f07723c843e982d311521ccc4008d689b6f0e5418e8db6a11b0834036901aa1170ee40b480e703e93a964008d81901a4c3a69fc039015934d6613827f186d3436295852f08f91f4e2aa83b7072a1f4c845903c99bf0ee41a1834104723602510c395058103063f380c08cfb1bdc7ac40c19a8608bc33e8b9d2362030415085f920fa01bc0398209160203dc6fc8eb302520bec7408be924b21864758840f17a903061dc8d43045e19f45ce891b123e04840348cdf149a288458080c101ee05d475290dd032528868fa8a21045e0ee486e91bd0af2343480d4a21845e0ee401d8039144134369b090d51a69337e33e8069211a350c5ce8121013e337c58080c101ee3afa33ecb9d1a7e08bc14d82990242343452683611e260bec16882d317d23abc796867d0c320194814912b807202ba686c3b9173a34fc117829b0532247c090809f012a337c58080c101ee3ab475782fb05a60d245f48ebb1d4a19f486e8d0c99bf246c48f8cdea21b443403380ac9dff15b4987818103c50986130827704da3bfa130ce2104c2387a836c7710e651b662aa83b70c661b648368bdc99bf15ec1068cdf2035379e1db8de6a2530d8452651218fce2faa88ec03905814446154811d05bd003e002800f1b2b18cc6ca501385520b7c82a80f50cb6404c47347c384761f0a87fc2e523360b7a87ec069229535ee3658d7a9b6f40f406f8db6a11b01a412d507b8cba41ac809d013264932ce154907a8c931924659507b878a41ea68ec175069d343686a82c2944340f41ca833c92af157c6864255a30a09548d88253265201cc8c947e798ae0c3c3f38da919fa34746068acd055240f431983ab21191f9e18483b901de43fc15487e714ca255c4ad8acf16a230141d4822f0b2a0b0c39986330c92191480a80050f9e0f1487e47e7a1fe0aa418483b901de0eac5109111058608bc3f390f124d944461d586331b1a1b5c405878b199d28861d582a90772281c5108555045e40f4161908b818e18cc84550ff85ee03bc51c8baf06b60eac6e2c3c90f0a1cd46e250fd963643de2b790a89ad340c481281451ad143c61ad83591441437618e813b0679433e1ca834492a30eac36a40ef92a2057c99980ee9a5b149c375495192a20c0c5458d2d219e2dfa83dc66b20f534b61d483a715152546184895106a20dbc53d83a907921e1439a8d2c92a3)) (q (ReplayFast.packedGroup 6 0x4a7e32586969a6b34d413e82811ad53f4e2b3858289ef0f6c2db85ad0d6613da7e2c3a903dd2b4e5698fc5081e3f4a7dfcad31ca62b562068e5a95a7105420d8fbe93172b544c58309253d262e569898aa5d3177432b52e5a5ca2a0c17b8a7ea5cb0c0c1768a92a5bf140c44052d98a062ad2968c56120b202f44f35271a4e22772966c54b26b14b2e94483c8a58f4b8c8c684eca43b127490e52c3931a25dc6128996a57b033c53442018ad21c4c1004bd38a062f4a94ec5dd2539487618e921ca55715342a7854b15894a7e4c682fd15a9129e25884a691b3010446c52998e6a309294bcf01057a3caa949c03b11b202ca026c163009937c609381251be14a261d483a707562a3a943c06b007a02c239fc73f04054a162b4934904054a0e06880cd14e149fe01e8fba943b0d7450e527d872a0e1c1a25279863a49e2271c4e308ed49e60a98142a4eb062c28984ee95a70c0c5695271938e0bac4dc526f819e2a0a936d069227d49ae2a6854b162549a62a6895093431264874846509dd0ba64d082e8a4bb15342a58be0a3eb47d4261469f86de1a7a78ec2d505a23c728ffc7ab0b050ba692e91ff05d22c8a92ecb57165e0bfc4e14f9f85aa0b447cf49a1a4ba268261ec22f18791d9e2b4876695ab2b5456e82ff1325499e1358c66a4c7140c57d525f85da2b72174c2e905da268a913c53d08f926c63d585849343489c4d882fd1341497618182f706122c7a92bc3a7075626fa927c2f706062892694c0131a51489e17582f1133d483e2db85ad0d6d47fe17982e9136947de08693568edf1dbc95f47638aba429c370437d876e1cd4401879b06fa031c3b1504ba60a412c66450e38abe316a68ed0e31a3941be34e906ea3b317843574c898abe32223e2c02b0f8945de044874b2161064e00a81929b8b157c261415d81ce05740fa4da9807a02b200ac01b002a047a08dc11b05c507361298d2500e60732696c55d098132668bb92ec93934d541c181f88f23157c1df80e713911a5634a87908f7b083c57146d38c721b4a34ac695018232641878bcb074a43943c1880d0ee24bfc3de9227163132666d486948ee70e9419942d7901a34b416b40798322100c03c46ef87561b5a34acdc50d2a03048ec87730dc6192c090866b176a2dc41d68773188a1a7491d831923ee2c040ee86ef0e121db464c51f7878615841e2905926c6279c873935aa3eb01148734773a4762ed418c8beb07621a843b988030dde31fa8eccb9d23b21b8c3258d56a3b348ec5da8beb07621a848bb88010ee545de1d89161901a34b48ec4d7b8abe43a234cc6010d311dce6bd86d48ddf15bc40887410ee61bbc4739161069941ee87b87438e861dd468e4d218aa2415a369c6a10da5347618c83551a3922a622091648d2b3714060920f188a1a746908bb517d22c042b7907b173a45dc91d8319257e308497f91ff01ea204c5ea877501560d3445482470d2a4134171517781822ed48fa91f6a0df05141994d219b8a483c6228d2122ee0f14154906f1ee1483e060920f176a2fa45f58b010ade4af41d88cc917b9483e1079177a41e2e726c8cd91180a2e2431d8c0c9b2345dc31b8d90a2ef45dc5c35049875e41228dac0c7236949062ee864e9a73088c69c51ff8c162fa28fec355069d1d8e31982c4836b14040da432f82960ebc0ed8763065d46de1db91b6a09f413c3c2512382e6448a6e2c0c11b8a48ec8fe91ff154a2bdc901c3a9240547fe1d283c90f061e14406873523fe20342ca92ff161d47f60608bb5155e2c041d791fca4770d5c1ae8bb4a46f10ac05752358aaa484a6e2c20f1b8948ce00d800d01d548ae1a7922782e622fa8f4c355065d47961d290e49b8b03048f28dc5154a0ea41ae83c90f0a1cd48f44dc5874a0bdc1a98dc4a3cb03045578b9d176a076c1d7831906ae0b5c39991e4a437147c82b52158d92157424c850f08ee13ba909c3631a86320a907cda905f62fa2902c03901d50e060bd8380a2c715548b1520381de0f22900cd810f0547fe97f8a72a3fb4bfc408873523c946fe1e791bea0df1a54359904d20dd47de1b990b8a3eb0d941b38a4ca3e71a54359505da0ba07a28f6c5f70b7547a62ca8bc0a3cb16545ee51e38af60e0c80d51d986320b5a3b7c69d262d1d8e3b78762a37f018c8df8c66a09341243c290e586ca0f22818c3b720611cee39d81e88703439498742b5856a0e028e1c5dd238547562eb8242a3a7405447351c3807a090a8decea5208546ee2eb82c4a24715dc8915163a2c6410a818c735100640c419590249aa717e46a9504f876e155439a8803209d46de48d90511991413e3cd904f0dad46d615182c6a3574b2c97f51a7809647f28d2c1810ada0d3c97a8202a2c720243888c82a2770b1c161911180864892856c42b09dd40b61ed83d509810306816820f018244ea077c8db0f05030685680c1266a44440778b71155e03348b1836f1d1603045b880cd234a3a5c35f8e931d361a3c37d51638182458a888d0ad266a44428d2c6ab2159468e8c191bb01d9466e317847ca307004c00480ec916708d4459516b8ade080a856d02d041e45ac5f580c1215945068a0803d067945ae62b91832277030489d916b0606229458051838182460a894c35d22511e0622e87810a45405e1e4901721ed464e37b8f32a31f40ec29151878df2) (ReplayFast.packedGroup 6 0x37be33b87548ffb18641498d068d134a2c5b482c68c33468468386190c2617d42178dee8c33086c2eb91ed272e33cc9cd86190d961acc6d94619a73e00ac207938f04ba356c2f887fd0c321a248f38de48ffb186c1b087fd1bde0b4c3418de4a73f366c9cec68f085d4e5e8d08245186e4e5c9ccc5f5188d4e5e623938f8d961aca932c68f189547b636686cb07ae47b28d0c2450c120a7a841c6cd0a860e7c29c85311b2e35f46e9c3d70d3135c60d981ad198130fe2fd8c3e9adb1b0c6194d59885e35e2344c6cd0ce20b3434443e188aa0f82673c41b24c932a66dc841518651fb66cd840f189510be36486f484a309446198d9f081e360a128c2511856104c6be42518816106461742458d960a1c1488251085e1fb468a9013048a14e429f84ef0d6917066b384111ac9091601e838b0732468465485e3096a12dc1a08245234232a425a8409073a0e2c6738d6d0c661702673c6bf1ab20d246724ca99952103466a8d4106923582671c4b9197532a66b28d45069233623f6c251081200f467187ed0382137c8578ca9032d1fb6128840919c61fb46e18ce304a2102414887ed272610ba671c2510d7610ba65ac40d19fd32a629c8393025e406a640cc81081a10446c14c819b3e105c6be46bb99fe1024206908719f117068ad82c6885f0a546834251852a09442e08da3085e46846e945c184a20a549ce828715ae3532217c29504a24e3c1eb86cd0a860e7c29c853104361704298853f273109469ce90b3203e0a4412e8251085e17ac6288ca90d76017c1a49127191e35c46b3908308f6359235dc6cb0a7214fc6408ce708de336427780630d76449c2fd8ce2995332a467391a11fe63362654c3491aea46847f98d64885f0a1c677425184ba0a1c14882510fb241a421785e50bd632d49cb442f85224e7480f86cb085e4e7c6288ca9274242cc12e901f224e4e8c36593a50d7617ec7f98daaa74b133427083f70d86367a9d1c6cb1ae217ec35d84cd09d60fdc6b24ca984ba4e7480f9127216632a46f2847b1fe636ca9cfc42f050e4e74859939f07ea35129cfc287273e356a65ac28707ae1b3436585310a7e086c9cd85bb1a8217846ac91cf196a065426f84c0a73f10ac3f6442f8d9610bc9cf93a18c0213ac35d539f850e4e7a217c287085e356c0318db2a73f33fc0318cee8fff35940318d3c885f0a443ff8d75085e1b0c6e147ff850e4e7480f8cef18a232a2217c42f09be07043ff539d8fae0a44143829504ba0944683539b8d9a1b2c10d83d50bc616ea9ccc5e109814e3e1eb86cd0a860e7c29c85310436178c2e0c6991ba509463668543073e14e4298821b04a20f5c2e085e30d324e3a2e0c6cd073a0e4c2e08d3d1ac217ac8be91811ae219cc2fe87470ce117061eb86cd0a861b2c1cf85390a62086c2e086990b7617f46cb917d1bc94e566ed917d1b1517062ee85e10b8217ac35f8d588b831fd435f8dde84a30e741c985c1272a094423982de84a34e5c1288d651a7a11cc8b98c8ea72f17a42f58d4484a31b343fa93970bf619c433991811b1609446cd53978d7e1fd47b28deb0d86370c0498deea72b1b34365821b07aa178c2dd85fb271f4e3c9c9c6c31ae94e3e6ba86bf1bd3370c25a8dea8b8317046b28dab22fa1afc3618d7d1b5e12d46cf45c18bd217046b887f50d7e376c6f186c31b7e024c6f445c18bd219e48be86110b824e3c8f38d40a71f479c9c74d6d8f7e35b29c8c7bf1b754e3e69e8d590d8612d46a4538da71a325c6458d4f19494e36859901f18a2355488c8d44a717170c2e08d92a71317c412f8c69204205fa9c2c069051602c29c1c2b921613a7615c8e9ca70301a401e82870161135e2c684d6a6ff177c80c537d8c6e166a9bdc54d26b14de632e90a0a6ef00ac2e383e2a2ef110469d414d834604dc01a814ca23f0ae41399176a2230cdc888509180560a0c2f4911f23013f6e033803b212139be7378fdb1ccd4dd63a5924a9fe311cc7f84fdb9f8610647ed4e6fa6ea39bc2078fc8a6eb102c2098e58a2f70094134917aa1a701541348086989f17c486947df88aa00c43ef87cc8fe31fc462753739e023c4c1318e2294470d641ad8a22a6e3155c260536f8ad24db62c1936ba13a4bfa9b2c5050b0940662ab850b2031199e1dc822f0ccd45e69b3864f0d9a45e28a8c319070126c61e489b10f1137862c2846321c936362b284fb0b01335e2af8cd681271a34049443180ae10c2460c029118105560aa8de0974715346c640238066008a336c5d317450e6e1d79364822b04548a842b18cda0ac21c4c39b000a18cc1c482c6a40f17ac903530187564c02975c3bf25d5166e2a6859aa43b0ea490e47c38ba61f0a84fc567213e1602026c239009937461d58dd0a6b7004c00480f0a35f08748d7521d9a8607ba0a9c15324394d2e98687c6a69312d41a05347a0a2148a475c7350f36031c1dc82c7072a23aa1e3c4f926b10e861e383a0a68315dc27752278a6a489a99fc075080d4ce639f8582a65318142dd531f8ad24d3298ec7c90b0537c66f88df902523a02988d2ab0d5b159c9884631898a130c356915a855b16ec1568630a62f2b4c56ace5315aa39a298ac59f080d4c4e1de86e4a6231fbc2c1401b8036003407653098ac21b92983c6c31a0d255e1dd8956a5f3153c2a58984982f0ecc60b52f58dee))) (q (q (ReplayFast.packedGroup 6 0x35721ccc68f0b8217e41348d5c863702642eb82df1a1d09461698b30839b175c34481cd0bae0fbc04c85430a72110c62082df047a49fc23e423d873a0e2c2da41cd8bae026493293990c3904d6204831b026a07348438251073208f43f646898d9a1b24345864e8b83026491f4399826a1024843831b039a09446da823d8b2208f216fc5f3251908f6364868f0de50736683831b0d7504d618d840901320e741c5803d026a07348ea823d234e090c2ee82df1b4632041cc80b50b6b04c4163439980d2019c66c8d4503960d246b242df813207348d3803d23aa04d403380690812306409880b519f210342058db903960b7a0e6c31b081202641ce838b039a02d40988cff0732103467c8c490f7e0b1a219c0990d1231221ccc31b026a019400c85390d9a150c365821b0866341a0e6c13500ca14e400c831b0d9a150c365821b039a0e646d184338bae10cc2dd4399826a019c18d8cd900d235141a48d65039616d20e6c13500ce01a40e68411081a17041a887fd06920e2c1cc8cdd0f3e33523fec38b073235246a0879f838e4d222e0c38b073216d40e581c7269235822dac31b0a6214fc2e080b71821073609a80650a720c6c2a181cd1a0e10ce2f9847c85bf33846a683491ad507361c9839d026a019403482df011e006404c86cd0d96086c2dd823b05d104d601e831b081202641ce838b026a0f542d285ad0482090c69d82c7039a32042028db91b46102c6c344058d16187a0e6c409016616b41c583990ffa024c88a8dd7196a0f5467c41358812026401e80b1073a150c09a8d3b025e031209ac099007a1024059819f01620c6c366839d0a861b2c1c58539072614c41cc853f0436008409a879f1a7604bc60c83252526050c0df9141207e1b7c16385bb039a1efc64084051b3e36e44558d831936359c6a485f31f3e00c405d8267042a46fa202c4051a8a319464b8d7d197e085402d83cd0b6910162058c611926350465d8d61005a02ec10a82d104ce46fa18dc409063610cc2028099007a01ac059928707ae0e742a1821b065a04bc06280211832054c87d90871b2d306604c839d071608f412185dd058d1e7e88d916f028510ce18d823508661e7c6c3443386361074219853907ae086c29886cd0a860e7c2f18699013231243448dc288671b2c6c184331b2d101618d879f18550c6e1eb86cd0d96086c18d85bb080a086c36683d7063614e42988543073e1a64380841708361024623821b0d961b341eb85bb0bfa091404c839d073214fc01e928704820acc3aa911b22de050c010930302051d560908dbf025e326c6a4867904d6016c3aa47fda2de072c1a0431b8e02105c20d8409063601ac6198607188d0c6e2f083dd0a6214fc18d859f080e11bc2ee87f51866137462347f587ae02641ce85430716086c19680b3018a0b1c010815304791c0611a8d06885f085419280b3033e0f341ce8543025e04c464f8c6d018a016c0109293026a16d466242358436175c8f64099846a02641428289043609142f08d071a221afc679433b9ae61af46b34235846a33fa122c6cd0d960f5c994423581320a141448245046a30dc6138d6d046a09143808c2b0fea02641448c370bd20a14613825d0d961b2435f8c431896476419d842f183219cc8dc470181320a141c583990e011fd604c8289048a08d461b828507160e642068411185630cc380c4b5096e0d046164235846a02641448d068a8b164435c43f5a2ce022211ac099046a4e6c30183f50d7e1b0c6f443f5813208d49cd8603050a35d211ac4150bd2015c04c828504ba1c041fa8d611ae6151411a822f0fea1ff48c047f580561f6c38d8087024204a40938c5d21ce323a1fac701013209741fa84310fea370466581a719ca37ac27086189997105402b90910ce610bc6f647f580ae026412e854506761fd46738717195f41a46d547f5886206b40d38cc1195e12f466545458d961b248ec43f58e02364c1fa81b3035a338c6c143f58e02364c20a85e900ae09741fa87a30f421c743ed808925221fd40138c611b1632ec19d85448e03026414287010d7e3582380c25d01320a1420a85e900ae1c046ac46198d9618626acc5e923021afc3fec6731ab1186630186b08c0f1b2c2194099813233ba27ac6cb20250266122861901321ff43648d3718861af46198c4b0b221bda219c6010ea502663fe86070132105402a84f48133181c3ab90690ffa186404c84331a6e4e2c6c78d930d7a360a6d5c5c31b1d10ce36586c923421e7c6d786bd1b3d026604c8433210d026630c8d370c0e1d5c83487fd271602646c7c41b227d02666be80991b2d181e02a87fd04ba181c204841b082a421c6be912708da363a616cc2d0d13012c1ce838b0d11181e30c86cb0d9246843fe860700aa378c3ec906927160974893913f1b55378e9c5825d00aa449c2f586111b5600ac1c882fb21a649b438b4dab8d96365c8268d8e9a6f1b2c36491a098eb1c548599157189d181e12e8055224e1ff4628939b0c0e1f5c3ed871b22f631d42fe8d3708e6325a69bc7fd00aa46543034c758bc631d492d8ad71b55181e12e8055224e4e6c2f1804b0ffa186414982450d9a1b2c36493970c0e17ec6ed8b691b7e195c35e8d3723b2378a303d3970bc61b3436486071eca1a043274607a7361e7c30353978cf609ba8d0c33723b1) (ReplayFast.packedGroup 6 0x17862fe83d50b16163c67c8cf7206d16762ce807d0b83120c2aa86cf0b4a16dc1ea8841092e030482b86af1012131c388814519bd167603e86cf0b4a16dc30c84831082125c06086a10d5e14640f3801f00220f54432814b02e23bb224bc8410182242a228c7351006170203ec451125e01f42aa85e10f923f4a24ad05118f1114603e80cb87aa0f6c2ab80cb0986092634e81451b39032e1ea83db26e101f6065807d0aae0924408930e84930f541ed87351006337c812814502731a7426440cb80fa133427c89290d7620642aa81db07ae0f2c00f80190022007449785810f921cd44018cdf0f3630948128c79028a00b406384510196232c34e86330ef2125428e819f0d4224040a7866711d6488c39591af0396070c70c86fe80fb13e449486bb103215540ed83cb003e006400883d5003a24ac285892f0b021f2439a880319be1e6c612902518f2051401680c708a2032c465869d0c66115431e86350ef21a4c09c84970b3a001c287885b190624043339223115a46bc059807d0492390a35dc56b1256142c35d46998b22346434c46bb8ace24ba34cc5910b12163468d90368c3316442fe4603a10231e22fec3d51e851786401873507aa17068128cdb19bd16d62e4911e8b53167c2d48652887301a488744338246020a1f0c05307c110be2e2861087c300a40d3827701110e6602a917b21860a0a19dce29024e3ad219ac3b50c72153436b431b8bb21b6c87a42838b8e0e62138cf4d099e3bea122d1c9098508d62e48098839b1afc7a54135826a2d3c3058b42826b18343078bf881330ae413890b08003026409a8001234e073493b8337046a421c20f8435086e4e6c9838cb71ad6309c6b293930c0634f463a8c7c846b02640e69277048a330400091a7066e359c9cd85e5026a421c21b8435083e30cc6dc8d9f1ae2009c14180572491073604c8001048a07342f185c10a6214fc26241cd848a000411a8435039a0cec6b541cd800208d421a8245039a091418d41cd8d7e07346e0431b9b9e1b046dc424588660002121c3b7208231e2120c439210d08f602a82691bdd08d6843800080c3072c05940018002018404c82351b46175c11e8db50d1e187211ec5f51b6508d63808001800208d42368d0e846b018467f4001846a18cc04c8243000200f4035842b250e04bc11e87f5262a0902000c2430bce08d433a85bf026a02641ce8393000230ac14086110fae407c12286191a81091616983908003090c11a85bf026a02643ef82450636304c8888c43000241a43ec917d073e0dd46234001826a026489280010ff6419c611431b826a0a048be87d920d24dda122c235026a16fc3ef82430c12026469a917d0fae1394122831b059a0b4c45e8c588637179c11a86751899091609a86091a6a45f43eb84e50486179c11a86750c5202641228661059a0b4c45e8c22848b026409a82350cea45f4015865b04861f6c38d831b066a049c3eb84e50bce18a41ce83930cc211bc3a382d304890cd64d6848113490c6e1ce8393024204b4869808705ca0144122c8bd1915090e11a865b0b7e018409a8d7d0fbe3194121917d0fb21f5c834824526ee30ba122c0611afa08d42df8135013209148bb8d9f066a1e3493b8cbe848b0194034938c8487018413f826b050235946a28245185d08d603082350486369a122d1991b65090e1f0868d1b6908d609a80990d9a1b2c10d83d7046a0c6c6c38dc71702177463682450b7600c46a685e50bfa372c16983e3186e00f4035842b250e10bc12143e384d204a402a9242863711b404c839d07260c6c30c839f84d633ba18dc39f06360f8c2da8dda87c704d404c917d0fb241a42da83e3005600c461d832d18e10f8e2e1813507c50e7e030821b1b161774841431b87ae04d43668543073e14e4298821b06364e548be85dd0d32379218dc7d7203e086c18d8ddb0bba09146aa8c5108de329218dc7d920d204d404c86790bc22d1421383e1013236ec3c686bd063517863eb901f0bc202641ce83930c331d1c45e45e181320e741c5839305c2178434682c71aa20cb416983911875178609a80991aba0b4c1c88b310856312a2dac6cd0d924ba21f0c6cd0d9249021ccc03107c1073635e81cc80c3018427c839900c213e419ac5310a7e13020e6c6c31ae5018619a80610d76073435f8d66897b13340ca41cd8d76018419a85450d7e35e2030c1cd1a0e01842e185bf2716360c6c580931b35018625e87d90fae1f6c834871b0b6a34448598335026a026410d85e124ee018430c8d971ac232ec3cf844118561fb602b8027035a02223cfd0b30d9a1b2c45685bb0c063fcc6a04619826a0f8c000918a897b16d42f48335026a1e7c03086110ce6022c68d4061813249dc2f48335026a09fc6ba8d61196e00d41f1878f21661fb425e861919a2133403083f68fdb17a41f781350ffe455c1fb479f826a35cc13f86110ce6022c6f64335866a1e7a1bac6cb101d0cd669b85310a7e132404c833503920dd23cfc13501321b2c6c18dc31a6e37043cf8cc10c4a17023cfc6cb101e1d946a446bb839a341a344c12f24fd170602392508b6b0e646e0408b8d92022a0e6c1cd087e14fc29884c10733026493b8d6e8637331c93b8dde839b073418d80990c4602642eb82df026a1b341ce86cb0726086c3478399115a16ec2fc82e104a2)) (q (ReplayFast.packedGroup 6 0x16b42d283d70b6e0f5426386af0d260dbc31e46bb8af249d2349c841028a16942db83d50d2519460e6892f028a16942db83d50ca22104349c0c10ccf131c2fe86ae8ca3029c0eb463d891e029c30e84468bfb0f541ed855d0985178636481df0ac240da2e4c3ab199d17061eb8f4f013210347b0426184c24dca24ac1cd08fe24442428933090e0c3c41b41cd839a178420885c90b8210242d685a507aa125479c45e187aa17241eb8f348b930734205841707ae02647a345c1839a0f5c1ea8f4f08163d0a228c03112b50c462e49382839b0c442e081cd0bfa0a547c285e10c7a018c18885c108a209741ea8fc91fde18d430c87491d9e407c8938ff08c7b0c440e685c10bfa0a3c7d04311862217f231ac2b902fd186615c93888bfb17f47a844518bfa1144345868d1fd911462fe84511ea117f62f0840d07aa3cda2f0c3d71e8917061eb8f45081216b42d2862107aa3d442068f3689b70adc75041cd87aa0f5c0e683cb081216b42d2861b07aa0f5c0e683cb0d1e39ba1e5cad30826107420c8fc0839b07342e0868f0796136a2e0c3d507ae39ba1e5c3d707aa0f2c28ac40b0822395226dc3d707aa2b52258c5b30b5a16942db8d99128218dc4ad44a787aa0f6c69641cd8b4a16b420481cd07aa0f5c7df861b1cd107362d285ad08120f5c253840b0399129e1ea83d7081216b42d28e511ca6104430d8e5487973944195c4171cb9073620b861b1cb906de79b8f45081e38a20a4c4731cd9051e2b4933881b30d247984091878a406a03ec3d707aa0242018c3d707aa01f401880918bc2051c06c86990121051e1eb8cff081a026468340d981b20f641ed858b0b1e151a06cc5e107ae3d3c20586991eb100c603e840907ae0f5404c80311e6a3ce420a84111c4a3cdc06c81b70b0a1f2439a880319be409463c869d028e072c35f8f22828f18cc0168145018e0f541eb8f350796006400880af016604bc75882bb00ba02ec25881cd0e1605240a388530cce21420e6c2150426129a0dbc0d900620f541eb8f3500fa026479c84111e6e1054712840907960064008881d039a125c0978eb100ba02ec19580b310ca12c40db8edd005a237a0dbc011003201f420483d500620f5c79a80991e72105471284111e6e073424b832b0166242c06c80c7097206da258c75d0ea2314463784a79e2a0a1c781432b87aa072c0528f2304fe22da0e6c03107aa0f5c79a807d01323ce42088f37082a38940f386cf064a0cac76e814b039a21940e58f228657007c00881c702e1073619285a50b6e0f5419586af1e7d036601883d507ae3cd403e80991e72104479b84151c4a102400c80110f363a3439a873d02621f244059165015e16148128edd0396125c1958f22806301f404c840900320734207840b081a3d4471584a71e5200c406381310f36459439a873d1dc61f244058585204a0cac24b403180fa073420680990812102c7a8840f1c56129c7948f610d9e007c00c8011003a3a4c01884b101b2459485780af1dc63bdc0cf81370a2a40c43ca84da81b301f404c81cd081a3a4c7b086cf0b66169406c82b305763d6c346865081b301f40e6840d0132103c715812f1d6e1b3c7b08e93096200c4205801f0032004400e80d90e421e4c26d85158f92161449e44db900640942e583e4896316cc2d2845509623d6a253c0190022072c05780b3026204bc148828b1d263adc7848f1b056e4e220e6c07d013210241eb801900223d1c20d85c3082e389c7a281cd1e4a072c05780b3026204bc12e829105163a3c7598f051e2e3144810922c839b01f41eb80991e8e105c7a28cff07aa45341ec81cd094e3d3426d920e839b01f41eb8099039a3d1a04cc4090b5a16941eb8099092a3d3a04cc5150812103c20583111eb238cc2d285ad0c42186c3f1825d052e0a5414786851ece3ccc7888f211ed6171c04c4311881216b42d28494813300dc03183110131145620485ad0b4a0f547a184958d1e186a228c4090b5a169430d428389f216020dbc5b30b5a169400f8019002216dc00e893d036e20243888cdf184a051446a83b9045e433c81e41b78b6616b42d285b718f2148c319902911a905e624a8cde82734d1c61240cb842e0864384407d80fa04e428a80ca827304e4008801f003a0064064893d036e20443758179019201f428685150ad6252a0bcc0c900fa032c2e040c9819204e40bc87c9036f1cd4401879b08aa31e20bcc5551fa5032603e85550bfa04e403e855507aa1f243e5873510061cc466f879b204a31e401a82830d3a18cc228878f09f21464286905710be24ec48280c9090620ea064ccdf028e1e6c063814510360f2c66180c911a21bfc333812902f206dc458459d819e4ac209cc07d0b3a120c09c459d8bc2167403e85550f361ce439a87a90f92160c292845b0bfb160c2b18618827317842ce807d027220ec2fe8481108917f61db855526fa332431b852525f904e606385fd0c6a033c06681388c6b1b3c2d985a509631a3432741398bc2167409c852b00fa15541ea88d10c321f2422884410a321434259885f1276159431a84b1182a22c433389048c6b01fc712461987ae0f6c2c2858325a614142b4893b10be49d444d41398272051466f87350e7a1f244058585204a13e434e902c82730f541ed813910121eac3f2858482730f541ed81392049) (q (ReplayFast.packedGroup 6 0x311c61785c5271e353c61f45fb8002345467785fb0b8a170c2df8d230f7e34c22fdccff271e353c2fd8d0e86eb0dd468a46678bc2341a128ccef04a2343a31ec2b91a15150e2a185390a6214fc16888708c1f17a421745fd8002307c15c8c3a8bc34e7468d45b78d1e188a2d2c127057232aa2b1c13122550f5609283d48a3700ec03381b9015d12561d4854f263e07ba238c4990a1613020fec1fd098613141ecc04525e50f5e00882c7058602f483b433d872a0e1c19e43d584ea0adc41641cd802203848a741b59de6388c0d08eda8007329c00190be81930034885401d803a38ac1348f1a803b0a041358e2080330de41e440118d32006400e801107aa159c0da83d707b213e496787331912032496f8667028a401a064c3d7036a1a6400c801107aa32242878167039a17f406443db874a37821ebc3d707b21a6427d801887b31a6400f801887af1a6400c81b51256140c9ac86990032152c49d41b590821a6400c801107aa0f6c66b81b481331e2c03ec3a92191007600e8c57002216942db81f90c1e1c8200ec07d003a006203ec011092a146c03e8910803b21f4008854f0ace160c3e3880d07ae225c00e809887af21f42b3854f0b061f1c406901508e20f5c1ec88e701ea11f42bb8099a61e2462008c7df0022007c04c85051095026600f84f90f36007c27c809902da1d1a04cc01f0afa16942db86af10a217842b187ff0132214c253c3a507370f2496787828133208400fd34b0b0900462a7809903ce00442c287c90e6a4d0c00f839b10ae1fd4803863d10a10e6e2be839b10b6232447f803181e64a7c37d401f83ce0044018878710b6249a008c4f9002214143c34011803e00442fe84a70d5605c2410c50510ad026604c88331042217e282885b86d61fd62a788bb08c61fe22e0d1db0f9116ce1d28363079116b646282d5213d125e2bc809081331f7c04c857d092e1bec2e044978132120c488856710b614142d684971102153c60a858110be24022d6c933122215f42d685a50c3611c437e89371ed63d841d586750b35125e2d985a507864ccc97085610fea194c24b8f528133120c24880190132244442d850506d64dec49b89290a9622ec3e8878b07921fe41d3888125c2232a04cc5c1090612440e6851d0dee1ae42ae83d707b20f5404c914d21d1217e3e487350c7a401a428c85106d60d9c47f485190ae0d9442947c584ee1f12422ce271c5e197c6fc48418d321ab400c483b8f8e161216ccf1f1ed20b6475f48378a0a4d6231ec1450c7920762a5936e90373d547a28eb50cbe3c62333c5a50b6e0f5433342bd9d1e3c1415e8f489033033474d480f821e0b8a3ffc50500311ff628285808feb232c494863b12651f962b393508fc70dac90e447188e21f7e00c86998d321252390c3d507b60584390479f9cb21e7c7334091821602423cfc40d1ce51cc662284b92665032644080c9126d125e25c86e488e311c432d90a10e621b2424b43b387660aec0f7479b8abe40b23c9c3ab19911e1e435803110951cc62a481b503be40da2e0c3d50b823d0a369c463079115ee94c87c889ef4b243e444978a9a152c4a341b58a9e152c442401d87ae15e40c584f68033007c00c8011003a1b4c0da84971082247c1d290e50f0a1cd42bd85e1111a165449e457b836a15ea385c56107861cc437141b5836a0d7448f445187824b520dac1b5111a114448f83a90022007c00e8019127a154c36ccd4303d906d636985e1036a1e4c3c141b58da6178438581b5123e1e1c69383c30ac216cc2d685a50b6e0f241d388d501ca192c36c86e48f27203498787de8e17247c385890a8f0f1b4c805888d123e0ea42288011003e007400c893d0aa607b439a87850f0e439448547878da6059c31e47318c96279a369c6d312b600c43c944b186ca0eac25846d392b6247c1d5801f0032004400e8365127a1544258d04120ad06d60da84b112b60eac48f44b1923e1e7c44681b50b6616b42d285b7074a0e9c24b92e111a906d648f89550962242c0da895b0da6202c328c78b219106d63cf888d08a217842b0902b10ca349c86487870e6215dc0da894a8963247c258879f111a25542d985ad0b4a16dc86487851006194446a86d325c2256a369ccc9128119464aa891f21921e14401879f111a16cc2d282b30da6256c37d879a896312c43cf888d0bc215ee24b857b0aee227c328894a8963125c19285b30b4a16dc357895b0d42193c2588f628fbf15dc4a5479f923e0ea486487850e6a247c1d4845103da154c4a047958c9632b2307c3c30d5d11463078865028a11440a283db07aa157c26485a50b6e315c3ca479b8ca61b8a3cad3330d5d1e4e4468c5712151d1e1ea83db1b891146446814b08a2242a395c3c303f91c862af84c88d6f03944ab445188a218f61ea83db0d561574264460f8e56247c31e86b70c1e1464497460f8c1e0f5c1ea835d0e41183e2d685a5014e029449788b70c42183c1b48f288e733c9471184151e511ade35b863c8e5718f439586b783961464497850f0b5a0f5c2db83d50d6e38c47a0840f1e991cae24b891f06ca33cc678872b0aba1c2c81b472b864a16942db895b0d5e1a8479747219c463c8c2078f248e1715dc4a58701874a480487246938df61a52328c31906ae469231ec6930c7a1942349c1450bf918f60e6892f028a) (ReplayFast.packedGroup 6 0xc440bf8f6505660c1c56b8f5f072e005c7ab4ad78ba21a2c8f0865290df08a471883911d3200e402d802f1e9a097c23681311ed217bc8938757210a05fc15980ed017221ba1c8c05b005e3d3412f8ad7254108a61148f41005200bc7a683910845304e3fd88ca845301540178f4d04be08a47af85eb1826449c6288f6908f63afa609c0290eae407c8428c1318de0c442048e99233a3d92608c02f166311bc7a6442388de3afa1c8c2d1005e3d3412f8b3106223d941c884231ebd0e4602a825f0bd6106c1c8901f1825108e01784231e992cc602a8ad78e92407c89388ca845300bc7a6846f1d7e097c92c8e990452232e2368f68845317bc917402f84be018c6088229005e38c420784131e823d5c92c8e99047e3da48938757210a12d491c8f6c805f08a42048c110be2018c12f88cb1e8200dc2058f57005e441c7988ad70eae4214188817f24963d941598f6d0d1616a49264ad7a24e31a47b484731d7d232e61a8c10897b11cc7b44229982217c4031825f04462b5c718802f088612f47a087bf24b23d941628e99119608a44db8749203e449c1258f6905f61a145bd44bd98222b5c7188443005e0fbc12f8b31097a3cc414b81bf01692b5e0148ad71d3204a46504ad78052304412f92591e82173c56b87150e921e6c18890b11d7e3d94159812c98233d7c60a8c11241231ba60acf5f0be2097c11182470812105420684111c623d047ab802f182200fc1cb8c6f00ca1d2475f901f18d130467af8223048e3a646088409082a10342088e311e823d5c0178039072e22148c1855f077e12dc8044c118be2018c12f8c111c622b5c609c0290b8a1c543a487d7010e42c41838610982317142f8825f15ae1e3c3eb86110cf63d943df91ef1e812fe66288ebe95ab12fc7b6402f8be2097c098812f1d323afc15b802f18d24e243ab8f41210a30d43e08f5e897b12f456a4b818ea21e5c8f744bda41a1e7425e8c4e9663097c5988297220e3d5c5a0c4f304e22d02598c0d91df52c7e23782e295ab48447744ad3a1961e1a096c68b0ec604b432a93630015279e35f8f30939b1b0c79847818c7e1e024d6c3c326111ffe10582090a561ffa19bc3372449256e20c915292ab00340048198929700f491849478b2210fc28e49418c6e180a49ec7c70b0524ee1d487830f0a405439a8587034a07b2456c8af25d5226e287889a8feb15743fa482d806a0f9228ac4130a291f7e1aa91508f0f015441646498a161e1a238c8ad0fbd11162ab847084a311141284439851610e2000c001183d181e3248606926f09ac90349338aee4852497cd2923450ab633182ac823b0f1408e4323805e0c8a34dc2770d351f0e2e887c280f3046403c48b386de22ca495c4990a1a2102494cd810f8d1b4e3698580924f0e0c41248bb91760f22476c8ed11cd241678e8904923f017c8938f689233154c90e491184be09d47d247ef8fde30a23b9c35306321dca485c5531112159c9a6479587821e52482cead05a63aea480c54f26dd23fe1d7859486730ce41b948eb8752154c0f648df80fa236698687828e571a7439548d58ff21b643c188d18a3e4b3a110c221261d22ee3c19015101a22ea467c54d096122ae4558e9511970aec15c8e8691930adc648436d86da0f2245dc8e722be4c9245cd1ff0f1122de2a685808e57051480c42b58e220ad21cfc5610e5506de1cf81b691630ebc90948ad83be1b241e190468247048c71948ab85760adc785489f863247f244dc6ab243d225e06089e8911b1454728488580260024075488183020d5c813487d9872080a43ac28721f921c62a980cf243921ae1e2913490cb04348e0485b878a042c1044857878a0042429d01b211a18f2428d00f0ff1212e2b48d3290830fec9a046d987521b62419d0150b0d02861d29234802315d489a80110419025e0508097004120b61349126817b02f402080109043406c3ffc38321b51fd635590f10d2d1f7e2ac85750786402477e9363226a083405e80108f9f0aa443a90548caf016c893453b8a7618b435186568f370144467443398a2432c94d402580a2009421947878ae246b2202c5d108091d8e09690e68023004480e42ad80220ab23aac0110ec51d1e00888d88e43004481946cb802241fa357c011226d198e00886628d3300446e646678022376208bc011022d18f600889cc8c0f00443e7453b802214ea2fdc01111711786008936082cb00440b245bb802241d22a2c0112605150e0088ca28a7f004486a45398022429a298c0110b750086008802089eb04bc7dd4425807e10941f644e19bba49ea1cfc39f1c4e102c712439f8832104c79a407b9a36151403d438ba11209e203dc66700f60e2a1cec6cb0a621b2429f86af0bbe130a1c5cd030d8633ca1bac35b202d0946034828f22dd022e2fc828f21f901ee33385e11a3600043648375073e138403d829d0116094434386f3090e26940938473190909461cf839d07260b84128408b882a13d404586870d1a33fc1ce839305c20e7c3038d5b071611bc2a1438b80020e741c582c3163e18f467544f5883a340a270c4e109ea3452270cd151a3617ec1ba8cff08221c842f086b50a7213846548c810d321d5403381bf007e02ba29cc5390a7e151427747218d961a1c045904d1b851a660008d2b05724e4464045fb86ea00042fd8c23183e)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x6f60368f57004a13340de89471ee101b60298e3100063d0401284cd18623d3420785f9080a3d9410e8271213601cc79884cb045a09f40d98f0f1d7e16c40364053804a13341288443238a3d5c7ed8270804b00949298f0f00a638c4221843880a7000c7a0803721363bec02980a90f321c743868241247a3d5c20c81a904e60222120c0031e821a2c7b282730c6902a6054868f1ee102a60018f41247a02a211fc0031e821a2c43c80a98cda3d5c6318f6c804b02a475f8025242e38c4116c5f91e62000c7a08d131a2a09f41168f4d00ee424c26584651e1e08fc20c84a91ead08fe2028f6500a2000c2d28f40845b17e42028f6501b3000c7a0840f00561e6c38b8715210a42cc31a91191e1e4a3c7b440a9804a485c7188f310bf2000c7a0806f2212132c7b4827d1e1e11bc2028f4d1eca103c02b85ed0c6a42d41fb4025804a419c7a64025a42e38c402b84091e62000c7a0843f1eae0fcc3ce87a320d21c7463188c11eda49dc7874003815238c40128f5f0006452478f4003800600947af80a91c6210f41168fdb1df6005c787925301b108b60128f5f015238c4114c295044f005c78740a9800600947af84b701523c3c9298f571e6212fc3608f6c8153000c02480251ebe02a423c8f4c815309cc00184b71eae104c02b83ef005202a477d827103520fd2054c0171e3e000c0128f5f096e3d5c84d8f3101522b52112c0171e3d02a62e6802911820ca413b928081073bec05e8ebe80db02f474c4025800612fc7b6802500971af47ab4025896e000e054806d1e1e012c0018ebf004a3d7c041843b096a3db427a829113cd018612e827f00c1035e7ab80d71399020e0128f5f01523d5c0368f0f0106035e05b80d681f73fcc78f408381063d7a06bc6bd1ed902a60018ebf166238c40128f5f082a02a478f805505023ba4013806d1e1e000c75f80d71ed203ec7b2867b04de08943b540fb8bc6012c0128f5f0d022da43168f570c9e1af47b886db1ed9035e2f5805500960b4c3fd83e30b7e3a647b282bf0ec502a60128f5f05023ba4013806d1e1e02a47b285bf0cf6035c7b485e701f63d3420a876b00ae1844112c1290fb63a6438d928b23123d5a07dc0030845035e0548f65004a3d7c0368f0f00063afc7749109050a3cc41c88281082a17a441487ec815300947af806d1e1e012c5b48f570d7a1b0c7b68f31050a0cda036c0031d7e00947af8ee9006609d403680a90fb2421463787c11d320acc0228762815338c47af827508de3d340548679097902a620a860e80db005c78f8f5f04ea00fc03690850fb21efc7b2867b08de3d342f480fb085e3cc4204828b09e901b613a8c6f0f8247c474c400380da000c21b8e30800701b420480031e1e005c78f80251ebe09d47748033024e1e6c06b87170e363d9484287db0bb61f0401182b31eda14ec7b485e70cf210ba036c0031e1e005c78f80251ebe09d4774803300da0b3416a8f6901523d9433d8311210a1f641128e31024e035a112c0251ebe42ac79880fb1e9a201411340fb8bd210bc208822881af00947af80031e1e09d4774803306221d4438d867b002e3c7c3cd822d18d6107477d8f4d18aa3d5a054c0031e1e005c78f80251ebe3ba4019806d05aa3da42ff82cd0bb60fb4004907c80db01b47188051024e02a47b2919d1d320f5464a8679082a3da42368f4c815309d433d8311057220aa036c03f015201b474c40a987aa19ec8b68f6480db00fc00b8f1f04ea46747b2867b06220ae43a68769062a04848ad93850bbe097a001cee90bc6000c01680271d3238c421b915a8007000c7188437210d000e2f1804b004a3d7c7748127050201b40d681a11e623bec0018f1f18a21d7438d90d308120fb2001c28524c201cc129914b1e9a0b342f28415000501b614084331e3e421c0368f4d20ce10841428083939a3d5a036d08708120a0494d8715216601448c540259dd201b475f80831e9a009478f801715ae3c3a012c2571c62049c013805108f22b5c0228f0f1d3209cc15b80bb004a03ec16688bd051a3cc41898c770e964a6a012c0bb004e1c94393871f210a1c6406b822502960092041cee924b210d474c80a91e3e30d48438e311e1e1a440418f56815310d400b90871e1d01b6774824100da0194038806f1df638c47a68f1f002e3c3c01381370342013c004826901523d5c11f8f31052649148ea85f3064a3da40a7875b224d08fe013831324b23a6409487f7047e3da2120c7d51e1e21bc1208f5680c30184798486f8faa3c3c56b886f1e992b5e025847890df1f547878c351c62132c78f82691dd206bc0138055082644ca3eacee9002e3c7c92c846f086a3a647a686911eae020c718828f007e13d2041c2b7006609cc09481af00ae104c64e80830b623db438b8f65210a1a2c63b866d1e611a4615b8033229238c4139812900ae1f541468f3106261a421cbc51709250c4e0d981ad1eae12dc774425f844e3cc2114cf57096a089e35f8f6c805f06e47744017845238c40178f4d002e3d0412b8f5f0b8a097c23687bf1ed23d941698679057218a46088ebf18a21d5c3ac87e1210a1da48ac8641044e0c4c2a884b0872311ec7a64017802e304475f4017806e00bc7a682291c6201ac12f8223048e0b4402d83911d3200e44378121085611b47b485ef224e1d5c3ac908522ea) (ReplayFast.packedGroup 6 0xbc27c846d088d005e01780251ebe012c78f80171e1e110406b404b805e00947af804b0bd210ac7a6404b805e00947af804b0ce619e433d8f691eca3dc431684411eae1af485d8f6c8097000c7a08053004a3d7c6d280251ebe000c7a08035006e3ba4787828724ee3db402589e680a700947af828104ea09fc7188f0f1e62012e05b8f6d004a3d7c0178441009500be0178e3100063d040128f5f195e014a02ac0251ebe179c46540538fb21e7438b80031e8200bc718802b004a3d7c140917d0f363da475f847b1e9a10c402b85e91eae0fdc67384cd033e14742c88f70805f000c7a080251ebe00bc78f806900c2014c02a87d922fa09647b4405580063d0402a802f1e3e01a4029916f1dd200d401285971ebd014e02a802f1e3e00947af82871e1e0a2c79886bf1eda014c25c8ee880ab00947af802f1e3e3d5c02a828b139901567ab805500c200947af806d168248644e64061804a3d7c03082751e1d01860178f1f00d200947af8003007a09fc0308f31016e10e4263406d805e3c7c03480251ebe01b4037807384ea018401e8f0e80df00bc78f9067005e3c7c1438f0f00de3a641458f3100da01a40128f5f00063d0423681311ed245948be838b1dd101be0128f5f18e6232a036cf5700da00bc78f828b1e6200943618f5e80db00bc8338f1e80ab00947af80031e8200e401e8e9911923c3a017c0251ebe09ac0178f4d00aa45cc75f4055804a3d7c0018f410b8600bc7a68d4f097900be02a802f1d7d01560018f41004a3d7c2e1805b182500be03580171e1e00f40128f5f00063d042e1847b1ed21fec8be805f0fb23bec834812f218200bc0574053804a3d7c0018f41170209e2012c0251e3e089c03685f31ed20154718806f24423d3401e8053088613d43118ebf0d1644643f88f6480db0154718806f24423d3402980251e3e000c7a0806d24a602dc0398ee880db01b479840738eca3db2036c0551c6201bc9108f4d0bae014c0128f1f0c3a3dc43418f6904ce479a029c06f00aa38c40018f41081201b47ab840b1e9a17dc0298f0f0bae4a1c244861e80df0154718802504523c7a036c06d00a63c3c01280551c623c7c798922900dd01b60128f1f044e015471891070242102414b81cb004a3c7c2eb803d245210b431080b31df63d342f980651ed23afc07e88791ec901560128f1f00063d040368f3100aa103c20c8f4d1eae005c78785d71b7901560128f1f04d201b479880031e82009478f8073010a3ba40448f0f052601dc02a84e10b8e020a044c0550b9e098c270408580da3cc40128f1f24a6089a041d1dd1ec901de0128f1f04d23da4039806d1e62009478f805500a63c3c9298ee915a64622039c0251e3e089c0398efb00da3cc40128f1f00aa000c7a0802b24a60a4c77481a104d2022438b871520d2407c8e787871eda3da488891dd1d320e647b2407380da3cc40128f1f00e6014c78785d705261e1c7b48685216d01ce7ab87f31e9a00948ae8f1e80db009478f805500063d04015826d00ee01b43ae871b0f4223340448f57034e3bec3f9807280ef000c7a080251e3e103c20c8f4d1eae1fcc037c3491df501b60128f1f00aa09b403b806d1e9a11b4037407780da3d340128f1f08f61e1c7b4406d80a63c3c10d80251e3e09b402a80031e8200ac1a48c671df60b3403b87a30e3a01b404480871dd2067c09080470276020c33381928107049c75f4077804a03ea039cff31e9901be78f8f6905b2491a029c225004b000c7a085f9004a09741478289051a38c47878f310056014c204840f08323d347ab87f308de3bec75f81a725361c5c842924b048249347b6405380de3ba40018f41004a0a2478785cf051e38c41468f3104ba08740298f4d00ae0c8c74c80770e2e4214039407780063d04015879b07c2020a039c0031e8200941448f0f0b9e0a3c71880531e9a015c1918e9900560a34798825d046a05fc7b282b322d204b47b487dd1d7d014e0018f41004a0a24787805300063d04012828f1c6200ac12e879b084501be0018f41004a0a3c718802b051a3cc41448f0f04ba06b403b87510e364a6c75f8b3100db103c3f6402580e63c3c037806d242e38c40018f41004a3ba401a812704e63afc2378f4d081e015c2da87c5011a3d947988f6d0d1619b2039c06f242e38c409380731d7d01de13b853280df01b490b8e3100063d040128ee9006a01bc75f805100ee1e6438e929b010a09cc20784191e1e3d3463d8f5680ef01bc03692171c62009477485f900063d0403b8f65080a08fc204843f1e62075c34d827d12c63c3c16e813280ef485c718806f1d7e014403680251dd217e40018f410b8e49ec7ab843f222a3db48e78c9d081e3c3c7a68077099501be03692171c62000c7a080251dd200d4037846f1e9a103c02b80850e2e41a48e78f6d01463d942da84cb1e1d028e2e980a280e701bc265406da42e38c40128ee9035a0684798909b1df5014e9068716804b00942fc80031e82014c718802b00da102421f84291eae3d341388057213601cc79884cb04fa06cc787895b01123db438b85d3210a090430e406d80a638c401284cd0bf2000c7a0840518623d947a6840f00da3d5c88a8f6d037a3bec0548f0f24a6132c798806f04fa036475f40a980063d04015822d1e6248f40549061048108b61f0827726e9)) (q (ReplayFast.packedGroup 6 0xc5613a820f11ca156c2a8831505da0f8c1d188c711fa3bf4804908b01be055c054811687c70ec418a42898c6e4ae213ac28904ea12144a143d98c5632241ec933c87c3200c39a8cdf0e56409202ac57100a90d266e88810866f02a48e342d980f6151a144c275069109ee1f6844484eb1214243847f04f624c413a833710860b64447900b10ce141c1f1427584f60fbc13a8485080909d61f7827b04ea4cf483c80c7051212144ae439989fa0c8a144c3cd05121e0444942898aa20f341e983d103ba15bc14442758732121c13a83ea873309ec4368891111e12440ee83d107a615442b787af0f521de43a083cd07c2208a13ac55107a60f440ed83990ade09d2202c8a112ba219c2b7836b057d0fbe1f78557066e09ec23f8487080a0b642428931111e083c62b88f705da237483c8791077e219c86f900909fe045c0b88191129910162ba847f106a141c27e881f107a0fd69ab818b09321c121f7c33704f611fc24283ef12620b64447820f11ee0bb446e907907c6219a0d9c3bf201a037c80480e703650f5e2ac83d687df121c42143eb908e0b6444843e382420f341e783d5810238a479b83d51e890f86473812508b50f5e378859287330b6441343918ade1df219bc50b064d0afe0ee83d307a21544294827e84f70cdc13d88a5073109ee2438337057e07742b7827b0722402c187867308fe0f341e7883507ae182c2838f371ea2450c7a243d7890e207a1ccc4f90a2e142c191886084f70f4c1e8827a87230cdc15f86730dea15cc23f8935090e211c1c8886901020e621eac03f00d602ba1ccc3cd079e3d3c7a18e3308da1efc61a8da08723156c995438b8c661a744d6433787220e2c19b820f05f221da19bc337072215641cc900b090e4d8c999905907861b240f091830036352c08b908f089a43a21ccc337072211c41e292ef05f20c3c4174337866e0e4410782f911f50e461c8830f104d0e461c5886d25de0c14449438b85b20e2c243882687170b64243820f05f220ba15fc349057e121c1878822857f15bc2a981dd07a60f443bd877d102a1e9415f932486930c3c2438838866f0eac2a8831486530fa49ae43278d6a000a191c3d3079e4c3c2b587b4862b0f341e8863725fa3322189c5230c7e0b7640387a908c10b661e683d11112154c2ce42bf879a0f4433b8458856f0dac3fc42ad879a0f4c1e88553019e0a22149c855201621ea144d25508b509060b6901882ef0f3c280824102ed09fe1d583c882ef07741e983d10ada14043bc87b102ed09ee2a88637260109e605381ce84ef07741e983d104eb1de4139c81125fd09c631b8c78848309043d98813261d05de1e983cf02ee134a137c57925c509b61198615054109ae352808284cb03044fb426384c63f342078fde84c7106c20a8fc284bf405440688ec84b3084c12bd06511fd094e2a88fd284a3320c836889e849b0f441e987788483148428f84d0847f0e940a58d4303d108d61db859a845b03f4012422986ba0d841ab8a3e844f3c8c794840d1e4908961d5904112a10876345905284370eac9bd854d07921b04960930a8427152c7e941fb87864b420e6c897177505c6010817101be07ea0e3c3bf21b504c6316919a811304c401c806521b202242b1412b825634fa0e0c2950d1106f6143894a817b1764317808280c3018405e409780c2025a0d9c06110ad00460308010835b018442941a780c20f5a0c9c0610399059603091ec829b0184156412f80c21d52096c0610e8d048e0308dd282370184390411780c21b2a07ec0610d5d03ee030866281d7018434c40d980c2199a06bc061022d02de030863c8167018430340a980c21782051c06102c9024e03085ba811b01842a2408980c217ea042c0610a71020e03085308043018401040779eea01dc7d182631ce101de13d82651c9101be664806f100101ce31b824280df2034993406d92223c42030c5af0b721acc0014057a5824c3a02ac4990a1613c2029cec102463a6a025c4ad07d6169a017c3ab06e90096126811a802f016405d8706800700bc0128f5f00063d0400b841b1c6210347a6806b082e3d5c2048072805f00947af80031e82005c20d8e31081a3d342368f690812015403584171eae012c798802f1e1e19e402987570eb21f848ba86bf1ee23db40498f650c521f3474c8d3b050e451478f4053804a3d7c0018f41002e106c718840d1e9a00bc787846d082e3d5c02984df1df6247c78f860510e9014e0128f5f00063d0400b840d1e9a10246188f1f08de2fe2017c04b1e62005c0018f41004a3d7c2068f4d082e3d5c20d8e31079a084c01b80530382071c77d8ee9026e09e419387490e9e1cb40a681e708de3afc01780591d321bfc01c8131017203aa029c0170812000c7a080251ebe10347a6841b1c6201ac2b18e99005f00947af80031e82005c2068f4d08da3da42e18679005d012e0128f5f00063d0400b841b1c6210347a6846d1ed201ac20b8f570812170c0e585631d3219e49578f0f005f48b415b874d0ed223e4211401780063d0400b8e310056014c0128f5f005e1f5c3ed90b30e361e6c75f847308de3da47a685e7191900be02980251ebe000c7a0917d1ed211cc0128f5f00963d5c01784271e9a17a40018f41002e38c4015805324e63afa025c053004a3d7c0018f4122fa3da40128003002e) (ReplayFast.packedGroup 6 0xeac375900f219109de2aa873310020ecc63c42758afa321a126c57b185107ce2a982a71f89051e04c87d0817b02940e9407180e2159c05e854f07a60f449af931c80e309d449f827500e20934431891d017a154c4a988b11212051c6438958828f09d41268863123a02f42a988b1121218dc16e80c7028d01c605e855300e209d448e824d10c60ea40ed81f312b204e405088d712120ee4060883f04ee1e0c3c282890e6a200c1be894903de1b5c11c80c70c660434163838f0556084213bc275049a218c05e82b7123907ce05e855304ea2474126886303e61cd43c2827711ae0ab606a87e284ef09d448e824d10c64a7c2d9890883e702f42a98275049a218c6418c25085d01c613a889d123a02f41268863056e1e0c0f98070849b09d448e824d0ade15ac44e894923ee361441f82f711e5093613a891d017a0d7442886ea83e7154c49f4177875206042b6887c828f09d418282f90616235c479905b116902f60a382751116077c15f83cf02ee07cc44e824d0d9215841e18c450dc603cc0fc86a31212218c1b385010a0e252449684990af2151c05e83fd06e63eb2126c14704ea256444582bf049a2524280856b10c607e41df83bb11ae242437586a1102224fc4018c5e849b051c13a81f3113a05dc44582bf09f224744e488630a0e0dac49689c90932157c62b837f0666130c1b990f31f7907ce0a382750ade07cc13b895883e7051c13a81f3049a218a13bc3d704ed07ce13a8147055a07cc4ac42ad84ea051c0bb80f320f624220bbc14704ea05dc1d1894882ef09d40a38391113a0ab44ac888b02ee10a21d1c275028e222c1568959084624241c8889d078607e44318d1d028e09d41c892ff11390e4613a814711160ab44ac83c3057e13e40fc88630a02141c4a4839912590ab613a86cf0ded07ce13a81471116315c48483d725da01c60ee83d307a20e42030c1f302d60c5403080b700e209ba108c57901520842126d00b1115051e12682ad049a0e8c15f84f90a0613ec43f888707f612642bb92e30d7605cc0a3886c8747093415f850510910c4e0c9905884a7100c9a0424d84a60afc27c8567062609342828869128a152c492862b191212641e983d118ae41e448690f30cb20d9488088a303ba14a41e4424da0160afc282850304a60c4c27c8859049a21341ccc37f2665093615f85050ace077442e854b049a204437543138626141427d900b10c10c4e27d894e84a70afc12983128727249c0fc431389f6141443083131271094e12985670a9a0f4c1e881f920f24cf431583830746031c34e93550daa20043be81dd07310e2e1a9822482bf057c0a993210326063404781ce84a70afc282825286ff15e424c815902d60c5406180a900420ffc13743158af212642af81df0416406c41080a9072645fa129c85d04a6213c31f83e284a7094c871881e84a704842b3854d04ea0f341e983cf07a2217412987c70f921df43d3880319ea345c67d845b0a46107c249868d018e213c84382c4857f0afc9bd831486f70efc96e43338abe1264210432389ee1602189c54d20f24cf4063831311a50c5619182bf062a4b3449c431588620afc2b38333124a21a44a2854b06290cce21882bf07de10d41998567079a0f4c1e8837b0a9615fc3e387c90efa1e9c22c8633135a12fc25c8d7e86f721742c287d108461e2c2d98902862b0dac18a4333886210d40a282bf0ace0fbc42a8915084623f41b3854b079a0f4c1e8857f0f8e1f243be876d0f4e0dec1bf845907160cca21ad33307dd10c61f783230862058499982750867143c33e4431a016253a15fc3ef06460afa215c57908090afe13a8949057e24741a98c5712110afe13a842b113a15bc48e843112b20afc49f443184ea2474215889d0ade108c2538908885f242494f88d6885709d448e842f20b210ac13a895907560f243c18785101a200c0b6890924361baa217c42b079a10bc218816d02c212dc1b98f22886309d433e442f88560f341e7842f1e8a3cdc7ac8275008215e437d80030c0212fc27586b3135a082c870864b01fe07ea217c4b7079a0f3c79a84dd000510ae13a891d04ea4ccc37b842d0856218a216c50f1eb110ae2af819f19da32f41b94429a016218a213c39f0ac243c44d6442382da1fd41cf44218a1a1312202c561021a082c410936301b602a20abc4a1031e055c8e643ef84ea222c156827526b2222a16ec3cd07a20b7437743d784ea15342a8893e87ab03fc3ff4313879a0f441894399879a0f444498313113103fe08280ff00410c561e983d10b021b4c3e3837b0ef90ab62a588828527024c87c428987a60f442b5877c84eb09d4144891708fe0e6448742898a1609d448a8275051212144914289890e09d441882ad112a0f54144820f11ca147c1e683d10526033c22d8dc90f490a4e13a82ad112a20c423f890f10f60c54149892487ab09d4156889503c20f3c0ed8c0f19f621ec2ad846f08d6471a144c67305110ab613a81dd0ade0f5c48a828984ea248c23f890f051224942438831055a0a4e1ea829285130f341e983d10aa20a221ebc275122a09d42b883d7124a15bc0ee83d307a215443be87a50aa209d41e683d108b2116c31f80c7118e403443d80cf092220c21f5c7ad0e7a30921eac3cd079e067c28383d484e70f8413943e3879a0f442a892fd0a45))) (q (q (ReplayFast.packedGroup 6 0x28f41ad85670b061f443c587f90c5a055c31241478912051c173857b0d59051e17386630afa1be41dd81468a4b10d4291863f0a4a4ab2331c2e70cbb49743564659874e189a202c54f0d590b9e17380fb0bce1ab42a5927085cf15e420282e7094e19620a3c505259a051a32cc8df08b22812320c45917310b9e17385e708b22772317c0d513690b9e2bc840505ce196432082e785ce2924513854b0ace160c3e48735184a280421585e712d50b9e173862f0c821966555854b106d19062a788368c7b4a7c13a462f88b22922316c5b30b922e52313c50506d626c2312c5c915390fc69278966828f141417c8585028e2b0a1eac3a721910eee0ab83f085cf4b8407d4169811a40f20abc57902ae05a407080db01fe02a410541698af2055c0b483d5015203fc1734169877605a40fa4193904a21941c7818f0322064c99182928c434d8c18a45e788b2179c2538a488bcf03ec2f3461d81e60fc2308c2ed1465183e3078b9f060e2d5a307c2fb05da2dca303cbdf060e2db22fdc9bf0b9225922f3c30305ee11645ac42e7a0360e3c17388208bcb0c3c313830316b90a7e0948e2285370f0c2b0936321b6429410440af8786352a01ec29b053e00f405744ed83be35ea1c4c0051b2a0e2213ed1b1258d09a62fb84ec84cf099c7c582691c9d099e13e82668bc7152c9bc45e18cba427a2eec6cd228d173e8438a1f0585173623482088b8f0a041348fa48b8717641a245bf8be20fe2108c0a303ad0826364855d21d1039e104818f0422113407345bb8ba246ea2dcc5a30c4916d619e903c8b6312640b785a7015d16be8b684bf0dc9169e033806b25c5125611784948a630b1c298864e8b4b049c758459d8bf2187a0cdc19b1c12388c0d88e288b37167c8ef4597a54e0b1219fc22f067e40f22bfc885225515ee2a6854b14b91516338922684cf099c7264531858e177416044f78a9a152c5d54171a5f24db207dc17109ee03ec0799310829b05347b045278aba226a27bc0fb0afa4bd48f544518772334a00fc4f9003d0fee18782f706122cd21f3c5f709e50f462818abc849f153c1e842298a9a153c559414d881a3d3a07dc3e7090205c407d814d0b0a149c3e388db26b2153c536414d81f6149c24c83e709f2498c114864b0aba0f0437286a70d46053420084f6845303ec0b8852724c6089e2b492ab26d903ee0b880fb0a624be42b385810fa21e2c8f2807d12fd03ee1f381710a8a192c2ae83c10dca1a9c351814d01f6089c1548795208a44ec021824f21b20b8a113c3e70a8a157422881710a62192c1e086e50d4e1a8c07d814d08021a3c2c287c910061cd42f2867305660fec28784b9096a0dcc1148f291db63c8c184822723711516298857d0dee3d6428783f087f73d547a98f510c520bdc2f385bf0cc20fec3f587e126621902298c1710d5a153c2a592d88a4f007c03d81e107ce32cc24c857702e213e4988864b0aba0f0437285470d4e1a8c226814d01f61004276826f231a17d4054818b06e608a479485311e4a3cac7968f130b7e353a225c50313b50fee5c7888915210fc61b982291e650f9e2bb84cd093247ac225850f0a4e10241fd91031082061c68d8d191eb23d3c1f8879d20d20f9c2a28f6f23e643d42fa855d0a8e113404b83c707d2111a2a2c19f0d821af47998f61037e06ec1b8828d1c663bac12e8f21004e42f21f3c4090b7a0f9c7a1913f218238cc0dc8eea8a7700fc8b6444b8afa14ca1f9c55d0896113404280a309890fc61f98ff307e2017479085ed1d824a547b5453987060b02299c373045242e2298c739007e089a294c37304523c9a293c57d0925140617b830f147513fe0938e2289a317241a989688997132c6444333a6ba43cc19944cba5e618aa25ec4992681039e0c880a90a7e031206fc0df01cd098e131879e81cf039c05442e78a5e0312119c36f045e0254173422d85520b04119822c878f063426541c78c9641120b8c4bd20f20f1c62b83bf0afa05c42a4854d0a96071c80480df0932024c20184f709f212e426883db178913462688730878f41e425e8c5702e2152c4528a4882e30efc24c855f21be1e44804817108060f1c27bd105268113760359236897b12f483c8c5709ba15f427b836b0a0a0dcc1df855f20123ccc79386fb0dee12e432589ac89ef285450884f58a9613861bf8fd289bb2bf42a588371425134e62284d1935a192c37d40d78af20f1480d820d031e035a265c1870041130e0309008897b12f41df8119016d12f63c8831487af055c845811701b20644054853f07ad05569aa838d0316055408b44a7a61642749b24495867a4b9c1a1447b8db6131a238c3c508e111e639a878523c9118e07791e488c34d9c3294459a696084a21fc64d0c8e020a21ec0ef00f910ee2b7828882bb0efc0ae44398f563f4a21ac54d0b06418c29144319a6644f49a9442f8ad21c4c425442986b621c2210c22f202106ce0a1802080e3156c0d9401780e2005a20fc07122e1001e038800687ff01c437f43fd80e21c0a1f7c5911e6d0f8e9be8bda87af11346db43d38cb61bb210dc5670a9a086c2c143d1892a04943b343cf8e8642a2198c5270eee34e419843cd8f0a01f21d9c65b07470f14838439186d61b4a10dc46304350dfe3e8878b23c90b7680a82bf8f061f1c40083c9054f22dc36092688513) (ReplayFast.packedGroup 6 0xf4442912b0c0a06da01ec3c105520b042d585cf0c0a06dc05a81bd045a0a54148803c810b0f0415485cf0ab20f0421f86e50562021221fc6db19d210fa302c66f0c0a2c7a2f3ca47061e25b22e1c61d0131165e98b83cb111914062cb8a330a02259a2cbc2f905f625aa268c1271c59125e1f88cde872b165c1ca85c288bb04dc20f41ad877e06b204cc09909a2117453286af14ba4bbc32a860f0bcd11762688099092e18e4526896b08ba284c32c8a27041e184232cc07105f628ca22eca490d3225ac31b855111b61e9440086d10d3a4bfc40a874511ce049422e83dd088918e624b84d101321964187830512e2259417c862712ce01c44b0449789a2026424b8a4d14924bbc31b86550bcd125e2688099092e29649778a290caa18e42f3c6f51ecd125e1d58cc9060a200417c880d0bce19c424b869a8ce30c1433892ef0c4e2832338c627142d179e51c92ef1449134604c8a5b149e298c2688973060628b42f38a1900e20bdc51d45e794ce10ec52744d1a5de28b4338903b14320bac95b8a3a8133179c04c8a5914b629242688659861e25ba268d2b705f228d204cc0990cb21abc35286370aa20c3c27b830512be202c4b282f90616180c121878b12ce258c063905b09a11966527897314ce282417b8303019e21c451d8a2d0c06288c1a982a90c66108452240998bce196404c8a5114ca4adc17c8a3c813319642f380990d211a6e9878a5f256e28da348ca0714024adc17c89fe813309c4400880d0132293495b9319146502661388099101519662438a628bcf179c34886590d36299c357ca51061e25d234dc69b0c4e1a964b591b714011a6e52789731412033c0f946598cb21a4234cceff1496189c53046919432284c4fd8a1b0c6e04e43018243141a0be418580c721de283c82d8a0a8cb319642438a648cb3121c5318a4d0c4f154481d84f68bcf2974524843b14290abe15780208bcb1d1440a86e683b317940ec4387870e09322e0cb7526fa2dca1c3c63b25890d061ca8387068115ee2928b56853726d461289808357039c19341a3925216020cac20b032a04ca0a3c10b223a216a073c0e708b2051c356854f140a108c5208a4911b247920a3c45901ce297410d8a4881cf068c0a380fb01ce077c22c829b03550e461d383a516c506ae07d85c10c4d051e0a3849701ce06ac97084590346229457082e7874e236486441ab88b2068c2b38391114a2c4a0d1c147041e11644528afc81cf068c07384590356261407d8303150d06ae22c80e70346051c08e820f01f6265c1818ae08347039c07d8459028e27745b68aab0a9e4d0c39a87c9041e1a4457e411d8752153c2b481ab0b021b4c0d1928481cf051c22c82e7023a039c32c42e78afa122422c86fb0bce15ec95582e70d2315a43fe42e78fa21e2c3e3901508b215a41738505199d196641b854f1556196454345e78bce2bf208ed2ab106d039e1e2810b219a06440c782a9011a039c1e0907302391a3e31d8bec8d170e9c1d289b28d130f545164669949e01f4504453d91b61a02083c669227104060808107004106c617e8b3883570ea40d8853d07921ccc0d588328363401c1d4853d03620f22342ca81060a2a9a341c65b101d1a062a5893c846b18dc11a445f88be112622482088cfb1124276467b914a265a292c54b0a4919e606892bc8ce328b42918a668c1f18dc31d8a2e884f1b24276844d0aba077c2ee84010806021421343298aba0ca22e0c3a707562e0a0d1c1a30b8116be02485ae873314341cc423f86c608fa044c089222d14f62a7893a83fb14f40fe45e58c1e04842f2421d8ba20872336c4cd064d071e1e081c68ccf03ec19341c188860702095c0650255172e2e5882c801f0484007452f8aee26821b6c3a906d907f629781fc8cc7105c49b46418066375231ec3c10c961b92312c54f0b59179e42f8a708af703cc29943918a9a0e42282c3ab07522b121c8c3ab0a0a0e42270d34517a1051e2bd814709c113de31b86ee89c313dc35644d3874a1bb20a3c5e70c4a15ec27081470a96108c28283db171d051e27085e70c4a051c2b4857b0afa160c85087cb0fa21c3c3c585b30c7a14141b58627074e2d5407d84d30d3a1b1c33c8489172518f621185e689c3179c312857b146a152c27084231461179e2bd85e70c5b153c2a58a968bcf15ec31281470c5a15a42c187c70f921f4480a87350f16080c2d985e71522189c1d3863d14fd18b622c8a34828f18942bd814715da283c2a585670b061f443c585b315d20adc2118a6a8c4b15ec32044278126109a2f3c3a9200e068c1e4457b8af6051c2f386ad0c5a1894935462d8c4a152c2a78a710a0a108c1ed8af48c4b141412f883a8bcf15ec0a385670bce152c57e85050b0a1f1c80a880d20d64c144ee848917bd17ee05f82088bcf20dc2bdc5fb028e1894316854f0a9615ec50284231482179c8f2462d828e18942b4858304be1f1a312c459142917ee0a38a491426152c9bc842f149e12244b545e78ad21e0c3c490150f56080c2c281730a0624ac529443981a60fc609b801685cf42a452440078e5a001a0a3c2e70cc6051c07d84390bce0eac31383f08bcf273c1818b5e887318942a6814701f6198c17385e70bf610e43c445fb85d617ea312c663028e03ec17385e707770bac4df41478cc6051c17384f70436)) (q (ReplayFast.packedGroup 6 0x2c3c0a8810382060434071809b02650546601812f860a2dfa069c01717ba300c01e856f1dfe2ffc1828b7f25c22b041d482f9174e0264376865b003102661a98359178205a45a44017807a005c04c8be917d6034c6648801101a04bc580821920962e746c2930f17c504be00b809917d62fa401e80d320763322069c3b1076e0ed45da8aaf115e2dc204cc017007a0264069812f181a2c642a88d85028e301c6c88349261d04be097814716360eac2a884f71002202440687110872043c0a380a5020208cc53980c701c6037498781f1162a05141e3850f039d051e1548146825f0c143de40d3813200f40978b19175a034c0a882f1169d0546052866e825f026401e812f0bce029417c8670825f005c3024099802e00f404c812f0c0a0aa40a888ad0c3a2b320a8c101159a0c4c0f9412f8c0a04bc313830b16a104be0808627059a07740908acf042e3bfc5e68169181104061df815d01ca07d411981510201026600b86f9007a02646068bad0756154406990e3159a08b44d481ef0dae031c3198455058a3d0c241908681a70bac5c340998ade1814084809901a5042607283bf03ea05440ae854302661794084802081a72b3c54c83ab209502662a9856f02420be45d788f10c6e13dc30188011012034c80a871122d6125c1024017802e0264097825b041e2c042b783c116762fa437d860d06be1dba12dcb3b173a0bd45f442198ad647dc5f1412f96e22fa41808b3a8133005c01e812f0132083c58092e1155e0f0405286fb25fe2044409876d0eea14045f18169176a48ec1d78319069e05cc2ae850f0dc241bc0e74099802e00f409780a5013219bc5804099802e00f42b78be9173a04bc9708aaf03b6029437d932710261dd404c8bb506de08bc12d82a0825f04bc5ce8c7f20162abc2a984e917d22dc431d80050df64bfc40888130f4e1dd4280845f17c504be5b882ef17d1005e097801707a608649708017159a083c30e8b1887a72d3c1788bac802f08642f3835d041e0b34970812107a6005c21cc30b15b10f4e1858a7a82072094432838f030a062408d808d0205086610c8b4f05fa2e1a00bc1dd002d08661858305165104be01e843f025e4b8410c820f14e6154c10792e114e60d7490e8313818e043c119421987824b840ee86fb0626086421c43138ade07fc279835d003205a432d84d3154904be1e985f31632361442d810b180e06140c48233261e0c4c0638811025e2b322f9c3d30c22361419343d38be62e1c1d383d28be704840ee82cd201619642f9443f807a10fc31c467195de19be432810d030a0624334c08d026518e631c8b1923ee19b4603463985f22bbc2dad1f7064d10fe01e843f25c218e43348bad045a118c0de88eb1796031c0a285b48cd3077409082f90cb30d7400b4639959a0be454c461d87520f4a00bc3a90ff21e14065801687a715bc1e94217875247941a983190f0a005c10b8708802f15bc1d485530ff2487443e86d90f06034c09b9015002e08120b4c15302d110e62a9861d087108661d4821704321c241e6461d87520d4490e88bb018e0a143f44439821e0b34090835d0ade0ea42a9921d1d861b6421c887c8c230c1457143d380320d741e945f3860a2a2a21fc5f305f210fc5c345f3887e2d6a150c2a10be60a62280c8810a01146628c81d6828f216c1e2810b030a06240a3808d0465183e04780208c0b36448c34169855205a22f9c5f9270d08ce052813282d308cc0b445b5845e0dbc2da45e786160be459945e58556040a2e1c4010adb143c8d6450181e62ed2279ca73158e15b41ae8181234a0de443e44e996e20354557449f86ba05da246c21704321dda21fc43f173a0c145d6443f85de0bac5f4438986ae326202bc6a10762015a088c4990a16155c2ba87bb10d6044406b80930cca0a4a19fcea50a450cf61db856b20950b5e16b8782859f471c18a892e81330d5c04c8319059d0ac6827827e84bf179466640198ade0d7461086eb01ea204c40b82e30eea1e2c123801906990926117903d067e092419e422d84be1cca0dbc38f0b9d00f60db8485007906de0db8a4d007a12244b880c114860d9411691e50f061dc418c922a845b00f424489710182290c5268463142d06de01e848912e2293417b8a38825f1cd40de4099875e1dfa01ec03d01321a4c4b84099807a02640db8a63149a0c1451583c1045a167c2d0812e845b29342418a6314aa182c7b0861b0be617e417c880f147106de37d803d813200f40db8a4f145a296c1168a0906ba305a116c1b7149e28b411682eb147508b60db8a4f08e2286446d87830d1106de0db8a27090e0c1c4b541b7890e06da0dec5531f8906de182830f12c900f60db803d149e28ec17b848712e500f60db80990b8600f49778500807b1404246803c836f08b404c81b714b6293c4b9835d10e228240388a191dfe298497f88170f1647942118a44836f02640de8071045a0e242ac86c90b860ac45098c2125fe03d440a83270e8a45ac0b985730b22000c0db846509d10ac604c822d037a01c415483c108fe173c158830f12c10ac6187856f12da0c9c1ae860b257e1a74222422da56e4bbc11692ef037908b650c80ef0cd106f604c85c308fe00f20dbc4ef09e6127c8269130810b0f043728697227500f601e84870a0100f624385e70b220f0415485cf010a) (q (ReplayFast.packedGroup 6 0x6ac2be832702a6025c37b800b10320ba21c9c393160904561358053022a007a1b3c54d0a9e2a3a08ac1ab0a060c9c5b58153012f025c005811484d7315c1358053041e0d9c97c85690b021f2439a829a86cf26744bb898d0272265a135cc5700a6083c11483670ad209ac1dd843526a22aaa1ddc5690b021f2439a8a8312362db21b3cadd0fca29b2135cab326a22dd2029cc5700a60d9c135897905fa25ea135c26b135e267c09c89a686cf014c107835984362672100c69d1b61014e029824f0401014e107857d0016014c37b8e9a84030c241818a7680a719e49418ae0803f06ac193852718ae0d6427c83270356007c1a883670ad2059c0e781730776014c07dc0fb13b9014e11481ab02ce073c0b9857d0dee002c02980f504010eee944887c872704e457e4367841e262a1acc327035615f421941f3830207cc290928484d715a418482fd11b6495c15f89be803f06ac00f90228313143c193418590b606240c2810b078a026c052826a85370a6c4ee4349964601f453b432b8dc21a343724301860a0c044d14313999a2b2a176d3170b2e0f2c28a832a81670aa4210864501650abe1e2912085430c0c595426d8b8e35a2135c2af0dbd02b603480ac842f333480a87c725a507d61359358823b0ab410141178136183a073c32703ea0a840af80e7022e085c293811d0cce152c2d6843d043609ae24183d0823b09ac08e850309060bac10d8b7c84d7152c217857d001616b428186f71d364d146c4411d8a9616b208bc1f50542057c2b480e7023a085c08b850505da199c46d81670f060f241788351062608bc22880a5197209b46d686450c2609aa189c2bf16950bb6282815f0ad2236c17582bf17050a860fa856902be085c29e82a085d3140c55440fb81f626044f1813913690a86073852724ba067c5f0891315560a84158850309062f42158c3b70ad22314942858120ca0ab2150c56901f627742188b6c8433140c2418ade83eb04140af81f50436045c93582f7133a4d6428184831619085e43980e683eb041408e815f091203ec92f8992823b07d40af8c57042e086415082b11592047453083a90ad2189427c850317ee059c053835d25f621f2158c15f18ae085c10c82f9054315a45f28aad04ea2f9c1db83e28433057c10b81f518ae045c10c82f9054213e4281856901ce120c5f8868105e240545a28587014a05cc9b442a78a06120c55d42a18c4a08d610d8ad0843308645f68ab1046a140c2418bd6846b0edc2a689210ad24a1446285810f921cd425382ac843315a410c82a10a06120c5ec823517a10a862819345155108662be86fd085a039a10bc10502be085c58b82f915fd085e082815f03ea315c08b821705f2086c58e421794da085c281848315f5085e581854f0bc107d619380fb03b105f607680bf09d9057e0af821882ef0d640bb415f842e086c0d5821702fa0a8427c850303ea2e5c5cc815f152604e45ab848f0ccd057e0af89570cce031c2bd42a191c604140d58217054215a42a6819f0b021f2439a887315260edc94282ad118905f608281ab042e0a842b4854d033e21cc0be88f5173e2a6c1d582bf202a161c10282ad0e6a1cf43c287c910160a9c13f42ad80b211740f6417d820a06ac10b8873054215a42a682ad07561c4c101820526fa067c02c83ab152e23a4864817d0f0a1cd420f42ad95260edc9be8b988543086c57542178356085c35685490a9e40ac54e4217842e06aa116d36b0b0107d627d8b9a83e7060426a41178a4e06aa082c1f3022e06ac1168b8d020a2a4c2a791f703ea2e6a116c11703e606ac5c686670ace270c5ab934f10e62a4a08bc2a10356045c0f9856707262a7c2a791f7045a2eca150c6670542045c0f989d08543045c0f982ed16c1096e079816707720dbc24a4117835616d408b423389f62f4a08bc1ab0cce0c9c0a9818b26aa045c1c6838311660ba2116c4fb0345086622c8b8e83e707cc2da81aa8423203413b420d8d2e1a3407941f589f64d62082d02b2642038406d810483e707cc0fa89c10606199c5aa41f583ea08340f9821b139d08360f982110419085e99a862d0d5908463338211266a06aa108d2e50606242c5ac420d83e6199c181821b16bd07ce17b81f305d6199c4d941f383e607d60d58527064d07ce17b821b0cce0eea0f7c50f042106ce04d81c5036506a60068009033905a67a98e2d035e3b920a1cee11dae06a4704412d835e3882071c0e31a3d034e12d85e707a5005e00b80f301a5005e37d80d3253e005a08dc10f01fa0b8a069c48901a6067c29940d38912034a042c55d0109041608d852d0a560834105838d020a03fc096814281e34d6c07880a30cc905761758a98802f122400b41518906188a097c0a70a31005e643801706e604bc5268bb506ce42e200bc19f002d04be0978151180504be0978151802e067c0a8912902ba2e1c58c86fb03de05a20aec017033e44a40a8830515c61bec0ae81ef988a10ac99986b506723ef20b4cacd0aa60ab20aeca8b0aa622c40798b6482a3229400b40998aa622c200bc03d002e034c04c8b0f0206054204ccbdd180630140a8815d178222bc1dc8ac105f23bfc5d38bff01320ac20aec56f17ba0eac1a9815d174e040456086ed0cee090a080c2a9020222b20aec2f917b905460a88bdc81a7005c5ee803d01a6) (ReplayFast.packedGroup 6 0x3ac07d80fd06060d6207ec0eb064e001c07d80fd07861b240ef857702c2143c3158c89097612040fe40fd86060c144cd40f582c2143c24c81f921f207440e7838501b6023c0d940e7864e001c07d80190196039c2b480eb0c56322487980f50606233c4ea40f5874e2f141b2912310f903ae19380eb000d039e07380eb82c2143c64490f9008a036c26583c704f1039e18189968197402c003c0eb01ea039c07e800701f6041c2a7812f05360454065412fa3a61cca08ad343053503f607380eb01f629b407a88e7202a1f1c1098aaa81d703ec00c800701ce03f42a7811515ba26d45b68b610ad203aa08ac0fb000e039c07e81070ad24d3c2b4854f269a0a6a083c01915e2264c12c8afc81fb039c07d800713022a0c536800b1556152c21780d115263a6c07e868d0d0e12041718df1270222aa07ec981060e2ac2073c0fb003203f4073824f06062b8412c8ada81cf03f42a78007020e006407389b306fe0452073c007020e15a407e854f0032039c1bf858281cf15a4073410781f6001c00c899108f24b0a07ec0fb01fa041c181881d150d041e1818a6881fb001c07d89770ad205c202cc21b1589001e244800712020162003c00701fa120c17440fd800e4b3455540bd831a094a02cc00701f629b456e854f15fa0fac09c400781fa016400384f908c6153c2b480bd0b05001e00380fd0ad2006455381071585001e07e8059033e04bc2a78305000e0c142b485030906041c5bb40078ad200645b18c290ece1f1c3e490150e6a001c2c3412f8ad200641828a871502041e1bf8c2881fb03ec00c80fd15f22b9453a8b1108f2309207ec059060a03ec10c40978a962b0a02cc0590a9e152c5618305150d016602c85690b021f243e887350f16041c07e91e50032025c5b340fd81fa04ba083c0590ad216043e8878b0f921cd494288c5033e0c148f280068177153c2a58a7080b3006407d83db020d001e02c80190d0a230c8038fc5005a04dc0a780bb000d04e656e8b0315fa03541c3412f80321a1205ec3a90a9e00643e387c90fa2405439a878b0b0e07b41e48173028a0d4405e812f16ce0c2c590412f860a06c2083caf9060a2b6a07ec569074a0d4c36940fb864e143c24c818b04a600649ab81130146073c0e88155013e0dc2079c4990a1e0fcc10440eb84ae160a073d34f0a9e27544e880d5269a06f2065c01916da09645b04097860a30945e1401f82ce04ba00cc1ab10e6025c2a5854f003e0c9400c810514e1025e192801901ce13ec192801901ce15940d1401f864a006410b80e6803300640d5820f003e21cc04b82e714d1025e46f801f803206ac107887315ba29b41c981ab10e629b42a7852715fe13ec0654019812e0b9c0d588731202007c04b801904362a3a00cc0f30d2e19fc00c4097835621cc2b4890101fa149c114936c80a7085c5f3401f820e014c00f8325035621cc0cf82752512025c0c087830f0a405439a80eb060a333456440eb860a077424f8c0a812f041c19281ab10e609d49448053003e15a40cf8367012e054c07d81390b0e13e40e980eb1b1a2a22075c56901d60afa0c0c30505fa01f453e41398ad203ec2c0854f042e2a2207dc7d10f160d2407d83690ff1041e02981ab10e6089c07e854f04ea060411b81391b1a2f6a07ec2171559014e00f8325035621cc0cf850f0a4e014c94480fd020e0c140e981dd05fa29f20eec54d0ad209dc075883283a706ac0b387350e7a1e1440592cb24d20d441004107860a0bf45a940fda51215a41b381530b0e025c08a87c70f921f4439a878b01d60d2407dc30b1519025e5c5830b1659014e19281ab10e6149c1148569033e014c04b83b504d6200440490150e2203f407d8ab081fb0c940d582290ad240540cf937d155603ee10180eba02a0774102848d0559025e559824d17c1014e2b48a8316ea0edc2e08b6c803f0c940d5801f10e615a40b3857d06de029407e8c8705624a24029809701d622dc27c81d302e60b742c340eb8ad203ac3c190150b0e0c4c0b9854f0506074a075c30503e5025e3e880eb0f1605cc18281d303e613e42a6809680a715a40cf836702a6161c0b981d309f216043e8878b020e014c07d42b1845215a411381810b0213e40e98173046e09ac8d4880084d7148c19a8bde846f36345f341818f8e1f2407590151006060419a8ccd17c906060c08be6844f085c5b740fd8356007c052836f10e615a40b3850f0a4e074c0b980fd2512161c80a878302a60c1415f81f380fa2b420a9d0150f064a2415f810780fa2a3a07ec1ab10e6149c07585690452160a075c5690e7d007e19380fd12ae06ac0b3801f0abe03ac2878499191218ac02290e70c62041c8f9910281d7007c07580fd0cba07cc19381ab0c56054c34e81730b0e1d044019269060a0c0c4fc41f381d603f49b5865d0ad2236c4008327035618ac34e926918522e0a0a9c9570abe0dbc0b3850f0932074c055863081fb089c075c6ab0356059c00f836f068e23846d68341071a0c7c18e823701fa03ac17241158ad2160a07dc1f31511032e2b385810f921cd46128afc812f0e9c2b485810ca21f42029c5690b021f240ee83b701960ac200fc1ab003e014c1de81670d2e1aac94e834324fa0d140e5838d063a131c87f803f01d5014e62b8053012e03ec193409798ae09ac029801f022a))))) (q (q (q (ReplayFast.packedGroup 6 0x10440c28f3b06363d0a0c2d0f30bbe10947a486db1e9d046608c8749062231bc7b1919d1d2d04662f5805f042a407c39783ff049631440c180b9059a3af40ff811e812f2edc1ed8bcf057e025c57c8185148a0dac08c89d90cda2f241f18507177a0e645e18871154d0f8e285852887b706145228bb706d60eac1ed822117910f6e15f92b307ab1b3c37a40d3856e0f843c24007800e034a00bc007002d00f6003803c84cb001c13241cd800e073209ac00702690f4e003869487a3001c6c843cb800e48ea1ddc00722510ed600387e68743001c354439f800e28aa1cec00713950e4e0038b5a8723001c5d7438d800e27d21c4c00718190e1e0038c0486ff001c5674369800e277a1b3c00713dd0d96003850886b3001c5c2434b800e2fd21a4c007158d0d1e0038be28687001c6034341800e302219ac00716110cce0038a728663001c57b4329800e2c02191c00716310c7e0038998863b001c5f54313800e2f7217ec00717a90bd60038be885d3001c5b242e7800e2f02172c00713ad0b760038bb4857f001c5e542bb800e2f32158c00714c50ab60038a06854f001c53242a5800e295214fc00713750a6e0038b888507001c5714279800e2dfa13bc00716e109d60038b8684d7001c5a64259800e2cda12bc00715b1093e0038b3a849b001c5454237800e2aba11ac007157108ce0038ac0845b001c5524229800e261a113c00714f5086e0038b4e8433001c4d54217800e2d0a109c00712e1084600389f68403001c5d341f9800e2a620fac007175907ce0038b9c83db001c60141dd800e2b320eac0071635074e0038bfa837b001c5f741b3800e27a20d8c007177506b60038ba08357001c5bc4185823a025c57c411d81960c9a04bc0071796025c4528aa70096291208cc007090e2f2a08ac5b920a5044e2b7835b02ea0dd485483790695042e582810b1dfe2f9a085c10b0dea001c9598bea8217001c08a404b8ab640ac06d40138026113402540c3800e121c5f540118aea44d4061801080370464086811301b202dc14983bf003503e617a82f113c103c614f8e8a81230e0c8fd40878aee15b202bc00715322b3c1c48aa480a3001c0138aaf176a005c5f18007237a2faa013c007004e121c00b81ad178d009e0038487002e047415981210dee015c0ff81ab06ca06c4166885b021602440c286b51daa04cc29a852b1cfe3ef402882fd038606ec7fa8ef109fa009c04387150e4603e405c80f08363001c00b815d000e0bac8de8bae8357001c00b8bcd067e2f0202bc007002e06c40d58acf1746015a0d5c00706ca06aa0aec00702b906c60038bcd154a0844987411d8346121c08e80070e0206b65639049181106ae8de920316350476003819f178e241c5e68b65154a15ac9878811102a1cd43a2811d02062bda08ec3b70aaa047461041a3800e121c00b418b83163ec47fe418b8d3a3ec47f586c11f69058614b837081b7036c1ec832681b7402c193851302c2126406d91028303001c4eb8463133105f60038bbb08c62c220b8c0071ac5059e0038d5682bf001c5b8915513bd05560038bd506ca2eea0a9c00713ae272c64c89f6829f001c5da8beb17ba2c042a891aa828f0c64198413d800e2e743e98b008183001c060413986ae4582097c0070d2504562428bea80a704f41d040078356001c0298666820f13b4193410580fa262207ed26f16d903ee364855d0a5d03d615292ba817707440ea808f0145025e21e8bb680a7101402940598aba13142d784c080a71224003907900a60164536881d155501660298007028e2a4c55885e31555014e02c80bb14ea014c04b8569074a0d9415386d28177016402991f70e022b2202cc05308c6014c02c800705f2040c5354059800e051c27a8a7080a701640298235154e3bfc2938ac880b3014c05d80590ad230a43e488030f26152c0fa405980b202ee02985690fde2a8c77f8527157d014e003805301761ab2065c579019503ae2ba81ac81cf057c5c840e181ba179206dc55f0665032e28783f480a7051c082401980320aec74e401989b63e0a003c0fb0032001c065805316da2b745b0854b0ad2160c3e487a710064cc45ba80db02c20e7c063854b03be32241ee844908b5036e02980cb01f6089c56e4053800e00640b0805309f203842b480e70a96036c06885830f921e9c075832681b7032c06d805301c2112c9a2832681cf038402980cb0a06138419340e180a6001c0b080db019603ec57e899301a2140c292832715f62c1419486c902fa0e7a029c00702c20064070854b01ce03442c287c90f4e014c28780eb8c5632241ce83dd0cfa116a073c0e10a96036c06580fb132615a411640e1800e006407d80cb201603d206dc0cb000e15f407e8161201643e407080db01ce03ac247823281cf195437e80e71ecd036e27d850317b6036c5e840fd800e058487c80e100a603ae06d84ca80a7006407d80cb000e402c07a925d01d616043e488030a46014c58240f5a4ba2bf45d88be10ad20c8a075c5650ad22bfa073c63f0d1d032e00c80e7019603d407540cb8a964dbc06540f5819615a4073800700320e445b1836510fa05cc193850f0932109c9a040eb96c6233c5c140cb81ce03ec570854b00322b6c06584b115cd036e0b08c8901ea43e41f480db078d039e07580e70a9615a445c83d481d7) (ReplayFast.packedGroup 6 0x464a02bc09d01ea02740338ba30d9e00b4166805681eb083c0fc409d819600f404e916300cd0276016809d05cd019e0338031041e038618982f70401031606780d101c5019e033812f00610276016822d019600f4018842905b9019e018802d00ce027465980b781ce0bdc16e409d805a00c4048c2e906060b72033c067012202741078031075e165439981db03e603d413b409d8062032c01e8091075e165439980cf03b6019c18e83c10c96029495d822305460b0a048c23700cf032c01e8031041e019c17b81f880cf0d8c43840318062001c03384890221019e0188067021a00b4065803d0912001c04b809903260772018c367005a0b94065821306d200c410883630aa2083c0a94031805a005c17280cb042600c4114836901320d9a018c3c30062064405b86208063005c1b4802d05ca0e940658213117e060c1ce402d806200b4065803d00a200c4090806702ae001c00b809103ba047c1e8824281231224018c20f01960eec018814501820da404888d5045102460b680318182032c1dd8369073a084c1b382eb053e0ee40188265013a0bc418b8091043102762e483ab05ad02461b482eb053e08bc018834504221a742a8822480df2a5417c8aba80db0e841b4839d05e20862033c369000e122417a40278ce604ba003c007041e045a003c20f00de0614003806d00ce009c0be803c80db001c03781851746083c00e803d02fa0c4c16e823704e20ec40a588090e2207c44128865018e04340708383071e02a409982c1012202748e14007800e00b6070810d104a21941c7818f032202a416d8668800f01bc107818500ce19cc00380c7005a01b4301406783e60c4c1a3833d046d001e339820f10ca005c03380c5045e001a062c3b9058a0e5416040678772005c09d80670012058c0cc406781fe03140998067004106160c280e506f604340708865090604cc054809d1fb5061662d852b01ca0dec086819482fb19cc0c2817d00db0be4036418585f207e20bec55507561b5c405878b056d01be10780170231007e1db806f0ade007a0bcc3830591050e77c8e2d03423b9206ec14301ba06840d78ef481bb38a40d28e14818b0aac06e80c5089e14c2088cbdf02222ea40a382f7020904460bc81111dfe30020bcc20f162104460bb8ac302f200f40f6817d1622315c088809717520e940c1c5b302721e0a0bec179114a00f20bcc1ed00962b0c5ef8177828e04140bb8b11041e0bdc5d44177887a2f7a0a3c48703d9047e00b8388820b0e3408f899b02f227e44f0810506ba05f4193839b13e205dc0a3898926c6006c18a41478a3e0f243c2876d0f060f0448c86d9018e051480c869d0d561b6c0a3809682fb27841d483a51312315c04b4105937a0e3408f899b02f227e44f089f102fa04144c4417d8ab20f0c805936320b2351c1674105984a1cd43c281e7020905e61ea8177871a05469598326823f278423189e1023e10f44c4411f871a025c99b8973005e27e4355811e826b03bc13f411f871a025c1208326822f045c13b82f90725046e174839f0fbe0d6208cc31d05f20e4208bc2ef060a07ca087c487021e083c0d6410f85f20bf200fc1db0c6e007a084c29b002e0a7a081c6970932177423040e381c629a4107810325ca25ea071ceff1512038c45289fd0a4e2a0c2318a8081c7093499d80e28207121c12640e3914a27f412680e30ae24ad412640e39dfe2a2205dc20f050502960a5905d0632052c8f4408d86ba02341e5409b98ae036a046c0c106d101460cf83ba805b07e417c81dc803f0edc13881790c0620040169015091a080c1f88204803b023408480510136007400f80a5197230f43e185f90912186a052c01f07720424081809b011a007400b848901760aa408785cf0df204cc06380a5022e038c0e98235128206f208bc2e304ce196c12b825f04d5038e61882630f86167205dc489000d007e00e801e814b0c8c0ee834305ea05dc10d409b802e029c052808f89121bf409a408d803a038405d801d01c206341e3809b03dd01362cd821e803b122400e804d21c60142036c1f50c6e0802026c103003a005c457836f0dfa0134046806d02a209b2036c08d003a0dbc4578103002e013437e80e1014e045c0df862324f201b4251823b0236001a046c36f003a0384833808d022e06fc69290fd24f2043c2ff9226811b22bc081804d02a2005c37e86b51ffe0a0473f404d84d6089c12b849f049d00762bb80e1011e06340df81c3078e061c04684830266122408c810f009a421c11882550c460bb400e8216809b005c0df83c7030e0634046804d058a166c2b6907d023e0dc2026c3b901c608e4954804c826b188c09a8f60811f023c070850f039e05f420180a282fb143c25e411f843a0a7208cc40308de19a2074c4650a8d023e2bb80e1014e023c0528117221e072c250932f268213c419084010d6502ee28780ba81730e145104015864e00540198f0301721af478640b98bbe109413792e31e0a15c4208805f82fa0bf2019c41700bd005609b80330c82005202fc78d20be0d9200ac05f0cc6005408c8f3e802b17ac02f8215002a1d2480f872f07fe092c0c180b9059a07fc08f90ed1209005602f86630b8a17ac10a90b1062231bc15981850f721edc1fe901f0e5e02e41258c510306008407482cd1d0207fc00a418586ca)) (q (ReplayFast.packedGroup 6 0x3541ae804700420ea403e839b0f061e1428f880d0e6a02ec90e93190dd2265403783b31389011e070855900f619cc0ef810f08e20c9c001912d008e138c27591c6821f03fc06a830f1329035607088a5087a035401e410d890a038207fc48701c101862ad84990a1600440308383201a351a070c0ff039a043438080e0821b03fc0e681b30182043406d82a50b661e0c80a90f70669043601080ff036603040aa8871037903fe07f81ab002e074c1d590c90f0a200c29181bc81ff007407f802d002e074c1d5834b0ad60e6c1ad82a481ff005c0e983ab066a0eec90183c900421e1462b88030362415c2a881bc81c300b41a540dd890e017e02f88a525fe00f419388150a2e15c424c874522d605cc02a84ef0b7218048f9805680bf07fc0e6832500bd03560258020819b1cd41e640bb8242079c4448fc5037a031c03780bb25e202da05dc889019a02ec3c240cd97e60ea41e4830906a22cfc12491e5177102ee5f981bd07c20c9a05bc30f019e05da049cbd7021e276a03cc0dd007901be0498456804301bc5378aa90042118c5504021816e01bc537823500422af403c856f0de22aec554835d00061bac1cd811510260de41d38775069a2a1418582470d3e29e205bc06f14de2294501407982a208d2037c23500422af455480790de201ba03cc23500422af4554807925e201be107806e80f301e4071800b01263a6a03cc235021e0332010caa9046a02dc2b880bb00f610ec53781e105120d7428f82250d3a1a8406585570a16126403385b1203203d455080d504fa11340ad80790041035621d8a6f016e02ec4c186cf206a0f149aa8a03199e1e0c40686e90cb60e8c06a40b7956e02dc77f8a6e816f02dc55d80e10176260c65982f7152902de05d80b681c302ec4c180d58606038a05dc235017603362488aba8177043c537903b0f262ad205bc30f130502a69bf83ec814b1ae46bc409183e612c42a8820080b7040401280c100b60ccc1168463046d016e01280c100b60cc40528091001d029682483288123009c012405b804a016c042c027001d016e06086cf087a053a012c101063e0da421e8228801f016c01e8091024203dc052800f002a192c03682a901090056090810c801f0474052809100b603dc05b812120160c9c00a800f110a48cc012864b078219ac3ca82a9050a069c1714025a0160d44070813d05ee21c40fc400f8c960f0400782c7058a0aac1188291078e24cc6f84015801e0c9c266812106de402c12e800b02ce02a433580250176072c0df81c5013e02ac0b0829105163a447428e831d263a2400a800281770c9c2e68df0816f04740528091016e03da054c121015102de090808d201602dc1e0864b01763a2c07882c7024a431c75740bb82420c9c046900b016e02ec678888521d63abc0938e230bf6481205dc1210cd61e540e3823121b20b8c757828709fd02de090800b01523a2a052c091024203dc05282650575029618e846303aa0c7418c8121011a0c0c17b829b07220f1415491e50cd61e0c170877125ed02460488211091203da048c01700b6084c00b8369201608a421e809080b7229407f801700b60246080831e80b703fc45280f700b6024405d830905ee02940608331016e096406a8794814b192c1e080cd04460294199822703f2035611880d7064d03363258795058a07e4063823e8177192c1e080c1046e0b740ed83af02960c64052822305860b1415180c70e75029618c8355075e0cbc8da80a4812303040b38091063202ec13b8237075a076c066814b01a902ee18180ba80b7016c0cf80c1022e0c0c0808328822f0a0c016811a80b7158431e869d02020ca499980c1028a0cc43b990390b65012602d901f009104360b8815e81530314054827881ff22940ea831d06b600b41a0856b07020de41cd40f781ee0ac407f88a5064503fe07f80f705621f7c0168342820300b419340ff812e0304082811f05ea0eac07b82b101fe0d0c1ba802d064503fe04b80c1020a047c17a83ab01ee0ac417a835b044103de07b834301fe041498788170f160bd406091e5012d03fe09680f70686047c19f811081ef03dc0fa80ff1b0a0c8c086810104ea40ec08f8523028d043617a8d85064610f40ee40f7821a04cc08280f7022d04ce00e827505d60bd2096c01d04e9045e0658322821b00b4610832281ff04bc08240d5814a0ad40f440d18ab2005a054c0a906ce035411440a981a203341194093856602a46c480cd1569015e07a827a809317bc8c84047805a024c07f81171a1a121423f92270af211f41e280cb007a043429b827d25ae1bd408a804906c205bc07a80570db60ce4023804102f2098414c8e8b252e2c9202bc05703360ddc12e881b025a06bc422412d9dce3b7c751865f1db1012696b86f5007a05bc07a82ed0d5601241b9819a822f024c103826f021b142c01640ff81fe00b42bc847d089a0cda07fc093005a081c06c84a10a164d0207ec0c501fa033455540f5888a012480c40a9818a3622049c093005a027623f807a812700b489a81e108d2019e2ab90e880af3c640968ed8806315e40b5815901b2157c0308820805b015c0f084990abe00b41e18209089a00c4033816b012602a412986fb09720caa033c057266600b2018c1e1005a082422680570062048438583d2805b00b406583730776) (q (ReplayFast.packedGroup 6 0x389a026ce2b009a38a2017ce911d1a04cc749402d802e0092013c23700b6005c1bf83ab004e038c00e82ad06b60f240178783005a20349878348805f009c071805b003a0ab41998237002e00bc1bf402780fe003c1bf8017004e009203fc08500fe0cca042c237041e057203fc8db1002148c119406d914a0e7a030c17503a9013e7548ea7021a37da00cc019022e0af2022c0850625010e45490ac807302047194015827a00e402283b50242005486e8e23008600f403f824f061e120407b4015824200e400a82b3008a0ed40218009009e03c42218437088236a47948f231e4e3244780404f876a04ac02080cd007a06d42868954807304f4090806d002a0aa402283b500860b3409082af1d5e049c0928e231d160cb42218441221a00e469f8f251e523c9c77980ad009e17a42678f13027644bc933404580be11fc021c04306ee010c01e808100c20114711406180860182022c121016a010e021805f031201140738485029e029c07f803f0552022c2dd82df05c60b840e0853881cf017c242818900be010c02280a701ce00fc07fc46f02a1039e0a781890b76187c2fb80e702aa04a400d81171d3d01360998e24808b1214022814f014e176c15485cf07060f042cd919f1abd01162429087058a053a021c05f00960624090814d21b20114242846f008603fc2ac804d007d03fe02f804b0242053423790d9008a15cc0c4803f0b6e164a021c11d029a048402f804b19fa002c239846f21b2011402181530f9e354c07f415380723eea0a6c05f009604840a68039110a02c20a6c05f009606240908153024e12140a780a7029a054419d81559c4e03e4712415380be012c0c48df9090a04840a780a7029a054c763810d02a23b2a0a9c01b022e3b140a8d06708da0b8a0a6c2a90b9e22141c186de81b74064193405f8242017c06d805a81ff05347128e2b01fe389a073ce2902523a42053c12107f6029a038c07101cd053e0a78309061a0bfc5b9414f829e0c1c1878b22829f0a8459e414d829a3ce40868f46829b046c09c8f34810b051c042814d06ba0eac1e4805f0f0a1adc1198de706fa08bc00e8376829b0d741d582e70d420f24824838b0f0a08cc2a4876d077e4b6c3b94085870e068c0428024828f051c4dc814d061e04420a6c48504f1052e3c283e101c6315c245812d07c5051e2438278827f0f448c240e1888e00fa047c0ed020900ce0198326807f051c7a38f5101f23ce2019c13f01c2188c04781cb038a00fc0a581c5011e038401f813f0c4601ec0cf81c503961334019808f037e163c2974033996233dc68280331a01052e7ac8f4302663d8201fc03f0151051e0a3810f02663cd20a3cf4501fe3cda09fc485011d038623f808e81a3155c12240a7814e03444d180e11385034606882fb165d029e59e80d10209023e09e8025014e005c047413d81820dc209dc40907ed006e20c801a8273106c00d4133882e006a096c5070035047e1ef801a8237105400d41178826006a087c41100350436207801a81ff103400d40f98816006a077c41d003503b6305801a802305ac00840e185e603e205dc55d0175037e06189e2816702cc98940dd82ea094428f83ce81ab0f4c01240818102006a069c36b13b90346184830d05e62e7a066c1d7033600f205fc13f028201e60e7807881771a8c67440b381a2156402f409380d6119403384068123006c0a68f4280e302441c8406186be0d8450e405f8182009602f8c570049017e193802d03020da200dc01b05fa01845eb805f13b60bec06e8b97041e2bea030c01b090a0bf202cc6ab077a016202fc12100360bf402f8afb0922024a02fc01b01ba0bf2023c12100b500c624c91788043145c01e401b80420c0c00d402181c20084023848516f5006e00d802101fe26dc0188995231e2792018c0ff004226dc10782eb1389006e00d802116fa03fc18189ec8043008400d803101aa2c32018c01b004207840308bbf008e2ff402f82f706122e945a383c501650086018807118ae0082018c0e100e2008483c803d077e156c1d5806106ea2bcc80483270a1600c2038c0bb00bd0186070806100960084824805f01c20184025802100360d4c4388bf280c301841d2801b007a01c41ba8b0c80e3018401e85b30f0a200c0668d21160d01861d2801b01c2018452b85b30f0601bc010807102722e92037c5b30f0623444584061864e01ec070857503c203fc2ab84990a8e01bc28583bf0f2207f4030831480bf006c07f80e113da0eac02f80bf12da02842d980210f0603344ca807102722712066c0ef0b6502fe02f80ff003627b483c806fa092008202fc0ff00de265408e805e80df038407f89d300be4cdc21e802080bf03fc4e9896d064e017c4ca8c5706d6480c010405f81fe006c4f680e107ae034c010401b808e03fc00d810d00be2c2a00dc0ff01c201bc193800326c6416405f80df0036471a05fd36320b215d40f085590d9207ec07691c7017e428a037c0ff01c20334005806f021e1bc474d410f81fe40ba066c0e10042011c07f92f113d6435c0bb4047861603fc023830f1349011e02380cd00420c3c33980ff13da27941d58cc9101640bc3c5907907920d6c01e40cd808e043c05d830501fe27944db86370c06090c063835106a609244e940bb8aaa033405d410f81fe0c3c4f6404781fe) (ReplayFast.packedGroup 6 0x1b240f085590932151c2858103089a26e44d98099015e038a020c9b506d6067c0158025064e1b3c1d586f502960f22015c02b064d00de065898c80574acc0124029a22600048e54017874a0ec418e40018002185c03d802b0bae17542e885d304ba005c7e790031f1200dc92587490ea2407c38d80291da611bc23980ad1fc64004147920b1f5100a67e7825d005202b47f1828f1f5217c463440299a12097423684652002195c7d4828f186239e400d929b00523fba00bc6150056000402080d50776005c00e83d08053135c02840018c2e185403d802b0002175c2ea85d11f563edc6bb8f7704ba18d43a484e500520a3c727810d00363eb47d9846d08ca30c47dc84d70cee03da014cf8b01663ee423684730051013e235933e805700ac020c5d50ba6111419340358d62000a015c6150df500a67d68f8b1eee1864761400782aa006c08b8f348003174414b802b006a134401a802b00020a342e8846d000e0b541688fa6800f0004237828d08da0b8c0148041000e01c2020c201090e271a01ac0350002167c2d18753000500d6015802900020a342eb8617006a006c0938f071e320ae411e846d1ea900d6000802b00520a3414b85d704ba387c71086350e92407c32b846d1c5d00ae0008041006a00ac237828d0bae3aac75682b9047a425a020c46f0ba23ae201ac029000211bc14682970bae174412e8dfd1bf6380431a874909ca11b40598e028057000423782971bf2185c014802b0036000423782970bae174412e8eab1d720cec31a87510f2e00d42c88ec08053000423785d5005216940148001051a175c2ea85d11e763c0c78a82b9047a11b479e4029852e17547124001805217540008f34805317540148001052e3892014c617022e00a42ea800107de185430b80dd0c2a1bcc014c001052e175472c8fc30ba217540008fcf0002175c2ea8f790b46185c30a85d10baa0004020825d00520c443a4901f0f0e166476484731fa101061468f911f2e0a347c682971c86045c7c7859101ee19dc7c9904d1f29000614685d70ba2185c12e8001021a00ac020804f1ee63e6c31a87510f2e3e742c88034809f010430b8001021a175c2e8825d009e018c2c88fe50f0e1d5c842808480c700040158617021a175c2e8861504ba03dc07287570f0e3f8403180d881cb000401590690069036631a86771ef902167c086351fc5013e23986170002043402785b91fcd013e02080010c2e043430a85a30b22413402740638ea21e5c01a404f9d9a049c01280170df9010630b8001021a006c14682970bae17442d1825d010a3e647bd86350e92407c3c38fd7209a3f62000c28d052e175c2e885a304ba000471b8e451cbe047c31a40358c2a185c2de806280030a3414b85d70ba2185430b85bd04ba03e4000804f1c8e38d472480370c6a1d443cb8063052e0a342c88e4c800300d414b85d70ba2185430b87490f1e010471d8e390392036460e800101ee147433b84b321d2119c71e4041852e174430a86170b7a097401b817f0c6a48b415985fd1a1239ac6f9804100c7124c00383e48083010424385732635013e12e829701c900d614682970bae17442e9861704ba018c01a804f0256398c7258e770622186486887491c0a407c89384731cf5018e7078e0d1c1638440318037062218643a48df5203e449c2398e12809f0a3414b85d70c2e097409480f9009e067c09d80e51c8e38d40e18641026e385a09dc2970bae185430b825d0e921e3c01185cb1c72001c1cb40e58be2018c80f90b3224e31a407284cd1a5e381c2398e7c82530a3414b85d70ba2168c12e8e371c8a397c011811f8e9213940598e61209a3992059c6770c520b4c2f78660809f00d414682970bae16f412e804f07ca1e3c3cc901f0e1a008c71a80630be231a48938dfb08e638f2027c61701f20a3414b861504ba001c01e8493023e008c0598749203e42cc0278e471c3605ec072404f851a0a5c70c85d50ba2185c12e859102860ae47269389224e03940bd8e1d08e6013a08fc2970bae38e406cc5911c8102ce30a8617000e124c07c828d052e175c2e8825d00461d2480f90b301b2021472382b900c6449c0a480b281b30a3414b85d50ba618542d0859f04ba16342c8811f099212747268c67059a25540cb80d90a89047e2668e4d01cb018c2df40dd802e124a038c6150c2e01c424940b39bfe391c71c93891cb501c6237828d08da185c30a80070baa174c059807105c616ec0ec40b388ca01ec0834071910a11148024007890e185c30a80710ba6174405983250252047c146829706a2175c2ea85bd04ba1bf40038f89015a3ea4115846f08da1d2476980492001001e003845308aa18dc1e885bb01ca04ec013407181ba068c24380708267163c16c407188de0a3423682e3120a01c206ec1a3025204cc31b848701b904ee90e810a81bb185400383d1057607542dd80e5003a009c06e803c82670a5c2ea85d10c2e039a042c0851cbe03e4735412b9efe043471f41298c2a121c07b4125828e2db2087c591007d03fe6808cf700360132078c0f101fe043c08d8e6a81ff397c0778fd481e339c47f481171fb9039e7168f3b021a3d22056ce791fc604347e740a7811639ac72b81331ce1022e0458fc701de3f2a045c13900363fa2042c01b021a3f5203fc3a9074e038a02dce29021e)))) (q (q (ReplayFast.packedGroup 6 0x82014c6091862392461d8d09210e12dc71d80771c22017c25a84a500c211dc73b85471c02008c23a8749009239d200dcd09003600a402f84a50063018423282d88053006c01480ef1b7634240308465095a05a2014c32701de00846dd8d0900da017c24c80e880371824045804b1f9d003e00a8326800317dc0004007809a006c09c80ef1e6d000e02580330d1a001c0014005828202a2001c00500061a3400b80330052003c05080ff00761372014c499064d0016019803e80071a3401980470006001436d8029098100163468033000600c402380410c6601ec00284690052151a018c68d0066038402380410262193c2ec9367098e071405940038d1a1bd400180330d1a00c2001c0330d1a11b4232846f0006011c020807b00c6027c04a8407114e16ac2cd85a92272151c36d86dd098e096c24e81b90a7e082c02940338d1a176c37a86db00ae0c9a003c0010b361b6c2fb80470096001c260403180621b6c0258047254a02ec323864d010600cc00380e0806717dc02580330037006c0264033809602640264031809616a432a86db0176021401a4029809600fc003c49d0006012c01487610002166c91386db0dba131c0038065006200ec29f4031852a0224160400f808e012c02088ef22f1000e00b86230066012c00780e108ca011c0208633000a00dc37a86470c9a048c001400f809e003c019804b0c6600148b68009254601e406680a506e2149c018404f80f6011c007820f006601ac02592a300f2013c066919d210e01040f0807108d212ec0ec808f07720dc2047c0b9068a0dc2038c5db0262478c84c81b70ca5013e0f0846f009e478c84c81b70b5101ae06586230096038423786b523821bd436d84c70376062a007c033009600f4035800f00e2005c040808e801f01ac0078033008e012c03d92a322da0034004807903c2016c054c46b033101c6311804c80d700f40198623009601aa007c03d0066188c025800f00d738ac7a881af00364a8c771400f807a00cc311804b0082016c00b808f08ca020460d804d001e4a8c8b684ab00e2032403c4033802e14ec023804b00f601ac28d80330a8202a4027847b0b3502a629d8623015100ce035851b009602d40198643008e05ba035c0b5006614ec311804b03a24cb4035803e8167489c24c849b095e465c0c5409981de04e404c401b9ea2006c79c405b80b603bc08d8f4481573d747aa80ef1c5d028e036805f0b61027618782f9131d010e03180430156027c04e84bf0372004a049c06d078e139c0f282ca80c7010c05980ab012a018c0368499014206e4051807b212a079430080928167018c24c80a1037212f2021c0b3008502fe2fb80b1803a0002021c06d00c6005c02f84990b4e05bc0508043016102ce0368063002e169c8fc401380e2021424c806300da02f442080a300f6004c02b403180da00c2057c06d0002045413440ad800204541f3403180be00c2052c1a9033a02fc052400f8266003a054c10f001d0296068800e8143475c00740218042003a049c093001d0276054800e80af015c007406780ce003a04cc3ef001d0226044800e80ab0154007408d8c92003a042c445001d01c680c800e80df4b5c007406d8ae2003a034c589001d018e288800e80c315cc007405f8aae003a02ec47f001d01462c9800e8097164400740478b1e003a022c58d001d01062c5800e804f15640074025813a003a00ec485001d005e243800e802b142c00740018c46000430d4007800e38a47a2810d1e6d003e00a800f008e03da007c03d0202005c1598045001e2294194400f8776003c1d590410f25005e080804b060a010200ac015004a007400b804701ee012c182848302020a0c21e83d9004d012e007810106520c4c8c78276802f00540128489002d011e00a8489004900b680280092365005e00a8025005a1ad400e865507a23d92007c101002a009401680c303aa011c15d8017001e0dd4153801d060a0422023c015005a0094061810103aa011c21e8026808f0054016800f0ce61be40078673002a00b40128047054e22bc09f4047801e0054016810103aa009406180610226078c08c82470d05005600a805f01820dca00ac121011a029400a825d0096011c02f803d00a204b4793851d099a157c0ef810709b2113423384691e4a3cb475785ed00ba0fe43d1875f0cae3c4c03485630525012e090805f018200f404680510102012a028c481025d012e1b98e22808706e4021404180da0a0a01bc14f00560c04082401193ba00dc4c28011087a265a01bc03713aa009499b803d002219ea01bc011132e118c4ee401193ba0c9c02589d5006e27cc0088050806f012c4ea8025006e271c6c2847100822612025c04b023a00f2028c0cb0079012e0258c571309012e012804b13e60c9c355820d01ea041417c80d7138d012e36780d313e6155401286d906da051434e80da808301bc01e4037804a0be4175810525e226e2008c025014226142ad83270932142c008838309863bf2008c55b01d644d400891f503ed00ae19389b5005625940208527136647943c188db006d0106193802b12ca009402580e3137e09cc01b402b936a0dac015898d008204d44df4041805626344da836b064e236c3c18063079100ae4da802b064e009402089bf0de20142031c68b084601fa028c0250ae2) (ReplayFast.packedGroup 5 0x1401e8e9b00ba15fc01c4005803a005c1938005007a041424c801500ba02bc01580ed1ea100160028326801f1a74009400580c2007400b800f0196264c00f802700ba0414076818900a2000c2b78011000a18ec4da83c1218a1a7495f83570a4e2742002c05d000600a4002401f802e007400780cb1326004404d8981020a007c06f402b80ba04b2007c00f064e0124015805d002e007424c803d020a03b409680af0dea3fb2024c017003a1264015803d06d6041402e804900b20dca015c11d003a005c082804d060a00aa026c017013601344bb804f002e026c026805712ed013600b801d00c210f4082835d00220c140158073133a0f040138053009a0624028805d00064112029c01d002e014c082843d0139014e00e80170136041417c897c800f00740c486a722b612640038029015e03fc079400780c2170c00e81150c02001a026c017018e00440268053003a005c04d810512ee0c9c17c8d8512f9013600b80550136002c0268057803a005c04d835d020a15bc97f839b10260de43ba834d0616091c4bc80291879015600b80c700a60042026c017018e0044026805386ba2462026c01701360134027c46312fd013600b80c7013600441ae8919023a25da024c01d01da04b40578fae806700cc02a4045802a03ea021c1890179010602f816e807f00a40e7403b803a29f2006c01701fa00340084035803a005c0888001007a0044193805d0061000619380cb15fa15bc00e832701962bf4088818925fe20543a2820302e60002019c05f08d60232018c017093200540cf8081025a03b400c80af1cd100b600e80ac800f00fc0258090800301740128029039e018400e805f00de000c002800125c60c9a000c05d00c211942368001000e02ac25686751a0900a602183268037017400d402180b638ac7a881171e8d006e00e805f031201bc00186970de9006600a80a2801b18bc4c04009809638ca002c00500360024078804b1ff6046c7f140098012001407340098012001400d802924b2005c843872921f20064162802b018a0492004c189096e1754593800d001200840a18015033100a692c8e948037001400d80f11eca008e2fa80b08037012c73c4005803602fc1ee80a70046342461d800500d211942548032800b011403a80210062067c002402382723d6a00dc01b0046371c6c585d502c9008e00d8d0908ca00a40338d09006e421c237846d186200b403b8035004500a600e801b00023f2a011cf871da23fdc7d18ff91dde195c81080228037342400d8e57187600a473b803780c2119425d402980521af4735403580c2119425640298052137c25b80338286)) (q (ReplayFast.packedGroup 4 0xea403e87850e6a014400f400580ba001c0968061000a38a2003c0610012001602e819f002e0c9a000c32700ba001c0028000800f0004193803d031201740768007008e004c0058d0500ba00940c48499008a00cc235809300820082005c0bf0046021a003c06f1ec214b403340018002229401e8327013600e40c4835d0ade118c02e86eb07360124409837900fe1dd41a7834d00b205cc123803b005a1a7a001c173001d0006000805d03ce002c0018007001a3a6a003c00303ce002c0318e9a800710f40f3800d00be00642a992ff0312204440a87350e8a07ac8b5814502e600fa000c003087a229401e8001000e005402a873d10160054821801b0091001e21e88a5007a000400181ff00a6042a001c43d00220004027818907820174364802700de000c862832709321a9c0338043000e314c0178e9323a200dc02d4011887a01740f38035009e004400cc03d00c204b40258e9100ca38a2002c005003a00c200bc0170031019e00e80ae80cb005c2bf4063803a02dc00240618102001202fc01d0c0e001202cc3090009015e47f800480ab246c0024053a36e0012028c5950009013e06780048017005c005404d803a2c0a024c01d012d00e600e8ab08057007453a4029861e001200fc01d0221005600e8bec8027007437a4011802e) (q (ReplayFast.packedGroup 1 0x1740028001009a284c04d8a6d15fa014c58280ed0006149c578400380ae0d5c18c87330e6e1dc4387834f00061b12003c005007a026c01480010056) (ReplayFast.packedGroup 0 0xc9c00080cb000a00f2000c007064e)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok31992 : (runProg 6 (evenMask 217) (s31992,get4 s31992 0) p31992).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R1_H4_R1.H3 := by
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
  have Z149 := (m.upC 3 0 [2, 11, 19] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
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
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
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
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z249 := (m.upC 5 0 [4, 7, 13] (by decide))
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
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z299 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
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
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z465 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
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
  have Z521 := (m.upC 10 0 [11, 2, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z534 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z539 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z543 := (m.upC 10 1 [11, 14, 2] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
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
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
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
  have Z618 := (m.sepC 12 (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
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
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z946 := (m.upC 18 0 [19, 2, 50] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z968 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z972 := (m.upC 18 1 [19, 2, 50] (by decide))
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
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1076 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1082 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1083 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1096 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1107 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1108 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1111 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1142 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1143 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1144 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1145 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1146 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1149 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1154 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1155 := (m.upC 22 0 [23, 18, 54] (by decide))
  have Z1158 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1161 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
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
  have Z1223 := (m.lowC 23 0 [22, 21, 19, 31, 55] (by decide))
  have Z1224 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1267 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1286 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1287 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1299 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1321 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1322 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1323 := (m.upC 25 0 [27, 9, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1328 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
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
  have Z1368 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1381 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1382 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1413 := (m.sepC 27 (by decide))
  have Z1414 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1416 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1417 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1418 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1419 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1420 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1422 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1423 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1425 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1426 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1429 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1431 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1432 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1433 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1453 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1461 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1462 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1463 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1464 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1466 := (m.pinC 28 0 (by decide))
  have Z1467 := (m.pinC 28 1 (by decide))
  have Z1469 := (m.upC 28 0 [29, 24] (by decide))
  have Z1471 := (m.upC 28 0 [29, 12] (by decide))
  have Z1477 := (m.upC 28 0 [24, 20] (by decide))
  have Z1478 := (m.upC 28 0 [24, 12] (by decide))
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
  have Z1531 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1593 := (m.upC 30 1 [28, 22, 14] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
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
  have Z1725 := (m.upC 33 0 [35, 37, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1810 := (m.upC 34 1 [38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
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
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1912 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1917 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1934 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1941 := (m.upC 37 0 [33, 45, 53] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1944 := (m.upC 37 0 [45, 53, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1947 := (m.lowC 37 0 [36, 39, 33, 53, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2006 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2008 := (m.upC 38 1 [39, 34, 46] (by decide))
  have Z2009 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2011 := (m.upC 38 1 [39, 46, 54] (by decide))
  have Z2013 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2015 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2021 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2061 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2062 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2063 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2064 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2065 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2066 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2073 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2074 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2075 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2076 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2096 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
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
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2211 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2221 := (m.upC 42 1 [43, 46, 58] (by decide))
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
  have Z2242 := (m.sepC 43 (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2250 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2251 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2252 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2259 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2261 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2262 := (m.upC 43 0 [35, 59, 11] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2277 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2279 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2281 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2283 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2286 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2297 := (m.upC 44 0 [45, 46] (by decide))
  have Z2298 := (m.upC 44 0 [45, 40] (by decide))
  have Z2299 := (m.upC 44 0 [45, 36] (by decide))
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
  have Z2329 := (m.sepC 45 (by decide))
  have Z2331 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2337 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2338 := (m.upC 45 0 [44, 37, 13] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2386 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2410 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2419 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2423 := (m.upC 46 1 [44, 38, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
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
  have Z2587 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2588 := (m.upC 50 0 [48, 54, 18] (by decide))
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
  have Z2645 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2646 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2648 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2661 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2667 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2670 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2673 := (m.upC 51 1 [55, 35, 19] (by decide))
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
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2742 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2751 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2756 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2764 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2769 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2773 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2775 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2778 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2781 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2782 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2783 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2784 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2785 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2786 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2796 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2805 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2816 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2817 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2819 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2820 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2823 := (m.upC 54 1 [55, 38, 22] (by decide))
  have Z2829 := (m.upC 54 1 [52, 38, 22] (by decide))
  have Z2832 := (m.upC 54 1 [50, 38, 22] (by decide))
  have Z2835 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2840 := (m.sepC 55 (by decide))
  have Z2841 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2844 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2847 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2853 := (m.upC 55 0 [53, 51, 23] (by decide))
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
  have Z2893 := (m.sepC 56 (by decide))
  have Z2901 := (m.upC 56 0 [57, 48, 40] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2933 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2957 := (m.upC 57 0 [59, 61, 49] (by decide))
  have Z2959 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2982 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z2989 := (m.upC 57 1 [61, 49, 41] (by decide))
  have Z2990 := (m.upC 57 1 [61, 49, 25] (by decide))
  have Z2991 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [49, 41, 25] (by decide))
  have Z2994 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z3006 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3046 := (m.lowC 58 1 [59, 56, 62, 50, 42] (by decide))
  have Z3047 := (m.lowC 58 1 [59, 56, 62, 50, 26] (by decide))
  have Z3048 := (m.lowC 58 1 [59, 56, 62, 42, 26] (by decide))
  have Z3049 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
  have Z3050 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3051 := (m.lowC 58 1 [56, 62, 50, 42, 26] (by decide))
  have Z3066 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3067 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3068 := (m.upC 59 0 [57, 43, 27] (by decide))
  have Z3072 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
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
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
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
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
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
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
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
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3679 := (m.bitC 37 5 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3771 := (m.bitC 48 3 (by decide))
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
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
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
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3934 := (m.poolC true [35] [16, 32] 0 1 (by decide))
  have Z3938 := (m.poolC true [37] [16, 32] 0 1 (by decide))
  have Z3954 := (m.poolC true [47] [16, 32] 0 1 (by decide))
  have Z3975 := (m.poolC true [7, 11] [32] 0 0 (by decide))
  have Z3976 := (m.poolC true [7, 11] [32] 0 1 (by decide))
  have Z3979 := (m.poolC true [7, 13] [32] 0 0 (by decide))
  have Z3980 := (m.poolC true [7, 13] [32] 0 1 (by decide))
  have Z3983 := (m.poolC true [7, 14] [32] 0 0 (by decide))
  have Z3988 := (m.poolC true [7, 19] [32] 0 1 (by decide))
  have Z3990 := (m.poolC true [7, 21] [16] 1 0 (by decide))
  have Z3992 := (m.poolC true [7, 21] [32] 0 1 (by decide))
  have Z3995 := (m.poolC true [7, 22] [32] 0 0 (by decide))
  have Z4007 := (m.poolC true [7, 31] [32] 0 0 (by decide))
  have Z4008 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4011 := (m.poolC true [7, 35] [32] 0 0 (by decide))
  have Z4012 := (m.poolC true [7, 35] [32] 0 1 (by decide))
  have Z4015 := (m.poolC true [7, 37] [32] 0 0 (by decide))
  have Z4016 := (m.poolC true [7, 37] [32] 0 1 (by decide))
  have Z4027 := (m.poolC true [7, 42] [32] 0 0 (by decide))
  have Z4031 := (m.poolC true [7, 47] [32] 0 0 (by decide))
  have Z4032 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4035 := (m.poolC true [7, 55] [32] 0 0 (by decide))
  have Z4036 := (m.poolC true [7, 55] [32] 0 1 (by decide))
  have Z4043 := (m.poolC true [7, 61] [32] 0 0 (by decide))
  have Z4051 := (m.poolC true [11, 13] [32] 0 0 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4055 := (m.poolC true [11, 14] [32] 0 0 (by decide))
  have Z4063 := (m.poolC true [11, 21] [32] 0 0 (by decide))
  have Z4064 := (m.poolC true [11, 21] [32] 0 1 (by decide))
  have Z4072 := (m.poolC true [11, 25] [32] 0 1 (by decide))
  have Z4079 := (m.poolC true [11, 31] [32] 0 0 (by decide))
  have Z4080 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4083 := (m.poolC true [11, 35] [32] 0 0 (by decide))
  have Z4084 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4087 := (m.poolC true [11, 37] [32] 0 0 (by decide))
  have Z4088 := (m.poolC true [11, 37] [32] 0 1 (by decide))
  have Z4099 := (m.poolC true [11, 42] [32] 0 0 (by decide))
  have Z4103 := (m.poolC true [11, 47] [32] 0 0 (by decide))
  have Z4104 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4107 := (m.poolC true [11, 55] [32] 0 0 (by decide))
  have Z4115 := (m.poolC true [11, 61] [32] 0 0 (by decide))
  have Z4116 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4123 := (m.poolC true [13, 14] [32] 0 0 (by decide))
  have Z4126 := (m.poolC true [13, 19] [16] 1 0 (by decide))
  have Z4130 := (m.poolC true [13, 21] [16] 1 0 (by decide))
  have Z4132 := (m.poolC true [13, 21] [32] 0 1 (by decide))
  have Z4134 := (m.poolC true [13, 22] [16] 1 0 (by decide))
  have Z4135 := (m.poolC true [13, 22] [32] 0 0 (by decide))
  have Z4136 := (m.poolC true [13, 22] [32] 0 1 (by decide))
  have Z4147 := (m.poolC true [13, 31] [32] 0 0 (by decide))
  have Z4148 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4151 := (m.poolC true [13, 35] [32] 0 0 (by decide))
  have Z4152 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4155 := (m.poolC true [13, 37] [32] 0 0 (by decide))
  have Z4156 := (m.poolC true [13, 37] [32] 0 1 (by decide))
  have Z4167 := (m.poolC true [13, 42] [32] 0 0 (by decide))
  have Z4170 := (m.poolC true [13, 47] [16] 1 0 (by decide))
  have Z4171 := (m.poolC true [13, 47] [32] 0 0 (by decide))
  have Z4172 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4175 := (m.poolC true [13, 55] [32] 0 0 (by decide))
  have Z4183 := (m.poolC true [13, 61] [32] 0 0 (by decide))
  have Z4195 := (m.poolC true [14, 21] [32] 0 0 (by decide))
  have Z4211 := (m.poolC true [14, 31] [32] 0 0 (by decide))
  have Z4212 := (m.poolC true [14, 31] [32] 0 1 (by decide))
  have Z4219 := (m.poolC true [14, 37] [32] 0 0 (by decide))
  have Z4220 := (m.poolC true [14, 37] [32] 0 1 (by decide))
  have Z4235 := (m.poolC true [14, 47] [32] 0 0 (by decide))
  have Z4236 := (m.poolC true [14, 47] [32] 0 1 (by decide))
  have Z4239 := (m.poolC true [14, 55] [32] 0 0 (by decide))
  have Z4247 := (m.poolC true [14, 61] [32] 0 0 (by decide))
  have Z4254 := (m.poolC true [19, 21] [16] 1 0 (by decide))
  have Z4256 := (m.poolC true [19, 21] [32] 0 1 (by decide))
  have Z4258 := (m.poolC true [19, 22] [16] 1 0 (by decide))
  have Z4272 := (m.poolC true [19, 31] [32] 0 1 (by decide))
  have Z4276 := (m.poolC true [19, 35] [32] 0 1 (by decide))
  have Z4278 := (m.poolC true [19, 37] [16] 1 0 (by decide))
  have Z4280 := (m.poolC true [19, 37] [32] 0 1 (by decide))
  have Z4294 := (m.poolC true [19, 47] [16] 1 0 (by decide))
  have Z4295 := (m.poolC true [19, 47] [32] 0 0 (by decide))
  have Z4296 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4300 := (m.poolC true [19, 55] [32] 0 1 (by decide))
  have Z4313 := (m.poolC true [21, 22] [16] 0 0 (by decide))
  have Z4314 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4315 := (m.poolC true [21, 22] [32] 0 0 (by decide))
  have Z4316 := (m.poolC true [21, 22] [32] 0 1 (by decide))
  have Z4317 := (m.poolC true [21, 25] [16] 0 0 (by decide))
  have Z4319 := (m.poolC true [21, 25] [32] 0 0 (by decide))
  have Z4327 := (m.poolC true [21, 31] [32] 0 0 (by decide))
  have Z4328 := (m.poolC true [21, 31] [32] 0 1 (by decide))
  have Z4332 := (m.poolC true [21, 35] [32] 0 1 (by decide))
  have Z4333 := (m.poolC true [21, 37] [16] 0 0 (by decide))
  have Z4334 := (m.poolC true [21, 37] [16] 1 0 (by decide))
  have Z4336 := (m.poolC true [21, 37] [32] 0 1 (by decide))
  have Z4347 := (m.poolC true [21, 42] [32] 0 0 (by decide))
  have Z4350 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4351 := (m.poolC true [21, 47] [32] 0 0 (by decide))
  have Z4352 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4354 := (m.poolC true [21, 55] [16] 1 0 (by decide))
  have Z4355 := (m.poolC true [21, 55] [32] 0 0 (by decide))
  have Z4356 := (m.poolC true [21, 55] [32] 0 1 (by decide))
  have Z4364 := (m.poolC true [21, 61] [32] 0 1 (by decide))
  have Z4377 := (m.poolC true [22, 31] [16] 0 0 (by decide))
  have Z4379 := (m.poolC true [22, 31] [32] 0 0 (by decide))
  have Z4384 := (m.poolC true [22, 35] [32] 0 1 (by decide))
  have Z4385 := (m.poolC true [22, 37] [16] 0 0 (by decide))
  have Z4386 := (m.poolC true [22, 37] [16] 1 0 (by decide))
  have Z4387 := (m.poolC true [22, 37] [32] 0 0 (by decide))
  have Z4388 := (m.poolC true [22, 37] [32] 0 1 (by decide))
  have Z4401 := (m.poolC true [22, 47] [16] 0 0 (by decide))
  have Z4403 := (m.poolC true [22, 47] [32] 0 0 (by decide))
  have Z4405 := (m.poolC true [22, 55] [16] 0 0 (by decide))
  have Z4407 := (m.poolC true [22, 55] [32] 0 0 (by decide))
  have Z4408 := (m.poolC true [22, 55] [32] 0 1 (by decide))
  have Z4415 := (m.poolC true [22, 61] [32] 0 0 (by decide))
  have Z4427 := (m.poolC true [25, 31] [32] 0 0 (by decide))
  have Z4428 := (m.poolC true [25, 31] [32] 0 1 (by decide))
  have Z4432 := (m.poolC true [25, 35] [32] 0 1 (by decide))
  have Z4435 := (m.poolC true [25, 37] [32] 0 0 (by decide))
  have Z4436 := (m.poolC true [25, 37] [32] 0 1 (by decide))
  have Z4449 := (m.poolC true [25, 47] [16] 0 0 (by decide))
  have Z4451 := (m.poolC true [25, 47] [32] 0 0 (by decide))
  have Z4452 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4463 := (m.poolC true [25, 61] [32] 0 0 (by decide))
  have Z4515 := (m.poolC true [31, 35] [32] 0 0 (by decide))
  have Z4516 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4517 := (m.poolC true [31, 37] [16] 0 0 (by decide))
  have Z4519 := (m.poolC true [31, 37] [32] 0 0 (by decide))
  have Z4531 := (m.poolC true [31, 42] [32] 0 0 (by decide))
  have Z4532 := (m.poolC true [31, 42] [32] 0 1 (by decide))
  have Z4534 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4535 := (m.poolC true [31, 47] [32] 0 0 (by decide))
  have Z4536 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4537 := (m.poolC true [31, 55] [16] 0 0 (by decide))
  have Z4539 := (m.poolC true [31, 55] [32] 0 0 (by decide))
  have Z4547 := (m.poolC true [31, 61] [32] 0 0 (by decide))
  have Z4548 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4556 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4568 := (m.poolC true [35, 42] [32] 0 1 (by decide))
  have Z4571 := (m.poolC true [35, 47] [32] 0 0 (by decide))
  have Z4572 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4575 := (m.poolC true [35, 55] [32] 0 0 (by decide))
  have Z4576 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4583 := (m.poolC true [35, 61] [32] 0 0 (by decide))
  have Z4584 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4599 := (m.poolC true [37, 42] [32] 0 0 (by decide))
  have Z4600 := (m.poolC true [37, 42] [32] 0 1 (by decide))
  have Z4602 := (m.poolC true [37, 47] [16] 1 0 (by decide))
  have Z4603 := (m.poolC true [37, 47] [32] 0 0 (by decide))
  have Z4604 := (m.poolC true [37, 47] [32] 0 1 (by decide))
  have Z4607 := (m.poolC true [37, 55] [32] 0 0 (by decide))
  have Z4615 := (m.poolC true [37, 61] [32] 0 0 (by decide))
  have Z4616 := (m.poolC true [37, 61] [32] 0 1 (by decide))
  have Z4675 := (m.poolC true [42, 47] [32] 0 0 (by decide))
  have Z4676 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4679 := (m.poolC true [42, 55] [32] 0 0 (by decide))
  have Z4687 := (m.poolC true [42, 61] [32] 0 0 (by decide))
  have Z4694 := (m.poolC true [47, 55] [16] 1 0 (by decide))
  have Z4695 := (m.poolC true [47, 55] [32] 0 0 (by decide))
  have Z4696 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4702 := (m.poolC true [47, 61] [16] 1 0 (by decide))
  have Z4703 := (m.poolC true [47, 61] [32] 0 0 (by decide))
  have Z4704 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4715 := (m.poolC true [55, 61] [32] 0 0 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [7, 11, 14] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [7, 11, 19] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [7, 11, 22] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [7, 11, 25] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [7, 11, 35] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [7, 11, 37] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [7, 11, 47] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [7, 11, 55] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 61] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [7, 13, 37] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 55] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 14, 19] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 14, 21] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [7, 14, 22] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [7, 14, 25] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 31] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 14, 35] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 14, 37] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 14, 47] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 14, 55] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 14, 61] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [7, 19, 21] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [7, 19, 22] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [7, 19, 37] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [7, 19, 42] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [7, 19, 61] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 21, 37] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [7, 22, 25] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [7, 22, 37] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [7, 22, 42] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [7, 22, 47] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [7, 22, 61] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [7, 25, 35] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [7, 25, 37] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [7, 25, 47] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [7, 25, 55] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [7, 31, 37] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [7, 35, 42] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [7, 37, 47] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [7, 37, 55] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 37, 61] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 14] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [11, 13, 22] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [11, 14, 19] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [11, 14, 21] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [11, 14, 22] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 14, 25] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 14, 31] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [11, 14, 37] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 14, 47] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [11, 14, 55] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 14, 61] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [11, 21, 22] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [11, 21, 61] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [11, 22, 25] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [11, 22, 31] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [11, 22, 37] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [11, 22, 42] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [11, 22, 47] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [11, 22, 55] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [11, 22, 61] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [11, 35, 61] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [11, 37, 61] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [11, 47, 61] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [11, 55, 61] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [13, 14, 22] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 14, 31] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [13, 14, 35] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 14, 37] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 14, 55] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [13, 22, 25] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [13, 22, 35] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [13, 22, 37] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [13, 42, 61] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [14, 19, 21] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [14, 19, 31] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [14, 19, 35] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 47] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [14, 21, 25] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 31] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [14, 21, 35] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [14, 21, 55] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [14, 21, 61] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [14, 22, 25] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [14, 22, 31] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [14, 22, 37] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 47] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [14, 25, 31] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [14, 25, 35] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [14, 25, 37] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 47] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [14, 25, 55] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [14, 31, 35] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [14, 31, 37] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [14, 31, 42] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [14, 31, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [14, 31, 61] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [14, 35, 37] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [14, 35, 47] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [14, 35, 55] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [14, 35, 61] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [14, 37, 47] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [14, 37, 55] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [14, 37, 61] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 42, 47] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [14, 42, 55] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [14, 47, 55] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [14, 47, 61] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [14, 55, 61] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [19, 21, 22] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [19, 21, 61] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [19, 22, 31] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [19, 22, 55] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [19, 25, 55] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [19, 37, 61] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [21, 22, 25] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [21, 35, 61] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [22, 25, 31] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [22, 25, 37] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [22, 25, 55] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [22, 25, 61] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [22, 31, 35] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [22, 31, 37] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [22, 31, 42] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [22, 35, 47] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [22, 35, 55] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [22, 35, 61] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [22, 37, 55] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [22, 37, 61] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [25, 35, 61] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [31, 42, 61] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [35, 37, 61] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [35, 47, 61] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [42, 55, 61] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5894 := (m.poolC false [15] [12, 60] 0 1 (by decide))
  have Z5954 := (m.poolC false [3, 5] [12] 1 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [60] 0 1 (by decide))
  have Z5958 := (m.poolC false [3, 6] [12] 1 0 (by decide))
  have Z5962 := (m.poolC false [3, 9] [12] 1 0 (by decide))
  have Z5964 := (m.poolC false [3, 9] [60] 0 1 (by decide))
  have Z5970 := (m.poolC false [3, 15] [12] 1 0 (by decide))
  have Z5974 := (m.poolC false [3, 17] [12] 1 0 (by decide))
  have Z5976 := (m.poolC false [3, 17] [60] 0 1 (by decide))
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
  have Z6018 := (m.poolC false [3, 57] [12] 1 0 (by decide))
  have Z6020 := (m.poolC false [3, 57] [60] 0 1 (by decide))
  have Z6022 := (m.poolC false [3, 58] [12] 1 0 (by decide))
  have Z6024 := (m.poolC false [3, 58] [60] 0 1 (by decide))
  have Z6026 := (m.poolC false [3, 63] [12] 1 0 (by decide))
  have Z6028 := (m.poolC false [3, 63] [60] 0 1 (by decide))
  have Z6030 := (m.poolC false [5, 6] [12] 1 0 (by decide))
  have Z6034 := (m.poolC false [5, 9] [12] 1 0 (by decide))
  have Z6038 := (m.poolC false [5, 10] [12] 1 0 (by decide))
  have Z6042 := (m.poolC false [5, 15] [12] 1 0 (by decide))
  have Z6046 := (m.poolC false [5, 17] [12] 1 0 (by decide))
  have Z6050 := (m.poolC false [5, 18] [12] 1 0 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6058 := (m.poolC false [5, 27] [12] 1 0 (by decide))
  have Z6060 := (m.poolC false [5, 27] [60] 0 1 (by decide))
  have Z6062 := (m.poolC false [5, 33] [12] 1 0 (by decide))
  have Z6064 := (m.poolC false [5, 33] [60] 0 1 (by decide))
  have Z6066 := (m.poolC false [5, 34] [12] 1 0 (by decide))
  have Z6068 := (m.poolC false [5, 34] [60] 0 1 (by decide))
  have Z6074 := (m.poolC false [5, 43] [12] 1 0 (by decide))
  have Z6076 := (m.poolC false [5, 43] [60] 0 1 (by decide))
  have Z6078 := (m.poolC false [5, 51] [12] 1 0 (by decide))
  have Z6080 := (m.poolC false [5, 51] [60] 0 1 (by decide))
  have Z6082 := (m.poolC false [5, 53] [12] 1 0 (by decide))
  have Z6084 := (m.poolC false [5, 53] [60] 0 1 (by decide))
  have Z6086 := (m.poolC false [5, 54] [12] 1 0 (by decide))
  have Z6088 := (m.poolC false [5, 54] [60] 0 1 (by decide))
  have Z6090 := (m.poolC false [5, 57] [12] 1 0 (by decide))
  have Z6094 := (m.poolC false [5, 58] [12] 1 0 (by decide))
  have Z6098 := (m.poolC false [5, 63] [12] 1 0 (by decide))
  have Z6102 := (m.poolC false [6, 9] [12] 1 0 (by decide))
  have Z6106 := (m.poolC false [6, 10] [12] 1 0 (by decide))
  have Z6108 := (m.poolC false [6, 10] [60] 0 1 (by decide))
  have Z6110 := (m.poolC false [6, 15] [12] 1 0 (by decide))
  have Z6112 := (m.poolC false [6, 15] [60] 0 1 (by decide))
  have Z6114 := (m.poolC false [6, 17] [12] 1 0 (by decide))
  have Z6118 := (m.poolC false [6, 18] [12] 1 0 (by decide))
  have Z6120 := (m.poolC false [6, 18] [60] 0 1 (by decide))
  have Z6126 := (m.poolC false [6, 27] [12] 1 0 (by decide))
  have Z6128 := (m.poolC false [6, 27] [60] 0 1 (by decide))
  have Z6130 := (m.poolC false [6, 33] [12] 1 0 (by decide))
  have Z6132 := (m.poolC false [6, 33] [60] 0 1 (by decide))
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
  have Z6164 := (m.poolC false [6, 58] [60] 0 1 (by decide))
  have Z6166 := (m.poolC false [6, 63] [12] 1 0 (by decide))
  have Z6170 := (m.poolC false [9, 10] [12] 1 0 (by decide))
  have Z6172 := (m.poolC false [9, 10] [60] 0 1 (by decide))
  have Z6174 := (m.poolC false [9, 15] [12] 1 0 (by decide))
  have Z6178 := (m.poolC false [9, 17] [12] 1 0 (by decide))
  have Z6184 := (m.poolC false [9, 18] [60] 0 1 (by decide))
  have Z6192 := (m.poolC false [9, 27] [60] 0 1 (by decide))
  have Z6194 := (m.poolC false [9, 33] [12] 1 0 (by decide))
  have Z6196 := (m.poolC false [9, 33] [60] 0 1 (by decide))
  have Z6198 := (m.poolC false [9, 34] [12] 1 0 (by decide))
  have Z6200 := (m.poolC false [9, 34] [60] 0 1 (by decide))
  have Z6208 := (m.poolC false [9, 43] [60] 0 1 (by decide))
  have Z6210 := (m.poolC false [9, 51] [12] 1 0 (by decide))
  have Z6212 := (m.poolC false [9, 51] [60] 0 1 (by decide))
  have Z6216 := (m.poolC false [9, 53] [60] 0 1 (by decide))
  have Z6218 := (m.poolC false [9, 54] [12] 1 0 (by decide))
  have Z6228 := (m.poolC false [9, 58] [60] 0 1 (by decide))
  have Z6238 := (m.poolC false [10, 17] [12] 1 0 (by decide))
  have Z6242 := (m.poolC false [10, 18] [12] 1 0 (by decide))
  have Z6252 := (m.poolC false [10, 27] [60] 0 1 (by decide))
  have Z6254 := (m.poolC false [10, 33] [12] 1 0 (by decide))
  have Z6256 := (m.poolC false [10, 33] [60] 0 1 (by decide))
  have Z6258 := (m.poolC false [10, 34] [12] 1 0 (by decide))
  have Z6260 := (m.poolC false [10, 34] [60] 0 1 (by decide))
  have Z6266 := (m.poolC false [10, 43] [12] 1 0 (by decide))
  have Z6268 := (m.poolC false [10, 43] [60] 0 1 (by decide))
  have Z6270 := (m.poolC false [10, 51] [12] 1 0 (by decide))
  have Z6272 := (m.poolC false [10, 51] [60] 0 1 (by decide))
  have Z6280 := (m.poolC false [10, 54] [60] 0 1 (by decide))
  have Z6284 := (m.poolC false [10, 57] [60] 0 1 (by decide))
  have Z6288 := (m.poolC false [10, 58] [60] 0 1 (by decide))
  have Z6294 := (m.poolC false [15, 17] [12] 1 0 (by decide))
  have Z6296 := (m.poolC false [15, 17] [60] 0 1 (by decide))
  have Z6298 := (m.poolC false [15, 18] [12] 1 0 (by decide))
  have Z6300 := (m.poolC false [15, 18] [60] 0 1 (by decide))
  have Z6306 := (m.poolC false [15, 27] [12] 1 0 (by decide))
  have Z6308 := (m.poolC false [15, 27] [60] 0 1 (by decide))
  have Z6309 := (m.poolC false [15, 33] [12] 0 0 (by decide))
  have Z6310 := (m.poolC false [15, 33] [12] 1 0 (by decide))
  have Z6312 := (m.poolC false [15, 33] [60] 0 1 (by decide))
  have Z6313 := (m.poolC false [15, 34] [12] 0 0 (by decide))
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
  have Z6340 := (m.poolC false [15, 57] [60] 0 1 (by decide))
  have Z6342 := (m.poolC false [15, 58] [12] 1 0 (by decide))
  have Z6344 := (m.poolC false [15, 58] [60] 0 1 (by decide))
  have Z6345 := (m.poolC false [15, 63] [12] 0 0 (by decide))
  have Z6346 := (m.poolC false [15, 63] [12] 1 0 (by decide))
  have Z6348 := (m.poolC false [15, 63] [60] 0 1 (by decide))
  have Z6350 := (m.poolC false [17, 18] [12] 1 0 (by decide))
  have Z6358 := (m.poolC false [17, 27] [12] 1 0 (by decide))
  have Z6362 := (m.poolC false [17, 33] [12] 1 0 (by decide))
  have Z6364 := (m.poolC false [17, 33] [60] 0 1 (by decide))
  have Z6366 := (m.poolC false [17, 34] [12] 1 0 (by decide))
  have Z6368 := (m.poolC false [17, 34] [60] 0 1 (by decide))
  have Z6374 := (m.poolC false [17, 43] [12] 1 0 (by decide))
  have Z6376 := (m.poolC false [17, 43] [60] 0 1 (by decide))
  have Z6378 := (m.poolC false [17, 51] [12] 1 0 (by decide))
  have Z6382 := (m.poolC false [17, 53] [12] 1 0 (by decide))
  have Z6384 := (m.poolC false [17, 53] [60] 0 1 (by decide))
  have Z6386 := (m.poolC false [17, 54] [12] 1 0 (by decide))
  have Z6390 := (m.poolC false [17, 57] [12] 1 0 (by decide))
  have Z6394 := (m.poolC false [17, 58] [12] 1 0 (by decide))
  have Z6398 := (m.poolC false [17, 63] [12] 1 0 (by decide))
  have Z6406 := (m.poolC false [18, 27] [12] 1 0 (by decide))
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
  have Z6432 := (m.poolC false [18, 53] [60] 0 1 (by decide))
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
  have Z6516 := (m.poolC false [27, 53] [60] 0 1 (by decide))
  have Z6518 := (m.poolC false [27, 54] [12] 1 0 (by decide))
  have Z6520 := (m.poolC false [27, 54] [60] 0 1 (by decide))
  have Z6524 := (m.poolC false [27, 57] [60] 0 1 (by decide))
  have Z6528 := (m.poolC false [27, 58] [60] 0 1 (by decide))
  have Z6530 := (m.poolC false [27, 63] [12] 1 0 (by decide))
  have Z6532 := (m.poolC false [27, 63] [60] 0 1 (by decide))
  have Z6534 := (m.poolC false [33, 34] [12] 1 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [60] 0 1 (by decide))
  have Z6541 := (m.poolC false [33, 43] [12] 0 0 (by decide))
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
  have Z6566 := (m.poolC false [33, 63] [12] 1 0 (by decide))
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
  have Z6594 := (m.poolC false [34, 58] [12] 1 0 (by decide))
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
  have Z6664 := (m.poolC false [51, 57] [60] 0 1 (by decide))
  have Z6666 := (m.poolC false [51, 58] [12] 1 0 (by decide))
  have Z6668 := (m.poolC false [51, 58] [60] 0 1 (by decide))
  have Z6670 := (m.poolC false [51, 63] [12] 1 0 (by decide))
  have Z6672 := (m.poolC false [51, 63] [60] 0 1 (by decide))
  have Z6674 := (m.poolC false [53, 54] [12] 1 0 (by decide))
  have Z6676 := (m.poolC false [53, 54] [60] 0 1 (by decide))
  have Z6678 := (m.poolC false [53, 57] [12] 1 0 (by decide))
  have Z6680 := (m.poolC false [53, 57] [60] 0 1 (by decide))
  have Z6690 := (m.poolC false [54, 57] [12] 1 0 (by decide))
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
  have Z6741 := (m.poolC false [3, 6, 43] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 6, 53] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 6, 54] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 6, 57] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 6, 58] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 9, 54] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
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
  have Z6791 := (m.poolC false [3, 15, 58] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 15, 63] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 54] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 63] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 57] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 63] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 27, 63] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 63] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 34, 57] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 34, 58] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 63] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 43, 53] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 43, 54] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 43, 63] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 51, 63] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 53, 54] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 53, 57] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 53, 63] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 54, 57] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 54, 58] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 58, 63] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 10, 15] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 15, 18] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 15, 53] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 15, 57] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 15, 58] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 15, 63] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 43, 53] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [6, 9, 15] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [6, 10, 15] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [6, 10, 33] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [6, 10, 34] [] 0 0 (by decide))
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
  have Z7080 := (m.poolC false [6, 15, 58] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [6, 15, 63] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [6, 27, 63] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [6, 33, 34] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [6, 33, 43] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [6, 33, 63] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [6, 34, 43] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [6, 34, 58] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [6, 43, 63] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [6, 51, 53] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [6, 53, 63] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [6, 58, 63] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [9, 15, 53] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [9, 15, 54] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [9, 15, 58] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [9, 15, 63] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [9, 33, 57] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [9, 51, 53] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [9, 58, 63] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [10, 15, 53] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [10, 15, 58] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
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
  have Z7419 := (m.poolC false [15, 18, 54] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 18, 58] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [15, 18, 63] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 27, 53] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 27, 54] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [15, 27, 57] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 27, 58] [] 0 0 (by decide))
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
  have Z7456 := (m.poolC false [15, 34, 53] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [15, 34, 57] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 34, 58] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [15, 34, 63] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [15, 43, 51] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [15, 43, 53] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [15, 43, 54] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 43, 58] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [15, 43, 63] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 51, 53] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [15, 51, 54] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [15, 51, 58] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [15, 51, 63] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [15, 53, 57] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 53, 58] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [15, 53, 63] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 54, 58] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [15, 54, 63] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [15, 57, 58] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [15, 57, 63] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [15, 58, 63] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 27, 63] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 33, 63] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 34, 54] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [17, 34, 57] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 34, 63] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 43, 53] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [17, 43, 63] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [17, 53, 63] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 27, 63] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 33, 53] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 33, 54] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 33, 58] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 33, 63] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7600 := (m.poolC false [18, 34, 53] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 34, 63] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 43, 54] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [18, 43, 63] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [18, 51, 53] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 51, 63] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [18, 53, 54] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [18, 53, 63] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [27, 33, 63] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [27, 34, 63] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [27, 43, 58] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [27, 43, 63] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [27, 51, 58] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [27, 53, 63] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [27, 54, 63] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [27, 57, 58] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [27, 58, 63] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 63] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [33, 43, 53] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 43, 63] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 51, 63] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [33, 53, 63] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [33, 54, 63] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [34, 43, 53] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [34, 43, 54] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [34, 43, 58] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [34, 43, 63] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [34, 51, 53] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [34, 51, 63] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [34, 53, 54] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [34, 53, 63] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [34, 54, 63] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [34, 58, 63] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [43, 51, 53] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [43, 51, 58] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [43, 51, 63] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [43, 53, 63] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [43, 54, 63] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [43, 57, 58] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [43, 58, 63] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [51, 53, 54] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [51, 53, 57] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [51, 53, 63] [] 0 0 (by decide))
  have Z7840 := (m.poolC false [51, 57, 58] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [51, 58, 63] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [53, 54, 63] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [53, 57, 63] [] 0 0 (by decide))
  intro h16 h24 h27 h60 h63 h64 h80 h88 h91 h96 h102 h103 h104 h106 h124 h127
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u24 := posOk (f:=f) (i:=24) ((cell (p:=z) (x:=23) (s:=0) (by decide) (by decide)).mpr h24)
  have u27 := posOk (f:=f) (i:=27) ((cell (p:=z) (x:=26) (s:=0) (by decide) (by decide)).mpr h27)
  have u60 := posOk (f:=f) (i:=60) ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mpr h60)
  have u63 := posOk (f:=f) (i:=63) ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mpr h63)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u91 := negOk (f:=f) (i:=91) (fun eq => h91 ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := negOk (f:=f) (i:=102) (fun eq => h102 ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := posOk (f:=f) (i:=103) ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mpr h103)
  have u104 := posOk (f:=f) (i:=104) ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mpr h104)
  have u106 := posOk (f:=f) (i:=106) ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mpr h106)
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u29 := Z1466
  have u93 := Z1467
  have u31 := (R u63 (R u29 (R u27 Z1566 27) 29) 63)
  have u39 := (R u103 Z1977 103)
  have u40 := (R u104 Z2030 104)
  have u42 := (R u106 Z2136 106)
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have u59 := (R u63 (R u60 (R u27 Z3006 27) 60) 63)
  have u61 := (R u63 (R u45 (R u29 Z3121 29) 45) 63)
  have good : Claims4 f s31992 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3873,(R Z7845 u64 64),(R u1 Z3 1)⟩,⟨(R Z746 u16 16),(R Z4910 u96 96),(R Z746 u16 16),(R Z746 u16 16)⟩,⟨(R u103 Z1808 103),(R Z5803 u102 102),(R u103 Z1808 103),(R u103 Z1808 103)⟩,⟨(R u113 Z2615 113),Z6743,(R u113 Z2615 113),(R u113 Z2615 113)⟩⟩,⟨⟨Z159,Z4152,Z159,Z159⟩,⟨(R u24 Z1008 24),Z5089,(R u24 Z1008 24),(R u24 Z1008 24)⟩,⟨(R u104 (R u103 Z2062 103) 104),Z6108,(R u104 (R u103 Z2062 103) 104),(R u104 (R u103 Z2062 103) 104)⟩,⟨(R u104 Z2869 104),(R (R Z6886 u16 16) u80 80),(R u104 Z2869 104),(R u104 Z2869 104)⟩⟩,⟨⟨Z329,Z4432,Z329,Z329⟩,⟨(R u24 Z1214 24),(R Z5263 u96 96),(R u24 Z1214 24),(R u24 Z1214 24)⟩,⟨(R u60 Z2252 60),(R (R Z6322 u16 16) u80 80),(R u60 Z2252 60),(R u60 Z2252 60)⟩,⟨Z3318,(R (R Z7400 u16 16) u80 80),Z3318,Z3318⟩⟩,⟨⟨(R u27 Z531 27),(R Z4757 u96 96),(R u27 Z531 27),(R u27 Z531 27)⟩,⟨(R (R (R u29 Z1483 29) u31 31) u61 61),(R Z5477 u102 102),(R (R (R u29 Z1483 29) u31 31) u61 61),(R (R (R u29 Z1483 29) u31 31) u61 61)⟩,⟨(R (R Z2458 u16 16) u64 64),Z6542,(R (R Z2458 u16 16) u64 64),(R (R Z2458 u16 16) u64 64)⟩,⟨Z3613,(R Z7538 u64 64),Z3613,Z3613⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3976,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R u113 (R u65 Z876 65) 113),Z4947,(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨Z1846,Z5978,Z1846,Z1846⟩,⟨(R Z2678 u124 124),(R (R Z6780 u16 16) u80 80),(R Z2678 u124 124),(R Z2678 u124 124)⟩⟩,⟨⟨Z182,Z4239,Z182,Z182⟩,⟨(R Z1041 u88 88),Z5117,(R Z1041 u88 88),(R Z1041 u88 88)⟩,⟨(R u109 Z2122 109),Z6150,(R u109 Z2122 109),(R u109 Z2122 109)⟩,⟨(R u60 Z2959 60),Z7017,(R u60 Z2959 60),(R u60 Z2959 60)⟩⟩,⟨⟨Z353,(R Z4537 u96 96),Z353,Z353⟩,⟨(R u93 Z1299 93),Z5314,(R u93 Z1299 93),(R u93 Z1299 93)⟩,⟨(R u45 Z2298 45),Z6362,(R u45 Z2298 45),(R u45 Z2298 45)⟩,⟨Z3375,(R (R (R Z7422 u16 16) u64 64) u80 80),Z3375,Z3375⟩⟩,⟨⟨Z567,Z4785,Z567,Z567⟩,⟨(R u93 Z1499 93),Z5546,(R u93 Z1499 93),(R u93 Z1499 93)⟩,⟨(R u113 Z2507 113),Z6578,(R u113 Z2507 113),(R u113 Z2507 113)⟩,⟨Z3649,(R Z7617 u64 64),Z3649,Z3649⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z4032,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z932,(R Z4982 u102 102),Z932,Z932⟩,⟨(R u104 Z1862 104),Z6018,(R u104 Z1862 104),(R u104 Z1862 104)⟩,⟨Z2756,(R Z6805 u64 64),Z2756,Z2756⟩⟩,⟨⟨(R u65 Z232 65),Z4316,(R u65 Z232 65),(R u65 Z232 65)⟩,⟨(R Z1142 u88 88),(R Z5160 u102 102),(R Z1142 u88 88),(R Z1142 u88 88)⟩,⟨(R u106 Z2183 106),Z6208,(R u106 Z2183 106),(R u106 Z2183 106)⟩,⟨(R u60 Z3068 60),(R (R (R Z7081 u16 16) u64 64) u80 80),(R u60 Z3068 60),(R u60 Z3068 60)⟩⟩,⟨⟨(R u65 Z447 65),(R Z4604 u102 102),(R u65 Z447 65),(R u65 Z447 65)⟩,⟨Z1356,Z5376,Z1356,Z1356⟩,⟨(R u109 Z2324 109),Z6412,(R u109 Z2324 109),(R u109 Z2324 109)⟩,⟨Z3462,(R (R (R Z7451 u16 16) u59 59) u80 80),Z3462,Z3462⟩⟩,⟨⟨Z600,Z4813,Z600,Z600⟩,⟨(R u93 Z1535 93),(R Z5620 u102 102),(R u93 Z1535 93),(R u93 Z1535 93)⟩,⟨(R u49 Z2524 49),Z6644,(R u49 Z2524 49),(R u49 Z2524 49)⟩,⟨Z3739,Z7735,Z3739,Z3739⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),Z4099,(R u1 Z103 1),(R u1 Z103 1)⟩,⟨Z991,Z5043,Z991,Z991⟩,⟨Z1949,Z6064,Z1949,Z1949⟩,⟨(R Z2810 u39 39),Z6852,(R Z2810 u39 39),(R Z2810 u39 39)⟩⟩,⟨⟨Z284,Z4364,Z284,Z284⟩,⟨(R Z1196 u88 88),(R Z5213 u102 102),(R Z1196 u88 88),(R Z1196 u88 88)⟩,⟨Z2225,Z6272,Z2225,Z2225⟩,⟨Z3207,(R (R Z7195 u16 16) u80 80),Z3207,Z3207⟩⟩,⟨⟨(R u106 Z498 106),Z4734,(R u106 Z498 106),(R u106 Z498 106)⟩,⟨(R u60 (R u27 Z1423 27) 60),(R Z5432 u96 96),(R u60 (R u27 Z1423 27) 60),(R u60 (R u27 Z1423 27) 60)⟩,⟨(R u109 Z2365 109),Z6496,(R u109 Z2365 109),(R u109 Z2365 109)⟩,⟨Z3517,(R (R (R Z7478 u16 16) u64 64) u80 80),Z3517,Z3517⟩⟩,⟨⟨(R u109 (R u93 Z660 93) 109),(R Z4855 u96 96),(R u109 (R u93 Z660 93) 109),(R u109 (R u93 Z660 93) 109)⟩,⟨Z1735,(R (R Z5723 u96 96) u102 102),Z1735,Z1735⟩,⟨(R u113 Z2557 113),Z6690,(R u113 Z2557 113),(R u113 Z2557 113)⟩,⟨Z3811,Z7787,Z3811,Z3811⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3878,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R Z771 u80 80),Z4917,(R Z771 u80 80),(R Z771 u80 80)⟩,⟨Z1818,Z5855,Z1818,Z1818⟩,⟨Z2628,(R (R Z6749 u16 16) u80 80),Z2628,Z2628⟩⟩,⟨⟨Z165,Z4170,Z165,Z165⟩,⟨Z1019,Z5096,Z1019,Z1019⟩,⟨(R u104 (R u103 Z2066 103) 104),Z6118,(R u104 (R u103 Z2066 103) 104),(R u104 (R u103 Z2066 103) 104)⟩,⟨Z2877,(R (R Z6933 u16 16) u80 80),Z2877,Z2877⟩⟩,⟨⟨(R u103 Z333 103),Z4451,(R u103 Z333 103),(R u103 Z333 103)⟩,⟨(R u24 Z1218 24),Z5272,(R u24 Z1218 24),(R u24 Z1218 24)⟩,⟨(R Z2264 u42 42),(R (R Z6330 u16 16) u80 80),(R Z2264 u42 42),(R Z2264 u42 42)⟩,⟨Z3323,(R (R Z7405 u16 16) u80 80),Z3323,Z3323⟩⟩,⟨⟨Z543,Z4764,Z543,Z543⟩,⟨(R u93 Z1487 93),Z5501,(R u93 Z1487 93),(R u93 Z1487 93)⟩,⟨(R u104 Z2466 104),Z6550,(R u104 Z2466 104),(R u104 Z2466 104)⟩,⟨Z3618,(R Z7560 u64 64),Z3618,Z3618⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3988,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z906,(R Z4957 u102 102),Z906,Z906⟩,⟨(R u104 Z1850 104),Z5990,(R u104 Z1850 104),(R u104 Z1850 104)⟩,⟨(R u49 Z2682 49),(R (R Z6786 u16 16) u80 80),(R u49 Z2682 49),(R u49 Z2682 49)⟩⟩,⟨⟨Z186,Z4258,Z186,Z186⟩,⟨(R u93 Z1070 93),(R Z5138 u96 96),(R u93 Z1070 93),(R u93 Z1070 93)⟩,⟨(R u106 Z2166 106),(R Z6164 u59 59),(R u106 Z2166 106),(R u106 Z2166 106)⟩,⟨Z2990,Z7059,Z2990,Z2990⟩⟩,⟨⟨(R u24 Z365 24),(R Z4556 u102 102),(R u24 Z365 24),(R u24 Z365 24)⟩,⟨Z1322,Z5322,Z1322,Z1322⟩,⟨(R (R u45 Z2312 45) u61 61),Z6374,(R (R u45 Z2312 45) u61 61),(R (R u45 Z2312 45) u61 61)⟩,⟨Z3390,(R (R Z7438 u16 16) u80 80),Z3390,Z3390⟩⟩,⟨⟨Z574,Z4793,Z574,Z574⟩,⟨(R u29 Z1503 29),(R Z5555 u102 102),(R u29 Z1503 29),(R u29 Z1503 29)⟩,⟨(R u113 Z2511 113),Z6586,(R u113 Z2511 113),(R u113 Z2511 113)⟩,⟨Z3675,(R Z7626 u64 64),Z3675,Z3675⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z4051,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z946,(R (R Z5003 u96 96) u102 102),Z946,Z946⟩,⟨Z1871,(R Z6026 u64 64),Z1871,Z1871⟩,⟨Z2773,Z6813,Z2773,Z2773⟩⟩,⟨⟨Z249,(R Z4328 u96 96),Z249,Z249⟩,⟨Z1146,Z5179,Z1146,Z1146⟩,⟨(R u106 Z2187 106),Z6218,(R u106 Z2187 106),(R u106 Z2187 106)⟩,⟨(R u109 (R u93 Z3141 93) 109),(R Z7136 u64 64),(R u109 (R u93 Z3141 93) 109),(R u109 (R u93 Z3141 93) 109)⟩⟩,⟨⟨Z465,Z4675,Z465,Z465⟩,⟨(R u27 Z1368 27),(R Z5385 u102 102),(R u27 Z1368 27),(R u27 Z1368 27)⟩,⟨Z2329,Z6424,Z2329,Z2329⟩,⟨Z3488,(R (R Z7456 u16 16) u80 80),Z3488,Z3488⟩⟩,⟨⟨Z607,Z4820,Z607,Z607⟩,⟨(R (R (R Z1629 u16 16) u31 31) u64 64),Z5639,(R (R (R Z1629 u16 16) u31 31) u64 64),(R (R (R Z1629 u16 16) u31 31) u64 64)⟩,⟨(R u49 Z2529 49),Z6658,(R u49 Z2529 49),(R u49 Z2529 49)⟩,⟨Z3759,(R Z7753 u64 64),Z3759,Z3759⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z4115,(R u65 Z117 65),(R u65 Z117 65)⟩,⟨(R u24 Z995 24),Z5058,(R u24 Z995 24),(R u24 Z995 24)⟩,⟨(R u104 (R u103 Z2007 103) 104),Z6076,(R u104 (R u103 Z2007 103) 104),(R u104 (R u103 Z2007 103) 104)⟩,⟨Z2820,Z6863,Z2820,Z2820⟩⟩,⟨⟨Z294,(R Z4385 u102 102),Z294,Z294⟩,⟨(R u24 Z1202 24),Z5222,(R u24 Z1202 24),(R u24 Z1202 24)⟩,⟨Z2232,(R (R Z6294 u16 16) u80 80),Z2232,Z2232⟩,⟨(R (R u63 (R (R (R Z3233 u31 31) u59 59) u61 61) 63) u64 64),(R (R (R Z7200 u16 16) u59 59) u80 80),(R (R u63 (R (R (R Z3233 u31 31) u59 59) u61 61) 63) u64 64),(R (R u63 (R (R (R Z3233 u31 31) u59 59) u61 61) 63) u64 64)⟩⟩,⟨⟨Z502,Z4738,Z502,Z502⟩,⟨(R u60 Z1431 60),Z5441,(R u60 Z1431 60),(R u60 Z1431 60)⟩,⟨(R u45 Z2386 45),Z6510,(R u45 Z2386 45),(R u45 Z2386 45)⟩,⟨Z3547,(R (R (R Z7484 u16 16) u59 59) u80 80),Z3547,Z3547⟩⟩,⟨⟨(R Z692 u16 16),Z4863,(R Z692 u16 16),(R Z692 u16 16)⟩,⟨(R u106 Z1753 106),(R Z5743 u96 96),(R u106 Z1753 106),(R u106 Z1753 106)⟩,⟨(R u49 Z2578 49),(R Z6700 u64 64),(R u49 Z2578 49),(R u49 Z2578 49)⟩,⟨Z3818,Z7818,Z3818,Z3818⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3882,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z776,Z4924,Z776,Z776⟩,⟨Z1826,Z5954,Z1826,Z1826⟩,⟨Z2651,Z6759,Z2651,Z2651⟩⟩,⟨⟨Z173,Z4183,Z173,Z173⟩,⟨Z1029,Z5102,Z1029,Z1029⟩,⟨(R u104 Z2076 104),Z6130,(R u104 Z2076 104),(R u104 Z2076 104)⟩,⟨Z2893,(R (R Z6939 u16 16) u80 80),Z2893,Z2893⟩⟩,⟨⟨Z340,(R Z4516 u96 96),Z340,Z340⟩,⟨(R u24 Z1222 24),(R Z5281 u102 102),(R u24 Z1222 24),(R u24 Z1222 24)⟩,⟨Z2275,(R (R Z6340 u16 16) u80 80),Z2275,Z2275⟩,⟨Z3337,(R (R (R Z7410 u16 16) u64 64) u80 80),Z3337,Z3337⟩⟩,⟨⟨Z556,Z4771,Z556,Z556⟩,⟨(R u93 Z1491 93),Z5516,(R u93 Z1491 93),(R u93 Z1491 93)⟩,⟨(R u104 Z2478 104),Z6558,(R u104 Z2478 104),(R u104 Z2478 104)⟩,⟨Z3633,Z7592,Z3633,Z3633⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),(R Z4007 u96 96),(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z921,Z4966,Z921,Z921⟩,⟨Z1854,Z6002,Z1854,Z1854⟩,⟨Z2731,(R (R (R Z6791 u16 16) u59 59) u80 80),Z2731,Z2731⟩⟩,⟨⟨Z190,(R Z4280 u102 102),Z190,Z190⟩,⟨(R u93 Z1083 93),(R Z5144 u96 96),(R u93 Z1083 93),(R u93 Z1083 93)⟩,⟨(R u106 Z2174 106),(R (R Z6174 u16 16) u80 80),(R u106 Z2174 106),(R u106 Z2174 106)⟩,⟨(R (R Z3046 u124 124) u127 127),(R (R Z7072 u16 16) u80 80),(R (R Z3046 u124 124) u127 127),(R (R Z3046 u124 124) u127 127)⟩⟩,⟨⟨(R u104 Z392 104),Z4575,(R u104 Z392 104),(R u104 Z392 104)⟩,⟨Z1329,Z5330,Z1329,Z1329⟩,⟨(R u109 Z2316 109),Z6384,(R u109 Z2316 109),(R u109 Z2316 109)⟩,⟨Z3434,(R (R (R Z7442 u16 16) u59 59) u80 80),Z3434,Z3434⟩⟩,⟨⟨Z581,Z4799,Z581,Z581⟩,⟨(R u29 Z1507 29),(R (R Z5599 u96 96) u102 102),(R u29 Z1507 29),(R u29 Z1507 29)⟩,⟨(R u113 Z2515 113),(R Z6594 u59 59),(R u113 Z2515 113),(R u113 Z2515 113)⟩,⟨Z3718,(R Z7716 u59 59),Z3718,Z3718⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z4064,(R u1 Z89 1),(R u1 Z89 1)⟩,⟨Z972,(R Z5010 u96 96),Z972,Z972⟩,⟨Z1934,Z6038,Z1934,Z1934⟩,⟨Z2782,Z6839,Z2782,Z2782⟩⟩,⟨⟨Z263,(R Z4336 u102 102),Z263,Z263⟩,⟨(R u24 Z1154 24),Z5188,(R u24 Z1154 24),(R u24 Z1154 24)⟩,⟨(R Z2210 u59 59),Z6252,(R Z2210 u59 59),(R Z2210 u59 59)⟩,⟨(R (R Z3179 u61 61) u64 64),Z7158,(R (R Z3179 u61 61) u64 64),(R (R Z3179 u61 61) u64 64)⟩⟩,⟨⟨Z486,Z4694,Z486,Z486⟩,⟨Z1413,Z5410,Z1413,Z1413⟩,⟨(R u45 Z2337 45),Z6432,(R u45 Z2337 45),(R u45 Z2337 45)⟩,⟨Z3495,(R (R Z7468 u16 16) u80 80),Z3495,Z3495⟩⟩,⟨⟨(R Z614 u80 80),(R Z4827 u96 96),(R Z614 u80 80),(R Z614 u80 80)⟩,⟨(R u49 (R u1 Z1678 1) 49),(R (R Z5708 u96 96) u102 102),(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u113 Z2549 113),(R Z6666 u59 59),(R u113 Z2549 113),(R u113 Z2549 113)⟩,⟨Z3764,(R Z7765 u64 64),Z3764,Z3764⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z4130,(R u65 Z127 65),(R u65 Z127 65)⟩,⟨(R u24 Z1000 24),(R Z5064 u102 102),(R u24 Z1000 24),(R u24 Z1000 24)⟩,⟨(R u104 (R u103 Z2011 103) 104),Z6084,(R u104 (R u103 Z2011 103) 104),(R u104 (R u103 Z2011 103) 104)⟩,⟨(R Z2835 u127 127),Z6869,(R Z2835 u127 127),(R Z2835 u127 127)⟩⟩,⟨⟨(R Z298 u102 102),Z4401,(R Z298 u102 102),(R Z298 u102 102)⟩,⟨(R u24 Z1206 24),(R Z5236 u96 96),(R u24 Z1206 24),(R u24 Z1206 24)⟩,⟨Z2238,(R (R Z6306 u16 16) u80 80),Z2238,Z2238⟩,⟨Z3304,(R (R Z7292 u59 59) u64 64),Z3304,Z3304⟩⟩,⟨⟨Z506,Z4746,Z506,Z506⟩,⟨(R (R (R Z1461 u91 91) u96 96) u124 124),(R Z5459 u96 96),(R (R (R Z1461 u91 91) u96 96) u124 124),(R (R (R Z1461 u91 91) u96 96) u124 124)⟩,⟨(R u109 Z2409 109),Z6520,(R u109 Z2409 109),(R u109 Z2409 109)⟩,⟨Z3572,(R (R (R (R Z7488 u16 16) u59 59) u64 64) u80 80),Z3572,Z3572⟩⟩,⟨⟨Z696,(R Z4872 u102 102),Z696,Z696⟩,⟨(R Z1786 u39 39),(R Z5757 u102 102),(R Z1786 u39 39),(R Z1786 u39 39)⟩,⟨(R u49 Z2591 49),(R (R Z6716 u16 16) u80 80),(R u49 Z2591 49),(R u49 Z2591 49)⟩,⟨Z3824,(R Z7829 u64 64),Z3824,Z3824⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3934,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R u49 (R u1 Z850 1) 49),Z4933,(R u49 (R u1 Z850 1) 49),(R u49 (R u1 Z850 1) 49)⟩,⟨Z1833,Z5964,Z1833,Z1833⟩,⟨Z2673,Z6770,Z2673,Z2673⟩⟩,⟨⟨Z177,(R Z4219 u102 102),Z177,Z177⟩,⟨(R Z1036 u88 88),Z5110,(R Z1036 u88 88),(R Z1036 u88 88)⟩,⟨(R u109 (R u106 Z2110 106) 109),Z6142,(R u109 (R u106 Z2110 106) 109),(R u109 (R u106 Z2110 106) 109)⟩,⟨(R u113 Z2933 113),(R (R (R Z6944 u16 16) u59 59) u80 80),(R u113 Z2933 113),(R u113 Z2933 113)⟩⟩,⟨⟨(R u103 Z344 103),(R Z4532 u96 96),(R u103 Z344 103),(R u103 Z344 103)⟩,⟨(R u29 (R u27 Z1255 27) 29),Z5303,(R u29 (R u27 Z1255 27) 29),(R u29 (R u27 Z1255 27) 29)⟩,⟨(R u106 Z2283 106),(R (R (R Z6346 u16 16) u64 64) u80 80),(R u106 Z2283 106),(R u106 Z2283 106)⟩,⟨Z3353,(R (R Z7416 u16 16) u80 80),Z3353,Z3353⟩⟩,⟨⟨(R Z562 u91 91),Z4779,(R Z562 u91 91),(R Z562 u91 91)⟩,⟨(R u93 Z1495 93),(R (R Z5533 u96 96) u102 102),(R u93 Z1495 93),(R u93 Z1495 93)⟩,⟨(R u49 Z2497 49),(R Z6566 u64 64),(R u49 Z2497 49),(R u49 Z2497 49)⟩,⟨Z3641,Z7598,Z3641,Z3641⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),(R Z4015 u102 102),(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z926,Z4974,Z926,Z926⟩,⟨Z1858,Z6010,Z1858,Z1858⟩,⟨Z2749,Z6799,Z2749,Z2749⟩⟩,⟨⟨Z194,Z4300,Z194,Z194⟩,⟨(R u24 Z1108 24),Z5152,(R u24 Z1108 24),(R u24 Z1108 24)⟩,⟨(R u106 Z2178 106),Z6194,(R u106 Z2178 106),(R u106 Z2178 106)⟩,⟨(R (R (R Z3050 u91 91) u124 124) u127 127),(R (R Z7077 u16 16) u80 80),(R (R (R Z3050 u91 91) u124 124) u127 127),(R (R (R Z3050 u91 91) u124 124) u127 127)⟩⟩,⟨⟨(R u1 Z415 1),(R Z4599 u102 102),(R u1 Z415 1),(R u1 Z415 1)⟩,⟨Z1349,Z5348,Z1349,Z1349⟩,⟨(R u109 Z2320 109),(R Z6398 u64 64),(R u109 Z2320 109),(R u109 Z2320 109)⟩,⟨Z3455,(R (R Z7447 u16 16) u80 80),Z3455,Z3455⟩⟩,⟨⟨Z593,(R Z4804 u102 102),Z593,Z593⟩,⟨(R u93 Z1531 93),(R Z5608 u102 102),(R u93 Z1531 93),(R u93 Z1531 93)⟩,⟨(R u113 Z2519 113),Z6632,(R u113 Z2519 113),(R u113 Z2519 113)⟩,⟨Z3726,(R Z7729 u64 64),Z3726,Z3726⟩⟩⟩,⟨⟨⟨(R u1 Z99 1),Z4083,(R u1 Z99 1),(R u1 Z99 1)⟩,⟨(R Z986 u91 91),(R Z5024 u102 102),(R Z986 u91 91),(R Z986 u91 91)⟩,⟨(R Z1945 u40 40),Z6052,(R Z1945 u40 40),(R Z1945 u40 40)⟩,⟨(R Z2786 u102 102),(R Z6847 u64 64),(R Z2786 u102 102),(R Z2786 u102 102)⟩⟩,⟨⟨Z270,Z4352,Z270,Z270⟩,⟨Z1167,Z5203,Z1167,Z1167⟩,⟨Z2220,Z6260,Z2220,Z2220⟩,⟨(R Z3183 u61 61),(R (R Z7189 u16 16) u80 80),(R Z3183 u61 61),(R Z3183 u61 61)⟩⟩,⟨⟨(R u106 Z492 106),Z4703,(R u106 Z492 106),(R u106 Z492 106)⟩,⟨(R u27 Z1418 27),(R Z5422 u102 102),(R u27 Z1418 27),(R u27 Z1418 27)⟩,⟨(R u109 Z2358 109),Z6440,(R u109 Z2358 109),(R u109 Z2358 109)⟩,⟨Z3501,(R (R (R Z7473 u16 16) u64 64) u80 80),Z3501,Z3501⟩⟩,⟨⟨Z618,Z4834,Z618,Z618⟩,⟨(R u113 (R u65 Z1704 65) 113),(R Z5715 u96 96),(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u113 Z2553 113),Z6674,(R u113 Z2553 113),(R u113 Z2553 113)⟩,⟨Z3794,(R Z7780 u59 59),Z3794,Z3794⟩⟩⟩,⟨⟨⟨Z139,Z4136,Z139,Z139⟩,⟨Z1004,Z5078,Z1004,Z1004⟩,⟨(R u103 Z2021 103),(R Z6094 u59 59),(R u103 Z2021 103),(R u103 Z2021 103)⟩,⟨(R u24 Z2847 24),(R Z6877 u64 64),(R u24 Z2847 24),(R u24 Z2847 24)⟩⟩,⟨⟨Z321,Z4408,Z321,Z321⟩,⟨(R u24 Z1210 24),Z5243,(R u24 Z1210 24),(R u24 Z1210 24)⟩,⟨Z2242,(R (R Z6312 u16 16) u80 80),Z2242,Z2242⟩,⟨(R (R Z3314 u96 96) u127 127),(R (R Z7302 u16 16) u80 80),(R (R Z3314 u96 96) u127 127),(R (R Z3314 u96 96) u127 127)⟩⟩,⟨⟨Z521,Z4752,Z521,Z521⟩,⟨(R u29 Z1469 29),Z5468,(R u29 Z1469 29),(R u29 Z1469 29)⟩,⟨(R u109 Z2421 109),(R Z6532 u64 64),(R u109 Z2421 109),(R u109 Z2421 109)⟩,⟨Z3591,(R Z7530 u64 64),Z3591,Z3591⟩⟩,⟨⟨(R Z720 u80 80),Z4899,(R Z720 u80 80),(R Z720 u80 80)⟩,⟨(R Z1791 u39 39),Z5779,(R Z1791 u39 39),(R Z1791 u39 39)⟩,⟨(R u113 Z2605 113),(R (R Z6733 u16 16) u80 80),(R u113 Z2605 113),(R u113 Z2605 113)⟩,⟨Z3860,Z7834,Z3860,Z3860⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3874,(R Z7847 u64 64),(R u1 Z4 1)⟩,⟨(R (R Z747 u16 16) u31 31),Z4911,(R (R Z747 u16 16) u31 31),(R (R Z747 u16 16) u31 31)⟩,⟨(R u103 Z1809 103),(R Z5807 u102 102),(R u103 Z1809 103),(R u103 Z1809 103)⟩,⟨(R u113 Z2616 113),Z6744,(R u113 Z2616 113),(R u113 Z2616 113)⟩⟩,⟨⟨Z162,(R Z4155 u102 102),Z162,Z162⟩,⟨Z1009,(R Z5091 u96 96),Z1009,Z1009⟩,⟨(R u104 (R u103 Z2063 103) 104),(R (R Z6110 u16 16) u80 80),(R u104 (R u103 Z2063 103) 104),(R u104 (R u103 Z2063 103) 104)⟩,⟨Z2871,(R (R Z6902 u16 16) u80 80),Z2871,Z2871⟩⟩,⟨⟨(R u103 Z330 103),(R Z4435 u102 102),(R u103 Z330 103),(R u103 Z330 103)⟩,⟨(R u24 Z1215 24),(R Z5264 u96 96),(R u24 Z1215 24),(R u24 Z1215 24)⟩,⟨(R u60 Z2259 60),(R (R Z6324 u16 16) u80 80),(R u60 Z2259 60),(R u60 Z2259 60)⟩,⟨Z3319,(R (R Z7401 u16 16) u80 80),Z3319,Z3319⟩⟩,⟨⟨Z534,Z4758,Z534,Z534⟩,⟨(R u93 Z1484 93),(R Z5479 u102 102),(R u93 Z1484 93),(R u93 Z1484 93)⟩,⟨(R (R (R Z2459 u16 16) u40 40) u64 64),Z6544,(R (R (R Z2459 u16 16) u40 40) u64 64),(R (R (R Z2459 u16 16) u40 40) u64 64)⟩,⟨Z3614,Z7547,Z3614,Z3614⟩⟩⟩,⟨⟨⟨Z35,Z3979,Z35,Z35⟩,⟨Z883,Z4948,Z883,Z883⟩,⟨Z1847,Z5980,Z1847,Z1847⟩,⟨(R Z2679 u124 124),(R (R Z6782 u16 16) u80 80),(R Z2679 u124 124),(R Z2679 u124 124)⟩⟩,⟨⟨Z183,Z4247,Z183,Z183⟩,⟨Z1042,(R Z5118 u102 102),Z1042,Z1042⟩,⟨(R u109 Z2128 109),Z6154,(R u109 Z2128 109),(R u109 Z2128 109)⟩,⟨(R u106 Z2978 106),(R (R Z7038 u16 16) u80 80),(R u106 Z2978 106),(R u106 Z2978 106)⟩⟩,⟨⟨Z354,(R Z4539 u96 96),Z354,Z354⟩,⟨(R Z1304 u91 91),(R Z5316 u96 96),(R Z1304 u91 91),(R Z1304 u91 91)⟩,⟨(R u45 Z2299 45),Z6364,(R u45 Z2299 45),(R u45 Z2299 45)⟩,⟨Z3382,(R (R Z7434 u16 16) u80 80),Z3382,Z3382⟩⟩,⟨⟨Z568,(R Z4788 u96 96),Z568,Z568⟩,⟨Z1500,Z5547,Z1500,Z1500⟩,⟨(R u113 Z2508 113),Z6580,(R u113 Z2508 113),(R u113 Z2508 113)⟩,⟨Z3651,Z7618,Z3651,Z3651⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z4035,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z933,Z4986,Z933,Z933⟩,⟨(R u104 Z1863 104),Z6020,(R u104 Z1863 104),(R u104 Z1863 104)⟩,⟨Z2757,Z6808,Z2757,Z2757⟩⟩,⟨⟨(R u65 Z233 65),Z4317,(R u65 Z233 65),(R u65 Z233 65)⟩,⟨(R Z1143 u88 88),(R Z5161 u102 102),(R Z1143 u88 88),(R Z1143 u88 88)⟩,⟨(R u106 Z2184 106),Z6210,(R u106 Z2184 106),(R u106 Z2184 106)⟩,⟨(R u60 Z3072 60),(R Z7127 u64 64),(R u60 Z3072 60),(R u60 Z3072 60)⟩⟩,⟨⟨Z455,(R Z4607 u102 102),Z455,Z455⟩,⟨Z1357,Z5377,Z1357,Z1357⟩,⟨(R u109 Z2325 109),Z6414,(R u109 Z2325 109),(R u109 Z2325 109)⟩,⟨Z3463,(R (R (R Z7452 u16 16) u64 64) u80 80),Z3463,Z3463⟩⟩,⟨⟨Z601,(R Z4815 u96 96),Z601,Z601⟩,⟨(R u93 Z1536 93),(R Z5621 u102 102),(R u93 Z1536 93),(R u93 Z1536 93)⟩,⟨(R u49 Z2525 49),(R Z6648 u59 59),(R u49 Z2525 49),(R u49 Z2525 49)⟩,⟨Z3741,(R Z7740 u64 64),Z3741,Z3741⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z4103,(R u1 Z104 1),(R u1 Z104 1)⟩,⟨Z992,Z5047,Z992,Z992⟩,⟨(R Z1950 u40 40),Z6066,(R Z1950 u40 40),(R Z1950 u40 40)⟩,⟨(R u103 Z2816 103),Z6853,(R u103 Z2816 103),(R u103 Z2816 103)⟩⟩,⟨⟨Z285,(R Z4377 u96 96),Z285,Z285⟩,⟨(R Z1197 u88 88),Z5217,(R Z1197 u88 88),(R Z1197 u88 88)⟩,⟨Z2229,Z6280,Z2229,Z2229⟩,⟨Z3208,(R (R Z7196 u16 16) u80 80),Z3208,Z3208⟩⟩,⟨⟨Z499,Z4735,Z499,Z499⟩,⟨Z1425,(R Z5434 u102 102),Z1425,Z1425⟩,⟨Z2382,Z6498,Z2382,Z2382⟩,⟨Z3525,(R (R Z7480 u16 16) u80 80),Z3525,Z3525⟩⟩,⟨⟨(R u109 (R u93 Z663 93) 109),(R Z4857 u96 96),(R u109 (R u93 Z663 93) 109),(R u109 (R u93 Z663 93) 109)⟩,⟨(R Z1736 u42 42),(R Z5738 u96 96),(R Z1736 u42 42),(R Z1736 u42 42)⟩,⟨(R u113 Z2558 113),Z6692,(R u113 Z2558 113),(R u113 Z2558 113)⟩,⟨Z3813,(R Z7790 u64 64),Z3813,Z3813⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3879,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R Z772 u80 80),Z4921,(R Z772 u80 80),(R Z772 u80 80)⟩,⟨Z1820,Z5858,Z1820,Z1820⟩,⟨(R u60 Z2645 60),Z6750,(R u60 Z2645 60),(R u60 Z2645 60)⟩⟩,⟨⟨Z166,Z4171,Z166,Z166⟩,⟨Z1023,Z5097,Z1023,Z1023⟩,⟨(R u104 Z2073 104),Z6120,(R u104 Z2073 104),(R u104 Z2073 104)⟩,⟨(R u104 Z2878 104),(R (R Z6935 u16 16) u80 80),(R u104 Z2878 104),(R u104 Z2878 104)⟩⟩,⟨⟨Z334,Z4452,Z334,Z334⟩,⟨(R u24 Z1219 24),Z5273,(R u24 Z1219 24),(R u24 Z1219 24)⟩,⟨(R u106 Z2269 106),(R (R Z6332 u16 16) u80 80),(R u106 Z2269 106),(R u106 Z2269 106)⟩,⟨Z3325,(R (R Z7406 u16 16) u80 80),Z3325,Z3325⟩⟩,⟨⟨Z545,Z4768,Z545,Z545⟩,⟨(R u93 Z1488 93),Z5504,(R u93 Z1488 93),(R u93 Z1488 93)⟩,⟨(R u104 Z2469 104),Z6552,(R u104 Z2469 104),(R u104 Z2469 104)⟩,⟨Z3619,(R Z7587 u64 64),Z3619,Z3619⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3990,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z907,Z4961,Z907,Z907⟩,⟨(R u104 Z1851 104),Z5992,(R u104 Z1851 104),(R u104 Z1851 104)⟩,⟨(R u49 Z2688 49),(R (R Z6787 u16 16) u80 80),(R u49 Z2688 49),(R u49 Z2688 49)⟩⟩,⟨⟨Z187,(R Z4272 u96 96),Z187,Z187⟩,⟨(R u93 Z1076 93),(R (R Z5139 u96 96) u102 102),(R u93 Z1076 93),(R u93 Z1076 93)⟩,⟨(R u106 Z2170 106),(R Z6166 u64 64),(R u106 Z2170 106),(R u106 Z2170 106)⟩,⟨(R u106 Z2991 106),(R (R Z7068 u16 16) u80 80),(R u106 Z2991 106),(R u106 Z2991 106)⟩⟩,⟨⟨Z380,Z4568,Z380,Z380⟩,⟨Z1323,Z5323,Z1323,Z1323⟩,⟨(R u109 Z2313 109),Z6376,(R u109 Z2313 109),(R u109 Z2313 109)⟩,⟨Z3412,(R (R Z7439 u16 16) u80 80),Z3412,Z3412⟩⟩,⟨⟨Z575,Z4794,Z575,Z575⟩,⟨(R u29 Z1504 29),(R Z5557 u102 102),(R u29 Z1504 29),(R u29 Z1504 29)⟩,⟨(R u113 Z2512 113),Z6588,(R u113 Z2512 113),(R u113 Z2512 113)⟩,⟨Z3677,(R Z7696 u64 64),Z3677,Z3677⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z4052,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z959,(R Z5006 u96 96),Z959,Z959⟩,⟨(R u109 (R u103 Z1911 103) 109),(R Z6028 u64 64),(R u109 (R u103 Z1911 103) 109),(R u109 (R u103 Z1911 103) 109)⟩,⟨Z2775,Z6815,Z2775,Z2775⟩⟩,⟨⟨Z256,Z4332,Z256,Z256⟩,⟨(R Z1147 u88 88),Z5181,(R Z1147 u88 88),(R Z1147 u88 88)⟩,⟨(R u106 Z2188 106),(R Z6228 u59 59),(R u106 Z2188 106),(R u106 Z2188 106)⟩,⟨(R u109 (R u93 Z3150 93) 109),Z7138,(R u109 (R u93 Z3150 93) 109),(R u109 (R u93 Z3150 93) 109)⟩⟩,⟨⟨Z471,Z4676,Z471,Z471⟩,⟨(R (R u27 Z1381 27) u31 31),(R Z5388 u102 102),(R (R u27 Z1381 27) u31 31),(R (R u27 Z1381 27) u31 31)⟩,⟨(R u45 Z2331 45),Z6426,(R u45 Z2331 45),(R u45 Z2331 45)⟩,⟨Z3489,(R (R Z7458 u16 16) u80 80),Z3489,Z3489⟩⟩,⟨⟨Z611,Z4821,Z611,Z611⟩,⟨Z1659,Z5643,Z1659,Z1659⟩,⟨(R u49 Z2530 49),Z6660,(R u49 Z2530 49),(R u49 Z2530 49)⟩,⟨Z3760,Z7754,Z3760,Z3760⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z4116,(R u65 Z118 65),(R u65 Z118 65)⟩,⟨(R u24 Z996 24),Z5059,(R u24 Z996 24),(R u24 Z996 24)⟩,⟨(R u104 (R u103 Z2008 103) 104),Z6078,(R u104 (R u103 Z2008 103) 104),(R u104 (R u103 Z2008 103) 104)⟩,⟨(R u103 Z2823 103),Z6864,(R u103 Z2823 103),(R u103 Z2823 103)⟩⟩,⟨⟨(R Z295 u102 102),(R Z4386 u102 102),(R Z295 u102 102),(R Z295 u102 102)⟩,⟨(R u24 Z1203 24),(R Z5224 u96 96),(R u24 Z1203 24),(R u24 Z1203 24)⟩,⟨Z2235,(R (R Z6296 u16 16) u80 80),Z2235,Z2235⟩,⟨(R (R u63 (R (R (R Z3234 u31 31) u59 59) u61 61) 63) u64 64),(R (R (R Z7201 u16 16) u64 64) u80 80),(R (R u63 (R (R (R Z3234 u31 31) u59 59) u61 61) 63) u64 64),(R (R u63 (R (R (R Z3234 u31 31) u59 59) u61 61) 63) u64 64)⟩⟩,⟨⟨(R u106 Z503 106),(R Z4740 u96 96),(R u106 Z503 106),(R u106 Z503 106)⟩,⟨(R u60 Z1432 60),(R Z5454 u96 96),(R u60 Z1432 60),(R u60 Z1432 60)⟩,⟨(R u63 (R u45 Z2394 45) 63),Z6512,(R u63 (R u45 Z2394 45) 63),(R u63 (R u45 Z2394 45) 63)⟩,⟨Z3550,(R (R (R Z7485 u16 16) u64 64) u80 80),Z3550,Z3550⟩⟩,⟨⟨(R Z693 u16 16),Z4864,(R Z693 u16 16),(R Z693 u16 16)⟩,⟨(R u106 Z1758 106),(R Z5745 u96 96),(R u106 Z1758 106),(R u106 Z1758 106)⟩,⟨(R u49 Z2579 49),(R Z6704 u59 59),(R u49 Z2579 49),(R u49 Z2579 49)⟩,⟨Z3820,(R Z7821 u59 59),Z3820,Z3820⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3883,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R u49 (R u1 Z840 1) 49),(R Z4926 u96 96),(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨Z1827,Z5956,Z1827,Z1827⟩,⟨Z2661,Z6760,Z2661,Z2661⟩⟩,⟨⟨Z174,Z4195,Z174,Z174⟩,⟨Z1030,(R Z5104 u96 96),Z1030,Z1030⟩,⟨(R u104 (R Z2082 u102 102) 104),Z6132,(R u104 (R Z2082 u102 102) 104),(R u104 (R Z2082 u102 102) 104)⟩,⟨(R u49 Z2901 49),(R (R Z6940 u16 16) u80 80),(R u49 Z2901 49),(R u49 Z2901 49)⟩⟩,⟨⟨(R u103 Z341 103),(R (R Z4517 u96 96) u102 102),(R u103 Z341 103),(R u103 Z341 103)⟩,⟨(R u24 Z1223 24),(R Z5283 u102 102),(R u24 Z1223 24),(R u24 Z1223 24)⟩,⟨Z2277,(R (R (R Z6342 u16 16) u59 59) u80 80),Z2277,Z2277⟩,⟨Z3339,(R (R Z7412 u16 16) u80 80),Z3339,Z3339⟩⟩,⟨⟨(R Z559 u91 91),(R Z4773 u96 96),(R Z559 u91 91),(R Z559 u91 91)⟩,⟨(R u93 Z1492 93),Z5517,(R u93 Z1492 93),(R u93 Z1492 93)⟩,⟨(R Z2484 u80 80),Z6560,(R Z2484 u80 80),(R Z2484 u80 80)⟩,⟨Z3635,Z7593,Z3635,Z3635⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),(R Z4008 u96 96),(R u1 Z43 1),(R u1 Z43 1)⟩,⟨Z922,(R Z4968 u96 96),Z922,Z922⟩,⟨(R u104 Z1855 104),Z6004,(R u104 Z1855 104),(R u104 Z1855 104)⟩,⟨Z2734,(R (R (R Z6792 u16 16) u64 64) u80 80),Z2734,Z2734⟩⟩,⟨⟨Z191,Z4294,Z191,Z191⟩,⟨Z1095,(R Z5146 u96 96),Z1095,Z1095⟩,⟨(R u106 Z2175 106),Z6178,(R u106 Z2175 106),(R u106 Z2175 106)⟩,⟨(R (R (R Z3047 u91 91) u124 124) u127 127),(R (R Z7073 u16 16) u80 80),(R (R (R Z3047 u91 91) u124 124) u127 127),(R (R (R Z3047 u91 91) u124 124) u127 127)⟩⟩,⟨⟨(R (R Z400 u80 80) u88 88),Z4576,(R (R Z400 u80 80) u88 88),(R (R Z400 u80 80) u88 88)⟩,⟨Z1330,Z5335,Z1330,Z1330⟩,⟨(R u109 Z2317 109),Z6386,(R u109 Z2317 109),(R u109 Z2317 109)⟩,⟨Z3451,(R (R (R Z7443 u16 16) u64 64) u80 80),Z3451,Z3451⟩⟩,⟨⟨Z585,Z4800,Z585,Z585⟩,⟨(R u29 Z1508 29),(R Z5602 u96 96),(R u29 Z1508 29),(R u29 Z1508 29)⟩,⟨(R u113 Z2516 113),(R Z6596 u59 59),(R u113 Z2516 113),(R u113 Z2516 113)⟩,⟨Z3719,(R Z7717 u64 64),Z3719,Z3719⟩⟩⟩,⟨⟨⟨(R u1 Z90 1),Z4072,(R u1 Z90 1),(R u1 Z90 1)⟩,⟨(R Z983 u91 91),(R Z5012 u102 102),(R Z983 u91 91),(R Z983 u91 91)⟩,⟨Z1941,(R (R Z6042 u16 16) u80 80),Z1941,Z1941⟩,⟨(R Z2783 u102 102),Z6841,(R Z2783 u102 102),(R Z2783 u102 102)⟩⟩,⟨⟨Z265,Z4347,Z265,Z265⟩,⟨(R u24 Z1155 24),Z5193,(R u24 Z1155 24),(R u24 Z1155 24)⟩,⟨Z2211,Z6254,Z2211,Z2211⟩,⟨(R (R Z3180 u61 61) u64 64),(R Z7166 u64 64),(R (R Z3180 u61 61) u64 64),(R (R Z3180 u61 61) u64 64)⟩⟩,⟨⟨Z488,Z4695,Z488,Z488⟩,⟨(R u27 Z1414 27),Z5413,(R u27 Z1414 27),(R u27 Z1414 27)⟩,⟨(R u45 Z2338 45),Z6434,(R u45 Z2338 45),(R u45 Z2338 45)⟩,⟨Z3496,(R (R Z7469 u16 16) u80 80),Z3496,Z3496⟩⟩,⟨⟨Z615,Z4828,Z615,Z615⟩,⟨(R u49 (R u1 Z1679 1) 49),(R Z5711 u96 96),(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u113 Z2550 113),(R Z6668 u59 59),(R u113 Z2550 113),(R u113 Z2550 113)⟩,⟨Z3765,Z7776,Z3765,Z3765⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z4132,(R u65 Z128 65),(R u65 Z128 65)⟩,⟨(R u24 Z1001 24),Z5068,(R u24 Z1001 24),(R u24 Z1001 24)⟩,⟨(R u104 (R u103 Z2013 103) 104),Z6086,(R u104 (R u103 Z2013 103) 104),(R u104 (R u103 Z2013 103) 104)⟩,⟨Z2840,(R Z6873 u64 64),Z2840,Z2840⟩⟩,⟨⟨(R Z299 u102 102),Z4403,(R Z299 u102 102),(R Z299 u102 102)⟩,⟨(R u24 Z1207 24),Z5237,(R u24 Z1207 24),(R u24 Z1207 24)⟩,⟨Z2239,(R (R Z6308 u16 16) u80 80),Z2239,Z2239⟩,⟨(R (R Z3311 u124 124) u127 127),(R (R Z7296 u16 16) u80 80),(R (R Z3311 u124 124) u127 127),(R (R Z3311 u124 124) u127 127)⟩⟩,⟨⟨Z512,Z4747,Z512,Z512⟩,⟨(R (R (R Z1462 u91 91) u96 96) u124 124),(R Z5460 u96 96),(R (R (R Z1462 u91 91) u96 96) u124 124),(R (R (R Z1462 u91 91) u96 96) u124 124)⟩,⟨(R u109 (R u103 Z2410 103) 109),Z6524,(R u109 (R u103 Z2410 103) 109),(R u109 (R u103 Z2410 103) 109)⟩,⟨Z3574,Z7492,Z3574,Z3574⟩⟩,⟨⟨Z714,(R Z4874 u102 102),Z714,Z714⟩,⟨(R Z1787 u39 39),(R Z5759 u102 102),(R Z1787 u39 39),(R Z1787 u39 39)⟩,⟨(R u113 Z2602 113),Z6726,(R u113 Z2602 113),(R u113 Z2602 113)⟩,⟨Z3825,(R Z7830 u59 59),Z3825,Z3825⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),(R Z3938 u102 102),(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R u113 (R u65 Z866 65) 113),Z4935,(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨Z1834,(R (R Z5970 u16 16) u80 80),Z1834,Z1834⟩,⟨(R Z2675 u124 124),Z6772,(R Z2675 u124 124),(R Z2675 u124 124)⟩⟩,⟨⟨Z178,(R Z4220 u102 102),Z178,Z178⟩,⟨(R Z1037 u88 88),Z5111,(R Z1037 u88 88),(R Z1037 u88 88)⟩,⟨(R u109 (R u106 Z2115 106) 109),Z6144,(R u109 (R u106 Z2115 106) 109),(R u109 (R u106 Z2115 106) 109)⟩,⟨Z2942,(R (R (R Z6945 u16 16) u64 64) u80 80),Z2942,Z2942⟩⟩,⟨⟨(R u103 Z345 103),(R Z4534 u96 96),(R u103 Z345 103),(R u103 Z345 103)⟩,⟨(R u29 (R u27 Z1267 27) 29),Z5305,(R u29 (R u27 Z1267 27) 29),(R u29 (R u27 Z1267 27) 29)⟩,⟨Z2286,(R (R (R Z6348 u16 16) u64 64) u80 80),Z2286,Z2286⟩,⟨Z3357,(R (R Z7417 u16 16) u80 80),Z3357,Z3357⟩⟩,⟨⟨(R Z563 u91 91),Z4780,(R Z563 u91 91),(R Z563 u91 91)⟩,⟨(R u93 Z1496 93),(R Z5536 u96 96),(R u93 Z1496 93),(R u93 Z1496 93)⟩,⟨(R u49 Z2498 49),(R Z6568 u64 64),(R u49 Z2498 49),(R u49 Z2498 49)⟩,⟨Z3642,Z7600,Z3642,Z3642⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),(R Z4016 u102 102),(R u65 Z63 65),(R u65 Z63 65)⟩,⟨Z927,Z4975,Z927,Z927⟩,⟨Z1859,Z6012,Z1859,Z1859⟩,⟨Z2750,Z6801,Z2750,Z2750⟩⟩,⟨⟨(R u1 Z195 1),Z4313,(R u1 Z195 1),(R u1 Z195 1)⟩,⟨(R u24 Z1111 24),Z5153,(R u24 Z1111 24),(R u24 Z1111 24)⟩,⟨(R u106 Z2179 106),Z6196,(R u106 Z2179 106),(R u106 Z2179 106)⟩,⟨(R (R Z3051 u91 91) u127 127),(R (R Z7078 u16 16) u80 80),(R (R Z3051 u91 91) u127 127),(R (R Z3051 u91 91) u127 127)⟩⟩,⟨⟨(R u65 Z434 65),(R Z4600 u102 102),(R u65 Z434 65),(R u65 Z434 65)⟩,⟨Z1353,(R Z5368 u96 96),Z1353,Z1353⟩,⟨(R u109 Z2321 109),Z6406,(R u109 Z2321 109),(R u109 Z2321 109)⟩,⟨Z3456,(R (R Z7448 u16 16) u80 80),Z3456,Z3456⟩⟩,⟨⟨Z594,Z4808,Z594,Z594⟩,⟨(R u93 Z1532 93),Z5612,(R u93 Z1532 93),(R u93 Z1532 93)⟩,⟨(R u113 Z2521 113),Z6636,(R u113 Z2521 113),(R u113 Z2521 113)⟩,⟨Z3733,(R Z7730 u59 59),Z3733,Z3733⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z4084,(R u1 Z100 1),(R u1 Z100 1)⟩,⟨(R Z988 u91 91),(R Z5025 u102 102),(R Z988 u91 91),(R Z988 u91 91)⟩,⟨(R Z1946 u40 40),Z6058,(R Z1946 u40 40),(R Z1946 u40 40)⟩,⟨Z2787,Z6849,Z2787,Z2787⟩⟩,⟨⟨Z275,Z4354,Z275,Z275⟩,⟨Z1192,Z5209,Z1192,Z1192⟩,⟨Z2221,Z6266,Z2221,Z2221⟩,⟨Z3195,(R (R Z7191 u16 16) u80 80),Z3195,Z3195⟩⟩,⟨⟨(R u106 Z495 106),Z4704,(R u106 Z495 106),(R u106 Z495 106)⟩,⟨(R u27 Z1419 27),Z5426,(R u27 Z1419 27),(R u27 Z1419 27)⟩,⟨(R u109 Z2359 109),(R Z6444 u59 59),(R u109 Z2359 109),(R u109 Z2359 109)⟩,⟨Z3503,(R (R Z7474 u16 16) u80 80),Z3503,Z3503⟩⟩,⟨⟨(R u45 (R u29 Z628 29) 45),(R Z4849 u96 96),(R u45 (R u29 Z628 29) 45),(R u45 (R u29 Z628 29) 45)⟩,⟨(R u113 (R u65 Z1705 65) 113),(R (R Z5719 u96 96) u102 102),(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u113 Z2554 113),Z6676,(R u113 Z2554 113),(R u113 Z2554 113)⟩,⟨Z3799,(R Z7781 u64 64),Z3799,Z3799⟩⟩⟩,⟨⟨⟨Z141,(R Z4147 u96 96),Z141,Z141⟩,⟨Z1005,Z5083,Z1005,Z1005⟩,⟨(R u103 Z2022 103),(R Z6098 u64 64),(R u103 Z2022 103),(R u103 Z2022 103)⟩,⟨(R u24 Z2853 24),Z6878,(R u24 Z2853 24),(R u24 Z2853 24)⟩⟩,⟨⟨(R Z323 u39 39),Z4415,(R Z323 u39 39),(R Z323 u39 39)⟩,⟨(R u24 Z1211 24),(R Z5258 u96 96),(R u24 Z1211 24),(R u24 Z1211 24)⟩,⟨(R u60 Z2248 60),(R (R Z6313 u16 16) u80 80),(R u60 Z2248 60),(R u60 Z2248 60)⟩,⟨(R (R (R Z3315 u96 96) u124 124) u127 127),(R (R (R Z7305 u16 16) u59 59) u80 80),(R (R (R Z3315 u96 96) u124 124) u127 127),(R (R (R Z3315 u96 96) u124 124) u127 127)⟩⟩,⟨⟨(R u27 Z522 27),Z4753,(R u27 Z522 27),(R u27 Z522 27)⟩,⟨(R u29 Z1471 29),Z5469,(R u29 Z1471 29),(R u29 Z1471 29)⟩,⟨(R u109 (R u103 Z2423 103) 109),Z6534,(R u109 (R u103 Z2423 103) 109),(R u109 (R u103 Z2423 103) 109)⟩,⟨Z3593,Z7532,Z3593,Z3593⟩⟩,⟨⟨(R Z721 u80 80),Z4904,(R Z721 u80 80),(R Z721 u80 80)⟩,⟨(R u103 Z1796 103),Z5781,(R u103 Z1796 103),(R u103 Z1796 103)⟩,⟨(R u113 Z2612 113),Z6734,(R u113 Z2612 113),(R u113 Z2612 113)⟩,⟨Z3861,(R Z7836 u64 64),Z3861,Z3861⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z3875,(R u1 Z8 1),(R u1 Z8 1)⟩,⟨(R (R Z748 u16 16) u31 31),(R Z4912 u102 102),(R (R Z748 u16 16) u31 31),(R (R Z748 u16 16) u31 31)⟩,⟨(R u103 Z1810 103),(R Z5809 u102 102),(R u103 Z1810 103),(R u103 Z1810 103)⟩,⟨(R u113 Z2617 113),Z6745,(R u113 Z2617 113),(R u113 Z2617 113)⟩⟩,⟨⟨Z163,(R Z4156 u102 102),Z163,Z163⟩,⟨Z1017,Z5092,Z1017,Z1017⟩,⟨(R u104 (R u103 Z2064 103) 104),(R (R Z6112 u16 16) u80 80),(R u104 (R u103 Z2064 103) 104),(R u104 (R u103 Z2064 103) 104)⟩,⟨(R u104 Z2872 104),(R (R Z6917 u16 16) u80 80),(R u104 Z2872 104),(R u104 Z2872 104)⟩⟩,⟨⟨Z331,(R Z4436 u102 102),Z331,Z331⟩,⟨(R u24 Z1216 24),(R Z5266 u96 96),(R u24 Z1216 24),(R u24 Z1216 24)⟩,⟨(R u60 Z2261 60),(R (R Z6326 u16 16) u80 80),(R u60 Z2261 60),(R u60 Z2261 60)⟩,⟨Z3320,(R (R Z7402 u16 16) u80 80),Z3320,Z3320⟩⟩,⟨⟨Z539,(R Z4759 u102 102),Z539,Z539⟩,⟨(R u93 Z1485 93),Z5494,(R u93 Z1485 93),(R u93 Z1485 93)⟩,⟨(R (R (R Z2460 u16 16) u40 40) u64 64),Z6546,(R (R (R Z2460 u16 16) u40 40) u64 64),(R (R (R Z2460 u16 16) u40 40) u64 64)⟩,⟨Z3615,(R Z7551 u64 64),Z3615,Z3615⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3980,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z904,Z4952,Z904,Z904⟩,⟨Z1848,Z5986,Z1848,Z1848⟩,⟨(R Z2680 u124 124),(R (R Z6783 u16 16) u80 80),(R Z2680 u124 124),(R Z2680 u124 124)⟩⟩,⟨⟨Z184,Z4254,Z184,Z184⟩,⟨(R u29 Z1044 29),Z5122,(R u29 Z1044 29),(R u29 Z1044 29)⟩,⟨(R u106 Z2164 106),Z6156,(R u106 Z2164 106),(R u106 Z2164 106)⟩,⟨(R u106 Z2982 106),(R (R Z7053 u16 16) u80 80),(R u106 Z2982 106),(R u106 Z2982 106)⟩⟩,⟨⟨(R u24 Z356 24),(R Z4547 u96 96),(R u24 Z356 24),(R u24 Z356 24)⟩,⟨Z1307,Z5317,Z1307,Z1307⟩,⟨(R u45 Z2303 45),Z6366,(R u45 Z2303 45),(R u45 Z2303 45)⟩,⟨Z3384,(R (R Z7435 u16 16) u80 80),Z3384,Z3384⟩⟩,⟨⟨Z569,Z4789,Z569,Z569⟩,⟨(R u29 Z1501 29),Z5549,(R u29 Z1501 29),(R u29 Z1501 29)⟩,⟨(R u113 Z2509 113),Z6582,(R u113 Z2509 113),(R u113 Z2509 113)⟩,⟨Z3671,(R Z7622 u64 64),Z3671,Z3671⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z4036,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z934,Z4987,Z934,Z934⟩,⟨Z1864,(R Z6022 u59 59),Z1864,Z1864⟩,⟨Z2764,Z6809,Z2764,Z2764⟩⟩,⟨⟨Z244,Z4319,Z244,Z244⟩,⟨(R Z1144 u88 88),(R Z5163 u102 102),(R Z1144 u88 88),(R Z1144 u88 88)⟩,⟨(R u106 Z2185 106),Z6212,(R u106 Z2185 106),(R u106 Z2185 106)⟩,⟨(R (R u60 (R Z3074 u59 59) 60) u64 64),Z7128,(R (R u60 (R Z3074 u59 59) 60) u64 64),(R (R u60 (R Z3074 u59 59) 60) u64 64)⟩⟩,⟨⟨Z459,(R Z4615 u102 102),Z459,Z459⟩,⟨Z1358,Z5378,Z1358,Z1358⟩,⟨(R u109 Z2326 109),Z6416,(R u109 Z2326 109),(R u109 Z2326 109)⟩,⟨Z3465,(R (R Z7454 u16 16) u80 80),Z3465,Z3465⟩⟩,⟨⟨Z605,Z4816,Z605,Z605⟩,⟨(R u93 Z1593 93),(R Z5623 u102 102),(R u93 Z1593 93),(R u93 Z1593 93)⟩,⟨(R u49 Z2526 49),Z6654,(R u49 Z2526 49),(R u49 Z2526 49)⟩,⟨Z3756,Z7748,Z3756,Z3756⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z4104,(R u65 Z115 65),(R u65 Z115 65)⟩,⟨Z993,Z5049,Z993,Z993⟩,⟨(R u104 (R u103 Z2004 103) 104),Z6068,(R u104 (R u103 Z2004 103) 104),(R u104 (R u103 Z2004 103) 104)⟩,⟨Z2817,(R Z6854 u59 59),Z2817,Z2817⟩⟩,⟨⟨Z287,(R Z4379 u96 96),Z287,Z287⟩,⟨(R Z1198 u88 88),Z5218,(R Z1198 u88 88),(R Z1198 u88 88)⟩,⟨Z2230,Z6284,Z2230,Z2230⟩,⟨Z3209,(R (R Z7197 u16 16) u80 80),Z3209,Z3209⟩⟩,⟨⟨(R u106 Z500 106),Z4736,(R u106 Z500 106),(R u106 Z500 106)⟩,⟨(R u60 Z1426 60),Z5438,(R u60 Z1426 60),(R u60 Z1426 60)⟩,⟨(R u45 Z2383 45),Z6500,(R u45 Z2383 45),(R u45 Z2383 45)⟩,⟨Z3545,(R (R (R Z7481 u16 16) u59 59) u80 80),Z3545,Z3545⟩⟩,⟨⟨(R u109 (R u93 Z664 93) 109),(R Z4859 u102 102),(R u109 (R u93 Z664 93) 109),(R u109 (R u93 Z664 93) 109)⟩,⟨(R Z1737 u42 42),(R Z5739 u96 96),(R Z1737 u42 42),(R Z1737 u42 42)⟩,⟨Z2575,(R Z6696 u59 59),Z2575,Z2575⟩,⟨Z3816,(R Z7793 u64 64),Z3816,Z3816⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3880,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R Z773 u80 80),Z4922,(R Z773 u80 80),(R Z773 u80 80)⟩,⟨Z1821,Z5864,Z1821,Z1821⟩,⟨(R u60 Z2646 60),Z6751,(R u60 Z2646 60),(R u60 Z2646 60)⟩⟩,⟨⟨Z167,Z4172,Z167,Z167⟩,⟨Z1024,Z5098,Z1024,Z1024⟩,⟨(R u104 Z2074 104),Z6126,(R u104 Z2074 104),(R u104 Z2074 104)⟩,⟨(R u104 Z2880 104),(R (R Z6936 u16 16) u80 80),(R u104 Z2880 104),(R u104 Z2880 104)⟩⟩,⟨⟨(R u103 Z335 103),Z4463,(R u103 Z335 103),(R u103 Z335 103)⟩,⟨(R u24 Z1220 24),Z5275,(R u24 Z1220 24),(R u24 Z1220 24)⟩,⟨(R u106 Z2270 106),(R (R Z6334 u16 16) u80 80),(R u106 Z2270 106),(R u106 Z2270 106)⟩,⟨Z3328,(R (R Z7408 u16 16) u80 80),Z3328,Z3328⟩⟩,⟨⟨Z547,Z4769,Z547,Z547⟩,⟨(R u93 Z1489 93),(R Z5510 u96 96),(R u93 Z1489 93),(R u93 Z1489 93)⟩,⟨(R u104 Z2472 104),Z6554,(R u104 Z2472 104),(R u104 Z2472 104)⟩,⟨Z3620,Z7588,Z3620,Z3620⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3992,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨Z908,Z4962,Z908,Z908⟩,⟨Z1852,Z5994,Z1852,Z1852⟩,⟨(R u113 Z2708 113),(R (R Z6788 u16 16) u80 80),(R u113 Z2708 113),(R u113 Z2708 113)⟩⟩,⟨⟨Z188,Z4276,Z188,Z188⟩,⟨(R u93 Z1077 93),(R Z5142 u96 96),(R u93 Z1077 93),(R u93 Z1077 93)⟩,⟨(R u106 Z2171 106),Z6170,(R u106 Z2171 106),(R u106 Z2171 106)⟩,⟨(R u106 Z2992 106),(R (R Z7069 u16 16) u80 80),(R u106 Z2992 106),(R u106 Z2992 106)⟩⟩,⟨⟨(R u104 Z383 104),Z4571,(R u104 Z383 104),(R u104 Z383 104)⟩,⟨Z1327,Z5325,Z1327,Z1327⟩,⟨(R u109 Z2314 109),Z6378,(R u109 Z2314 109),(R u109 Z2314 109)⟩,⟨Z3417,(R (R Z7440 u16 16) u80 80),Z3417,Z3417⟩⟩,⟨⟨Z579,Z4795,Z579,Z579⟩,⟨(R u29 Z1505 29),Z5577,(R u29 Z1505 29),(R u29 Z1505 29)⟩,⟨(R u113 Z2513 113),Z6590,(R u113 Z2513 113),(R u113 Z2513 113)⟩,⟨Z3679,(R Z7704 u64 64),Z3679,Z3679⟩⟩⟩,⟨⟨⟨Z87,Z4055,Z87,Z87⟩,⟨Z968,(R Z5007 u96 96),Z968,Z968⟩,⟨(R u109 (R u103 Z1912 103) 109),Z6030,(R u109 (R u103 Z1912 103) 109),(R u109 (R u103 Z1912 103) 109)⟩,⟨Z2778,(R Z6817 u64 64),Z2778,Z2778⟩⟩,⟨⟨Z261,(R Z4333 u102 102),Z261,Z261⟩,⟨Z1148,Z5183,Z1148,Z1148⟩,⟨Z2189,Z6238,Z2189,Z2189⟩,⟨(R u109 (R u93 Z3151 93) 109),(R Z7143 u59 59),(R u109 (R u93 Z3151 93) 109),(R u109 (R u93 Z3151 93) 109)⟩⟩,⟨⟨Z480,Z4679,Z480,Z480⟩,⟨(R (R (R u27 Z1382 27) u31 31) u59 59),Z5403,(R (R (R u27 Z1382 27) u31 31) u59 59),(R (R (R u27 Z1382 27) u31 31) u59 59)⟩,⟨(R u45 Z2332 45),Z6428,(R u45 Z2332 45),(R u45 Z2332 45)⟩,⟨Z3491,(R (R (R Z7459 u16 16) u59 59) u80 80),Z3491,Z3491⟩⟩,⟨⟨(R Z612 u80 80),Z4822,(R Z612 u80 80),(R Z612 u80 80)⟩,⟨(R u49 (R u1 Z1669 1) 49),Z5645,(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u49 Z2531 49),Z6662,(R u49 Z2531 49),(R u49 Z2531 49)⟩,⟨Z3762,(R Z7758 u64 64),Z3762,Z3762⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),Z4123,(R u65 Z125 65),(R u65 Z125 65)⟩,⟨Z997,(R Z5062 u96 96),Z997,Z997⟩,⟨(R u104 (R u103 Z2009 103) 104),Z6080,(R u104 (R u103 Z2009 103) 104),(R u104 (R u103 Z2009 103) 104)⟩,⟨(R u103 Z2829 103),Z6865,(R u103 Z2829 103),(R u103 Z2829 103)⟩⟩,⟨⟨(R Z296 u102 102),(R Z4387 u102 102),(R Z296 u102 102),(R Z296 u102 102)⟩,⟨(R u24 Z1204 24),(R Z5226 u102 102),(R u24 Z1204 24),(R u24 Z1204 24)⟩,⟨Z2236,(R (R Z6298 u16 16) u80 80),Z2236,Z2236⟩,⟨(R (R u63 (R (R Z3235 u31 31) u61 61) 63) u64 64),Z7254,(R (R u63 (R (R Z3235 u31 31) u61 61) 63) u64 64),(R (R u63 (R (R Z3235 u31 31) u61 61) 63) u64 64)⟩⟩,⟨⟨(R u106 Z504 106),Z4741,(R u106 Z504 106),(R u106 Z504 106)⟩,⟨(R u60 Z1433 60),(R (R Z5455 u96 96) u102 102),(R u60 Z1433 60),(R u60 Z1433 60)⟩,⟨(R u45 Z2395 45),Z6516,(R u45 Z2395 45),(R u45 Z2395 45)⟩,⟨Z3564,(R (R (R Z7486 u16 16) u59 59) u80 80),Z3564,Z3564⟩⟩,⟨⟨(R Z694 u16 16),Z4866,(R Z694 u16 16),(R Z694 u16 16)⟩,⟨(R Z1761 u102 102),(R Z5748 u96 96),(R Z1761 u102 102),(R Z1761 u102 102)⟩,⟨(R u49 Z2587 49),(R Z6708 u64 64),(R u49 Z2587 49),(R u49 Z2587 49)⟩,⟨Z3821,(R Z7822 u64 64),Z3821,Z3821⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3885,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R u49 (R u1 Z846 1) 49),(R Z4928 u102 102),(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨Z1828,Z5958,Z1828,Z1828⟩,⟨Z2667,(R (R Z6764 u16 16) u80 80),Z2667,Z2667⟩⟩,⟨⟨Z175,(R Z4211 u96 96),Z175,Z175⟩,⟨Z1031,Z5105,Z1031,Z1031⟩,⟨(R u45 Z2096 45),Z6134,(R u45 Z2096 45),(R u45 Z2096 45)⟩,⟨(R u113 Z2921 113),(R (R Z6941 u16 16) u80 80),(R u113 Z2921 113),(R u113 Z2921 113)⟩⟩,⟨⟨(R u103 Z342 103),(R (R Z4519 u96 96) u102 102),(R u103 Z342 103),(R u103 Z342 103)⟩,⟨(R u24 Z1224 24),Z5298,(R u24 Z1224 24),(R u24 Z1224 24)⟩,⟨(R u106 Z2279 106),(R (R (R Z6344 u16 16) u59 59) u80 80),(R u106 Z2279 106),(R u106 Z2279 106)⟩,⟨Z3351,(R (R Z7413 u16 16) u80 80),Z3351,Z3351⟩⟩,⟨⟨Z560,Z4774,Z560,Z560⟩,⟨(R u93 Z1493 93),Z5519,(R u93 Z1493 93),(R u93 Z1493 93)⟩,⟨(R u49 Z2490 49),(R Z6562 u59 59),(R u49 Z2490 49),(R u49 Z2490 49)⟩,⟨Z3637,(R Z7595 u59 59),Z3637,Z3637⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z4011,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z923,(R Z4970 u102 102),Z923,Z923⟩,⟨(R u104 Z1856 104),Z6006,(R u104 Z1856 104),(R u104 Z1856 104)⟩,⟨Z2742,Z6793,Z2742,Z2742⟩⟩,⟨⟨Z192,Z4295,Z192,Z192⟩,⟨(R u24 Z1096 24),(R Z5148 u102 102),(R u24 Z1096 24),(R u24 Z1096 24)⟩,⟨(R u106 Z2176 106),Z6184,(R u106 Z2176 106),(R u106 Z2176 106)⟩,⟨(R (R (R Z3048 u91 91) u124 124) u127 127),(R (R Z7075 u16 16) u80 80),(R (R (R Z3048 u91 91) u124 124) u127 127),(R (R (R Z3048 u91 91) u124 124) u127 127)⟩⟩,⟨⟨Z406,Z4583,Z406,Z406⟩,⟨Z1347,Z5336,Z1347,Z1347⟩,⟨(R u109 Z2318 109),Z6390,(R u109 Z2318 109),(R u109 Z2318 109)⟩,⟨Z3452,(R (R Z7444 u16 16) u80 80),Z3452,Z3452⟩⟩,⟨⟨(R Z588 u16 16),(R Z4802 u96 96),(R Z588 u16 16),(R Z588 u16 16)⟩,⟨(R u29 Z1509 29),(R Z5603 u96 96),(R u29 Z1509 29),(R u29 Z1509 29)⟩,⟨(R u113 Z2517 113),(R Z6600 u64 64),(R u113 Z2517 113),(R u113 Z2517 113)⟩,⟨Z3722,(R Z7721 u59 59),Z3722,Z3722⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),(R Z4079 u96 96),(R u1 Z91 1),(R u1 Z91 1)⟩,⟨(R Z984 u91 91),Z5016,(R Z984 u91 91),(R Z984 u91 91)⟩,⟨Z1943,Z6046,Z1943,Z1943⟩,⟨(R Z2784 u102 102),Z6842,(R Z2784 u102 102),(R Z2784 u102 102)⟩⟩,⟨⟨Z267,Z4350,Z267,Z267⟩,⟨(R u24 Z1158 24),(R Z5197 u96 96),(R u24 Z1158 24),(R u24 Z1158 24)⟩,⟨(R Z2212 u59 59),Z6256,(R Z2212 u59 59),(R Z2212 u59 59)⟩,⟨(R (R Z3181 u61 61) u64 64),(R (R Z7172 u59 59) u64 64),(R (R Z3181 u61 61) u64 64),(R (R Z3181 u61 61) u64 64)⟩⟩,⟨⟨(R u106 Z489 106),Z4696,(R u106 Z489 106),(R u106 Z489 106)⟩,⟨(R u27 Z1416 27),Z5418,(R u27 Z1416 27),(R u27 Z1416 27)⟩,⟨(R u45 Z2339 45),Z6436,(R u45 Z2339 45),(R u45 Z2339 45)⟩,⟨Z3498,(R (R Z7470 u16 16) u80 80),Z3498,Z3498⟩⟩,⟨⟨(R Z616 u80 80),(R Z4829 u102 102),(R Z616 u80 80),(R Z616 u80 80)⟩,⟨(R u113 (R u65 Z1695 65) 113),(R Z5712 u96 96),(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u113 Z2551 113),(R Z6670 u64 64),(R u113 Z2551 113),(R u113 Z2551 113)⟩,⟨Z3771,Z7777,Z3771,Z3771⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z4134,(R u65 Z129 65),(R u65 Z129 65)⟩,⟨(R u24 Z1002 24),Z5069,(R u24 Z1002 24),(R u24 Z1002 24)⟩,⟨(R u103 Z2015 103),Z6088,(R u103 Z2015 103),(R u103 Z2015 103)⟩,⟨Z2841,Z6874,Z2841,Z2841⟩⟩,⟨⟨Z300,Z4405,Z300,Z300⟩,⟨(R u24 Z1208 24),(R Z5238 u102 102),(R u24 Z1208 24),(R u24 Z1208 24)⟩,⟨Z2240,(R (R Z6309 u16 16) u80 80),Z2240,Z2240⟩,⟨(R (R (R Z3312 u96 96) u124 124) u127 127),(R (R Z7300 u16 16) u80 80),(R (R (R Z3312 u96 96) u124 124) u127 127),(R (R (R Z3312 u96 96) u124 124) u127 127)⟩⟩,⟨⟨(R u27 Z518 27),Z4749,(R u27 Z518 27),(R u27 Z518 27)⟩,⟨(R (R Z1463 u91 91) u124 124),(R Z5462 u96 96),(R (R Z1463 u91 91) u124 124),(R (R Z1463 u91 91) u124 124)⟩,⟨(R u109 Z2412 109),(R Z6528 u59 59),(R u109 Z2412 109),(R u109 Z2412 109)⟩,⟨Z3575,Z7496,Z3575,Z3575⟩⟩,⟨⟨(R Z718 u80 80),Z4894,(R Z718 u80 80),(R Z718 u80 80)⟩,⟨(R Z1788 u39 39),Z5774,(R Z1788 u39 39),(R Z1788 u39 39)⟩,⟨(R u113 Z2603 113),Z6731,(R u113 Z2603 113),(R u113 Z2603 113)⟩,⟨Z3830,(R (R Z7832 u59 59) u64 64),Z3830,Z3830⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),Z3954,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R u113 (R u65 Z872 65) 113),(R Z4941 u96 96),(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨Z1838,Z5974,Z1838,Z1838⟩,⟨(R Z2676 u124 124),Z6775,(R Z2676 u124 124),(R Z2676 u124 124)⟩⟩,⟨⟨Z179,Z4235,Z179,Z179⟩,⟨(R Z1038 u88 88),Z5113,(R Z1038 u88 88),(R Z1038 u88 88)⟩,⟨(R u109 (R u106 Z2116 106) 109),Z6146,(R u109 (R u106 Z2116 106) 109),(R u109 (R u106 Z2116 106) 109)⟩,⟨Z2946,Z6952,Z2946,Z2946⟩⟩,⟨⟨(R u103 Z346 103),(R Z4535 u96 96),(R u103 Z346 103),(R u103 Z346 103)⟩,⟨(R u93 Z1286 93),Z5308,(R u93 Z1286 93),(R u93 Z1286 93)⟩,⟨(R Z2293 u124 124),Z6350,(R Z2293 u124 124),(R Z2293 u124 124)⟩,⟨Z3359,(R (R Z7419 u16 16) u80 80),Z3359,Z3359⟩⟩,⟨⟨(R Z564 u91 91),Z4782,(R Z564 u91 91),(R Z564 u91 91)⟩,⟨(R u93 Z1497 93),(R Z5537 u96 96),(R u93 Z1497 93),(R u93 Z1497 93)⟩,⟨(R u49 Z2505 49),Z6574,(R u49 Z2505 49),(R u49 Z2505 49)⟩,⟨Z3644,(R Z7604 u64 64),Z3644,Z3644⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z4027,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨Z930,Z4977,Z930,Z930⟩,⟨Z1860,Z6014,Z1860,Z1860⟩,⟨Z2751,Z6802,Z2751,Z2751⟩⟩,⟨⟨(R u65 Z221 65),Z4314,(R u65 Z221 65),(R u65 Z221 65)⟩,⟨Z1114,Z5155,Z1114,Z1114⟩,⟨(R u106 Z2180 106),Z6198,(R u106 Z2180 106),(R u106 Z2180 106)⟩,⟨(R u60 Z3066 60),(R (R Z7079 u16 16) u80 80),(R u60 Z3066 60),(R u60 Z3066 60)⟩⟩,⟨⟨(R u65 Z440 65),(R Z4602 u102 102),(R u65 Z440 65),(R u65 Z440 65)⟩,⟨Z1354,(R Z5369 u96 96),Z1354,Z1354⟩,⟨(R u109 Z2322 109),Z6408,(R u109 Z2322 109),(R u109 Z2322 109)⟩,⟨Z3458,(R (R Z7449 u16 16) u80 80),Z3458,Z3458⟩⟩,⟨⟨Z595,Z4809,Z595,Z595⟩,⟨(R u93 Z1533 93),Z5613,(R u93 Z1533 93),(R u93 Z1533 93)⟩,⟨Z2522,Z6638,Z2522,Z2522⟩,⟨Z3735,(R (R Z7732 u59 59) u64 64),Z3735,Z3735⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),(R Z4087 u102 102),(R u1 Z101 1),(R u1 Z101 1)⟩,⟨Z989,(R Z5027 u102 102),Z989,Z989⟩,⟨(R Z1947 u40 40),Z6060,(R Z1947 u40 40),(R Z1947 u40 40)⟩,⟨(R u63 Z2796 63),Z6850,(R u63 Z2796 63),(R u63 Z2796 63)⟩⟩,⟨⟨Z276,Z4355,Z276,Z276⟩,⟨Z1193,(R Z5211 u96 96),Z1193,Z1193⟩,⟨Z2223,Z6268,Z2223,Z2223⟩,⟨Z3199,(R (R Z7192 u16 16) u80 80),Z3199,Z3199⟩⟩,⟨⟨Z496,Z4715,Z496,Z496⟩,⟨(R u60 (R u27 Z1420 27) 60),Z5427,(R u60 (R u27 Z1420 27) 60),(R u60 (R u27 Z1420 27) 60)⟩,⟨(R u109 (R u106 Z2361 106) 109),(R Z6448 u64 64),(R u109 (R u106 Z2361 106) 109),(R u109 (R u106 Z2361 106) 109)⟩,⟨Z3505,(R (R Z7475 u16 16) u80 80),Z3505,Z3505⟩⟩,⟨⟨(R u45 (R u29 Z634 29) 45),(R (R Z4850 u96 96) u102 102),(R u45 (R u29 Z634 29) 45),(R u45 (R u29 Z634 29) 45)⟩,⟨Z1712,(R (R Z5720 u96 96) u102 102),Z1712,Z1712⟩,⟨(R u113 Z2555 113),Z6678,(R u113 Z2555 113),(R u113 Z2555 113)⟩,⟨Z3800,Z7782,Z3800,Z3800⟩⟩⟩,⟨⟨⟨Z149,(R Z4148 u96 96),Z149,Z149⟩,⟨(R u24 Z1006 24),Z5084,(R u24 Z1006 24),(R u24 Z1006 24)⟩,⟨(R u103 Z2029 103),Z6102,(R u103 Z2029 103),(R u103 Z2029 103)⟩,⟨Z2867,(R Z6879 u59 59),Z2867,Z2867⟩⟩,⟨⟨(R Z325 u39 39),(R Z4427 u96 96),(R Z325 u39 39),(R Z325 u39 39)⟩,⟨(R u24 Z1212 24),(R (R Z5259 u96 96) u102 102),(R u24 Z1212 24),(R u24 Z1212 24)⟩,⟨(R u60 Z2250 60),(R (R Z6314 u16 16) u80 80),(R u60 Z2250 60),(R u60 Z2250 60)⟩,⟨(R (R Z3316 u96 96) u124 124),Z7323,(R (R Z3316 u96 96) u124 124),(R (R Z3316 u96 96) u124 124)⟩⟩,⟨⟨(R u27 Z524 27),Z4754,(R u27 Z524 27),(R u27 Z524 27)⟩,⟨(R u29 Z1477 29),Z5471,(R u29 Z1477 29),(R u29 Z1477 29)⟩,⟨Z2435,Z6536,Z2435,Z2435⟩,⟨Z3595,Z7535,Z3595,Z3595⟩⟩,⟨⟨Z722,Z4906,Z722,Z722⟩,⟨Z1799,Z5784,Z1799,Z1799⟩,⟨(R u113 Z2613 113),Z6735,(R u113 Z2613 113),(R u113 Z2613 113)⟩,⟨Z3866,(R Z7840 u59 59),Z3866,Z3866⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z18 1),Z3877,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z767,Z4916,Z767,Z767⟩,⟨Z1815,Z5853,Z1815,Z1815⟩,⟨Z2626,(R Z6746 u59 59),Z2626,Z2626⟩⟩,⟨⟨Z164,Z4167,Z164,Z164⟩,⟨Z1018,(R Z5093 u102 102),Z1018,Z1018⟩,⟨(R u104 (R u103 Z2065 103) 104),Z6114,(R u104 (R u103 Z2065 103) 104),(R u104 (R u103 Z2065 103) 104)⟩,⟨(R u104 Z2874 104),(R (R Z6932 u16 16) u80 80),(R u104 Z2874 104),(R u104 Z2874 104)⟩⟩,⟨⟨Z332,Z4449,Z332,Z332⟩,⟨(R u24 Z1217 24),(R Z5268 u102 102),(R u24 Z1217 24),(R u24 Z1217 24)⟩,⟨(R u60 Z2262 60),(R (R Z6328 u16 16) u80 80),(R u60 Z2262 60),(R u60 Z2262 60)⟩,⟨Z3321,(R (R Z7404 u16 16) u80 80),Z3321,Z3321⟩⟩,⟨⟨Z542,Z4763,Z542,Z542⟩,⟨(R u93 Z1486 93),Z5499,(R u93 Z1486 93),(R u93 Z1486 93)⟩,⟨(R (R (R Z2461 u16 16) u40 40) u64 64),Z6548,(R (R (R Z2461 u16 16) u40 40) u64 64),(R (R (R Z2461 u16 16) u40 40) u64 64)⟩,⟨Z3616,Z7552,Z3616,Z3616⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3983,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z905,(R Z4955 u96 96),Z905,Z905⟩,⟨(R u104 Z1849 104),Z5988,(R u104 Z1849 104),(R u104 Z1849 104)⟩,⟨Z2681,(R (R Z6784 u16 16) u80 80),Z2681,Z2681⟩⟩,⟨⟨Z185,Z4256,Z185,Z185⟩,⟨Z1065,Z5123,Z1065,Z1065⟩,⟨(R u106 Z2165 106),Z6158,(R u106 Z2165 106),(R u106 Z2165 106)⟩,⟨(R u106 Z2989 106),Z7058,(R u106 Z2989 106),(R u106 Z2989 106)⟩⟩,⟨⟨(R u24 Z359 24),(R Z4548 u96 96),(R u24 Z359 24),(R u24 Z359 24)⟩,⟨Z1321,(R Z5318 u102 102),Z1321,Z1321⟩,⟨(R u45 Z2305 45),Z6368,(R u45 Z2305 45),(R u45 Z2305 45)⟩,⟨Z3385,(R (R Z7437 u16 16) u80 80),Z3385,Z3385⟩⟩,⟨⟨Z573,(R Z4790 u102 102),Z573,Z573⟩,⟨(R u29 Z1502 29),(R Z5554 u102 102),(R u29 Z1502 29),(R u29 Z1502 29)⟩,⟨(R u113 Z2510 113),Z6584,(R u113 Z2510 113),(R u113 Z2510 113)⟩,⟨Z3672,Z7623,Z3672,Z3672⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z4043,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z936,(R Z5002 u96 96),Z936,Z936⟩,⟨Z1868,(R Z6024 u59 59),Z1868,Z1868⟩,⟨Z2769,Z6811,Z2769,Z2769⟩⟩,⟨⟨Z247,(R Z4327 u96 96),Z247,Z247⟩,⟨(R Z1145 u88 88),Z5178,(R Z1145 u88 88),(R Z1145 u88 88)⟩,⟨(R u106 Z2186 106),Z6216,(R u106 Z2186 106),(R u106 Z2186 106)⟩,⟨(R (R u60 Z3078 60) u64 64),Z7130,(R (R u60 Z3078 60) u64 64),(R (R u60 Z3078 60) u64 64)⟩⟩,⟨⟨Z460,(R Z4616 u102 102),Z460,Z460⟩,⟨Z1359,Z5380,Z1359,Z1359⟩,⟨(R u109 Z2328 109),Z6422,(R u109 Z2328 109),(R u109 Z2328 109)⟩,⟨Z3467,(R (R Z7455 u16 16) u80 80),Z3467,Z3467⟩⟩,⟨⟨Z606,(R Z4817 u102 102),Z606,Z606⟩,⟨(R (R (R Z1604 u91 91) u96 96) u127 127),Z5638,(R (R (R Z1604 u91 91) u96 96) u127 127),(R (R (R Z1604 u91 91) u96 96) u127 127)⟩,⟨(R u49 Z2528 49),Z6656,(R u49 Z2528 49),(R u49 Z2528 49)⟩,⟨Z3758,Z7749,Z3758,Z3758⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z4107,(R u65 Z116 65),(R u65 Z116 65)⟩,⟨(R u24 Z994 24),Z5052,(R u24 Z994 24),(R u24 Z994 24)⟩,⟨(R u104 (R u103 Z2006 103) 104),Z6074,(R u104 (R u103 Z2006 103) 104),(R u104 (R u103 Z2006 103) 104)⟩,⟨(R u103 Z2819 103),(R Z6855 u64 64),(R u103 Z2819 103),(R u103 Z2819 103)⟩⟩,⟨⟨Z290,Z4384,Z290,Z290⟩,⟨(R Z1199 u88 88),Z5220,(R Z1199 u88 88),(R Z1199 u88 88)⟩,⟨Z2231,(R Z6288 u59 59),Z2231,Z2231⟩,⟨(R (R u63 (R (R Z3232 u59 59) u61 61) 63) u64 64),(R (R Z7198 u16 16) u80 80),(R (R u63 (R (R Z3232 u59 59) u61 61) 63) u64 64),(R (R u63 (R (R Z3232 u59 59) u61 61) 63) u64 64)⟩⟩,⟨⟨(R u106 Z501 106),Z4737,(R u106 Z501 106),(R u106 Z501 106)⟩,⟨(R u60 Z1429 60),Z5439,(R u60 Z1429 60),(R u60 Z1429 60)⟩,⟨(R u63 (R u45 Z2385 45) 63),Z6508,(R u63 (R u45 Z2385 45) 63),(R u63 (R u45 Z2385 45) 63)⟩,⟨Z3546,(R (R (R Z7482 u16 16) u64 64) u80 80),Z3546,Z3546⟩⟩,⟨⟨Z671,Z4862,Z671,Z671⟩,⟨(R u106 Z1752 106),(R Z5741 u96 96),(R u106 Z1752 106),(R u106 Z1752 106)⟩,⟨(R u49 Z2576 49),(R Z6698 u64 64),(R u49 Z2576 49),(R u49 Z2576 49)⟩,⟨Z3817,(R (R Z7796 u59 59) u64 64),Z3817,Z3817⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3881,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R Z774 u80 80),Z4923,(R Z774 u80 80),(R Z774 u80 80)⟩,⟨Z1822,(R (R Z5894 u16 16) u80 80),Z1822,Z1822⟩,⟨(R u60 Z2648 60),Z6755,(R u60 Z2648 60),(R u60 Z2648 60)⟩⟩,⟨⟨Z172,Z4175,Z172,Z172⟩,⟨Z1025,Z5100,Z1025,Z1025⟩,⟨(R u104 Z2075 104),Z6128,(R u104 Z2075 104),(R u104 Z2075 104)⟩,⟨(R u104 Z2883 104),(R (R Z6937 u16 16) u80 80),(R u104 Z2883 104),(R u104 Z2883 104)⟩⟩,⟨⟨(R u103 Z336 103),(R Z4515 u96 96),(R u103 Z336 103),(R u103 Z336 103)⟩,⟨(R u24 Z1221 24),(R Z5280 u102 102),(R u24 Z1221 24),(R u24 Z1221 24)⟩,⟨(R u106 Z2272 106),(R (R Z6336 u16 16) u80 80),(R u106 Z2272 106),(R u106 Z2272 106)⟩,⟨Z3333,(R (R (R Z7409 u16 16) u59 59) u80 80),Z3333,Z3333⟩⟩,⟨⟨Z551,Z4770,Z551,Z551⟩,⟨(R u93 Z1490 93),(R Z5512 u102 102),(R u93 Z1490 93),(R u93 Z1490 93)⟩,⟨(R u104 Z2475 104),Z6556,(R u104 Z2475 104),(R u104 Z2475 104)⟩,⟨Z3632,Z7590,Z3632,Z3632⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3995,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z920,Z4964,Z920,Z920⟩,⟨Z1853,Z5996,Z1853,Z1853⟩,⟨(R u113 Z2713 113),(R (R Z6789 u16 16) u80 80),(R u113 Z2713 113),(R u113 Z2713 113)⟩⟩,⟨⟨Z189,(R Z4278 u102 102),Z189,Z189⟩,⟨(R u93 Z1082 93),(R Z5143 u96 96),(R u93 Z1082 93),(R u93 Z1082 93)⟩,⟨(R u106 Z2172 106),Z6172,(R u106 Z2172 106),(R u106 Z2172 106)⟩,⟨(R Z2994 u124 124),(R (R Z7071 u16 16) u80 80),(R Z2994 u124 124),(R Z2994 u124 124)⟩⟩,⟨⟨(R u104 Z386 104),Z4572,(R u104 Z386 104),(R u104 Z386 104)⟩,⟨Z1328,(R Z5329 u96 96),Z1328,Z1328⟩,⟨(R u109 Z2315 109),Z6382,(R u109 Z2315 109),(R u109 Z2315 109)⟩,⟨Z3422,(R (R Z7441 u16 16) u80 80),Z3422,Z3422⟩⟩,⟨⟨Z580,Z4797,Z580,Z580⟩,⟨(R u29 Z1506 29),Z5579,(R u29 Z1506 29),(R u29 Z1506 29)⟩,⟨(R u113 Z2514 113),Z6592,(R u113 Z2514 113),(R u113 Z2514 113)⟩,⟨Z3703,Z7712,Z3703,Z3703⟩⟩⟩,⟨⟨⟨Z88,Z4063,Z88,Z88⟩,⟨Z969,(R Z5008 u96 96),Z969,Z969⟩,⟨(R u109 Z1917 109),Z6034,(R u109 Z1917 109),(R u109 Z1917 109)⟩,⟨(R Z2781 u102 102),(R Z6838 u64 64),(R Z2781 u102 102),(R Z2781 u102 102)⟩⟩,⟨⟨Z262,(R Z4334 u102 102),Z262,Z262⟩,⟨(R u24 Z1149 24),Z5185,(R u24 Z1149 24),(R u24 Z1149 24)⟩,⟨Z2198,Z6242,Z2198,Z2198⟩,⟨Z3158,(R Z7157 u64 64),Z3158,Z3158⟩⟩,⟨⟨(R Z483 u42 42),Z4687,(R Z483 u42 42),(R Z483 u42 42)⟩,⟨(R (R (R u27 Z1383 27) u31 31) u59 59),Z5408,(R (R (R u27 Z1383 27) u31 31) u59 59),(R (R (R u27 Z1383 27) u31 31) u59 59)⟩,⟨(R u45 Z2333 45),Z6430,(R u45 Z2333 45),(R u45 Z2333 45)⟩,⟨Z3493,(R (R (R Z7460 u16 16) u64 64) u80 80),Z3493,Z3493⟩⟩,⟨⟨(R Z613 u80 80),Z4824,(R Z613 u80 80),(R Z613 u80 80)⟩,⟨(R u49 (R u1 Z1675 1) 49),Z5648,(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u49 Z2532 49),Z6664,(R u49 Z2532 49),(R u49 Z2532 49)⟩,⟨Z3763,(R Z7762 u64 64),Z3763,Z3763⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z4126,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨Z999,Z5063,Z999,Z999⟩,⟨(R u104 (R u103 Z2010 103) 104),Z6082,(R u104 (R u103 Z2010 103) 104),(R u104 (R u103 Z2010 103) 104)⟩,⟨(R u103 Z2832 103),(R Z6868 u64 64),(R u103 Z2832 103),(R u103 Z2832 103)⟩⟩,⟨⟨(R Z297 u102 102),(R Z4388 u102 102),(R Z297 u102 102),(R Z297 u102 102)⟩,⟨(R u24 Z1205 24),Z5230,(R u24 Z1205 24),(R u24 Z1205 24)⟩,⟨Z2237,(R (R Z6300 u16 16) u80 80),Z2237,Z2237⟩,⟨(R u63 (R (R (R Z3237 u31 31) u59 59) u61 61) 63),Z7278,(R u63 (R (R (R Z3237 u31 31) u59 59) u61 61) 63),(R u63 (R (R (R Z3237 u31 31) u59 59) u61 61) 63)⟩⟩,⟨⟨(R u106 Z505 106),(R Z4742 u102 102),(R u106 Z505 106),(R u106 Z505 106)⟩,⟨Z1453,(R Z5458 u96 96),Z1453,Z1453⟩,⟨(R u63 (R u45 Z2398 45) 63),Z6518,(R u63 (R u45 Z2398 45) 63),(R u63 (R u45 Z2398 45) 63)⟩,⟨Z3566,(R (R (R Z7487 u16 16) u64 64) u80 80),Z3566,Z3566⟩⟩,⟨⟨(R Z695 u16 16),(R Z4871 u102 102),(R Z695 u16 16),(R Z695 u16 16)⟩,⟨Z1765,(R Z5756 u102 102),Z1765,Z1765⟩,⟨(R u49 Z2588 49),(R (R Z6712 u59 59) u64 64),(R u49 Z2588 49),(R u49 Z2588 49)⟩,⟨Z3823,(R Z7826 u64 64),Z3823,Z3823⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3886,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R u49 (R u1 Z849 1) 49),Z4932,(R u49 (R u1 Z849 1) 49),(R u49 (R u1 Z849 1) 49)⟩,⟨Z1832,Z5962,Z1832,Z1832⟩,⟨Z2670,Z6766,Z2670,Z2670⟩⟩,⟨⟨Z176,(R Z4212 u96 96),Z176,Z176⟩,⟨Z1035,(R Z5106 u102 102),Z1035,Z1035⟩,⟨(R Z2107 u42 42),Z6136,(R Z2107 u42 42),(R Z2107 u42 42)⟩,⟨(R u113 Z2928 113),(R (R Z6943 u16 16) u80 80),(R u113 Z2928 113),(R u113 Z2928 113)⟩⟩,⟨⟨Z343,(R Z4531 u96 96),Z343,Z343⟩,⟨Z1254,Z5299,Z1254,Z1254⟩,⟨(R u106 Z2281 106),(R (R (R Z6345 u16 16) u64 64) u80 80),(R u106 Z2281 106),(R u106 Z2281 106)⟩,⟨Z3352,(R (R Z7414 u16 16) u80 80),Z3352,Z3352⟩⟩,⟨⟨(R Z561 u91 91),(R Z4775 u102 102),(R Z561 u91 91),(R Z561 u91 91)⟩,⟨(R u93 Z1494 93),(R Z5532 u96 96),(R u93 Z1494 93),(R u93 Z1494 93)⟩,⟨(R u49 Z2491 49),(R Z6564 u59 59),(R u49 Z2491 49),(R u49 Z2491 49)⟩,⟨Z3639,(R Z7596 u64 64),Z3639,Z3639⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z4012,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z924,Z4973,Z924,Z924⟩,⟨(R u104 Z1857 104),Z6008,(R u104 Z1857 104),(R u104 Z1857 104)⟩,⟨Z2748,Z6797,Z2748,Z2748⟩⟩,⟨⟨Z193,Z4296,Z193,Z193⟩,⟨(R u24 Z1107 24),Z5151,(R u24 Z1107 24),(R u24 Z1107 24)⟩,⟨(R u106 Z2177 106),Z6192,(R u106 Z2177 106),(R u106 Z2177 106)⟩,⟨(R (R Z3049 u91 91) u124 124),(R (R Z7076 u16 16) u80 80),(R (R Z3049 u91 91) u124 124),(R (R Z3049 u91 91) u124 124)⟩⟩,⟨⟨(R u1 Z408 1),Z4584,(R u1 Z408 1),(R u1 Z408 1)⟩,⟨Z1348,Z5347,Z1348,Z1348⟩,⟨(R u109 Z2319 109),(R Z6394 u59 59),(R u109 Z2319 109),(R u109 Z2319 109)⟩,⟨Z3454,(R (R Z7446 u16 16) u80 80),Z3454,Z3454⟩⟩,⟨⟨(R Z590 u16 16),Z4803,(R Z590 u16 16),(R Z590 u16 16)⟩,⟨(R u29 Z1510 29),(R Z5604 u96 96),(R u29 Z1510 29),(R u29 Z1510 29)⟩,⟨(R u113 Z2518 113),Z6630,(R u113 Z2518 113),(R u113 Z2518 113)⟩,⟨Z3725,(R Z7726 u64 64),Z3725,Z3725⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),(R Z4080 u96 96),(R u1 Z92 1),(R u1 Z92 1)⟩,⟨Z985,Z5019,Z985,Z985⟩,⟨Z1944,Z6050,Z1944,Z1944⟩,⟨(R Z2785 u102 102),Z6843,(R Z2785 u102 102),(R Z2785 u102 102)⟩⟩,⟨⟨Z268,Z4351,Z268,Z268⟩,⟨Z1161,Z5198,Z1161,Z1161⟩,⟨Z2217,Z6258,Z2217,Z2217⟩,⟨(R (R Z3182 u61 61) u64 64),(R (R Z7173 u16 16) u80 80),(R (R Z3182 u61 61) u64 64),(R (R Z3182 u61 61) u64 64)⟩⟩,⟨⟨Z491,Z4702,Z491,Z491⟩,⟨(R u60 (R u27 Z1417 27) 60),(R Z5420 u96 96),(R u60 (R u27 Z1417 27) 60),(R u60 (R u27 Z1417 27) 60)⟩,⟨(R u109 (R u106 Z2356 106) 109),Z6438,(R u109 (R u106 Z2356 106) 109),(R u109 (R u106 Z2356 106) 109)⟩,⟨Z3500,(R (R (R Z7472 u16 16) u59 59) u80 80),Z3500,Z3500⟩⟩,⟨⟨(R Z617 u80 80),Z4833,(R Z617 u80 80),(R Z617 u80 80)⟩,⟨(R u113 (R u65 Z1701 65) 113),(R Z5713 u96 96),(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u113 Z2552 113),(R Z6672 u64 64),(R u113 Z2552 113),(R u113 Z2552 113)⟩,⟨Z3793,Z7778,Z3793,Z3793⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z4135,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨Z1003,Z5073,Z1003,Z1003⟩,⟨(R u103 Z2016 103),Z6090,(R u103 Z2016 103),(R u103 Z2016 103)⟩,⟨(R u24 Z2844 24),Z6875,(R u24 Z2844 24),(R u24 Z2844 24)⟩⟩,⟨⟨Z308,Z4407,Z308,Z308⟩,⟨(R u24 Z1209 24),Z5242,(R u24 Z1209 24),(R u24 Z1209 24)⟩,⟨Z2241,(R (R Z6310 u16 16) u80 80),Z2241,Z2241⟩,⟨(R (R (R Z3313 u96 96) u124 124) u127 127),(R (R Z7301 u16 16) u80 80),(R (R (R Z3313 u96 96) u124 124) u127 127),(R (R (R Z3313 u96 96) u124 124) u127 127)⟩⟩,⟨⟨Z519,Z4751,Z519,Z519⟩,⟨(R (R (R Z1464 u91 91) u96 96) u124 124),(R Z5464 u102 102),(R (R (R Z1464 u91 91) u96 96) u124 124),(R (R (R Z1464 u91 91) u96 96) u124 124)⟩,⟨(R u109 (R u103 Z2419 103) 109),(R Z6530 u64 64),(R u109 (R u103 Z2419 103) 109),(R u109 (R u103 Z2419 103) 109)⟩,⟨Z3589,(R Z7521 u64 64),Z3589,Z3589⟩⟩,⟨⟨(R Z719 u80 80),Z4896,(R Z719 u80 80),(R Z719 u80 80)⟩,⟨Z1789,Z5775,Z1789,Z1789⟩,⟨(R u113 Z2604 113),Z6732,(R u113 Z2604 113),(R u113 Z2604 113)⟩,⟨Z3854,Z7833,Z3854,Z3854⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3975,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R u113 (R u65 Z875 65) 113),Z4942,(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨(R u104 Z1845 104),Z5976,(R u104 Z1845 104),(R u104 Z1845 104)⟩,⟨Z2677,(R (R Z6779 u16 16) u80 80),Z2677,Z2677⟩⟩,⟨⟨Z181,Z4236,Z181,Z181⟩,⟨(R Z1040 u88 88),(R Z5116 u96 96),(R Z1040 u88 88),(R Z1040 u88 88)⟩,⟨(R u109 Z2121 109),Z6148,(R u109 Z2121 109),(R u109 Z2121 109)⟩,⟨(R u60 Z2957 60),Z6992,(R u60 Z2957 60),(R u60 Z2957 60)⟩⟩,⟨⟨Z347,(R Z4536 u96 96),Z347,Z347⟩,⟨(R u93 Z1287 93),Z5313,(R u93 Z1287 93),(R u93 Z1287 93)⟩,⟨(R u45 Z2297 45),Z6358,(R u45 Z2297 45),(R u45 Z2297 45)⟩,⟨Z3373,(R (R (R Z7421 u16 16) u59 59) u80 80),Z3373,Z3373⟩⟩,⟨⟨Z565,Z4784,Z565,Z565⟩,⟨(R u93 Z1498 93),(R Z5538 u96 96),(R u93 Z1498 93),(R u93 Z1498 93)⟩,⟨(R u113 Z2506 113),Z6576,(R u113 Z2506 113),(R u113 Z2506 113)⟩,⟨Z3645,Z7614,Z3645,Z3645⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z4031,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z931,(R Z4980 u96 96),Z931,Z931⟩,⟨(R u104 Z1861 104),Z6016,(R u104 Z1861 104),(R u104 Z1861 104)⟩,⟨Z2754,Z6803,Z2754,Z2754⟩⟩,⟨⟨(R u65 Z227 65),Z4315,(R u65 Z227 65),(R u65 Z227 65)⟩,⟨Z1140,(R Z5159 u102 102),Z1140,Z1140⟩,⟨(R u106 Z2182 106),Z6200,(R u106 Z2182 106),(R u106 Z2182 106)⟩,⟨(R u60 Z3067 60),(R (R (R Z7080 u16 16) u59 59) u80 80),(R u60 Z3067 60),(R u60 Z3067 60)⟩⟩,⟨⟨(R u65 Z441 65),(R Z4603 u102 102),(R u65 Z441 65),(R u65 Z441 65)⟩,⟨Z1355,(R Z5373 u102 102),Z1355,Z1355⟩,⟨(R u109 Z2323 109),Z6410,(R u109 Z2323 109),(R u109 Z2323 109)⟩,⟨Z3460,(R (R Z7450 u16 16) u80 80),Z3460,Z3460⟩⟩,⟨⟨Z599,Z4811,Z599,Z599⟩,⟨(R u93 Z1534 93),Z5615,(R u93 Z1534 93),(R u93 Z1534 93)⟩,⟨(R u49 Z2523 49),Z6640,(R u49 Z2523 49),(R u49 Z2523 49)⟩,⟨Z3738,Z7734,Z3738,Z3738⟩⟩⟩,⟨⟨⟨(R u1 Z102 1),(R Z4088 u102 102),(R u1 Z102 1),(R u1 Z102 1)⟩,⟨(R u24 Z990 24),Z5042,(R u24 Z990 24),(R u24 Z990 24)⟩,⟨(R Z1948 u40 40),Z6062,(R Z1948 u40 40),(R Z1948 u40 40)⟩,⟨(R u63 Z2805 63),Z6851,(R u63 Z2805 63),(R u63 Z2805 63)⟩⟩,⟨⟨Z281,Z4356,Z281,Z281⟩,⟨(R Z1195 u88 88),Z5212,(R Z1195 u88 88),(R Z1195 u88 88)⟩,⟨Z2224,Z6270,Z2224,Z2224⟩,⟨Z3206,(R (R Z7193 u16 16) u80 80),Z3206,Z3206⟩⟩,⟨⟨Z497,Z4733,Z497,Z497⟩,⟨(R u60 (R u27 Z1422 27) 60),Z5429,(R u60 (R u27 Z1422 27) 60),(R u60 (R u27 Z1422 27) 60)⟩,⟨(R u109 (R u106 Z2362 106) 109),Z6494,(R u109 (R u106 Z2362 106) 109),(R u109 (R u106 Z2362 106) 109)⟩,⟨Z3506,(R (R (R Z7477 u16 16) u59 59) u80 80),Z3506,Z3506⟩⟩,⟨⟨(R u109 (R u93 Z654 93) 109),(R Z4854 u96 96),(R u109 (R u93 Z654 93) 109),(R u109 (R u93 Z654 93) 109)⟩,⟨Z1725,(R (R Z5721 u96 96) u102 102),Z1725,Z1725⟩,⟨(R u113 Z2556 113),Z6680,(R u113 Z2556 113),(R u113 Z2556 113)⟩,⟨Z3810,(R Z7786 u64 64),Z3810,Z3810⟩⟩⟩,⟨⟨⟨Z158,Z4151,Z158,Z158⟩,⟨(R u24 Z1007 24),Z5088,(R u24 Z1007 24),(R u24 Z1007 24)⟩,⟨(R u104 (R u103 Z2061 103) 104),Z6106,(R u104 (R u103 Z2061 103) 104),(R u104 (R u103 Z2061 103) 104)⟩,⟨Z2868,(R (R Z6883 u59 59) u64 64),Z2868,Z2868⟩⟩,⟨⟨Z328,(R Z4428 u96 96),Z328,Z328⟩,⟨(R u24 Z1213 24),(R Z5262 u96 96),(R u24 Z1213 24),(R u24 Z1213 24)⟩,⟨Z2251,(R (R Z6316 u16 16) u80 80),Z2251,Z2251⟩,⟨Z3317,(R (R Z7398 u16 16) u80 80),Z3317,Z3317⟩⟩,⟨⟨Z525,Z4755,Z525,Z525⟩,⟨(R u29 Z1478 29),(R Z5476 u102 102),(R u29 Z1478 29),(R u29 Z1478 29)⟩,⟨(R (R Z2456 u40 40) u64 64),Z6541,(R (R Z2456 u40 40) u64 64),(R (R Z2456 u40 40) u64 64)⟩,⟨Z3596,Z7536,Z3596,Z3596⟩⟩,⟨⟨Z724,Z4907,Z724,Z724⟩,⟨Z1800,(R Z5802 u102 102),Z1800,Z1800⟩,⟨(R u113 Z2614 113),Z6741,(R u113 Z2614 113),(R u113 Z2614 113)⟩,⟨Z3868,(R (R Z7842 u59 59) u64 64),Z3868,Z3868⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p31992 ok31992)
