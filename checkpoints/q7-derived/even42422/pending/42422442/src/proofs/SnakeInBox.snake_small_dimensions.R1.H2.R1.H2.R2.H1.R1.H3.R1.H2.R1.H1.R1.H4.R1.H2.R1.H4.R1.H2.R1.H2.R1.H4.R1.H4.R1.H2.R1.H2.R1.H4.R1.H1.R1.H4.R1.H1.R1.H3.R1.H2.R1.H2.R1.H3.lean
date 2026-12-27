import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H1_R1_H3_R1_H2_R1_H2_R1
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
private def s25292 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3473791) (lf 57349) (lf 57349)) (node (lf 15772000427) (lf 1008900885000323100) (lf 15772000427) (lf 15772000427)) (node (lf 118210990497927) (lf 1130485979774369812) (lf 118210990497927) (lf 118210990497927)) (node (lf 132507057823917) (lf 9076870070726705397868) (lf 132507057823917) (lf 132507057823917))) (node (node (lf 13490004101) (lf 131952334995486) (lf 13490004101) (lf 13490004101)) (node (lf 1080969475564880044) (lf 1135019264605519902) (lf 1080969475564880044) (lf 1080969475564880044)) (node (lf 16040681615) (lf 1130511270958104632) (lf 16040681615) (lf 16040681615)) (lf 8389566517)) (node (node (lf 3557007381) (lf 1080969474624847936) (lf 3557007381) (lf 3557007381)) (node (lf 105015642742935) (lf 1135024765519495214) (lf 105015642742935) (lf 105015642742935)) (node (lf 2056413) (lf 9002839847275296391180) (lf 2056413) (lf 2056413)) (lf 3219847)) (node (node (lf 1351843) (lf 864785690750451728) (lf 1351843) (lf 1351843)) (node (lf 16980091061) (lf 117660630106176) (lf 16980091061) (lf 16980091061)) (node (lf 16443580645) (lf 1098975077108449316) (lf 16443580645) (lf 16443580645)) (lf 3506491))) (node (node (node (lf 1597587) (lf 112163272884240) (lf 1597587) (lf 1597587)) (node (lf 130303739125901) (lf 1080973872201596956) (lf 130303739125901) (lf 130303739125901)) (node (lf 936859236700815496) (lf 1130512368188047382) (lf 936859236700815496) (lf 936859236700815496)) (lf 62129856929839)) (node (node (lf 42333143932933) (lf 117659288231980) (lf 42333143932933) (lf 42333143932933)) (node (lf 31339638464533) (lf 1008905284120641580) (lf 31339638464533) (lf 31339638464533)) (node (lf 15101206733) (lf 1130538760359821392) (lf 15101206733) (lf 15101206733)) (lf 13798732086116386390070)) (node (node (lf 118209782145159) (lf 117661435715660) (lf 118209782145159) (lf 118209782145159)) (node (lf 466999) (lf 1080973873812209716) (lf 466999) (lf 466999)) (node (lf 15101305037) (lf 936845489046421518) (lf 15101305037) (lf 15101305037)) (lf 3244303)) (node (node (lf 1368103) (lf 117659824193552) (lf 1368103) (lf 1368103)) (node (lf 12953575599) (lf 123159665279052) (lf 12953575599) (lf 12953575599)) (node (lf 7986798663) (lf 9002947946860493013028) (lf 7986798663) (lf 7986798663)) (lf 3211591))) (node (node (node (lf 13221568645) (lf 864780749122306076) (lf 13221568645) (lf 13221568645)) (node (lf 61026049810447) (lf 1135001672419213342) (lf 61026049810447) (lf 61026049810447)) (node (lf 59928820162573) (lf 1130537657895387172) (lf 59928820162573) (lf 59928820162573)) (lf 62129856946257)) (node (node (lf 918828892453707908) (lf 864790095440904244) (lf 918828892453707908) (lf 918828892453707908)) (node (lf 134702591025301) (lf 8855355984270085161004) (lf 134702591025301) (lf 134702591025301)) (node (lf 16309182611) (lf 6124994647185017716744) (lf 16309182611) (lf 16309182611)) (lf 958521)) (node (node (lf 1261038683465875464) (lf 138553498501187) (lf 1261038683465875464) (lf 1261038683465875464)) (node (lf 94905178124558540946620442) (lf 1135006070600597556) (lf 94905178124558540946620442) (lf 94905178124558540946620442)) (node (lf 1843409) (lf 1098975076034707476) (lf 1843409) (lf 1843409)) (lf 3473695)) (node (node (lf 12416508069) (lf 14362935312) (lf 12416508069) (lf 12416508069)) (node (lf 12953526449) (lf 138553498517628) (lf 12953526449) (lf 12953526449)) (node (lf 1621357445551800420) (lf 936857585956028486) (lf 1621357445551800420) (lf 1621357445551800420)) (lf 3260771))) (node (node (node (lf 4765048839) (lf 94568939094046) (lf 4765048839) (lf 4765048839)) (node (lf 131404458746023) (lf 123157516566558) (lf 131404458746023) (lf 131404458746023)) (node (lf 8707854109071898132676) (lf 138001864065092) (lf 8707854109071898132676) (lf 8707854109071898132676)) (lf 16175145137)) (node (node (lf 1224988445433233416) (lf 117659958534198) (lf 1224988445433233416) (lf 1224988445433233416)) (node (lf 93694038668630720082395158) (lf 1008906383766503470) (lf 93694038668630720082395158) (lf 93694038668630720082395158)) (node (lf 1108007568553951430) (lf 792714907673067532) (lf 1108007568553951430) (lf 1108007568553951430)) (lf 9335178535360133824700)) (node (node (lf 12684861581) (lf 123155771523088) (lf 12684861581) (lf 12684861581)) (node (lf 4362575925) (lf 1080987068085960758) (lf 4362575925) (lf 4362575925)) (node (lf 1925283) (lf 7674674279463350894614) (lf 1925283) (lf 1925283)) (lf 3506477)) (node (node (lf 15637881009) (lf 1135039055815114768) (lf 15637881009) (lf 15637881009)) (node (lf 125907840344261) (lf 1062934733338279944) (lf 125907840344261) (lf 125907840344261)) (node (lf 1941613) (lf 8560226100085774745656) (lf 1941613) (lf 1941613)) (lf 3277175)))) (node (node (node (node (lf 1138821) (lf 10938990608) (lf 1138821) (lf 1138821)) (node (lf 1417261) (lf 900815593455075356) (lf 1417261) (lf 1417261)) (node (lf 8486466154191170060422) (lf 96767426330644) (lf 8486466154191170060422) (lf 8486466154191170060422)) (lf 139104127590605)) (node (node (lf 11476770955) (lf 138551552344094) (lf 11476770955) (lf 11476770955)) (node (lf 12282405043) (lf 138552827412510) (lf 12282405043) (lf 12282405043)) (node (lf 16040845455) (lf 1130531062167699512) (lf 16040845455) (lf 16040845455)) (lf 16443662517)) (node (node (lf 12147925139) (lf 112163608428579) (lf 12147925139) (lf 12147925139)) (node (lf 7010591510958326464662) (lf 123156980285486) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 2056415) (lf 6051207674188580175886) (lf 2056415) (lf 2056415)) (lf 3350935)) (node (node (lf 1351717) (lf 123156845395984) (lf 1351717) (lf 1351717)) (node (lf 1564735) (lf 1080976074177642572) (lf 1564735) (lf 1564735)) (node (lf 15906676933) (lf 7674674287159932289060) (lf 15906676933) (lf 15906676933)) (lf 3408193))) (node (node (node (lf 1409359877) (lf 15033720848) (lf 1409359877) (lf 1409359877)) (node (lf 103915460010125) (lf 8855355975473992138780) (lf 103915460010125) (lf 103915460010125)) (node (lf 1044949476249731208) (lf 1130494776941264932) (lf 1044949476249731208) (lf 1044949476249731208)) (lf 110621361578709332567834670)) (node (node (lf 95118293049483) (lf 864786796906020910) (lf 95118293049483) (lf 95118293049483)) (node (lf 93089501971846011145191444) (lf 963870387358580780) (lf 93089501971846011145191444) (lf 93089501971846011145191444)) (node (lf 16175079633) (lf 1071986464089030764) (lf 16175079633) (lf 16175079633)) (lf 135805928259766)) (node (node (lf 963870385950048390) (lf 112161125810252) (lf 963870385950048390) (lf 963870385950048390)) (node (lf 532537) (lf 1008918478797242420) (lf 532537) (lf 532537)) (node (lf 2072797) (lf 8707800029585975410702) (lf 2072797) (lf 2072797)) (lf 3490065)) (node (node (lf 10847144907794593103878) (lf 918834384642424848) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 1441187619047702584) (lf 1080987069562355788) (lf 1441187619047702584) (lf 1441187619047702584)) (node (lf 16577798375) (lf 828759099599945766) (lf 16577798375) (lf 16577798375)) (lf 3391821))) (node (node (node (lf 11074183301) (lf 109964250284060) (lf 11074183301) (lf 11074183301)) (node (lf 11142112669538808283150) (lf 123156979630110) (lf 11142112669538808283150) (lf 11142112669538808283150)) (node (lf 100344827885064449117683724) (lf 1130504672680280102) (lf 100344827885064449117683724) (lf 100344827885064449117683724)) (lf 1657386792662138960)) (node (node (lf 25840603766799) (lf 117659824193571) (lf 25840603766799) (lf 25840603766799)) (node (lf 9002857885867424759956) (lf 1080981569856733228) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 16443482309) (lf 792723703497785352) (lf 16443482309) (lf 16443482309)) (lf 1024123)) (node (node (lf 1286299) (lf 15033983102) (lf 1286299) (lf 1286299)) (node (lf 1548443) (lf 117661167435830) (lf 1548443) (lf 1548443)) (node (lf 106994141370981130044981282) (lf 6125057705276382412822) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (lf 3309861)) (node (node (lf 11879637129) (lf 117661435002896) (lf 11879637129) (lf 11879637129)) (node (lf 581699) (lf 138004682096667) (lf 581699) (lf 581699)) (node (lf 16175145189) (lf 1107999869354557520) (lf 16175145189) (lf 16175145189)) (lf 3211625))) (node (node (node (lf 13355786375) (lf 100066497314846) (lf 13355786375) (lf 13355786375)) (node (lf 8781505959783715651726) (lf 918839882200645662) (lf 8781505959783715651726) (lf 8781505959783715651726)) (node (lf 8707854109071898083468) (lf 138002669371472) (lf 8707854109071898083468) (lf 8707854109071898083468)) (lf 7852679219)) (node (node (lf 1204243) (lf 1135014320695902262) (lf 1204243) (lf 1204243)) (node (lf 93696104730989123407757334) (lf 918844286823923758) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 1108007568553853078) (lf 6789140486433576091660) (lf 1108007568553853078) (lf 1108007568553853078)) (lf 115457101795695841518534718)) (node (node (lf 10551960982613777399822) (lf 95660598870032) (lf 10551960982613777399822) (lf 10551960982613777399822)) (node (lf 4094074925) (lf 1135007170112225334) (lf 4094074925) (lf 4094074925)) (node (lf 1876069) (lf 6789149506826970382372) (lf 1876069) (lf 1876069)) (lf 3309875)) (node (node (lf 1044936280432230564) (lf 810733698323562524) (lf 1044936280432230564) (lf 1044936280432230564)) (node (lf 15369609413) (lf 1130493675819008012) (lf 15369609413) (lf 15369609413)) (node (lf 68727060930637) (lf 9003056044246666379320) (lf 68727060930637) (lf 68727060930637)) (lf 3187075)))) (node (node (node (node (lf 1138823) (lf 98966985670672) (lf 1138823) (lf 1138823)) (node (lf 11068316684945203691532) (lf 8855247889082935050268) (lf 11068316684945203691532) (lf 11068316684945203691532)) (node (lf 128107132035271) (lf 1130531059751780372) (lf 128107132035271) (lf 128107132035271)) (lf 9298240007368016167116)) (node (node (lf 7453250302387237781643) (lf 878297596391964716) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 16308953267) (lf 15033417758) (lf 16308953267) (lf 16308953267)) (node (lf 1071978771065159822) (lf 1098979474550980664) (lf 1071978771065159822) (lf 1071978771065159822)) (lf 16443547829)) (node (node (lf 12147925125) (lf 14362935459) (lf 12147925125) (lf 12147925125)) (node (lf 9076653869361651826838) (lf 1008906384169156660) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 1728667) (lf 6789140487533087719438) (lf 1728667) (lf 1728667)) (lf 3547567)) (node (node (lf 12148121765) (lf 109962840096784) (lf 12148121765) (lf 12148121765)) (node (lf 8523358271) (lf 131955758268528) (lf 8523358271) (lf 8523358271)) (node (lf 15369543845) (lf 9076626836764408348708) (lf 15369543845) (lf 15369543845)) (lf 3522881))) (node (node (node (lf 2483134469) (lf 138549404860432) (lf 2483134469) (lf 2483134469)) (node (lf 8707709976289488486564) (lf 117658214187036) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 13758980235) (lf 1130504672546062372) (lf 13758980235) (lf 13758980235)) (lf 16175194343)) (node (node (lf 112710479093893) (lf 117659422449710) (lf 112710479093893) (lf 112710479093893)) (node (lf 101716973740181) (lf 918844286689706028) (lf 101716973740181) (lf 101716973740181)) (node (lf 132506252353737) (lf 1130538762775740532) (lf 132506252353737) (lf 132506252353737)) (lf 1112522164304265398)) (node (node (lf 188437) (lf 131955757965424) (lf 188437) (lf 188437)) (node (lf 12953526453) (lf 123159665082420) (lf 12953526453) (lf 12953526453)) (node (lf 16980353181) (lf 7305586274501646270484) (lf 16980353181) (lf 16980353181)) (lf 3391773)) (node (node (lf 11745419399) (lf 1135007169977434128) (lf 11745419399) (lf 11745419399)) (node (lf 175926223028280) (lf 1135019264740130892) (lf 175926223028280) (lf 175926223028280)) (node (lf 16040911047) (lf 882806693846089784) (lf 16040911047) (lf 16040911047)) (lf 3244369))) (node (node (node (lf 1006706695) (lf 117658684194844) (lf 1006706695) (lf 1006706695)) (node (lf 97318524477583) (lf 117659824193566) (lf 97318524477583) (lf 97318524477583)) (node (lf 130305886871749) (lf 1062940781927301158) (lf 130305886871749) (lf 130305886871749)) (lf 16175194345)) (node (node (lf 9961448974183116652550) (lf 123158390014004) (lf 9961448974183116652550) (lf 9961448974183116652550)) (node (lf 1499191) (lf 1135030262943416364) (lf 1499191) (lf 1499191)) (node (lf 120960373522580) (lf 828759097586679816) (lf 120960373522580) (lf 120960373522580)) (lf 2056427)) (node (node (lf 10478020865789331144716) (lf 138546921832515) (lf 10478020865789331144716) (lf 10478020865789331144716)) (node (lf 1564827) (lf 109963377623094) (lf 1564827) (lf 1564827)) (node (lf 1876163) (lf 7305649325995941199894) (lf 1876163) (lf 1876163)) (lf 3227943)) (node (node (lf 15637733513) (lf 112158642372624) (lf 15637733513) (lf 15637733513)) (node (lf 1630403) (lf 1130493675550572552) (lf 1630403) (lf 1630403)) (node (lf 7449976939) (lf 1071986465498316908) (lf 7449976939) (lf 7449976939)) (lf 3162479))) (node (node (node (lf 11208417415) (lf 13423370270) (lf 11208417415) (lf 11208417415)) (node (lf 106114751783085) (lf 14362935326) (lf 106114751783085) (lf 106114751783085)) (node (lf 14966988999) (lf 138004548419692) (lf 14966988999) (lf 14966988999)) (lf 16443662547)) (node (node (lf 10134659219) (lf 109964048228416) (lf 10134659219) (lf 10134659219)) (node (lf 105015777091735) (lf 109962840752174) (lf 105015777091735) (lf 105015777091735)) (node (lf 1007709) (lf 6789149493632830849036) (lf 1007709) (lf 1007709)) (lf 16175079617)) (node (node (lf 15033958556) (lf 13422018576) (lf 15033958556) (lf 15033958556)) (node (lf 8389107757) (lf 1080973874617516096) (lf 8389107757) (lf 8389107757)) (node (lf 7047258149) (lf 9076545771971115532324) (lf 7047258149) (lf 7047258149)) (lf 3424565)) (node (node (lf 1044936280432214152) (lf 918820090991067164) (lf 1044936280432214152) (lf 1044936280432214152)) (node (lf 179227241013314) (lf 1130531059214909452) (lf 179227241013314) (lf 179227241013314)) (node (lf 68726792429613) (lf 9076897063737167347768) (lf 68726792429613) (lf 68726792429613)) (lf 3416479)))) (node (node (node (node (lf 1204363) (lf 13423108112) (lf 1204363) (lf 1204363)) (node (lf 90673421238057828838834188) (lf 900825489059872796) (lf 90673421238057828838834188) (lf 90673421238057828838834188)) (node (lf 114912455598217) (lf 1130494776001740822) (lf 114912455598217) (lf 114912455598217)) (lf 9298226494919463764140)) (node (node (lf 42332338626565) (lf 109964250415148) (lf 42332338626565) (lf 42332338626565)) (node (lf 31339638579237) (lf 963865989312004140) (lf 31339638579237) (lf 31339638579237)) (node (lf 62127843418129) (lf 1062958374113345606) (lf 62127843418129) (lf 62127843418129)) (lf 7986896951)) (node (node (lf 2080563207) (lf 138551888470140) (lf 2080563207) (lf 2080563207)) (node (lf 3825655861) (lf 864790092957876276) (lf 3825655861) (lf 3825655861)) (node (lf 8389369933) (lf 9002749776382260445198) (lf 8389369933) (lf 8389369933)) (lf 3326217)) (node (node (lf 15369412773) (lf 1080959575597105168) (lf 15369412773) (lf 15369412773)) (node (lf 4228243487) (lf 15034024062) (lf 4228243487) (lf 4228243487)) (node (lf 7047274535) (lf 7674737337554715590692) (lf 7047274535) (lf 7047274535)) (lf 3227973))) (node (node (node (lf 4630814725) (lf 85766403506204) (lf 4630814725) (lf 4630814725)) (node (lf 8707709976289488437388) (lf 918828887084204062) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 1679437) (lf 1062939682415673380) (lf 1679437) (lf 1679437)) (lf 16040911023)) (node (node (lf 918820095354028164) (lf 1080959579020197934) (lf 918820095354028164) (lf 918820095354028164)) (node (lf 103916265447573) (lf 1135017068803883052) (lf 103916265447573) (lf 103916265447573)) (node (lf 1990867) (lf 6789041405042750504968) (lf 1990867) (lf 1990867)) (lf 7986815033)) (node (node (lf 3825377289) (lf 14362329155) (lf 3825377289) (lf 3825377289)) (node (lf 499755) (lf 1135030263480287284) (lf 499755) (lf 499755)) (node (lf 1843423) (lf 7674584206371291693076) (lf 1843423) (lf 1843423)) (lf 3522845)) (node (node (lf 100617059360903) (lf 117660629598224) (lf 100617059360903) (lf 100617059360903)) (node (lf 1581247) (lf 1135039061855010928) (lf 1581247) (lf 1581247)) (node (lf 15503777959) (lf 1062950678941237304) (lf 15503777959) (lf 15503777959)) (lf 3318163))) (node (node (node (lf 1543626759) (lf 1134996726765027356) (lf 1543626759) (lf 1543626759)) (node (lf 96218744414351) (lf 98964502642718) (lf 96218744414351) (lf 96218744414351)) (node (lf 130306155323533) (lf 101166882185272) (lf 130306155323533) (lf 130306155323533)) (lf 16175177961)) (node (node (lf 9346855575561) (lf 864791194952532022) (lf 9346855575561) (lf 9346855575561)) (node (lf 65424633258023) (lf 900818893197967406) (lf 65424633258023) (lf 65424633258023)) (node (lf 134155184144532) (lf 8707800026287440527368) (lf 134155184144532) (lf 134155184144532)) (lf 14020088513050675216444)) (node (node (lf 85837127663780156267462668) (lf 819740897712504848) (lf 85837127663780156267462668) (lf 85837127663780156267462668)) (node (lf 2056371) (lf 123159665098806) (lf 2056371) (lf 2056371)) (node (lf 1892547) (lf 828759098526203926) (lf 1892547) (lf 1892547)) (lf 3309867)) (node (node (lf 12416491657) (lf 14362329104) (lf 12416491657) (lf 12416491657)) (node (lf 1459208065340948484) (lf 1130504670667014152) (lf 1459208065340948484) (lf 1459208065340948484)) (node (lf 15906726059) (lf 1108016362028974190) (lf 15906726059) (lf 15906726059)) (lf 3408241))) (node (node (node (lf 1122313) (lf 14361845790) (lf 1122313) (lf 1122313)) (node (lf 12953460909) (lf 13422805022) (lf 12953460909) (lf 12953460909)) (node (lf 14966988943) (lf 134152231018612) (lf 14966988943) (lf 14966988943)) (lf 9224480056519836713138)) (node (node (lf 14161436819) (lf 117660629598243) (lf 14161436819) (lf 14161436819)) (node (lf 135802102669463) (lf 9298077843139431333934) (lf 135802102669463) (lf 135802102669463)) (node (lf 104576584825608356753915930) (lf 1098975075497836556) (lf 104576584825608356753915930) (lf 104576584825608356753915930)) (lf 138554573062336)) (node (node (lf 303139) (lf 131948911771664) (lf 303139) (lf 303139)) (node (lf 12953559197) (lf 8855355995265201438784) (lf 12953559197) (lf 12953559197)) (node (lf 7852564549) (lf 936845490522816548) (lf 7852564549) (lf 7852564549)) (lf 3506487)) (node (node (lf 7181033515) (lf 6715389547731715719196) (lf 7181033515) (lf 7181033515)) (node (lf 14430052551) (lf 138000521609230) (lf 14430052551) (lf 14430052551)) (node (lf 139104127639757) (lf 9076861042636729712710) (lf 139104127639757) (lf 139104127639757)) (lf 3359103))))) (node (node (node (node (node (lf 548871) (lf 3506559) (lf 548871) (lf 548871)) (node (lf 11745452171) (lf 8855211860285916020764) (lf 11745452171) (lf 11745452171)) (node (lf 15503909063) (lf 738675560972320788) (lf 15503909063) (lf 15503909063)) (node (lf 139104396091597) (lf 9076897092324469669996) (lf 139104396091597) (lf 139104396091597))) (node (node (lf 109960357789828) (lf 131948912074782) (lf 109960357789828) (lf 109960357789828)) (node (lf 1466419) (lf 112158642372638) (lf 1466419) (lf 1466419)) (node (lf 16040845511) (lf 1130512370469748792) (lf 16040845511) (lf 16040845511)) (lf 68727329300533)) (node (node (lf 29139004465157) (lf 1135012670153392192) (lf 29139004465157) (lf 29139004465157)) (node (lf 135802505322663) (lf 117659422146606) (lf 135802505322663) (lf 135802505322663)) (node (lf 1810587) (lf 8707800028486463782924) (lf 1810587) (lf 1810587)) (lf 3227907)) (node (node (lf 1368227) (lf 109962705862672) (lf 1368227) (lf 1368227)) (node (lf 12684992669) (lf 1080969472141819968) (lf 12684992669) (lf 12684992669)) (node (lf 15638241477) (lf 1107982276363206692) (lf 15638241477) (lf 15638241477)) (lf 3522875))) (node (node (node (lf 7158066364012550996100) (lf 14361583632) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 97318390243469) (lf 1135017067730141212) (lf 97318390243469) (lf 97318390243469)) (node (lf 8560226109437932765320) (lf 1130531059885998102) (lf 8560226109437932765320) (lf 8560226109437932765320)) (lf 69826572574823)) (node (node (lf 42334217805837) (lf 1135001675037114412) (lf 42334217805837) (lf 42334217805837)) (node (lf 64325255864357) (lf 8855247897879028072492) (lf 64325255864357) (lf 64325255864357)) (node (lf 16174948557) (lf 1062977065811017832) (lf 16174948557) (lf 16174948557)) (lf 135805995245751)) (node (node (lf 100065692762246) (lf 117661435002947) (lf 100065692762246) (lf 100065692762246)) (node (lf 4362543157) (lf 1135017069340753972) (lf 4362543157) (lf 4362543157)) (node (lf 16980386013) (lf 1098975075632054286) (lf 16980386013) (lf 16980386013)) (lf 3375377)) (node (node (lf 30239724199943) (lf 123157382332432) (lf 30239724199943) (lf 30239724199943)) (node (lf 12819292335) (lf 1080981572004216908) (lf 12819292335) (lf 12819292335)) (node (lf 7986798631) (lf 9076734923155465437220) (lf 7986798631) (lf 7986798631)) (lf 3293511))) (node (node (node (lf 10000375941) (lf 864776894858919964) (lf 10000375941) (lf 10000375941)) (node (lf 34637770711055) (lf 94566456066078) (lf 34637770711055) (lf 34637770711055)) (node (lf 59928551661581) (lf 1130538757407031332) (lf 59928551661581) (lf 59928551661581)) (lf 62129856913489)) (node (node (lf 1171471) (lf 864790088998453300) (lf 1171471) (lf 1171471)) (node (lf 134702322458773) (lf 9298077842039919706156) (lf 134702322458773) (lf 134702322458773)) (node (lf 16443400389) (lf 792716006916276232) (lf 16443400389) (lf 16443400389)) (lf 860217)) (node (node (lf 1269787) (lf 138553499082876) (lf 1269787) (lf 1269787)) (node (lf 1564861) (lf 900825490804703286) (lf 1564861) (lf 1564861)) (node (lf 843877) (lf 8781478922788425629716) (lf 843877) (lf 843877)) (lf 3490079)) (node (node (lf 11208532105) (lf 15034023952) (lf 11208532105) (lf 11208532105)) (node (lf 1581241) (lf 1135039055949430896) (lf 1581241) (lf 1581241)) (node (lf 132506789404873) (lf 1044949474571255888) (lf 132506789404873) (lf 132506789404873)) (lf 3309923))) (node (node (node (lf 9597689991) (lf 95668450738206) (lf 9597689991) (lf 9597689991)) (node (lf 7010555477762724118670) (lf 1080963973643681822) (lf 7010555477762724118670) (lf 7010555477762724118670)) (node (lf 8117504253868195217548) (lf 108863463579718) (lf 8117504253868195217548) (lf 8117504253868195217548)) (lf 16174948529)) (node (node (lf 1225023080250851340) (lf 117660831891510) (lf 1225023080250851340) (lf 1225023080250851340)) (node (lf 93696104730989123407855654) (lf 900825490267832366) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 999917328870719638) (lf 8707529812508821061644) (lf 999917328870719638) (lf 999917328870719638)) (lf 14093884496544902529086)) (node (node (lf 8117414155484147122316) (lf 1080949679992307728) (lf 8117414155484147122316) (lf 8117414155484147122316)) (node (lf 4362575917) (lf 1135030263614505014) (lf 4362575917) (lf 4362575917)) (node (lf 1990851) (lf 8781478923887937257494) (lf 1990851) (lf 1990851)) (lf 3359023)) (node (node (lf 15637815433) (lf 131949851967504) (lf 15637815433) (lf 15637815433)) (node (lf 112713432342661) (lf 1130533257969762312) (lf 112713432342661) (lf 112713432342661)) (node (lf 68726792478797) (lf 8707800052675719594040) (lf 68726792478797) (lf 68726792478797)) (lf 3375481)))) (node (node (node (node (lf 1204357) (lf 4496539664) (lf 1204357) (lf 1204357)) (node (lf 59926403964965) (lf 963865988238262300) (lf 59926403964965) (lf 59926403964965)) (node (lf 114912455614661) (lf 828747553519894548) (lf 114912455614661) (lf 114912455614661)) (lf 139104127590573)) (node (node (lf 11476787339) (lf 10939777054) (lf 11476787339) (lf 11476787339)) (node (lf 12148170899) (lf 14362329118) (lf 12148170899) (lf 12148170899)) (node (lf 1071978771065159878) (lf 1062950677531951160) (lf 1071978771065159878) (lf 1071978771065159878)) (lf 16980549861)) (node (node (lf 99516339626117) (lf 112163609141324) (lf 99516339626117) (lf 99516339626117)) (node (lf 9076653869361651925158) (lf 1080959576537169966) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 1826971) (lf 792716007318929422) (lf 1826971) (lf 1826971)) (lf 3449251)) (node (node (lf 10773348927599370608674) (lf 1080958476085461008) (lf 10773348927599370608674) (lf 10773348927599370608674)) (node (lf 4362592311) (lf 1135019269706186828) (lf 4362592311) (lf 4362592311)) (node (lf 15906676901) (lf 8560118002699601379364) (lf 15906676901) (lf 15906676901)) (lf 3440961))) (node (node (node (lf 2483101701) (lf 15032934416) (lf 2483101701) (lf 2483101701)) (node (lf 130304812884133) (lf 918820094346887196) (lf 130304812884133) (lf 130304812884133)) (node (lf 1663051) (lf 96768030367780) (lf 1663051) (lf 1663051)) (lf 13503521126143666995246)) (node (node (lf 112710479093899) (lf 109962841055278) (lf 112710479093899) (lf 112710479093899)) (node (lf 93091568025198314593337380) (lf 1008906383632285740) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 123709085556937) (lf 1099008061853302892) (lf 123709085556937) (lf 123709085556937)) (lf 135805928128694)) (node (node (lf 117659959222406) (lf 112158642372675) (lf 117659959222406) (lf 117659959222406)) (node (lf 106115288719541) (lf 8855355988668131672116) (lf 106115288719541) (lf 106115288719541)) (node (lf 1810589) (lf 9076861011850404134926) (lf 1810589) (lf 1810589)) (lf 3375385)) (node (node (lf 10847144912192639614982) (lf 117659958427664) (lf 10847144912192639614982) (lf 10847144912192639614982)) (node (lf 1441187619047702584) (lf 123158993551436) (lf 1441187619047702584) (lf 1441187619047702584)) (node (lf 15638257863) (lf 1098975077242667046) (lf 15638257863) (lf 15638257863)) (lf 3457357))) (node (node (node (lf 13221666949) (lf 918820090991370268) (lf 13221666949) (lf 13221666949)) (node (lf 11142328850567594852390) (lf 864790088797028382) (lf 11142328850567594852390) (lf 11142328850567594852390)) (node (lf 100344827939109294114947084) (lf 1130512369261789222) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (lf 1657386792527921232)) (node (node (lf 25840603750411) (lf 117659825102900) (lf 25840603750411) (lf 25840603750411)) (node (lf 9002839869819446395028) (lf 1135024765385277484) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 14832672917) (lf 7674584199774221926408) (lf 14832672917) (lf 14832672917)) (lf 1040507)) (node (node (lf 1269907) (lf 131952335110256) (lf 1269907) (lf 1269907)) (node (lf 2056381) (lf 123158725574710) (lf 2056381) (lf 2056381)) (node (lf 1892581) (lf 792723704437309462) (lf 1892581) (lf 1892581)) (lf 3326245)) (node (node (lf 15637815463) (lf 123158993141776) (lf 15637815463) (lf 15637815463)) (node (lf 614467) (lf 1130480481410842632) (lf 614467) (lf 614467)) (node (lf 15638241481) (lf 1062977067220303976) (lf 15638241481) (lf 15638241481)) (lf 3228009))) (node (node (node (lf 10134610055) (lf 105564055535646) (lf 10134610055) (lf 10134610055)) (node (lf 8781505959783715618958) (lf 117660629598238) (lf 8781505959783715618958) (lf 8781505959783715618958)) (node (lf 14027415751) (lf 127555161251944) (lf 14027415751) (lf 14027415751)) (lf 7986896979)) (node (node (lf 1543675923) (lf 100066497904694) (lf 1543675923) (lf 1543675923)) (node (lf 101717107957927) (lf 117661167370286) (lf 101717107957927) (lf 101717107957927)) (node (lf 9076798001593970114710) (lf 7305649320498383061004) (lf 9076798001593970114710) (lf 9076798001593970114710)) (lf 16980517089)) (node (node (lf 15101075613) (lf 98959536406544) (lf 15101075613) (lf 15101075613)) (node (lf 4094074909) (lf 918844288031883328) (lf 4094074909) (lf 4094074909)) (node (lf 7315726437) (lf 7674593222366639472676) (lf 7315726437) (lf 7315726437)) (lf 3326259)) (node (node (lf 1044931881714614408) (lf 819740897712521244) (lf 1044931881714614408) (lf 1044931881714614408)) (node (lf 13758931077) (lf 1130494775330652172) (lf 13758931077) (lf 13758931077)) (node (lf 68727060930605) (lf 9076843020541638803512) (lf 68727060930605) (lf 68727060930605)) (lf 3219847)))) (node (node (node (node (lf 1204359) (lf 100066497314832) (lf 1204359) (lf 1204359)) (node (lf 11068532865973856059428) (lf 810733703289798684) (lf 11068532865973856059428) (lf 11068532865973856059428)) (node (lf 114912455614601) (lf 1062934734143586324) (lf 114912455614601) (lf 114912455614601)) (lf 9298240007368016167084)) (node (node (lf 1155085) (lf 810742501865848876) (lf 1155085) (lf 1155085)) (node (lf 16308920467) (lf 1135039055815114782) (lf 16308920467) (lf 16308920467)) (node (lf 1071978771065127054) (lf 1130537659237564472) (lf 1071978771065127054) (lf 1071978771065127054)) (lf 1135041812513980596)) (node (node (lf 810733704834072708) (lf 15034024003) (lf 810733704834072708) (lf 810733704834072708)) (node (lf 9076653868811560468630) (lf 900825490670485556) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 2056395) (lf 7305649321597894688782) (lf 2056395) (lf 2056395)) (lf 3178761)) (node (node (lf 11611185285) (lf 918829986595848208) (lf 11611185285) (lf 11611185285)) (node (lf 4228309039) (lf 138552828035196) (lf 4228309039) (lf 4228309039)) (node (lf 1892455) (lf 7674728330355460833316) (lf 1892455) (lf 1892455)) (lf 3547567))) (node (node (node (lf 4630618117) (lf 10939777040) (lf 4630618117) (lf 4630618117)) (node (lf 8707655931444491223180) (lf 1080949680932519964) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 1925323) (lf 882795697320525860) (lf 1925323) (lf 1925323)) (lf 132507192058031)) (node (node (lf 112711552835717) (lf 117659421663278) (lf 112711552835717) (lf 112711552835717)) (node (lf 99517816152213) (lf 117661167353900) (lf 99517816152213) (lf 99517816152213)) (node (lf 1080987069898653896) (lf 792710509358055432) (lf 1080987069898653896) (lf 1080987069898653896)) (lf 7986913385)) (node (node (lf 3825393673) (lf 138552827732092) (lf 3825393673) (lf 3825393673)) (node (lf 105565532897460) (lf 1080981570393604148) (lf 105565532897460) (lf 105565532897460)) (node (lf 1826911) (lf 792723704303091732) (lf 1826911) (lf 1826911)) (lf 3440925)) (node (node (lf 15503581351) (lf 100064014286864) (lf 15503581351) (lf 15503581351)) (node (lf 175926223011896) (lf 131956429471856) (lf 175926223011896) (lf 175926223011896)) (node (lf 16040911015) (lf 891813893100847160) (lf 16040911015) (lf 16040911015)) (lf 3277139))) (node (node (node (lf 1543577607) (lf 117658213703708) (lf 1543577607) (lf 1543577607)) (node (lf 131403519221927) (lf 123157382332446) (lf 131403519221927) (lf 131403519221927)) (node (lf 112713566560397) (lf 1130533259983028262) (lf 112713566560397) (lf 112713566560397)) (lf 132507192074417)) (node (node (lf 11745222795) (lf 1135006073083625524) (lf 11745222795) (lf 11745222795)) (node (lf 31339772698647) (lf 123156846067756) (lf 31339772698647) (lf 31339772698647)) (node (lf 134155184259220) (lf 936845488643768328) (lf 134155184259220) (lf 134155184259220)) (lf 2072701)) (node (node (lf 10478164980977407000588) (lf 138551552360572) (lf 10478164980977407000588) (lf 10478164980977407000588)) (node (lf 2056383) (lf 963882482657755190) (lf 2056383) (lf 2056383)) (node (lf 1876131) (lf 7674584207470803320854) (lf 1876131) (lf 1876131)) (lf 3260711)) (node (node (lf 12416589989) (lf 15034138640) (lf 12416589989) (lf 12416589989)) (node (lf 1663171) (lf 1130494775062216712) (lf 1663171) (lf 1663171)) (node (lf 7449960491) (lf 1099008063262589036) (lf 7449960491) (lf 7449960491)) (lf 3244399))) (node (node (node (lf 13355901063) (lf 112161125400606) (lf 13355901063) (lf 13355901063)) (node (lf 132503030849709) (lf 15034023966) (lf 132503030849709) (lf 132503030849709)) (node (lf 16040730823) (lf 130853696135278) (lf 16040730823) (lf 16040730823)) (lf 16443662515)) (node (node (lf 12013707411) (lf 109964250579008) (lf 12013707411) (lf 12013707411)) (node (lf 135802505339063) (lf 963882482120884270) (lf 135802505339063) (lf 135802505339063)) (node (lf 761883) (lf 828759097855115276) (lf 761883) (lf 761883)) (lf 16913400032)) (node (node (lf 15033958556) (lf 112155286552592) (lf 15033958556) (lf 15033958556)) (node (lf 8389107741) (lf 1135017070146060352) (lf 8389107741) (lf 8389107741)) (node (lf 7852630117) (lf 828759099465728036) (lf 7852630117) (lf 7852630117)) (lf 3359031)) (node (node (lf 1400875) (lf 117658213400604) (lf 1400875) (lf 1400875)) (node (lf 179225160597510) (lf 1062934733606715404) (lf 179225160597510) (lf 179225160597510)) (node (lf 68726792233005) (lf 7674737355146901635140) (lf 68726792233005) (lf 68726792233005)) (lf 3473789)))) (node (node (node (node (lf 1335435) (lf 13422321680) (lf 1335435) (lf 1335435)) (node (lf 11068532865973856010252) (lf 918844285615964188) (lf 11068532865973856010252) (lf 11068532865973856010252)) (node (lf 128106595131529) (lf 96767426347030) (lf 128106595131529) (lf 128106595131529)) (lf 9298240007367613317292)) (node (node (lf 24740957921293) (lf 918828892922937388) (lf 24740957921293) (lf 24740957921293)) (node (lf 31339638579221) (lf 1008901985585709100) (lf 31339638579221) (lf 31339638579221)) (node (lf 184725470322764) (lf 1130538759688732742) (lf 184725470322764) (lf 184725470322764)) (lf 8523800679)) (node (node (lf 3691241495) (lf 13423108222) (lf 3691241495) (lf 3691241495)) (node (lf 3825655861) (lf 918844287226576948) (lf 3825655861) (lf 3825655861)) (node (lf 6241755165) (lf 9076536752677232869390) (lf 6241755165) (lf 6241755165)) (lf 3178765)) (node (node (lf 99517413499013) (lf 819754091852234768) (lf 99517413499013) (lf 99517413499013)) (node (lf 8523341871) (lf 1135039060915486832) (lf 8523341871) (lf 8523341871)) (node (lf 7986864231) (lf 8560181053094384680996) (lf 7986864231) (lf 7986864231)) (lf 3293509))) (node (node (node (lf 9463472261) (lf 107212852936732) (lf 9463472261) (lf 9463472261)) (node (lf 1433647) (lf 117659287257118) (lf 1433647) (lf 1433647)) (node (lf 59928820162635) (lf 1130533259848810532) (lf 59928820162635) (lf 59928820162635)) (lf 1080995317913796782)) (node (node (lf 918828891447050372) (lf 1135002774548742190) (lf 918828891447050372) (lf 918828891447050372)) (node (lf 134702859493557) (lf 109962706534444) (lf 134702859493557) (lf 134702859493557)) (node (lf 1728659) (lf 5534689829625983565832) (lf 1728659) (lf 1728659)) (lf 974905)) (node (node (lf 172041) (lf 131956429054064) (lf 172041) (lf 172041)) (node (lf 516147) (lf 123157382938676) (lf 516147) (lf 516147)) (node (lf 1827031) (lf 8560027921910960783380) (lf 1827031) (lf 1827031)) (lf 3359007)) (node (node (lf 127005875364007) (lf 1080969471201902608) (lf 127005875364007) (lf 127005875364007)) (node (lf 12953559217) (lf 131955757662320) (lf 12953559217) (lf 12953559217)) (node (lf 9076870068535266164902) (lf 1071957878195994680) (lf 9076870068535266164902) (lf 9076870068535266164902)) (lf 3514795))) (node (node (node (lf 2617368583) (lf 89620667678748) (lf 2617368583) (lf 2617368583)) (node (lf 131403384971431) (lf 109963377033246) (lf 131403384971431) (lf 131403384971431)) (node (lf 130306960629957) (lf 101166881923128) (lf 130306960629957) (lf 130306960629957)) (lf 132507057856721)) (node (node (lf 44531361898509) (lf 109963377926198) (lf 44531361898509) (lf 44531361898509)) (node (lf 65424633258007) (lf 963869287981154350) (lf 65424633258007) (lf 65424633258007)) (node (lf 118211661586583) (lf 9076861008551869251592) (lf 118211661586583) (lf 118211661586583)) (lf 14020088513050138345532)) (node (node (lf 10537312397) (lf 109961631989776) (lf 10537312397) (lf 10537312397)) (node (lf 1400987) (lf 1080981570527821878) (lf 1400987) (lf 1400987)) (node (lf 1892515) (lf 882802294054748182) (lf 1892515) (lf 1892515)) (lf 3375405)) (node (node (lf 15637880997) (lf 131956428636176) (lf 15637880997) (lf 15637880997)) (node (lf 11953940561512599404548) (lf 1130512367248523272) (lf 11953940561512599404548) (lf 11953940561512599404548)) (node (lf 16040943819) (lf 7674728341350577111096) (lf 16040943819) (lf 16040943819)) (lf 3457393))) (node (node (node (lf 1140924421) (lf 15033720862) (lf 1140924421) (lf 1140924421)) (node (lf 16174686381) (lf 117661435002910) (lf 16174686381) (lf 16174686381)) (node (lf 16040730767) (lf 138005085290612) (lf 16040730767) (lf 16040730767)) (lf 2007157)) (node (node (lf 7748434236364146507923) (lf 117660630409280) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 100617327796375) (lf 918829989951537198) (lf 100617327796375) (lf 100617327796375)) (node (lf 1827037) (lf 7231952416195958210572) (lf 1827037) (lf 1827037)) (lf 16107962560)) (node (node (lf 319523) (lf 138546786844688) (lf 319523) (lf 319523)) (node (lf 16980123837) (lf 918839885556187200) (lf 16980123837) (lf 16980123837)) (node (lf 7852564517) (lf 1044931881579905060) (lf 7852564517) (lf 7852564517)) (lf 3359035)) (node (node (lf 90068884478223274941366282) (lf 7084324429206577840156) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 15503794375) (lf 1130504671069667342) (lf 15503794375) (lf 15503794375)) (node (lf 139104127639725) (lf 9076861048134287851600) (lf 139104127639725) (lf 139104127639725)) (lf 3383707))))) (node (node (node (node (node (lf 77978150488493595035746308) (lf 3539327) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 15772016811) (lf 9297933718055750565916) (lf 15772016811) (lf 15772016811)) (node (lf 14430036103) (lf 1130493676355878932) (lf 14430036103) (lf 14430036103)) (lf 139104396091565)) (node (node (lf 1006739467) (lf 138549404860446) (lf 1006739467) (lf 1006739467)) (node (lf 3691421747) (lf 15034138654) (lf 3691421747) (lf 3691421747)) (node (lf 14966907023) (lf 936849887965347896) (lf 14966907023) (lf 14966907023)) (lf 16980549875)) (node (node (lf 99516339626131) (lf 105564056043584) (lf 99516339626131) (lf 99516339626131)) (node (lf 135802505322647) (lf 1080987067549089838) (lf 135802505322647) (lf 135802505322647)) (node (lf 1827027) (lf 9076861010750892507148) (lf 1827027) (lf 1827027)) (lf 3293443)) (node (node (lf 1400995) (lf 918828887084204048) (lf 1400995) (lf 1400995)) (node (lf 16980091053) (lf 1135012667670364224) (lf 16980091053) (lf 16980091053)) (node (lf 15638241445) (lf 7231952429390097743908) (lf 15638241445) (lf 15638241445)) (lf 3350935))) (node (node (node (lf 1089541) (lf 14362632208) (lf 1089541) (lf 1089541)) (node (lf 130304007577765) (lf 109961632792604) (lf 130304007577765) (lf 130304007577765)) (node (lf 1044945627757707400) (lf 1062934734277804054) (lf 1044945627757707400) (lf 1044945627757707400)) (lf 69826572574767)) (node (node (lf 81000833945388945089052676) (lf 94568939765804) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 64325255864341) (lf 9297969755648862617644) (lf 64325255864341) (lf 64325255864341)) (node (lf 15101206729) (lf 1130533264412213352) (lf 15101206729) (lf 15101206729)) (lf 135805189939383)) (node (node (lf 117657878806662) (lf 123158993141827) (lf 117657878806662) (lf 117657878806662)) (node (lf 4362543157) (lf 109963243405364) (lf 4362543157) (lf 4362543157)) (node (lf 15101304989) (lf 1107982274886811662) (lf 15101304989) (lf 15101304989)) (lf 3408145)) (node (node (lf 10846928735012479320070) (lf 98964502642704) (lf 10846928735012479320070) (lf 10846928735012479320070)) (node (lf 105565935550638) (lf 1135024767532761164) (lf 105565935550638) (lf 105565935550638)) (node (lf 6912794663) (lf 9076843009546522525732) (lf 6912794663) (lf 6912794663)) (lf 3342663))) (node (node (node (lf 11074117765) (lf 109962102800412) (lf 11074117765) (lf 11074117765)) (node (lf 61027123585063) (lf 109962840096798) (lf 61027123585063) (lf 61027123585063)) (node (lf 100344827939109294114947140) (lf 96768164585510) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (lf 62129722695761)) (node (node (lf 17043571204107) (lf 109963242799139) (lf 17043571204107) (lf 17043571204107)) (node (lf 6936804533563976614036) (lf 918828890439909420) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 14161584277) (lf 6789077433839769534472) (lf 14161584277) (lf 14161584277)) (lf 1693418338862825528)) (node (node (lf 237595) (lf 15033720958) (lf 237595) (lf 237595)) (node (lf 1548467) (lf 963875885587890230) (lf 1548467) (lf 1548467)) (node (lf 827427) (lf 9076626827968315326484) (lf 827427) (lf 827427)) (lf 3178789)) (node (node (lf 15637733541) (lf 138551887888400) (lf 15637733541) (lf 15637733541)) (node (lf 1581233) (lf 137997836312584) (lf 1581233) (lf 1581233)) (node (lf 16175145191) (lf 1062963873080770640) (lf 16175145191) (lf 16175145191)) (lf 3342691))) (node (node (node (lf 10134560903) (lf 98966985670686) (lf 10134560903) (lf 10134560903)) (node (lf 8781505959783715651750) (lf 1135007169977434142) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 8707854109071898132620) (lf 138001998282822) (lf 8707854109071898132620) (lf 8707854109071898132620)) (lf 8892402629997261095088)) (node (node (lf 1225023080250851336) (lf 123158390030390) (lf 1225023080250851336) (lf 1225023080250851336)) (node (lf 93696104730989123407855638) (lf 963875885051019310) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 1108007568553951382) (lf 6125057699778824273932) (lf 1108007568553951382) (lf 1108007568553951382)) (lf 14093884496544902398014)) (node (node (lf 10551816850382935736334) (lf 85770362912784) (lf 10551816850382935736334) (lf 10551816850382935736334)) (node (lf 4362575901) (lf 123157517156406) (lf 4362575901) (lf 4362575901)) (node (lf 1990819) (lf 9076861016248450646038) (lf 1990819) (lf 1990819)) (lf 3457327)) (node (node (lf 15637880969) (lf 138546921832464) (lf 15637880969) (lf 15637880969)) (node (lf 15369576645) (lf 1130534357481406472) (lf 15369576645) (lf 15369576645)) (node (lf 68726792478765) (lf 8781587028970692018232) (lf 68726792478765) (lf 68726792478765)) (lf 3424633)))) (node (node (node (node (lf 1335429) (lf 94568939094032) (lf 1335429) (lf 1335429)) (node (lf 59926403964941) (lf 1008901984511967260) (lf 59926403964941) (lf 59926403964941)) (node (lf 128106595147973) (lf 1130504671472320532) (lf 128106595147973) (lf 128106595147973)) (lf 130307497500845)) (node (node (lf 13624270987) (lf 8456265758) (lf 13624270987) (lf 13624270987)) (node (lf 16308936883) (lf 131956428636190) (lf 16308936883) (lf 16308936883)) (node (lf 999913480043151502) (lf 1130533261190987832) (lf 999913480043151502) (lf 999913480043151502)) (lf 139104664461493)) (node (node (lf 10537312389) (lf 112163608428611) (lf 10537312389) (lf 10537312389)) (node (lf 9076653869361651925142) (lf 7084369478396991160372) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 1728715) (lf 6125057700878335901710) (lf 1728715) (lf 1728715)) (lf 3482023)) (node (node (lf 10773348923200854310916) (lf 1135001672419213328) (lf 10773348923200854310916) (lf 10773348923200854310916)) (node (lf 4362592303) (lf 112163608838220) (lf 4362592303) (lf 4362592303)) (node (lf 16443547845) (lf 8707691955289546227748) (lf 16443547845) (lf 16443547845)) (lf 3473729))) (node (node (node (lf 4630585349) (lf 15033982992) (lf 4630585349) (lf 4630585349)) (node (lf 130303739076749) (lf 1080981568782991388) (lf 130303739076749) (lf 130303739076749)) (node (lf 1679563) (lf 138000521789476) (lf 1679563) (lf 1679563)) (lf 16175194347)) (node (node (lf 112711552835723) (lf 918829992434565166) (lf 112711552835723) (lf 112711552835723)) (node (lf 93091568025198314593337364) (lf 900825490133614636) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 132505178579145) (lf 1108015261108060268) (lf 132505178579145) (lf 132505178579145)) (lf 1112522164304265398)) (node (node (lf 1543675913) (lf 15034138691) (lf 1543675913) (lf 1543675913)) (node (lf 12416639157) (lf 9298077846437966217268) (lf 12416639157) (lf 12416639157)) (node (lf 16980353229) (lf 792716007721582612) (lf 16980353229) (lf 16980353229)) (lf 3424537)) (node (node (lf 88859811120685952352403462) (lf 123157516566544) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 1441187619047702584) (lf 9298239989218691383372) (lf 1441187619047702584) (lf 1441187619047702584)) (node (lf 15638257831) (lf 1107982276497424422) (lf 15638257831) (lf 15638257831)) (lf 3490125))) (node (node (node (lf 13221798021) (lf 918841536836894748) (lf 13221798021) (lf 13221798021)) (node (lf 11142328850567594852366) (lf 109963242799134) (lf 11142328850567594852366) (lf 11142328850567594852366)) (node (lf 100344827939107644646129676) (lf 1130517866820010022) (lf 100344827939107644646129676) (lf 100344827939107644646129676)) (lf 132507192107241)) (node (node (lf 25840603750407) (lf 123157383241780) (lf 25840603750407) (lf 25840603750407)) (node (lf 9002857884217955877012) (lf 117659287928876) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 16443285653) (lf 6789149491433807593480) (lf 16443285653) (lf 16443285653)) (lf 2072827)) (node (node (lf 1269899) (lf 131949851967555) (lf 1269899) (lf 1269899)) (node (lf 1564851) (lf 1080973873946427446) (lf 1564851) (lf 1564851)) (node (lf 1925349) (lf 6789140491931134230550) (lf 1925349) (lf 1925349)) (lf 3162407)) (node (node (lf 12416508041) (lf 1080976068271767568) (lf 12416508041) (lf 12416508041)) (node (lf 680003) (lf 1130481580922486792) (lf 680003) (lf 680003)) (node (lf 16175145161) (lf 1071984266475061352) (lf 16175145161) (lf 16175145161)) (lf 3309929))) (node (node (node (lf 11208351879) (lf 105557613084702) (lf 11208351879) (lf 11208351879)) (node (lf 8781505959233624260750) (lf 1135012667535654942) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 16040730827) (lf 138004279984232) (lf 16040730827) (lf 16040730827)) (lf 7986896947)) (node (node (lf 5570207763) (lf 100064014393398) (lf 5570207763) (lf 5570207763)) (node (lf 101717107957911) (lf 123158725509166) (lf 101717107957911) (lf 101717107957911)) (node (lf 778333) (lf 8560027917512914272268) (lf 778333) (lf 778333)) (lf 16980517057)) (node (node (lf 1573020) (lf 100059182252048) (lf 1573020) (lf 1573020)) (node (lf 8389107765) (lf 117661167517760) (lf 8389107765) (lf 8389107765)) (node (lf 7852597349) (lf 8560036937906308562980) (lf 7852597349) (lf 7852597349)) (lf 3375413)) (node (node (lf 1044936279761125512) (lf 864776894657314844) (lf 1044936279761125512) (lf 1044936279761125512)) (node (lf 8412634141899923931268) (lf 96767426265100) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 62129722466349) (lf 8781713129760258621496) (lf 62129722466349) (lf 62129722466349)) (lf 3375485)))) (node (node (node (node (lf 1335431) (lf 105564055535632) (lf 1335431) (lf 1335431)) (node (lf 11068532857727317475340) (lf 900819991501651996) (lf 11068532857727317475340) (lf 11068532857727317475340)) (node (lf 128106595147913) (lf 1130537656821645332) (lf 128106595147913) (lf 128106595147913)) (lf 8855504637150434525356)) (node (node (lf 15944059559947) (lf 864785697394393132) (lf 15944059559947) (lf 15944059559947)) (node (lf 8929043885775664726162) (lf 138546921832478) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 1071978770662473870) (lf 1130538758749208632) (lf 1071978770662473870) (lf 1071978770662473870)) (lf 2023543)) (node (node (lf 1237015) (lf 131954818023491) (lf 1237015) (lf 1237015)) (node (lf 1515577) (lf 963875885453672500) (lf 1515577) (lf 1515577)) (node (lf 1663131) (lf 7674584203072756809742) (lf 1663131) (lf 1663131)) (lf 3211529)) (node (node (lf 15369347237) (lf 117659421491216) (lf 15369347237) (lf 15369347237)) (node (lf 4228309023) (lf 14362935422) (lf 4228309023) (lf 4228309023)) (node (lf 7449944167) (lf 9002893903664964468772) (lf 7449944167) (lf 7449944167)) (lf 3178821))) (node (node (node (lf 2483200005) (lf 8456265744) (lf 2483200005) (lf 2483200005)) (node (lf 8707709976289488486540) (lf 1134992876461064220) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 1663115) (lf 1130512369127571492) (lf 1663115) (lf 1663115)) (lf 16175194287)) (node (node (lf 112711552966797) (lf 123156980588590) (lf 112711552966797) (lf 112711552966797)) (node (lf 134702322573477) (lf 123158725492780) (lf 134702322573477) (lf 134702322573477)) (node (lf 1522279351784587282) (lf 6789032397843495747592) (lf 1522279351784587282) (lf 1522279351784587282)) (lf 974965)) (node (node (lf 188425) (lf 138552827412547) (lf 188425) (lf 188425)) (node (lf 516157) (lf 117659824799796) (lf 516157) (lf 516157)) (node (lf 8523603999) (lf 6789140490831622602772) (lf 8523603999) (lf 8523603999)) (lf 3473693)) (node (node (lf 12282290311) (lf 109964048203792) (lf 12282290311) (lf 12282290311)) (node (lf 12953575609) (lf 138553499238524) (lf 12953575609) (lf 12953575609)) (node (lf 16577781959) (lf 936849889374634040) (lf 16577781959) (lf 16577781959)) (lf 3359067))) (node (node (node (lf 2617319431) (lf 123155771842588) (lf 2617319431) (lf 2617319431)) (node (lf 131404458762415) (lf 1080962874132037662) (lf 131404458762415) (lf 131404458762415)) (node (lf 130306155323589) (lf 1130534359494672422) (lf 130306155323589) (lf 130306155323589)) (lf 16175194321)) (node (node (lf 11745222791) (lf 98966986276916) (lf 11745222791) (lf 11745222791)) (node (lf 65424767508519) (lf 1080958477025542188) (lf 65424767508519) (lf 65424767508519)) (node (lf 134154513055892) (lf 7674674271766769500168) (lf 134154513055892) (lf 134154513055892)) (lf 14020088513050675347548)) (node (node (lf 10478164998020038606868) (lf 85763920461840) (lf 10478164998020038606868) (lf 10478164998020038606868)) (node (lf 1466539) (lf 1008918478931460150) (lf 1466539) (lf 1466539)) (node (lf 1925351) (lf 8560027923010472411158) (lf 1925351) (lf 1925351)) (lf 3309863)) (node (node (lf 11879620745) (lf 131955757547536) (lf 11879620745) (lf 11879620745)) (node (lf 1728707) (lf 96767426232328) (lf 1728707) (lf 1728707)) (node (lf 16040960235) (lf 1108015262517346412) (lf 16040960235) (lf 16040960235)) (lf 3285391))) (node (node (node (lf 13356032135) (lf 112155286855710) (lf 13356032135) (lf 13356032135)) (node (lf 12953460911) (lf 131954818023454) (lf 12953460911) (lf 12953460911)) (node (lf 14027382927) (lf 138004682637422) (lf 14027382927) (lf 14027382927)) (lf 16577880275)) (node (node (lf 12013723795) (lf 918839888039215168) (lf 12013723795) (lf 12013723795)) (node (lf 101717107859607) (lf 1008918478394589230) (lf 101717107859607) (lf 101717107859607)) (node (lf 778315) (lf 936845488912203788) (lf 778315) (lf 778315)) (lf 16913400000)) (node (node (lf 1835200) (lf 14361542672) (lf 1835200) (lf 1835200)) (node (lf 12953559221) (lf 109964048711744) (lf 12953559221) (lf 12953559221)) (node (lf 7315693637) (lf 882802294994272292) (lf 7315693637) (lf 7315693637)) (lf 3408183)) (node (node (lf 3154485291) (lf 123155771539484) (lf 3154485291) (lf 3154485291)) (node (lf 1468229558381068294) (lf 96767426281486) (lf 1468229558381068294) (lf 1468229558381068294)) (node (lf 132507057873101) (lf 9003074065242245660740) (lf 132507057873101) (lf 132507057873101)) (lf 3506557)))) (node (node (node (node (lf 1597579) (lf 13423370256) (lf 1597579) (lf 1597579)) (node (lf 95119232770189) (lf 117661167222812) (lf 95119232770189) (lf 95119232770189)) (node (lf 128107132035209) (lf 138000521674774) (lf 128107132035209) (lf 128107132035209)) (lf 1957999)) (node (node (lf 42333143965709) (lf 918841537910636588) (lf 42333143965709) (lf 42333143965709)) (node (lf 29140480991253) (lf 900818893063749676) (lf 29140480991253) (lf 29140480991253)) (node (lf 184723389906960) (lf 1130531063778312272) (lf 184723389906960) (lf 184723389906960)) (lf 8523800631)) (node (node (lf 30238650327059) (lf 13422805059) (lf 30238650327059) (lf 30238650327059)) (node (lf 4362543159) (lf 117661167419444) (lf 4362543159) (lf 4362543159)) (node (lf 8389369885) (lf 792724803412082702) (lf 8389369885) (lf 8389369885)) (lf 3195149)) (node (node (lf 125906229502117) (lf 109963242799120) (lf 125906229502117) (lf 125906229502117)) (node (lf 8523341855) (lf 131954818138224) (lf 8523341855) (lf 8523341855)) (node (lf 7449927751) (lf 8560226089090658467876) (lf 7449927751) (lf 7449927751)) (lf 3342661))) (node (node (node (lf 10000343173) (lf 774708756574732316) (lf 10000343173) (lf 10000343173)) (node (lf 25841409253391) (lf 123156845395998) (lf 25841409253391) (lf 25841409253391)) (node (lf 59928820162629) (lf 1130534359360454692) (lf 59928820162629) (lf 59928820162629)) (lf 1974385)) (node (node (lf 918828892453707914) (lf 95668451393582) (lf 918828892453707914) (lf 918828892453707914)) (node (lf 101716973625493) (lf 963882481986666540) (lf 101716973625493) (lf 101716973625493)) (node (lf 16309215443) (lf 792714907404632072) (lf 16309215443) (lf 16309215443)) (lf 958569)) (node (node (lf 466965) (lf 131956429316208) (lf 466965) (lf 466965)) (node (lf 516139) (lf 9298239976024551850036) (lf 516139) (lf 516139)) (node (lf 1843423) (lf 828759098391986196) (lf 1843423) (lf 1843423)) (lf 3408159)) (node (node (lf 8486322024707295297670) (lf 105561572507664) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 1581245) (lf 138552827428988) (lf 1581245) (lf 1581245)) (node (lf 1908841) (lf 1098979475960266808) (lf 1908841) (lf 1908841)) (lf 3195235))) (node (node (node (lf 2617434119) (lf 85770363232284) (lf 2617434119) (lf 2617434119)) (node (lf 131403384971407) (lf 918834384642424862) (lf 131403384971407) (lf 131403384971407)) (node (lf 121509793800333) (lf 138001058758712) (lf 121509793800333) (lf 121509793800333)) (lf 16175177905)) (node (node (lf 44531361898505) (lf 109963377139766) (lf 44531361898505) (lf 44531361898505)) (node (lf 65425170161703) (lf 1008905284254859310) (lf 65425170161703) (lf 65425170161703)) (node (lf 122609976533143) (lf 792711609138135052) (lf 122609976533143) (lf 122609976533143)) (lf 114852565098911132447113276)) (node (node (lf 12684861589) (lf 918820090991050768) (lf 12684861589) (lf 12684861589)) (node (lf 2056363) (lf 1135024766056366134) (lf 2056363) (lf 2056363)) (node (lf 1990891) (lf 1098975076168925206) (lf 1990891) (lf 1990891)) (lf 3391789)) (node (node (lf 15637717129) (lf 138553498501136) (lf 15637717129) (lf 15637717129)) (node (lf 1459221259480481796) (lf 1130517864806744072) (lf 1459221259480481796) (lf 1459221259480481796)) (node (lf 16040943787) (lf 8707746009480191049784) (lf 16040943787) (lf 16040943787)) (lf 3482023))) (node (node (node (lf 1188959098322862084) (lf 15032934430) (lf 1188959098322862084) (lf 1188959098322862084)) (node (lf 132504104607917) (lf 123158993141790) (lf 132504104607917) (lf 132504104607917)) (node (lf 16040681671) (lf 135251742646390) (lf 16040681671) (lf 16040681671)) (lf 8389566579)) (node (node (lf 1220629) (lf 117660629622848) (lf 1220629) (lf 1220629)) (node (lf 135801968418983) (lf 123159665033262) (lf 135801968418983) (lf 135801968418983)) (node (lf 1810643) (lf 7674674273965792755724) (lf 1810643) (lf 1810643)) (lf 3162371)) (node (node (lf 352291) (lf 8455962640) (lf 352291) (lf 352291)) (node (lf 12685058221) (lf 1080981571198910528) (lf 12685058221) (lf 12685058221)) (node (lf 6778560549) (lf 1062946280089419812) (lf 6778560549) (lf 6778560549)) (lf 3391803)) (node (node (lf 11745468587) (lf 7527046286976412385308) (lf 11745468587) (lf 11745468587)) (node (lf 13490512007) (lf 1130531059349127182) (lf 13490512007) (lf 13490512007)) (node (lf 130307900154029) (lf 9076861061328427384936) (lf 130307900154029) (lf 130307900154029)) (lf 3408255))))) (node (node (node (node (node (lf 1106053) (lf 89620666875920) (lf 1106053) (lf 1106053)) (node (lf 8633859947400709554314) (lf 774704906270769180) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 15503777927) (lf 1130494775867523092) (lf 15503777927) (lf 15503777927)) (lf 132507057627309)) (node (node (lf 9597722763) (lf 138546787147806) (lf 9597722763) (lf 9597722763)) (node (lf 92487031301390908245950482) (lf 131955757547550) (lf 92487031301390908245950482) (lf 92487031301390908245950482)) (node (lf 16040648847) (lf 1130517868027969592) (lf 16040648847) (lf 16040648847)) (lf 139104664576181)) (node (node (lf 10537312403) (lf 105561572532288) (lf 10537312403) (lf 10537312403)) (node (lf 135801968320663) (lf 1135030263077634094) (lf 135801968320663) (lf 135801968320663)) (node (lf 1827019) (lf 6789068429939049660430) (lf 1827019) (lf 1827019)) (lf 3326211)) (node (node (lf 1466531) (lf 117659287257104) (lf 1466531) (lf 1466531)) (node (lf 16980091037) (lf 123158994157644) (lf 16980091037) (lf 16980091037)) (node (lf 16443613413) (lf 7305739405685070168100) (lf 16443613413) (lf 16443613413)) (lf 3375425))) (node (node (node (lf 872488965) (lf 14361845776) (lf 872488965) (lf 872488965)) (node (lf 130304007577741) (lf 963882480912924700) (lf 130304007577741) (lf 130304007577741)) (node (lf 1044949476249747592) (lf 1130538756467507222) (lf 1044949476249747592) (lf 1044949476249747592)) (lf 69826438324271)) (node (node (lf 81000834017446539126980612) (lf 810743601377476654) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 64324987297813) (lf 810742499382820908) (lf 64324987297813) (lf 64324987297813)) (node (lf 16174948553) (lf 1130534363923857512) (lf 16174948553) (lf 16174948553)) (lf 135805928259798)) (node (node (lf 117659959222418) (lf 1080976071694614604) (lf 117659959222418) (lf 117659959222418)) (node (lf 466997) (lf 963882482523537460) (lf 466997) (lf 466997)) (node (lf 1810637) (lf 7674674275065304383502) (lf 1810637) (lf 1810637)) (lf 3457297)) (node (node (lf 10847144912193109418018) (lf 109963377033232) (lf 10847144912193109418018) (lf 10847144912193109418018)) (node (lf 1581121) (lf 117661435412556) (lf 1581121) (lf 1581121)) (node (lf 16040927463) (lf 9076861023945032040484) (lf 16040927463) (lf 16040927463)) (lf 3375437))) (node (node (node (lf 13221601413) (lf 109961632309276) (lf 13221601413) (lf 13221601413)) (node (lf 61026049777679) (lf 117659421491230) (lf 61026049777679) (lf 61026049777679)) (node (lf 100344237589254090412032012) (lf 138000521805862) (lf 100344237589254090412032012) (lf 100344237589254090412032012)) (lf 1657386792662171728)) (node (node (lf 17043571204103) (lf 918833290969448500) (lf 17043571204103) (lf 17043571204103)) (node (lf 9002857885867424759972) (lf 123159665016876) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 16443400341) (lf 7305586267904576503816) (lf 16443400341) (lf 16443400341)) (lf 2056315)) (node (node (lf 253979) (lf 15033417795) (lf 253979) (lf 253979)) (node (lf 1548459) (lf 918844287360794678) (lf 1548459) (lf 1548459)) (node (lf 843843) (lf 9076861015148939018260) (lf 843843) (lf 843843)) (lf 3195173)) (node (node (lf 12416589991) (lf 13422805008) (lf 12416589991) (lf 12416589991)) (node (lf 565315) (lf 129752774959212) (lf 565315) (lf 565315)) (node (lf 15638257865) (lf 1071971072335528016) (lf 15638257865) (lf 15638257865)) (lf 3178857))) (node (node (node (lf 11208302727) (lf 98960543219742) (lf 11208302727) (lf 11208302727)) (node (lf 8781442908838841073806) (lf 109964048203806) (lf 8781442908838841073806) (lf 8781442908838841073806)) (node (lf 8707854107422429315212) (lf 114361021718608) (lf 8707854107422429315212) (lf 8707854107422429315212)) (lf 7986913395)) (node (node (lf 1225023080250834952) (lf 1135007172595253302) (lf 1225023080250834952) (lf 1225023080250834952)) (node (lf 93696104703966975552176150) (lf 1008911881324724270) (lf 93696104703966975552176150) (lf 93696104703966975552176150)) (node (lf 1108003719927611542) (lf 792723703766220812) (lf 1108003719927611542) (lf 1108003719927611542)) (lf 14093884496544365527102)) (node (node (lf 10551960982613777399830) (lf 94560953024528) (lf 10551960982613777399830) (lf 10551960982613777399830)) (node (lf 8389140541) (lf 1080963974583681078) (lf 8389140541) (lf 8389140541)) (node (lf 8929278100447367282850) (lf 792724804888477732) (lf 8929278100447367282850) (lf 8929278100447367282850)) (lf 3506479)) (node (node (lf 828759099600830600) (lf 774704900767727644) (lf 828759099600830600) (lf 828759099600830600)) (node (lf 13490495621) (lf 1130538755527983112) (lf 13490495621) (lf 13490495621)) (node (lf 62129722662989) (lf 9076734934150581715000) (lf 62129722662989) (lf 62129722662989)) (lf 3449251)))) (node (node (node (node (lf 1597573) (lf 95668450738192) (lf 1597573) (lf 1597573)) (node (lf 59926403915789) (lf 900818891990007836) (lf 59926403915789) (lf 59926403915789)) (node (lf 110514274869385) (lf 882790749048438804) (lf 110514274869385) (lf 110514274869385)) (lf 139104127393965)) (node (node (lf 13624500363) (lf 783720904101576748) (lf 13624500363) (lf 13624500363)) (node (lf 12282388627) (lf 138553498501150) (lf 12282388627) (lf 12282388627)) (node (lf 1071971074081079438) (lf 1130534360702631992) (lf 1071971074081079438) (lf 1071971074081079438)) (lf 16980549813)) (node (node (lf 12147990677) (lf 14362935331) (lf 12147990677) (lf 12147990677)) (node (lf 9076626847213796245654) (lf 963870387895451700) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 2056403) (lf 792723703900438542) (lf 2056403) (lf 2056403)) (lf 3514795)) (node (node (lf 10773348927598900822020) (lf 94566456066064) (lf 10773348927598900822020) (lf 10773348927598900822020)) (node (lf 4362592287) (lf 15034138824) (lf 4362592287) (lf 4362592287)) (node (lf 16443547813) (lf 9002839860469435924516) (lf 16443547813) (lf 16443547813)) (lf 3506497))) (node (node (node (lf 1409392645) (lf 131952334995472) (lf 1409392645) (lf 1409392645)) (node (lf 6936768500368374268044) (lf 1135024764311535644) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 15772262603) (lf 828752501791981604) (lf 15772262603) (lf 15772262603)) (lf 132507192090799)) (node (node (lf 95118293049477) (lf 117659421491235) (lf 95118293049477) (lf 95118293049477)) (node (lf 101716973740197) (lf 963875884916801580) (lf 101716973740197) (lf 101716973740197)) (node (lf 132506252353741) (lf 1130538762238869612) (lf 132506252353741) (lf 132506252353741)) (lf 135805122822326)) (node (node (lf 3825393685) (lf 15034138819) (lf 3825393685) (lf 3825393685)) (node (lf 12953526455) (lf 918833288486420532) (lf 12953526455) (lf 12953526455)) (node (lf 14832738461) (lf 6789077440436839301140) (lf 14832738461) (lf 14832738461)) (lf 3375389)) (node (node (lf 12282355879) (lf 1080963973643681808) (lf 12282355879) (lf 12282355879)) (node (lf 175926223028284) (lf 1080976069211586636) (lf 175926223028284) (lf 175926223028284)) (node (lf 16577847527) (lf 9076861025044543668262) (lf 16577847527) (lf 16577847527)) (lf 3539277))) (node (node (node (lf 1105927) (lf 117658213441564) (lf 1105927) (lf 1105927)) (node (lf 131403519221931) (lf 918833285130780702) (lf 131403519221931) (lf 131403519221931)) (node (lf 100344827939109294114897932) (lf 1130531060959739942) (lf 100344827939109294114897932) (lf 100344827939109294114897932)) (lf 16175194349)) (node (node (lf 81604190059559036492267526) (lf 123157382455348) (lf 81604190059559036492267526) (lf 81604190059559036492267526)) (node (lf 9002857885867424645268) (lf 1080987067414872108) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 134155184259268) (lf 7305658325498614562824) (lf 134155184259268) (lf 134155184259268)) (lf 2056435)) (node (node (lf 1286173) (lf 138549404876924) (lf 1286173) (lf 1286173)) (node (lf 1564843) (lf 1135017069474971702) (lf 1564843) (lf 1564843)) (node (lf 1990885) (lf 7231862349700968775702) (lf 1990885) (lf 1990885)) (lf 3211559)) (node (node (lf 15637880999) (lf 1135019264605519888) (lf 15637880999) (lf 15637880999)) (node (lf 1614019) (lf 1130485978969063432) (lf 1614019) (lf 1614019)) (node (lf 1080992019110461640) (lf 1108013063494090856) (lf 1080992019110461640) (lf 1080992019110461640)) (lf 3342697))) (node (node (node (lf 13355835527) (lf 13422321694) (lf 13355835527) (lf 13355835527)) (node (lf 11879702701) (lf 112163608428574) (lf 11879702701) (lf 11879702701)) (node (lf 14027415695) (lf 129754184507500) (lf 14027415695) (lf 14027415695)) (lf 16577896691)) (node (node (lf 3422740499) (lf 109964049014848) (lf 3422740499) (lf 3422740499)) (node (lf 135802102669491) (lf 1135017068938100782) (lf 135802102669491) (lf 135802102669491)) (node (lf 761931) (lf 9076536751577721241612) (lf 761931) (lf 761931)) (lf 16980385985)) (node (node (lf 1835164) (lf 105557411479568) (lf 1835164) (lf 1835164)) (node (lf 4094009373) (lf 123158725656640) (lf 4094009373) (lf 4094009373)) (node (lf 7047258181) (lf 9002758795676143108132) (lf 7047258181) (lf 7047258181)) (lf 3391797)) (node (node (lf 1044936280432230536) (lf 109961632006172) (lf 1044936280432230536) (lf 1044936280432230536)) (node (lf 1630279) (lf 138000521592844) (lf 1630279) (lf 1630279)) (node (lf 68726792429645) (lf 9076861034940148318264) (lf 68726792429645) (lf 68726792429645)) (lf 3391869)))) (node (node (node (node (lf 1597575) (lf 13422059536) (lf 1597575) (lf 1597575)) (node (lf 11068532865973856059404) (lf 963870386284838940) (lf 11068532865973856059404) (lf 11068532865973856059404)) (node (lf 128107132035269) (lf 1130493676490096662) (lf 128107132035269) (lf 128107132035269)) (lf 9298240007368015970476)) (node (node (lf 15944059559941) (lf 109962705862691) (lf 15944059559941) (lf 15944059559941)) (node (lf 1482805) (lf 900815594528817196) (lf 1482805) (lf 1482805)) (node (lf 1712209) (lf 1062957274601717828) (lf 1712209) (lf 1712209)) (lf 8523800691)) (node (node (lf 2080563219) (lf 138551887888451) (lf 2080563219) (lf 2080563219)) (node (lf 35737953558581) (lf 8855301945472603127860) (lf 35737953558581) (lf 35737953558581)) (node (lf 9224371956932425629850) (lf 8560027918612425900046) (lf 9224371956932425629850) (lf 9224371956932425629850)) (lf 3293449)) (node (node (lf 12148056197) (lf 123156979630096) (lf 12148056197) (lf 12148056197)) (node (lf 8523341879) (lf 138553499123836) (lf 8523341879) (lf 8523341879)) (node (lf 7047274567) (lf 9076680879959936892964) (lf 7047274567) (lf 7047274567)) (lf 3195205))) (node (node (node (lf 4630683653) (lf 89620666892316) (lf 4630683653) (lf 4630683653)) (node (lf 8707709974640019669132) (lf 109962705862686) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 15772246155) (lf 1130531060825522212) (lf 15772246155) (lf 15772246155)) (lf 16040943791)) (node (node (lf 774704907278172292) (lf 123158389964846) (lf 774704907278172292) (lf 774704907278172292)) (node (lf 134702322573461) (lf 1080973873275338796) (lf 134702322573461) (lf 134702322573461)) (node (lf 1761491) (lf 792711608869699592) (lf 1761491) (lf 1761491)) (lf 974953)) (node (node (lf 466967) (lf 14362632318) (lf 466967) (lf 466967)) (node (lf 499763) (lf 1080987067951743028) (lf 499763) (lf 499763)) (node (lf 15101321431) (lf 7231862348601457147924) (lf 15101321431) (lf 15101321431)) (lf 3490077)) (node (node (lf 15503646887) (lf 918839882200645648) (lf 15503646887) (lf 15503646887)) (node (lf 12953575601) (lf 15034138750) (lf 12953575601) (lf 12953575601)) (node (lf 16577781927) (lf 1044936280431722552) (lf 16577781927) (lf 16577781927)) (lf 3391835))) (node (node (node (lf 4764803079) (lf 123158389817372) (lf 4764803079) (lf 4764803079)) (node (lf 131403519221903) (lf 1135006070465789982) (lf 131403519221903) (lf 131403519221903)) (node (lf 114912724033677) (lf 1130538757541249062) (lf 114912724033677) (lf 114912724033677)) (lf 16175194289)) (node (node (lf 95667109314694) (lf 98964502765620) (lf 95667109314694) (lf 95667109314694)) (node (lf 65424767508503) (lf 1135001672554086444) (lf 65424767508503) (lf 65424767508503)) (node (lf 1098999269451923604) (lf 9002839845076273135624) (lf 1098999269451923604) (lf 1098999269451923604)) (lf 14020088513050675347516)) (node (node (lf 10478164998020038606860) (lf 774704900767711248) (lf 10478164998020038606860) (lf 10478164998020038606860)) (node (lf 1466523) (lf 8855355989767643299894) (lf 1466523) (lf 1466523)) (node (lf 1990887) (lf 7305658333195195957270) (lf 1990887) (lf 1990887)) (lf 3326247)) (node (node (lf 15637815461) (lf 138552827412496) (lf 15637815461) (lf 15637815461)) (node (lf 1613893) (lf 138000521560072) (lf 1613893) (lf 1613893)) (node (lf 15906726091) (lf 1099009162774216814) (lf 15906726091) (lf 15906726091)) (lf 3375473))) (node (node (node (lf 7305658333200028598407) (lf 14362632222) (lf 7305658333200028598407) (lf 7305658333200028598407)) (node (lf 16174686383) (lf 138551887888414) (lf 16174686383) (lf 16174686383)) (node (lf 16040845521) (lf 134152230699035) (lf 16040845521) (lf 16040845521)) (lf 16577880243)) (node (node (lf 14161207443) (lf 918839882200670272) (lf 14161207443) (lf 14161207443)) (node (lf 135802102669479) (lf 8855355985369596788782) (lf 135802102669479) (lf 135802102669479)) (node (lf 778267) (lf 1062946278478807052) (lf 778267) (lf 778267)) (lf 16913268928)) (node (node (lf 15033958556) (lf 15032631312) (lf 15033958556) (lf 15033958556)) (node (lf 12953559213) (lf 963882483328843840) (lf 12953559213) (lf 12953559213)) (node (lf 7315693605) (lf 891809494249029668) (lf 7315693605) (lf 7315693605)) (lf 3424567)) (node (node (lf 7181017131) (lf 6420241642551826022428) (lf 7181017131) (lf 7181017131)) (node (lf 1468229558381068294) (lf 96766553710606) (lf 1468229558381068294) (lf 1468229558381068294)) (node (lf 132507057873069) (lf 9076861041537218084932) (lf 132507057873069) (lf 132507057873069)) (lf 3539325)))) (node (node (node (node (lf 1335443) (lf 112161125400592) (lf 1335443) (lf 1335443)) (node (lf 130303739125925) (lf 123158725361692) (lf 130303739125925) (lf 130303739125925)) (node (lf 1044949476249747652) (lf 1130504671606538262) (lf 1044949476249747652) (lf 1044949476249747652)) (lf 69826572574827)) (node (node (lf 42334217707533) (lf 117659287257123) (lf 42334217707533) (lf 42334217707533)) (node (lf 64324987412517) (lf 7527082324569524437036) (lf 64324987412517) (lf 64324987412517)) (node (lf 14027432137) (lf 1062963871671484496) (lf 14027432137) (lf 14027432137)) (lf 69826975260727)) (node (node (lf 118209782145171) (lf 13423370366) (lf 118209782145171) (lf 118209782145171)) (node (lf 4362543159) (lf 123158725558324) (lf 4362543159) (lf 4362543159)) (node (lf 1843421) (lf 828759097989333006) (lf 1843421) (lf 1843421)) (lf 3162383)) (node (node (lf 8412526040113556504708) (lf 918833285130780688) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 12953575607) (lf 138551887904892) (lf 12953575607) (lf 12953575607)) (node (lf 7449927719) (lf 8781587017975575740452) (lf 7449927719) (lf 7449927719)) (lf 3162439))) (node (node (node (lf 11074084997) (lf 819744752848519196) (lf 11074084997) (lf 11074084997)) (node (lf 61026049810471) (lf 1080958476085461022) (lf 61026049810471) (lf 61026049810471)) (node (lf 44535388872717) (lf 1098968479434702884) (lf 44535388872717) (lf 44535388872717)) (lf 62129856946281)) (node (node (lf 7527046286980775231620) (lf 95665967882286) (lf 7527046286980775231620) (lf 7527046286980775231620)) (node (lf 134702591025317) (lf 1008918478260371500) (lf 134702591025317) (lf 134702591025317)) (node (lf 14430134419) (lf 6789068426640514777096) (lf 14430134419) (lf 14430134419)) (lf 7852597305)) (node (node (lf 466953) (lf 138553498820732) (lf 466953) (lf 466953)) (node (lf 417835) (lf 1080962875072053300) (lf 417835) (lf 417835)) (node (lf 1843421) (lf 1062946279015677972) (lf 1843421) (lf 1843421)) (lf 3440927)) (node (node (lf 11879637157) (lf 112163608428560) (lf 11879637157) (lf 11879637157)) (node (lf 12953526449) (lf 131956428750960) (lf 12953526449) (lf 12953526449)) (node (lf 7584161893) (lf 1107986675215024184) (lf 7584161893) (lf 7584161893)) (lf 3228003))) (node (node (node (lf 4764917767) (lf 107212853723164) (lf 4764917767) (lf 4764917767)) (node (lf 105015105872015) (lf 117659958427678) (lf 105015105872015) (lf 105015105872015)) (node (lf 130305886822541) (lf 107763951951940) (lf 130305886822541) (lf 130305886822541)) (lf 16175145169)) (node (node (lf 44531361882121) (lf 117659959320630) (lf 44531361882121) (lf 44531361882121)) (node (lf 65424633159703) (lf 963870387492798510) (lf 65424633159703) (lf 65424633159703)) (node (lf 135804116066455) (lf 6789041407241773760524) (lf 135804116066455) (lf 135804116066455)) (lf 16980549869)) (node (node (lf 14832345237) (lf 117658213384208) (lf 14832345237) (lf 14832345237)) (node (lf 9224227824150015983770) (lf 117659959017526) (lf 9224227824150015983770) (lf 9224227824150015983770)) (node (lf 1925315) (lf 1107982275423682582) (lf 1925315) (lf 1925315)) (lf 3457325)) (node (node (lf 12416589961) (lf 15033417744) (lf 12416589961) (lf 12416589961)) (node (lf 13758963909) (lf 1130531058946473992) (lf 13758963909) (lf 13758963909)) (node (lf 9224444023324234301610) (lf 7674737348549831868472) (lf 9224444023324234301610) (lf 9224444023324234301610)) (lf 3252619))) (node (node (node (lf 13490004103) (lf 15033983006) (lf 13490004103) (lf 13490004103)) (node (lf 16174817457) (lf 1080976068271767582) (lf 16174817457) (lf 16174817457)) (node (lf 13624729743) (lf 138005219508342) (lf 13624729743) (lf 13624729743)) (lf 68727329415221)) (node (node (lf 29139004465171) (lf 123158188548160) (lf 29139004465171) (lf 29139004465171)) (node (lf 135801968418967) (lf 1080981569990950958) (lf 135801968418967) (lf 135801968418967)) (node (lf 1810635) (lf 8707691942095406694412) (lf 1810635) (lf 1810635)) (lf 3195139)) (node (node (lf 417827) (lf 810742494416699408) (lf 417827) (lf 417827)) (node (lf 12685058205) (lf 1135024766727454784) (lf 12685058205) (lf 12685058205)) (node (lf 15906709733) (lf 1071953479344177188) (lf 15906709733) (lf 15906709733)) (lf 3473723)) (node (node (lf 11611234443) (lf 963864888726618140) (lf 11611234443) (lf 11611234443)) (node (lf 127008023060679) (lf 1062934733740933134) (lf 127008023060679) (lf 127008023060679)) (node (lf 132507057823949) (lf 9076897090125446414440) (lf 132507057823949) (lf 132507057823949)) (lf 3441023))))))
set_option maxRecDepth 524288 in
private def p25292 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x1841e483211e4e3c6678c83f69ea3143428384e09e671e5c3f580611e653d3e01d80828a8b15142a182d303553d0628684e089d30f3c0238f40857313a479342b185720ac41af4f4d9e423c6416a4f4b885a124216ac17b05a93d260ad8f049e8f056c0b64f458ab2156c01142ed85da0d7a2d0c3c905be16847938f199e321e8a7a1c3d10afe011c2068f4188be0fb222ec45d08a6145a797c5831e5d3cfe29d85169e7b0f1c1ee4f3b8b3a0fd279cc15b008602e2274c4e90ead3cde02b8f209e6b1b7c37a42fd85fa0c0c1af47bd8fd61ef42a44f338f423b42798c3c502e90b562d182d49e5f10342e74f2d8afe19642e744dd89ba145a795c02d07b93ca6102835e9d8b3b143cb4f0f805a3c3a792cf251b393c9e0bd85a503553c9609f8d8903c235e2791c7a31e3206a2790c3c90b413c7e25b84ea9e3b04ec69c4f1b9cce1e8278cc7b90ea93c5e3cf87948abb16bc3ed855d0c753c56113845f01753c4e1fa8f119d6a1f1a787c3c70af20f72274c7850f4a0fd21f9c3c907e5139e273850509d13c3625b84e49e1719bc2c685669e13010c0ad8ed69e0f0b7c1674f05877e05b22d0c5a107ed1c5e3dc8716862316d40348408861f0c3c1a683109e0700ec6e3403582f200d2167c17b059d1d463a887218fbe1c82780c00b000e048a167c59900ba06aa165c2cf068a0b2a77fc53b07f21382095c36706c20d8c55241278256004c093461b885a123230bc0f10225153630d854d0c2d3bf6255852108d13bee3648519013e13bc2f982171df31fcc3afc7dd0ebd3bde249848b1deb023406b4ef38b22067a778c4c50a2d3bbe04380b69ddb19bc3494eeb8cde163434942ef85e60bbc1af4ee987460c22773c0f102493b962a5854d0c7537866f08de50c7e378a710c24d0d9638823e7c7850f9d1e7e3f4879f07e906360bc8031041e0632771c66f0fb53b8608782c89dbf021c06b4dc7810e02ea357c6cd0ded1aae35585570d5d370e6e28dc70c7e370a76ec183037b16dc0de444f8742113a3c1c80506821e4c3c147e78ffe1dde3f387769db71304295810709a53b6635486a7060e138a76bc08701713b560a6814901713a9625c86789b9f3a946e741ff830a07fc0114ec180ae3b0216ac2d503553b4e00a85669da316941fac3c907e9095612a863a9be31af43618df09d9f0a241af4ecd830616cc2b34ecb9c4a1c4a764c53909193b1e03180c08e8f01f43a38ec58fd61c52761ce250f8d3b061e483f51d7f01f43cf87e90e253af60fe8262982b324c1508c149d77159c36786750a2d3ae6190832916851f961b283ac8e171c2c3f24eb786ce1b5a1edc3c707b50fc61e483f09d6b1fa43cf4eb38a0614542314eb182f2063236bc6c90dad3abe03280828dab1b2436a4ead8d920db436b46718d9e19c2755c3c70ade0f6a338c6710a2d00d61508571006a063a060c1fd0116035a05ec0bd00120302754c52707be118a753c147072a046c0b34e99871a3a6270cc68b0d0a159a277c3710be61b6a227c1fd04e209a2224c44909de113a380c5190bd2386237fc0050e021bfa396c7e70e593a8626f8ea09b9f36dc35d8dce9d4b1b0c35b8dbe9d4715c40c644c98986132428b4ea1860e3a1a74fc08b04b2035a74ec1750a4a05b274dc29106bd3a5e74b80d69d330d9c1d74e9780320492732c1491cc93a5607881289d270f142a081749d230f3c0c0804d00453a3e25b85168fa3149c28b44718fd21f42235c46b08e2136c28b4e8d8b2201341f6479b8f721e6a745c1230032035a744c7eb0e8d3a1e33786ac8e970a5c19940f381e60d7a384c7090e9502460a680909d0b397c1ee4e658a2e0d2c0b1473b9cca1cea741c5b10b720992740c521085a12842314e7f8326008a73ec61d04d139ee1e18d589cf3060c0de4e778d021a4c6de4e7581ea048a739c0f1024539c60fe826f04d139be0868107004539b629384d09cd7060c2dc81bc9cd3148425584629ccf1fac3cb475d8fe21d72732c7fb0fd9398e3cd87b90e91398629684668ee30ddc72547338ee21f9c3994e5f8f2e1fac3e44e5d8d020db436c4e5b8baa184a3ebc7d70c8d39660fe82649caf16a42e74e558a961aa2729c7250fe91fe604985e11c951f6e2d786a88faf1fe43fd87d68e1b1c343ed4e3786de38da728ce0f0fd9391e1b58e469c9f0c4c1aa826c9c9b06140c3835e9c9707f411a4e498d9a0e1430786e09c531b247144e478d92147434086d89c8b1c3439380e29c871e24398c7f10e611ca671583aa8e1f1c3c3944e4183220df41174e3f86ce0d8c55c4e3d8f121dbe3f8876e903b0f4c1ea85169033207440c8022855f0abc7184e3b81fa19ec2694e398bd6085a71bc51d0bd61b6a71ac2891c6138ce1b38365144538c60fe837d06bd38be0a2851d02a938b636483250d020eac36b8e2b8fde1e22714c51d0db1389e3a28e258fd21d32711ce0907611e4640283ab0e231c443c84e218dce20043b2c7dd0ec9387e1d086f48ec71fec3b14e1d81e2008a70dc4b709a5386632386db0fb21fbe3f887ee9c2f051c1c783af02d238563c38e138ff61cea708c8030e871eec3a14e0f8ff61fe2706c0930469382e1be82309c131fe43fd87868e6f0d940a283af01361e3c0ab87258e1e1cda1d9c7310fe21c921d8c3b3066a0ec2703c31d07160ec2702c4330915) (q (ReplayFast.packedGroup 6 0x1f243e38e671c4a36740d58d331d2a352a68bc6431afe360c3f88d8099db353c6cb82391b291e663cc8ced03be04dc6c54ced8f3233b40ef86c31ad134561fa86431a2933b60ef813719da361c2d087571b22343616886aa99db369435e85b51eae363a3ccc1df0f32345c3618d1099d33ad4768479983be1e646aa86c31a991e660688ce9083e33a43cc80d119da077c03f808107ee1b0c6c38d690b2e3b443ab8eb505a21f1c09480191e2a36342b586450b8133a60ef80d100fe103c6748d6900b63b9c6c585991b0a34d46d28d9d0b6a1e5435e8e251b1e06ac33782d10d5933a6361813d1dce34ea3ccc1df0f3233a43618cec99d3361c6748d6899db366c6b68ce98eae0b44093479983be034403f83f7081e33b47738d0d1b1633a478580db093b33943cc87b10939343609e86c31a7533b66c2813d1dce34da188c42d1d51034678980d1062207340e481371ae533ae08480fa99cb00cc72e47f18cde3662188c1c91a9503460688f13062207943f88d4b19ca04dc6b44ce58f8a35ca3f8c7e91aed0c460f180d181a2343c0688d171e26342468683111a26077c3e28d1086230c4468d86b903be3442068c0d11e261fc46a580591af635dc6b387d50eae16846bf82d11b0616bc74386bd1b011fc60688f1319da077c1fb89c119ca00ec041801113821fc45384aeb82da09e405b47f181921fc45754ce581b6339467587c519d11fc613a826f02ea1fc405d4cef85a21d5a676c1df1aa235247a98d4c81a30fdc068806906223d3c4e080db19da33bc35c8ce881a3077c034808300763cac4e04005800a03427bcc0410b060fb27bbc06901053dd632885ce8e430a3c07d40058e4200127b9c4d10a1a118a7b8c42d08c53dbe1f6858d09a53db62c48d9e9b4b36946c886b71b151fa603487e8886310c40484e4f8746393a7b3c43f07b53cae06d8ce69e471bf43ca4ce581b6339c0e48ce49e2701947898eae9e33397c74b4f0b9b0a10fc6744efb9cce3cf274ac2d11d293b6670981669d4710d42484e978ade1702745c5b10811397621f8eaa9c731f847684e378b120fb26d2c6bb0d8636926c4c5050a1a12323fdc3a306151d46068875103511f863d28da3035113ee27d87e08fe314e430d47eb8b7210223f4c5ab08111f8627f848c8fbf16dc76c47018d921c023abc0610ead1f760218d888fab167479147c580c23c623e1c3711df51f060358e8a8f7f01ac74b47bb86e238e23dcc3cf1e55151602e85448f6f0f3c78545a180c2168212ac65704a91ed60bc8ea289df1b242774155828a05520b2c14702c905a60a381688dbb1b2436e418b82f2062a0c7c179031d055e0a2815682b305140ac4151828a05420a9c14502a50f661e383d882cf051c0b341ad82f606b20d2c17b034906a60bd81a8834f05ec0d346e38d961b8a374c6cb0dd11b9636586e48f5b1b2471b47938d92397236cc6c90db11b6e36486da8dcf1b2c37347398f261ce23c2c7bb0f591c0e3c287028e0f1e1438347198f0a1c62382c7b90e091e8e3dc87a28f571f743d547278fba1c9a3b5c7f10ed51d663f887588f531fc43d444f98ff613e23b9c7fb0ee512d63ea84b48f671f543f047b18fbe1ec238ec7eb0e391bf63f486fc8a931f142a447818f8615223bfc7c10a911df63df854889f31ed427c476b8f6e13e225ac7b309690d063c083408ed31dfc1a047598efa0d02143c769050d1c0e3b5828683f71d640fd40058e06001237ec6fd00091c1638280048e0f1c1c0024f2780c23c9a188c3d106213bce0c08ef29d4b1b3c752418d8aee0632768c0611da13a7e0368e9e81f7052c07d46798d9e19e2103c185040d058e0a48162833f06040cf45df8da2177a204c3d108110a560c382948dc31b343704e2986e638a21f6c3cf07d93d762da8f5c9cd701d47354e8d879e3a32724c52d1c911d5e79387570f0a1e947684f2b88ae0fb2792c355069e0c2a78ec4b709c13c4e00581249e23137c11cc5b505f23a1a119c233068e08e2761c6350cc9367601b83dc9b13056c0898019016d35e62ea861087ef35e41fb8d9d0d86077c6c444e98b1213a271ac3a31c69368e3c2875685d70bac1af4da1878605d26cfc42d08c936662d786a69b273b0c2e04d6b8baa381269ccf130b81345678885c0999714342754797885a122a1fbc3f71a2a3d9c66543dd878e15bc1ee43f7999636746cc83c90b2e015c1fb87a10fd61e5c35e8da1027634e46ce84cd1e56364a6a9ce43075134567928ccb1b3a1adc35e8da31b4219bc7b68d6b0b32015409a8d5305f23a1c3ed85b51b3e36647918d1500d63c727b6c5b705ee3a1a778c4cb1de13dae0bd824703513cee23e85169e5715bc79541ab82f606aa791c17b1e76091c791430781b201f20dec07103060c1c0de4f679b3a04d46a984df1ecd3da60ad81129ecf1adc6d14f1d9d2a3c727b2c0d300453d8e2cb8f128e9b1fa43a682ce9ec3175c28b4e85878e00b474247cf8e321f3c2e04f5f890a145a7aec3d100e6137c2044f5b8a4e134a7acc14f09270e9c0b6448f891e141c249471f8fd21c7a3e9c7df0fa51dee3fd877b068111a629384689e5f16ac7974f578cde1a9a792cd89027e332a78cc3c90b4a3c641698f269b3b3c946658d9d03c635e226cc03d0105135626a84fd09b13d360308f4c9eab0ddc1174f538b4a) (ReplayFast.packedGroup 6 0x1c9c3a042eb87460bac136405f8ed21fa4030805f19811fa63b48ccf00ba331a3b4c05300aa015c6ab471d882a1fa2244c5810b0637d215cc06b1c3902960528d9b1a9e336c6578cad0912120415c802d005237dc7788d4685730ae46ea44838b4a06a215cc2b903c237bc05281cb1b5e366c6a78cdb08f6121c6fd8df90b4a3b0406f8aeb1a090ae60528d9b09061c746d38dd5014a353c66d81d3037e37bc6d78133027235946a3806b05711c763b4871c8c2f15c401587150e263a2471287b5031e35241b481f50c2d1da6052806b1f12359238ecd4f19b637f438e8df90b2e00ac0528d9b08f63b046fd80df1a0a3754043825701ad1c7605284871b35185e2cc80551a9206ac1428393049a1d943b445798b4a3dea2a2c4991e65120e2438df8857316946a78cdb00aa39cc16882b8814b02946a78cdb1a5601442418df7005a35a403e87131c4a38046d785450356375416885791bfa15bc30b83bf0665185e0528d4f19b634ac02884831bee00b46b4807d0e2a3a247a48297057a35522bccdd503c202922a2cd4f19b634ac02884831bee00b46b4807d0e2a399c2a18f3c814b37bc2a28d4f19b634ac02884831bee00b46b4807d0e263ad438a871d1e9238046d7814f02b6341404280a5087e37ec6cd84731df515166a78cdb1a5601442418df7005a35a403e87151cce3d242a280491f0115166a78cdb1a5601442418df7005a35a403e87151cce3d242a28e931b4e3cf416185791c0515166a78cdb1a5601442418df7005a35a403e87131c4a1c547338f491c0236bc30b8d650a8a3cf26b4cd2b1a9e336c06e8dfb0a82353c66d8d2b1baa03646828f4902b6353c66d813f1ad205da121c5710056166402887150e263a2471287b5031e35240d5828506d208f412184cb8ef61d6c10b4483899634146958d4f19b635b46fe87b91bf6037424184cb1a0a3d240258d4f19b634ac028807d026a04fc0158d651bde3e146d34483890635b46fe44838e263ad42658d051e92012c7008daf1b3632bc65685831da237e438d845309063bc26b6cd6d1e91132e7a484cb1ada37f2265cd2b1a9e336c06c80271c0236bc2658df90b4a3b02265c5831e92012c38d842d1e92160c02584cb0e36366c0498f8388e611927a4cd471a9e04ec66d474b8e96063a799cf3307b53bee7688df89d2715f46a64e019c023752743c07d1df61c523e7c5710f9d397e2ee82069c03353c66d81c71cbd366e6cd8e931ba9366e7008e871bfa3e3c6d38f490ae216542e086431bf6353c66d805100ae366a7a4cf831aca3d246828d4f19b61f3438b83071a5601ac7c38d4f19b63d2468287cd0e2e0c1c69587c71c023a1c6fe8f8f1b4e15c47c58f8d1bf53a4e6a78cdb1c023a1c6fe8f491a0a3e3c6d385711f163a4a183c02700a20c1a7c3c0551b5e353c66d813b027e351c6f782f51ce53e0e6a78cdb1f06369c0998f869f1f3a1c6fe8dd50d86074c6f74f8d9d6a38047438dfd0b2a11d41fa8df89f073a1c6fe8e010ae2353c66d8f491a0a014c7c18f8b804e165406f86430f9f1f3c03e4f499e9237526c6c04302b6185c14b8d8d1e793e266a7813519b53d266a78cdb027604fc6a38f491bdd3e1e6f781d31ba912161238d4888ff11fc2428ef09f0b056c07882bd022535b62668d6c9a2b165468a4f839baa3a4e7498dfa9f03369c2be8f3c9d0f3a1c6ea4f7f8afa0f6c75884390412371a3cfc79f0e891ee62c184170f713df61bc81629ef700ac76047b9808e1ee27afc47f1ebd3dd60ad8eee9e57010c05b4f1985463c6278dc57d07b536962cf802701b2369278cc57b031d3c562be8f669e27167401380df1d813c2e21785de9d2b0a241864d9b9b3637e2743cd4f19b6078472fc13f1bdd2bae0438d4f19b604e46a3804302b62baa72ec59f00aa03746d2c24700fa3b2c0d44d9b88ea34aa38dc40d07d9029e37e871b014d366621c83f51e360f6a6cbc3db1cbe170201bc0370542063a6cac4b71e7d36462938d9e9b1f00e42be8f3d054236363ce8709031d353e6a78dd49b17056c0b74d87870608c26c2c0631e9d35c62d38f749adf15f47588e631e791fc63f884e49adb1af47014d69878237ba6aac18f1b4d353e0f18d4f1bf9354612880d687c30f8429787989a9f077c3618dee9a9b00e479e4d498b3206a269dcf1919c934de260867701f5072602f83f481a303440e881c89a6b0884676c5d919d9346e3af87689a330a241624d17840a159a282c5050fe3143424841c981a207243f88d7a9a270e9c0ba41c983920342688c2f5024d34362858515091934262aa861099df1774676c089040d1fc636181cd1ae51e662168460835b046c0d6474d829e05da11cc2c1099d03460688239082a078c2e381e50e9a35a436086bb1ade1fc46b8474d8e9a344468986c10d76346468d866f19de1ab23a6cd771ae63d343608cec84731e6411c8d7a8ceb19d46cc45a18a3e134211cc3f701a21e6411c874d0b42359a3f8c7f1091d1d362078d670d6e1af468b85991aea360c6c08e970b6a3a1c3e382d10e9916866bb85a10eae34346c142398f32343c1fb80d10f3207a411c8d670d6e1af4676cd8300b635dc6c087d50fe235fa11cc07f081e34d46768d090d6e1af468d82391a3134d66a486b70d7a35c411c8d6e99db166402d86b70d7a33b42b78d170b82))) (q (q (ReplayFast.packedGroup 6 0x3cba052c08501b60144628811d19520694612817b004e0c1c38a87131cce3a2475a80cf1da2326463780a503560b3c2a38ca30dfe03ac0f08c13191612240eb8c388913125c28a85030126119478a8f19192e1224025871a814b08ec01382d105a60b7c64580a503c2328c0e98c390f9e18f42ae41a598a2009c02883070e2a1c4c7338eb51da232642a18e2503560b440d245438a8616642d18ca3195a3d742068f67192d06963898eb502963b4464c807302450476123859f0ea1033e0bd871f1c4a06a40d280cf0a8e047437e47cf8b321f3a7efc53502d13f760a6806301ad3f6e2b585c09fb314741b986da9faf38541d64fd58ae23e2a7e9c14902d93f46034848c9f9f14d46fe8e111d4d3f36612813319153f2e0a4854102e53f260a4816e9d67150424644559132013c1ad83490292142c1a8851117da3acc5fa80d901b62f54633806500ce01a460d8c4504c6318c271817b0b4a05bc7e489f30136027451d8a7b046a11547404fc98792021406483f514161e8408b80970dfd3ace031806b1d653f1e09a8c1a9f8b0f442454fc3829605341e7804100453f064df895b0146260a7dfc35b06a2053406b848704c93ef60a481709a9314d46a44f8d894205ba713ce2703511a36024868c9d7f015c75f8f369f07193c3094f4585f2048a796c5d51d99226644c8c6b1e5a1b0c62c4f2d913231ac0a58f2d02460be435b8c7c9e5b306c7a28f831e5a08e60a581490a06144411c81129f07306c44c8c6b0262302426686bd18f122762c4889c9e8b306c759803d1e5b04c46044eb3983604d45ea4ce98ade15c462f804d1855227622a83ec913311ec28a814b0a06053444e8ce900460f3c44c8463079e157c2bf85030a22196430886df099d22665f6814d029622746748023079e317c01983d118c6157c23d857f06b60d2432d8eb3045e30ac30a857d08720f6c3ca8eb511322f5409f8c59039e3b446224899829605240a6841d1092226404d88189d67076c0ee8c59027e2f52674cbed030230ac018834906b608bc2b08183113a3d1423d857f1e5a173430a84391f06319c7598fb70836318c5ea805719d2037c389807c9f07060461584170822317c631857d19d21e541ed4ce9830633a46224f2785a23c9a7a2c14b029a3d12790c0570e2a1c4c7338eb51e1e3c8463c866f18f922767c18c5f17da3eec5ea889d18ce208406f8025009230ac78a879d0e3201f409f813500aa316460d8f8d188922767c18c5f1f762f54012847b17da0d6c1a4865b113a01241178c2b0afa3ef438a8e671e1e0f6c63c84390dbe15327dec14b0a1614441838bf5027e04d423a8c591836049473982f909c1227644e8fbb9f0622462818511112115d6384854888f711ec2ba8c5f1f07012c604804102762f522bacbed18de11ec2ba820f185600fc024889d97aa208609d8c088aeb140c28a83d708ce2fb4637844308f60d241ad82350aea00fc0248bd518122084426c13918b120864108c09057e213454f482187ae20822bacbed18de11ec0128c2b088615d41ed879d0e12063244dc041112300f4268484d829204044fe48218a06144426b447b904211ea3a2c14d01ad11ee23d834906b608d428a814b06a2140c0a68c6f17da31cc615884d041e119c1e78023030609946228891048e035c5fa447b86920d6c11a85150296140c0a68c6f17da2084615820f109a119423383cf0046060c2a98c451f06063463187450b4a018471281a910c211ec5fa80c910192136615820f0296053444d84410886319c62f83cf0046060c2a983ed0832105c0f5482197da31bc1a4835b046a14540a581490a0605340c08e910046119c62f8443113a213404d88209f730e3c1d6489b8296053444d889d00453e0e28a85031f6e3e0c1f64fb7881e10340f5489182960534448888f004517fe05181568beb17d42ff85669f6b16242c384ce9f671b442ed85169f6312dc268468d858609aa2e1c6870d1a159a283c5c307fe107a19cc0b102c5086e286850709c9085610d833904293ea613b8fa89f5f383c709839d1f3205a430e80c30929332e29d8ccb09293eb62518f4a9f570dbc04d81569f5306bc1334fa786c63dea135c58f033d099e135834f04cd3e960d78f259e4a09927d1c585033d3e8630e81a1074209927cfc1f50f8503ee25f80fa9f3b07d42f680a3042d3e6e3128f99873a14d43734f979b721b7c6de4f95886a02427c9c0930421366e07e8d9a9f23146436d4f8f8bda2e327c6c2f500e239ca73ec0c31cf93e2612687678e861d9a7c3c6250dc53e160d782649f03163c2c586e09ef707d410b4f498be6146436e44ef8a3213ba799c7050f0117de30085f70acd355e1c886e48fb3359432384f51aae1f6277dc1910589387631286e69c071ca436c4e018d2a04541874dfd8a6a33026fdce2b0db5111665784448fcf0b943f386e49bf31ddc39f4df78b1a0fb26fac28f097603ea6f7c3730a3a178436d4dd5832236bc36f82309b5f06441634da7896e138a6cdc67b059135b603680229ad318946b2c7d70dcd355e3d4844a9aab1d941254d4f87360e745224d49873a1b946a3ce1102d134ae2f082349a0b04040aa4cdb8fde1e4a667c2cd198f0d541184cc1872e1a743724447888e1eac39a4caf8f0a1fd2575c3d708890c3608a869506191fa60d782628ed3) (ReplayFast.packedGroup 6 0x1c4c38b85d50b62399c71287cd19ca3c1c62f8c7d0f6e31e42b685c10c7a18ea067c6df014b0f0437a403788b23b5201ac5150a16018c7e84033806600d464f803717c2104c64c841d1946165c0a580a50f2a3ad40e486b7184a32b436180651e8a322a052c0cf192e02947498c38806f00dc0198079035a033c2128c9900ae325c0528c39007205cc2bc807d093a314438a820900e2399c0e5811d113105ce0198079035a033c212822317fe01ac0b981e2844703645f980cf192e029461c857d007236341214173835a326402b81cb18a216940b941e3814a00cc01a8c9f06b60d240a482311132127c05e41ad819e325c0528c390afa00e40a4813b182604d409f8c25191605b40398d8d077e11ea052c0a5007e2f840248242814b00cc01a8c9f035a328c20e8be103b602920d6c0cf0a06144426781ad17c2076464581e3027a304a0f1c14b02920b0c08941ad8302052c0a681ad19320f440118073006d06b601980790b7a033c1f78424819f00d464f8033082e328c06786bd1955033e1678035193e00cc20c813b17c100de09a8c24806731bc019804f0a16144401b8be100c6019c034806517fe314464c8c2509c616940e489c114e21e940648da3035900de01b80a5827e322a01bc03503c6327a019c03717e60294651847b019e325c111825117fe02142b78033078e140c28a846706b60d240a4825717c203647e0895b102e08dc024819b1826267407f8f3d00a23c8a12bc223019e2242128c035193e05341284223806e11ec0528ca3006a327c0a6822304a311d406b8c9904a2165c628806102e5088e5ff803717e6052c0a6881901b2020c5f040cf84462f84067808284470294651814d02960f3c0678023030631442cc803708f600d464f805504462ffc23a81731931088e0a6814b019e00dc5f980d91031033e1f580ce82e705340b940cf829a052c74880a5194601045f0835b006e0d2411b847b17e605240678c990b2e015c7e080d917fe05ce06b823b04a20fd43f08c50819f01045f0835b006e0d240a6814b1d2208dc5f98035193e052423a8bff01b23f0201bc0a5194600d464f8173192e033c012804518720f7401a8c9f02e6325c3ce8709006e322c63781e3877e3f2a067c0a5194600d464f80cf193211cc654859507a205cc64b856f029605240a680b70ca6008c23a820918a206045ff8c3900b6091c01c8542819f02946518035193e05cc64b856f0292053406781e30872095c05b8209044630e401c83db9e361e743848eb084af00ec0218be1048704ec60941e38b2e00d464f8173192e15bc0a4814d017202f4012803b008a08245f08c3900ae1e7c7584173808e115c76a40cf806a327c0a18457192e10e40528ca3019e3d3c5f040cf8ade165c01680cf07b5050e1ad83490292053405c80bd008a08c2067c0571e2d029606780a518de00d464f87b9192e00b40a481d703c230e464580370e921e6c08e82790272304c0218ed5094205ca08ec035193e1ee464b802d029202f421c8f1a806f15f40a4814d1d6200dc1048f2b1825029601a8c9f17e611ec0a18c9908ea11cc5ff8ca9010a02945f080d900a2072c08e8c50828711ec5f9814d0396314403085a51da21e946d18719035208ec06b8bff060e033e5f080a586b60d240a4814d03ba078c44c8231007602da01ac5150a16125c12b848d0a8e00d45f98047014a103c7bb40a5806a2fcc2a38047079e095c5ff80a518722f1c0a18be1005603740288c6f0c2e194c628807d1cba090c65480cf1945194e0a5814d030601d4011461784ae142c28a84970919151e24b85030a2a118464b825717fe029461c803517e6069476a820900762f8406e8051093b15f401c87471d61095e24e82568a87389c758425798de125c12b806d18a2326424b8c6f04ae01ac61281490f8a3c1464542578a2a142c0a680d704ae122a24ec03517e6125c63781a5029a01bc13780d6891308c40d2c5150292140c0a680bd016e011c23040a5806a2fcc0228149029a31bc11180b6806b024c01a8bff034a0294628806d037e11ea052c1a5014a2f8401a8bff01261224651849d03ae11ea24ec06b03b63f32244c0a517c2037c013805500fa1c4c75a87151cce069401a8bff029605342cc8ce5192e3a4403783f5193106960528be1004e037c01a8bc7028630e40d28ca30ae2122462880551f16185c03e4489806a2ffc049814d00da354423d41a5806a2ffc04981a518a2072c0368898834b30e40d28c9706b6024c1a48237014a2f8402a802701be125c28a8503012611940a4807d0e263ad47e0840d1da232620d2c0a517c2009c06f8f1518de1e740e5871918a2015403e40a5806a2ffc24b85150a06024c232850b00c63f7423d825704a232a4628848b014a325c0d2859f0c8634ea01ac03517c2030c24b85150a06024c232835b02960d24285814d091a0f4403480a5192e10fc24e890b0912008c01f8236893b125c28a85030126119401a8be10a16030c24680a5192e10fc06d8415093a328a244c4970a2a140c049846501b605247e041a583c6328a052c06900823f0c207855307d900d606184970a2a024c28580a5006a226403a848c806b069464580a5004e06fc0e583071872328c38a8e671d123c5478c8035192e32ac167c4cd182506960e380a5860e3b2c05240cf8ca6)) (q (ReplayFast.packedGroup 6 0xb8a6ccc39902d1364e3f786da9b1f03547b24d8d82960a2c7184d698a3a0dcc6b481549adf042c19c4d6d83120b126b4ce531c5135460cd8ed69a77043c1624d1787be3ec268ac5f3013e33da682c1050216008a674ce1502c9333e72183ae998f149c6074cad9c2a0eba655c37f1dc132a670a816885670df41aa82b3045d328e0648164993f03245464c9983e60d7a64bc355068e0d6c6314c8b86aa0d1c163493d851a19e249dc93b127a159a2efc4330bbd31f6145802298f30df47188e4d051a159a639c52707be21342674c6f8a5e058a387c70f0f1d31ae29384608a2b143424541a58a0614540d2846498cf011c2144c639c9a345c1af4c5f9c860ec2628cdf90471311608782cc987f0a341af4c39819205a23f0c7e1059930ce2958162984b0d7c72682010acd306e1e98fc498273f5c75342af83fa0df401482af045d303e1ef84609813022c1034c03821e058a5ffc4b9099d1f562f987d497e70e3c0b44bed870602d411a4be1816a36425eac31f07592f1e1b384ef0f861fdc19e89c18e220eba485c27b0322116c162489d8f1211ea448c37d032209ec667484d8a1a1182410c37d021e02d40b148198bd23e423f5c51d1f551fa63d6851d1ca63eaa3f0c355046d1f5604f82168f9f18b431885668f9b06440f847b98a7612423cfc37d04e606740fe82308c670fe4273462f8c5e18cc2b3479d873635a2067c65d019d1e6e2cc8fda8f2b0e6c70e44e9885a13a23a8c36b1a091d261be8dae8e8f01ac092448580aa12123a2c0391add12d61e684b4850f05fc143470382fe1c0a0fdc17d03f517fe1b785fe8af314d42bc45118a721442228c37308a10fbe29083ee89070184241471f80ca3b9a38dc3711e911c5e1b38e2c8e2b1adc6f842578b16095a329c3d10ca51c4e20d8f788e1301d43f546ff809a3bca37ec39d1c26383c29a857902ce1a5408a84e48d5b06cc72c45ff8a3617fa32dc51b075a390c2ff461b8a8212ca30bc10d02c516763fb87111d3115e61ce86e48a8f0dcc28e87310fde05546cd8e288a8706bc7744511885a1284248450b86c60ea2173c51b05cd13a67b68462893b0a2c22c447b86520ec2239c3a30fd1116e1aa8345032208c222cc26504d2021c6b6445786fa331c16344518a3a055a1f7c42d07bb128423243db8932038a19dc11b02c90c1e0ab87390fee1b6a167c2cf09210ba62518d9e85cf02740ab42cf9dbe01bc24542bd858a04140ff4257808a08b40cf425188a2116c28b42438b0e3cb2016c597005a15bc78b8f3c84730ba419d82e68447149c2168d94823b052c0a6811c8273018468a40379b2606a201ac49f0c3500a60148bd51f7600cc01a8037113100d603f8034806f3b5422f8036806b142c288803511321154034806509c6270201bc0330272088a01acfbb01063eec01980370069088e6158c5f0072090a0e5c0390afa3ac20d6c607017105ce1fe85ce827305240a6822d016d02fe00b8ed2805300a401981cb044608e463980bf02e6226205fc033017e06b409c84e918be090e0198149029a02e405b8439041208b4615857d07b508e601981ad017e088c63381390396318c02b8149029a16747898ec107ea2fb406e87a109d202dc5fa8e671d12317c1168f7f185506b601381ad17d902fe1118c670066072c631802900f2108405f889917da3c4c63981738b4e1454285817301aa123205fc033027202fa111c0330272072c01481e318be00dc0168c6300ae142c288889908aa01f475f87131e4231f475a85a91da231140da807109c61ab20f1c4171139072e0e580731f8d072e1e88139005200cc0a5814d1132008c0d68f431f8e317c0c08c2b0afa22640e58c591b1e363460441cb8472208209cc0071132010c60480290272073c42641398272318c0038025005200cc0e58c4518ce078c6398e5d0485078e2d5835b06a205cc24382628273001c44c8043181200cc0148057027231640e78c4503c6169c0b9823b0445078e6228c7303c61f545fa42238b4a38e20f1c35b06a209943a241cb8b5615fc32d84110b9d00a60148c6a823b06040228022817f117c76a4029817e00a408e807918ce072c02281ea839700dc01940bf8052072c1e8811d0ca6011405f807906b605241a88c6708ea09a473581f1065e05b205fc47318cd00a608e81cb005202fc023822318be33a40f18bf500a23a1a0f1c0330292078a111c0330292037462f8bf503c7121c63985950c863a5c3e48e671d12088c0f180bc84873efc5fa40bf823a00a405f80330292053405b81e31cc6088a05fced5023900a60e583d1023a01e40198149029a0094016802b0052194c121845f017e08b460184cd0d7a30fa121cc33181e162c116819f057a07ba0e5c11d0396318a111c43908be3aac62f41e38066082411687b5185506b60a4814d0359072e02b8033029205340d68033029205340e580b9016e10e422f8209045a317c7558c2b0f3a1c243da41cb8b2e05240228c2b0396011c62f8ce90b2e36620e5c0bd04121e7c3da41ad804a00b40158c5f1856117c11680be823b04746318c6b035a009c5f641ad8b2e115476041738baa193c31d411d913201bc03a804f023a11cc6398c4517ea36945f6411d86a22264037835b00ea098c0398015006631145fa8c6b17da306c6338599004e39741838c730e2a) (ReplayFast.packedGroup 6 0x9a46c7810b032d35b63688f2884b7096c1854cef84b23ba2676c6370c72159a65bc4b70a4e0f7c26742db872e14d42bc82db02cd30fe3678c3e9967010c02282ca993f149c747408b8116397a61cccb3196e036406e8cf497eb14bc1bf8d6e8eb736843ad4acf897e145a3adc75b02e91d9e1b183ae8eb730e43ad86ed02de0f141dc876717ea3eec6778a910c4a3fa23b3cc3904661d6c3768acf03ea3fcc5df8a8d193e1d9c6a4869d1f7530e60b7875b1c5a2b845fac2890fab1a3c655475b8de605d411987d5073e1d6c5688b0717822a3c0fa8ff30ecd1d6e3ea8dbf073e05bc1bf83c517ea1d6c601476781921d9a3adc1f50f860dc47f9828902de0dfc119815b1ada0b243ad875f0cf6384c3f986d909da33b461c8a9099db383c1bf828902b60b140c0830d0dca21fc53e869519da0c2a5facff302de0dfc1198a3d15a603247f08bf500da3b7c6014dbf873e0a240b7837f04663f9c60183c51b7d0c3629a839d061936fe54d88b7116a0dfc0ad82c5031233b457a84ef1df2400a3eac7d5160e2a3c5b180c91dcd1f561e2816f04663cf47f98df103ea1f0c800852f085a1f545488b6519df03247ed47d5821e3fcc0a487d50d3a0c8462e8dbf1b2a1aaa3eac1f506e229840a3870f0faa1cf2676c37f0292056c80482c5038a33b43e78cef0d9e0d7a676c42d09460b3c332850919d90c367098e0f06194026162858f0591401e34a84ea825301cc09450058e0615226b6c37f0126056c6b64ff1885a128c248862d1fe10d061a0870e9e0b0324782870e86831d0c1a05003813e17cc10a500197562d547e78a7c99db33b41af47698ed203827ffce0f0af13ff60d0830a9b2317842518d908aeb0e441d7418b8aea062a1c9c06b024508fe1c98e0f0ee608fc3bd4ffb82120b227fcc0471ddd3fde7158e289feb16d43544c998b6e1aa2567cad3147a3e9c56747679fc21c3c0d0876697eb2fd41448fe10e1e06843a0876519313b9e5e08fcd151d37c65698ee71c2237c215ec73905790ece04d83b29fe70e641cd8a908ecf1d9c1244ff18946124431885670bea16342304fef8a1e14042684cb981be32e27f6c39b1c261c3a7f5c1fd04de08c23ecc499073618943ec4f6d8b7a07b276ecedf000e3b5a6e7c3f909c5019e031806704c508ce119817488af0364668423384660df413c83310322115c1d081fd1baa3904118828d0c16183c36f82cb1e123ce41348263003a3cb222bc2330662115c144868f0e91115e119837d04f20cc47b681910d9a3f2472684570c1617ec30786df0e92322c165828d1c82010c79c8011003a159c7f58edd0b5a373a22bc23304f20cc40c8868f08ad3fae0f481e70b8e020a7b6c191066209e41be8f6c9da70e4c769419b86fa066c7a24fe98d3a0c846df855d1b753f9e5848fe114913f962d9863a9fc736a41238dba9c5b38b45844fe18a6a0e74144830b19a6391634a81151c893e4604e81529eff0dcc1734f798c3a3e62717c3731c5d3dde07e8140846708cc0ba4f3d96122b84716cfcf1491177e2fb85df0acd08ce1dc823302e934861ce85351c5a3e62119c3c31a42060c119827103fa06440d78e41036205bc7bb8e7991ca21fc7e789489a4308cc1388e590c6a1bca66ec39d1efd334e1448308846705d41e182328dbb1264225455581263e42183c3730a3a0c1a15ec7f70db906b60d6822e84673cc41be855503223de40c8837d057a07c40b78cdd058a056c669823299bb064415e81f108b6334e32c86f2857b06440c1837d00ce3cf473c855902de3ddc7208355057932de65b8cdd01be348264ccbf919320922659ccb71966036c6694d3b885a12522aacf310322079c0f4816f03220df469d8f3d030e0d54145845b1c8215fc32c80b5015218442af8555004601fc2e74fdd80ca048a7edc11b0642347c3e08d589fa3030476f82349f9b1a746a44fc787f23f1629d848a9e7b06441be803d00763cf228ac53b0a293f0e2d486a89f773eec57043b388a20ecc0704fbf8e86200c2bc4fbb96c229845b28fa787323d9a7c9c7730e5d3e4639284509eef02bc7bb4f8b8d2a1ba27c4c06b01813dfe0fe82631cb2030c30e8f659eca3f7a7bcc289058a043c0b74f7786fa056c0548c7d05893db61a6834f058a362c7204f678c4a1c3c7b2ce111f31151601c85449e931a7437148218a5e20823cfc6010f3d3d16057822e9e87046c17249c193821fda79ece4106aa0b12795c32d06fa0644791c2891a75300e2958c029e431a5408a83129e3714d47534f199b12138a5eac38b17a93c5614580f105893c1e1b386d89d8309dc0d985c51d82099a782c6251f113bce27b86e49dcf28f43878a9a9dc31a542bc4ed59aa60542769c69d1f0d08fe11f86e29adb35b41084e279f4e0d8c3ae8e269d97162c1664ec19e0607ba75fc2050bbd145628a84e29d630fe42104eab999e0b9a749c67b0d89065e0cb82ca9d0f1b7c1654e7d86ca0b9a731c3f9091d37c66f88aaa893b0d341aa849c9c8b15e4716ce1102cd0c362bc830d02cd389e3c483ae9c3b061c63e4ddb9f3239f47ef44438886376a6fcc53b1f5937c66fe8a3c8e1f14d461c40e58e1e039264fcc9f160931be05a8c6e9b5f0d5416447d586fe1b243ae87590faa0a0c5aa82c50a5e06247c981629b4b39143a04d9b85061dea11fc33f047e)))) (q (q (ReplayFast.packedGroup 6 0x41f64aa85ff12e541ee04e89e6a0f30fb40068566a0ef28ec54485f314f533ae1458ceaa0eb154c2b08618a0e70e3c1d742c39d1a0b0a752c691058d1a263448ea48587134416184cea0e3160c267506f8012001c06b4ffb8d123fea612c37d1849110e2218de2a0db060c0f34a0586ca0d8c1b38a0493e3027c04d89f099530e3c654506b80d601b4669506986c60d9c451506786fe052463ece4d18fa0d7a5f0c60709462f824e0c36713823c1a832c65f0915418e668813b1a79039607283b0847b0e640a3823ca0c3124428b84b919d9417e2ff8e430ecd0b863ca8e51103108f670987730ef6059411e82e0a0bb12dc37e505b9ca21b6a82cc3952095415e2c78692803b40ec00e85669e8b162c0cf467783263d1214dc52b09a10a6617c833281eb0bfc07a429580763b5a009c0190026035a00ec0bf003a035a07ac0f50cee0a520acc14505320a6c0ac4c6f870631ba807c11b201d185e2958383015e185a82ac0711ce91c3e1cd870ea0a717ac38b50518a761bf2827c361075d33061b386da847f383c11f84f7198141362958d949d7716d475d504b8e7e1ddc18c5049872a0e745b250479e361cfc3bb869d063141160fa83690eb1410e28c8792a0830db480ec6810dad3d0e3038bec86330a1418c8f429c8b0c6415647d78c4a1f5c7694543815e058a14fc3a3035e0e7429a85431c8a0c2a109c75d0eb20a7c1094ffd89e61b6a3a0ce5b0baa4072124c73d0e821d643b282831ffa092262fc32318be1d4281fc38506bd40f611785d50b16184281dc01b002a035a81cc31905c91cce399875084bb097428b4fff86e63ffa81bc04302251fe613883a106ee1fe2774c39d1dd140d6148830aa06709bc0d783a319b940c613781af0746396210cc391043140be2608678a05b1b3c149835e8017006400580b8a057006405c4ddb9c26383c6ed502986c2406a813c365075d34ae0f98d2a847f0a1411f4eab87f2109a18bc3651d550aae1428317055540961b68818a04719fc3de50218302060c0f44dbb878636ea80fc03b017140762a5863a847f1b2c34e823ea017402c3c3501b87220c941d650199c26383c7948f99018640627b6c07903123db219fc1e9067e07ba80cc61d04d9405e2c78045033d405633786a89e0b0e647824d1b8b56159a301c52d0c060ba214dc2a10536346c108429986d20a62809c1af1c9d40361d181af04ea0cbc8068743100615e47cc86950c3a3c92806c32f04ea0e7429a8f2902ce030c08a900d08e5404674c8e170f1213b46c9500f872a1dcc70982e102ca06840618262a01b0d542a14d918c6a3ea239ac0931b21097625d84b90529022e12e808a85331cbc39a877b0ebe0a6219fc03f04d50a6619f829904211c1e07f81030e0d402e7098f288ff307f43fc87fd0e7a376a39dc73b0f253c6628e8f191c8d402628e8750a00712dc80147f986e6147439887ef0ff1376e1ce8ddaa0071a5427247ff850a1ff43ff876f0eee0ab409882e4a00300f40894fff9efe394c40c4ff78a961a4a7f4c7ed0f251fe622887f90db538f634a8d5685570ea471e82aa9fcf16043494fe1812611a27efcff707513c663fa87250ea10af628e8373057a1142760c01b001a02e2693c04500860b1266ac69505c91f567ff8786820b04140ba475b99fa335406c8d2688af0d8c109417399e6115c68f4105878604140b982890fa905ce082838102de300c7f0828b051a04141c0816f0a623f7c1e2875b07421b347e48e4d1e32056c65982cb03320d54760826304d206c40e18ced1cea00740b94fe1820a1f563ea816e9fbf1a3c0824ec19d82363a7edc011000e02ea0b9cec10046363c0d8807704ce07bc2d881729f7714d41ce81669f5b0e043478f3d8a521b82794c39d1fbd3c6637681049cdb0fac0888e6c9df33c047574ee9875a3b9e70a8f1a9d8324bc29d881c9d1f18d47d64105820a05d273cc203015610c2082c3c50209397e0f9826c9c5b0fe4708c53b1e3104160ba83c3020932ae30e80c304cd17261ef8e6c84b7161c30942198f221b9a082c17504321d6c1d08105151e17245e0423384063e5210cc16f020a0a2465586f30eb605bc0a4837f0742041410c825b051235b432882330d2218bc766818103d1096e144866f04b630fa10cc6f30eb60e846f88105046608626f8c18503060992119c87f0b92252210cc16f0eb604141d0867b1be20dc43ad837f02920a246b682331806043c348868901260b1472f8e2d0312178410c4df18eb608cc51e8ad30b9306bc7f04105820a2d8c5478395178214d434e8f1b1c221b92082c1050de5065e2198d94821736e46b9820f19e504163ad816f0b9218d473c875b074204140c38196820b0dfc73c875b074205246b682c9058e042c0828181033238b410180230362363c13345c98eb618d42e44d479f320e7429a8d468b9305bc1bf8e7904661d6c1d08df1030e0d54146828b056a300c22c803b03e219642e48ebf1cbd37c60b78e79021e05bc1bf82331be23b041628189030240243ad83a1029235b433d83711c5a3a3c10cc1f30dae3be410c4ec18126027c0b1852f20013a3e3ad816f07420dfc0a48d6d20120b140c082330bc21a2472fc37f0ace300c2e28ec109461992716c37f029230fc13281b30acd37c651e8dbf95563f3c5694d6f8b16184a0cbc3550516) (q (ReplayFast.packedGroup 6 0x3064376894291e723cc4a449198042003c08948f391d2053c1e188f3201a21fa479c8d105361564010800f0ac62394354831b0d3a044c6a248e9852e2fea424ce2b1f710a6e07e884901fa0f3c1ea829a9093215c080884911a122261c381629093212464d42c986ea0b2242fc8190bd21fcc3d5844890930f3c1ea868f09af14a426b483b86ce380a40ec6cd029214c440e445b88b61d22416ce4302a90b26144832b059112c61b38bd487a70a24195839f06110f461e8884909620f44479865118350f4629c853f07a21b343778fd310390f4648c84a5183614e41e883d3091a15642af863b0c3a030c48f86f5111220b442f8d47107522264448953201a3f3c474491f82d61bd248ccc8311e51dc6138877091e70f441e7884910e3129420f484990e223cc0b588490dde2462438c54107a20f4c29c8c1b091a18740618871123e0e3c7b24919905a2462658c53709c532861d08ebc993720b44a14c1b8a72306a641c5590aa2173a633c2d10d512f665ec8e2e984f0a241be8efa984342a42ff4c1d82fa05fc3ac44458a3a11147ec4c199e322fea603c2852071111e04e844691c70e441d6482d879e053c36985510042003c2b188e3105a041434990c097f720b408288d097b3394c7ec48e3879e0f5428f88e309a22b7e33d80fd1ad1238e1e783d521891f1604983068eab00ec63347458baa176413446f982b602f410487448d7f15c42e046b98b0e1b7c77646b39efa05d2358c5b50f6d1a7e35d86c3194216a464e45bb8cc643322c9c3730e523f6216bc6cd05ad163e36686f2890b1af43618c9285ef144c85542d7878a1bd216ac0f10e8d0b4e36785b705ee1aa215fc50f09ad094e34f87bc844b1b341e185410df1075e36882531fc9075636886cf07a2428a016c02d038207140ea81d717be1b0c5ec41db8c8631d20ebc02d038206fc09f8c5c83a716dc353405f8d9e3fd2016c02d03a6017c0eb86bd18f507662b78e8483af1b3c36682bf20ad017e01681db03a631b2016c05f027e00b202fc05f03aa2f7c0eb8bd683931b4436783d11a3506661e88eba826704ec603405f8d8600b602f81d506a60d645ec8c49005a32048678133190607242d585b1061607bc6448c8f05a6433c2d88c8f0b5632242c980550332433c2d58225191104ce09981d9191104ce0168c81219e07545ec8c4900aa16f40f781331ec608963cd8c8d0cba0892099c63d044a323431f8c8f0b5e4322016c1331906076464481d5005a2f620ecc1d718b904ce36886cf03020f440998c890b0a346a099cc4900be07545ec81c9192a168c1ac835306160f442de81ef026616c464781d91d2e0b4e31e863f044a32320ecc05503331f1c71281a9090a08ec0ec41338da21b3c0c08567033204ca0e4c6cf09be16d4353405f83aa017c47141338d9e1b3435990571925017e02f81d703920b4c09986b90391089636886cd04490b4e0eb81d50d722f7a112c2251add072602f81d706b20d4c18481d50d9e07241698ff517cd0b4e16a85b505a50b561e886d10d9e06042b3858f02660b5c16a86b085af1afc65842d58d9e142428786a909c904ce0998c2283930d641a9830903aa072436782d50d522f9a16ac1330d9e1aa461341c983aa07242d78be705a704cc61341c980be075c1ac8353061216ec284850f09c61aaa02fc35906a60c240ea85090a1e07bc0ee82d30b2617142d385ab09d6017c64a8c57184e1f1464d405f80be0d4c1ac830918ba31941ae835304ca072460c8c5505ae2b7c5af862516b5072616a87550f46072460e42d383020d641a9830903aa07bc2c281dd0da21b3c2b3835906a60c2416988e397b204d460f42d38a12143c1e884eb05a6306462b82d711c50b4e1e885090a1e13ac1698c271e9a3082169c2d311c507763678fc283b31f045fd41d583b207540ee8c6d0d863172868cc750c8631a2867c6d10d9e06041e785910acd43362a086f2a1971b0c864c6b71929431e2d385b303d500de2cc80368fa310b43e847918f22355a862c51f099d430e28684ff099d430608984d4a17f14dc6d350bd8a4e133a85dc52502c542e628f8e1a8fc30df40c887e0a16f3ed43088f618da23d82805d00b076112761468ced09393c2e1b385eb1bf61d9a2fcc5f91e1542d6304868b0dc11e0e36581f50f061e522efc5df091d3e4628d8f90805b015c01650b381a608ca817c293205d3afe31b8ebe9be30d6c01485e1069208d222ccdf108b13ebe29a8fae9bab0df46ea4e1d86fe341470e82cca1630bc410d50af87ce33ac0114d5386ca354a816c14b205942b61b886d89b270d9c6c94d539aa6055a855c509091942a672984ee9c1b151c22883551c191f961c787e49b3303246cc50a78a2612423dcc10f0f72300a852c53b09c5428e2dc85668f73134c2688691008e0fb22efc7b9081108062b382010bbd428628684ff09a5427e1c086e09e833d0424a5091830242426a8c37d0462354411a509d8a621b8284dc5090a26122a84cc10f1121425e0b78c0386fe300a675c4bb19d51a261468688a12b08c402280b8a1270d940ab5091830a08c22bac3670ae9423e09a8c1ca11b1784014508b86c615d2844c5810b0a0b1a843c39f074239aa32dc36f0cb542161c085c30dc1420e2968460a10314bc230507f8302060c0f6507da0fa259a836c18120d9) (ReplayFast.packedGroup 6 0x154c844805c806f04cc2a0803700023be41ac835306163d7484d4133806e000477c835906a60c2c7ae85130a121b34379865120c900de000835306b200dc0ee81d1061100de01b8063010600f40208fee806f142428784e5000200c42898501006e3994099854102dd00de1ae834b005a0004018822f007a00dc04141338e3a0bda067c465014b19643094037802a1c7436885130d9e1404366850f006e01760078fe7099e160c38985670b8a184c1ee86f2806f0004289834b0a120d648448d71092900c6289850906a60d64287803b03a2020c034806500c60c2427181dd0062056c759816e806300b40188037183e305c1508c00806f04dc62e4031805a0d641a582c506a60c240188c951892307c16f8b0e806304dc09e8c00800700040018bdf027e3222001c00100063224757803d027a3042001c001184604dc644400180060002015c083007a058a001c3c30a821aba000c02d03b200042b8856b05a630b40678c3a800300040e382250e820764018800305a200b401b805d0f921f1c7448eb5078602940158c42814b00b402f8ed1186a00ae015874a80bb166436685c10c7a1bd41e090d0806f07640e382250e82000401880030b32076c01686cd006e1f242e0863d0dea0f040f54037814a01740ec81c7044a1d040008031000616640bd80370f790296018869d1239017634c8030806f071c112874103b20004018800305b20b740ed8315005a1b1c366869d173e07ac1e08b7506ce0eac3c387890fde00dc55d826f04f62bc45ce81f90c422f243bd403783ee17947fe877a80070b4401686cd1852313462a8c4702f215c4015864300ba165435f800300ae1f243e58c4b1d121ec402f87b518ae082434c87bd0ba2314c32e854d0872126a018c00103b208940e38741005a1b340188c75187a31541e0859900aa06ac71286f50f8e18f435f40318002076401686cd0b2a00dc02a81ab0062389461683f70f8e0f04321879b0dea197461d403783b2165400081c7005a1b4428985010d9a30a46268c470ae200ac32186bf0f923a240c787b5052e082401b8beb031a15b46294037838e00dc000405d805a30a401585950c861afc3e48e890f6a08242b8818f052e3f545f580378fba04ca018c595035638943e386cd0d7e18f432180a518d100060ed81d9044a071c3a0802d0d8e2f5c5ee8bd317ca2f445e285990c8615c435f81390f921f1c5ed8e891c4a11c41238bcd00de00c40498037000201740c787b5179e3d745f381a30e9e069a0d1c369000605ec0d182dd050a132c12986288997174c2e884ca806f00b45e885990d7e1f24744803100de15c401b874f84763b7a018c02d17a21b4428985010d9a2f2c018818d0f6a2f8c104856d8cba239430941db83b208940e387410ada077c0168c4718d230b463a8bf903b615c4123c24700b600da2b6c1df00c600b46238c69185a16640ed86bf01061f24020803b1cce31846728bee83b3089463681d9044a32740e38c4f0e82329c0168c37005639745fe874f00d615b23a7c22518da0f0436686f5044a31b464e81c70e82329c0168c37189e00ac72e8bfd0a26140432e8ca504f609dc76f8bf108ca037c220820f13091d063a08c6d188e1d3c63287570e8231b436782d10fb61adc63f474f805a30b462385990da20d743678353090e16c41318bf90c76016c31e86bf0f8e1adc7128c7f18ce06aa3a0c6cd0782195c37a456d826a308a169c02d0ae215b462041d983be2f7a0e3c225038e076432b81d683b331b435b82d318fd071e11281d9038e434463641d9844a071c84d802d185a05e463a8c6d0b2a15c40c186cd03aa073435f8bd70f923a240ec802b031e31842c6858918f631c433285d11736245481141d9805a30b40ec86be8cbf14042878f6e8aef193c3a04225839e1b441ae83530d9a08942bb85ab090e194431d86f504ea098a2bbc6cd128607840f2802d188e30b463a8bd718e2167c02a85d10aee423c7ae8c7f0cbe1d3c35a869d18f6246c2c081c88e9f05ec0d588dd16a21d3c34b87bc8cbf078436786cd065a3f9c35a8c7a844b1b3411286511275089628485130916197c11249438cb224ee1e186f4925f333c0ab491f896e133a229c16309a2134c023858d08a60fb248cce991c2a1c3a479c00f046a08c40438e7e91d30d541a382c491cb15342c4846291c7003c2c58f2c823b003c08e889891a319bc81a42e58ee61c441728337075922de0bc857d00723cca43fc36517a9215e1b288e28ac70e7c2b1481d874209c472c47839a4a36b41238dd88e9b03f40aa456386563a5226bc39b0f050d060a386cb073a0d021e8c35d09ad003e1e8800e8abf03246854559a0b63e622a8c38f0ecd135e016823087ab00b41ae834b04e208c21e7c27119410ab61b3881885370cb43a440178c76123a007c00f002e00863768174802f05d40078bfb04fe005c193827f052e250c2a885631ced005e43f8943052e154401080170ac60cbc34988e502461a0408d8d5c801f1bcc0078857103a14ec497400f8e9a158c2a885590abe247c49d800f062a23cc45b88e911a20dac0a7829b12320f3c19788e5050a0ab43b68e0f1da625221e7c3cf07aa19ec34084d71285003e60c89430dda158c2a885590abe24ec47988b711d223440a7829b0042003c4a4863b0c4a044c1938d42923f))) (q (q (ReplayFast.packedGroup 6 0x1844848446b88d63d02363c183030e1fea35fc00d003e05ac08946b1890a253a357c78908e31cc43f784708d3f20bc06488b88d33053c0b64661872e412c78d465f8b92056c7544655871e0e4444545878a6a0e3c1918361030606148278ee90bee1e1c47388bb0adb0e8c80c446189c2138c34a81150fcd07fe0a486cd070e39320cec1490d9a0e1c0ce81ff1c990f063c384ed1db10d5e29a85f68597224c34088a2833b05240ce42bda0321e1a15bcca907610ace0c181852032229212dc3a3114a218444780c9201507fe1d18280833b0e7c1bc8e4c831f0e8c0fe826902920e0c1af828f052215b405480af0045034604f809d140d02b64ef869d1359019e033837506ae034477d406784b6034403380ad045a3a1a056cfad00cf096c1d0818f1c620dd472681fd00ce382c0ce80450781019e12d83a103fa0dd40c780d11b1a08b41658587056602b405985fd05ae07740ff8067218d0ace068825b045a0b2c2c3867b0bc20acc04983a1031e38d40fe8d8d0c2217543a281dd018602bc02382b7020a14fc7d88461057a27cc50b8fcd146111865448b5d1f9a2ef215bc2b7057a27944d88fcd12f50ade4aa89651f9e2562159c25b01260e840fe8375187e063c7268d8d0dda1bc43cf81d7020a113c0ee80af016632cc6a889dd12c219ec2f082bc84b707f472041db820a270a068c1fd031e0dd41d080d1056637c41af40d183fa03440c88e0a81a3010c0c783a11b1a07f40ee83750bc217540148c3f01a2117c2c48f090d3103461d0818f0bc200a40fe83751c9a010c6c681dd0c9e03442a0865f0de503460fe83a103b6183478482630afe063c2f080291c620adc71a822d1b1a1f340d88d8b0a7e247c09180d10df2356c09b8db083b70e840c785e1005238c41ba8e4d00860f020c7c37506b200b416283a106ba076c117815b1a4e0b1c1e8858701fa19ec00086d10d9e1b34266810903ba19840c786f30a82096c2308d69110a33744a74461906e337442d425b807212742d3841e83b70dd41ac802d058a03f4163867b0da20d7428986cf0d9a0e840ed816b0a821bc412d86b1022213340848c6b0d5e00dc2308a03107a255c4fe803909321a7c64344619ad22b5c4c68a411586376c3978f9083b70dd41ac802d058a0b1c368835d0a261b3c28086cd0742425c0ad8003017a09a4131818f03b6163423086550de51ac61ba8359005a3a92357c00303ba1a660c782628cc300b41ae83d1045e193c0ee40118022001c05c465f832207f47f58e411baa182c36f8cb30781194629d83f9006918be7eb81668c53147c1ef8e690a1a1342310c60f17d917e61c6905e8bef0e3c6568d988beb08142fc45d3a036171637e87868b8714dc82e45b19c22123c08a861d1a4116b627681688b2b0d9c6fd83ae8b270e1c298810d067115c61fc90a48adb07f41318e4b11c608ba2b5c1fd0152034c7ca456986ca20b442b45678c3a113a115c7310fde38bc71d86d8843f087c115835e8a13362477f44d9810e010c00744cb8d1e386a24ec5d50b6200e224ac36720e5121629a840888cb1cbc3f6847088c714746a984650b250f8e1f180b108c511c62288fd908cb024c22cc5e107dd10261ce8e131c1e3ca437380c30c3a14421eece2b09610ae629b8f1c801f003c15c43c1801e12721d9c00f20f10eae00790ae85bf003c70e42dd801e3092100c00f04010b66007908485af003c63e42d3801e419a152c00f1a090a8e007906084a7003c6764247801e3fc2121c00f0f9d08960078d8e83ff003c63c41f9801e318a0f6c00f192d0776007845883b7003c12141d9801e17da0ebc00f0c5d075600785f48397003c2e141c7801e39ba0d3c00f03fd063e0078ecc8083003c70c4039801e159a011c00f004500960208069081e102411183ec8007010c7ba4001800600043688025030600e486584850d62063a0d1c0f11ed100e60128003000200e40c7c6cf0a12143c3ef90ca8073000c000802d00721b0c6184039804a000c000818f030607543618569190200e40d181a70cba198c32b8c8d190e323c21e85951b2d069e01c81a30ad21b345cd81d7191e165435e8e971b2e324c3e485871d1232342f981ca834718f40eb8c8f0c7e1af464685871925063e0008c5d0d86000a012c0030b7a0004016802503d904ce7288578804b00b428985090a021b342878079034e068c32e866304f6071c061806309b236147328465004a2fa41fb8c3b08823f045c58ab10766286a012c1a70346071c000800300c613646c281d90b3218f42b886bf0f923a2428085130cc61974232802d06b20d2c16281db004a063c0c6813283b71404287865f09a107663618c48838f069c0d185090cc6195c85341a3800200b40d18002834f000c00082d7005a068e2de81e8831b1b3c28086cd0a1e1a4c2c684d082f73bac2684031806205ec54f85e9154505ee2f985eb165500c65968aa50bda2cf2001c0030062198416b4031800600c436686cf000206347f385010a1e41c4007802d0da21b3c0bd418d801e00b436886cf06960d64844817ba0da159c2d681e682f315fc3084139863a3ba2099c02d026630c462082a5180904ce60a82a3054e303202ec57f014900de0168c2d17de083c638403180060744000835d069600b4018822f0da2144c36785010d9a0d6428780371ae2) (ReplayFast.packedGroup 6 0x154c0c18565061e1c4c48f83b305711a9e2b0855b0aa6159435382f3060a247c6d383b387660094206907e8d8f15842ad86550c76142c1c381ff0306061c0c0874d20761d3c34a82f3058e0ca43c18863117a229c2bc83610d8d1e0e7f18d1e8e9f40ec28585610ab618ec0c185410a7a17143c1879f0e9e220434f87b38652402a3cfc88b01921ad4691474f8c4a1ad46eb45c5a07615842ad863b10c622f44588329076214142e2474d8caa142c1d383a503fd1ac61b083568a171bbc375865503fe24141c4886b1f9e142c1d188d88d430b0419946839f9e236233fc5cf010641fa32ac6ef02d9184e1c783168adb060c0c288c711ea24a4493887306c2406c32a8f670f0e15b445645a3830a06041bd822f006d15f619683a48a1722a440a890110d63d9c48244e581920ada263c11b1ac1130e1b2851b02a9118e341867f0a910ea60c3818106fa0b121a9c7890cf61cc423143518cf60d4a177c94f0f9215e216bc7871c26383c12242cb86ce0c944248792848b3ca46558f9882e321cc7cc892882bb033c2be8171065a204c4068037102a057433d8245106212c43c387891c261fbc85684ed1d4e2022122c1710d1e05720b8c0cf006e05742be85530aca05c41228693066607fc1c3853105e60bc40b18175098e209415dc53709c90916006801b017620544068363062a154c2b2869303fe0e24419817510120ea40d5c4850f0d05c601b816c82bb0574067880882bb0914067857d006e05c40d5833302ea0e3c4128811101a14ac0c090b9123e14dc0ad815d0566168c41842b38292061436681ff1de20bbc85841ab82e20dfc0d541718afa00dc2b08553001a061400a801f003605c4159832d0246147c15d86cd0702427c2f086eb0052185416b835111be3f3c49b42bb848a15f418a8a051f721e1c3c48e130e620aec165883f11be118e717835381fa42e2165c245071e15f418a8ea70a660b2c45088510cb6118c49042cb8a3e060c0c090b9123e03f46d38e2f1f6e211215dc8e710b224cc75390b909da1d32159c245003e0034089803702e215f418a90b91142214485c838f122213541ef865b124109160678037102906ae0c381811889033e01b81ab019e043c0b6421b813605420f2c42103ca107a095c37f2175033e0d58105035600340c381810036147c09582cd2142135485c837f0702228449980b7019e0f7c83a8d151241033e2b0855b0aa6060c00680150302020c1f681eb0b9e12bc067412b8a3e1d3c2a9800d0256244425b84d107da0004111412b83561a3c2be82bb0cf6086c095874f062a00dc006801b048a228416583630a1a143c2618e4d0712142c3c387890fde0acc05b80bb095642042f086d70d622212165c1ab006e003400d85c901760ace601816c848b147c2ad81830aca06041228fb0843704ac10d42459f6e1aa415c421b806e23644358fcf120906ae095857d006e0cca095c74f0afa00dc2a98183030a1594196812b112a2304165821b03fe240c3498681048a22a41328353030a061c0c08c7b03560aca1a9c5610aa63e0a122c6c903fe0da43a785610aa6060c0c28187030207d46d58d8118ee31ec1af816102ba1ed41598d411d5a184c327829d0fda375c122877a84370d4c17882f31d3a086c47d42cb806e230444a800d003e006c05b88410226026c0808ce0825715f4196812a85671ed46e9425b9a6633841078d3e835705841af412b806e05b43a783150aa600542b2801b035607fc095869304b60e3c1d487870d420b2c15980d7111e1d4e0648d228d4300dc0b681ff0e9e154c2b2869304b605d4006801b0d42056c05d81611c9a143c7ad46a18d42234c5e388cb118e128421682231d520002350c38f0302168c2c3894e8b471a043da871684b707fc0c281870302218443288850d020ec463d878906be1fbc0b087b51d5906ae01b8e9d0e9e0c5400a801b07120bc417983a304b6142c06b87870f12384c70781ab1a4a157c431879f1115157e0648579117906ae00a801b0746035c0d588bd10c63e64458861d19960fe445541ab802a006c1d180d707120b443a781830f3e235444581470192157c5fb8d1d023241142d181ab0cda1d4c3d986a08f3f0d4c38788770437086c6ca46c79c12406a2bed06d204200dc0c2879f11de173420a841d0afa0c8446c86c70d2a1f1c23980c310d6352448247c7806e240444a88a903ea20544358f0512091b1e0c1801500360c3c363871301ae14223cfc3290afb41b48108183001a00540c08083083610546d88db31ae636a42be85a500c23c5c6a6479b8a6222223a2c7d510ad1afe34782c68abf22f400a801b01ae157c4194037877200da1a8c52706a60d4425b891f0a6e0942256c681118d02962568c0e806f1e6c05280370d9a1d1401b85530aca1e6c366869318f5029601b879b0aa6159436686930a02143c35f84d2806f1f1c3cd834b0d9a15842a9818703020cc416382c5014a19ec07e810f0f3e00dc4518d6910791f2634e88e68f8f0cc481047bd883213523cdc3bd0f351ed667c820f1b011e7e006801b016d1e6e0c2818706be1d3e00680150036052405b88988e9706140c38377212242341af4745919a1a0449f47418c1e0e14848471d8ac2154c0c281811d82184411b41ad86ee00340c28181003609f40d690908e27005400f81248df3)) (q (ReplayFast.packedGroup 6 0x17843038037062a0cb400d82cd0cf6060c1d884b10f0e1e2470787ef1d6e0bba0c1c33110d60f6c482401b802a057400b8181030a382c3038e4100363ce201bc185002a0574720801b1e720ea200bc01502ba154c0c1800d003e15940c080370a12005c0f383050d26044c0b68377076a424438e83b304fe0afa182c1830302005400b81e702ba00dc28484930609005e00a815d006e142424980170a060c1619883048a1300542b08553070602d437c45038aa615943498015006e005c0ae800d003e006c05c8493022614841828377076a42441d982bf88be0afa01bc01502ba06140c08036802f00540ae855b0aa6060c0c2818103d2173c20d8415083a005c01bc037045e0e0c0b640178aa600540c0815d0ac2061400b85031d8218446c345038aa61594349801502ba003400f80b52181005e2ad8553002a05742b085650752056c249830500ce007400b4501873638821dfc68111810c1640a80cf10820efc4808815019e240c4208015030a06041828fff1c82382c47a85e10a150efe2848902806f00540c281811eaa00da1ddcea71c2a381a00bc5610ab6005a1dbc493108108de28c8594802b005413b823687030ec42ba832311a900561e280150de90c162498841112a240440a87e9120508de11b8279002a0c1437a435782920e0c726430584f608da0b8c0b50c0e05c213fc5010a06393211bc3c5002a08dc418880d102a202440788291d321e1c3c487ef09de207c2428832846f0a0400a800d0036195c11b827f01760d5c45a810506090d5e2b285530ac2156c00e8510846f22544518237114909fe14086630cba195c00a8f3104fe15942a985610ab60074292853d06ae22a445d8bc71e9622b21abc381120622144a7906906ad0e067cf8381076e0ba449443b79f3e2464174887287033d2c47a427f892621ac40a8903112a22a442087eb0e5e384c3878904846f223c48c886083ff1a044e040b79c1e384c29a80b702cd05de08a900682e306140c08383046d02de7008578802b033c00a83b7102a20a44048833074a1bac4174015802a0efc0ff816c806714dc801401584fe033c0b881ff100e003400d803307760e141c08815101a02dc1d887890e6217fc40f81770ab6154c0068015003e044c314867e8067061c0c086bf019e204413f86cd1c9a07fc006801f0066044c6054033819e07fc403836b101209fc0c08c2f02e220bc1538c91078a1b7c7e58815006620cc64285350c82086213fc0cf04fe0f1440a427f862a033c0c38181074e196a0b8c1ff019e09dc13f827b02e22034301831504ee09fc0ff8171019e09ec4068603030e060432dc65b07021afa32dc81506462042301c0cf102a203c1c681ff100e196c301881e832b06547f5471383620354133452d8a5a1b8201fc1ef007e07a2002c059010a001207dc28f01f51c2611187088d8f12e43e846c584e6392a114c38721390876114821d05f90f061c7876707823c2a155c3610555029629380a4843f00b410f43e38a5e0f8a265c52909951ac60618c388d4f147c48f41a38086068a34fc52d21690d3e2c08eec83db0d3c0f643d186960f42341c02d1859084e1b4821282b30dbc0ac438b86361ffa155c38b055519e61c68e268403090c100435d872a411a146c28d1ff50c661ca831883db0d740f6465587be3dc2302c2910cf1171625b85708b4712ec268457d83fa3d0a179c38505e515b6366903e8abf0274183450b812602d418388408a133c6446044b1910a21cc43484b10a32364c3c4446b8a32330216bc2d71f710f6e196868287671d2c01b43a586523f3c40983a3101e0c3e7118f9a85e718148484171801a006c05b8ec104f61d02067c0cf0d9a0bcc1c281711c9a3ef41e2874a82e30ee40b84305919a23fc4a286b110f50bce006801b05e602dc0ff8171076e00da179c171019e168c1db81ff02dd0ace25b8dce84ab0dac173417182ea033e375850b0caa07fc067801f002a0e8c09185650ab61aa4194838907621e1c709817104aa0acc31982f30d3a21a2179c3b10f0e384c78d88da856721dc7e788de84ab15942ad86a911d6222c08d8165126e030c48d84a5033b0fe4284417187460ca41d887871c26007c00a81230aca156c35483890ac205c4475888b0236059429c8d5f126e030c2a082550fe105c61d1832907621e1c707801f002a048c2b2855b0d5215e443b8d570a663c32067c50b074e0acc33d865503fe0e242b0855b0c760e94194819d07621e1c3c58e0f0e16033c34a82f3060a1b140b88135061e125c072855f10c63e1c445430f8b7a1b7c6f086450c8637b20b8c5bd1ac61b7c2a086431bc1033e28583a70caa07fc1c48329033a0e942b0855b0c76052429186cd0306033c18781710e2506764a588810a6a1a7c15b4171822a0ec43c38e1302e2222c65188bc82e30ec43c38e0f1c2614dc08a903b1f76218c312851108d605c424c8de4819f14e432a81ff0a160e9c1d282f11e1a142c1d3865503fe22c415983a5019e1b7c285831507621e343938655070e06140c08237012602d4498892107b6032443b40cf8caa067406742b38a160e9c32a81ff070e052429186cd0dc2178436382810c1e089c2a0853d02c60e942e286a707660c542be83b10ada1e3438682b3126212643238625126d0ace1c385230566247a1d9c5610ab6) (ReplayFast.packedGroup 6 0x233c193835703be0f7c6d843579fd2051c1e683cb0d960d5a256c4530a2d127624f8cc6892b12dc328842d0b92003475440b78ece02dc3c342d987f21b9c372861d0d2a0b62055c0ab0162005a239c52b1c35111e25b8efe888b088c21684a30d9e0004052803907be141a1d5c5311c35078608784ca83bf00d428c8924816f06bc05b412f880a020a01ac12f03be00d4478412f82d611140f083ab006a111c09786ef122d111e01a884683c30eac01a81e10de22452222c6f1006a24521d5c035123a05ac22286ef0d9600d41e683cb10de211c1d58916888b00d448643518fde1cc471783511c51101e29b8f0c87b7121423243b78d1e39221d5c1450a3a14d427c846487530d842e943578a6a13e20efc1df06ae0ea401a881a87530e9c194847b20161e1c2e183a886af00d448e41e18932206a0efc03510dd04be1e383cb06ad00d62528035076e221c1d5880b10ea00d409783c90dd6220c194849910f20fe46e08ddf03c2077c21343ab806a0eac3668521107205242168d9510f10eae1db80351016221c44683ab10ea04bc1c8852306ca00d41d787890e620f6c43c43ab825e00d41d584990dd6220a1fdc3e71f610f6e1ef8d17196e03f436f8fe102a10efe0f081df08510ede1db803511190a8e1ef82a30cf631cc86185e10f8a3aa21dbc03510f204bc1c88367077e147428c8329075a1e243f784b7025e0d9c01a883910ea0edc2e443bf825e0e441b38035077e0ca41d687890fde1b6433d90b90f2620e40878866877f0ca41c883670ad20d447ef412f825e00d440543b58cf61b6c2f08c7286a71cc47bf412f894a00d41da8353110e04bc01a86f111060efc43a83df054619ec3538878877f0f1c1e5849906ad0ed63778353806a21b2097c03502d620e201ac12f06a600d4377890687570f1c1e58e7d0a36111a01ac353006a24e41fc89390a720e3c19483b10f0e384c0b281151b4d00d61a9812f0dd6253441a8539094a0f1c1e480c3006a217419483b112721e341fc8651033a1c34246848f125610cc30e85af093237cc323801f0bc208a201ac353106a032445f80c3025e148c29c838f094a0c5c495842d006a14441fd863707be331c00e860917fe075a1a9c3ab094a0d4c41343b38652215a1d5c535025e12943778353075223f419482b6875314d41ce80c3019222cc47e8fcf08f623843c38e131c1e059c37383a58af204541c2c61d0d2a404a097c12f126a1504097895106a714d41ce8345868a030c0b48d490e861a544018f79094a0fe416ccf511f8d04be09784ed0a6a24e425282d910ba0d4c1d2892b07be32dc33d82a286a70dcc3788907071e0ca47ef835305910b660b5890706520b243c487ef1e0e1e4c33d88d70567043c85c412f85b205ac097885d070a0454429853705650b661d9816d076a0e3c1b383ab02b615040a386c9077e0b6428c811506520b243c38e0f0a4a19541d443bf8f1212521dac12f1086241c3648147076a1fbc16c8519021e23dc461836d11fa0ede1ef86a70cf6056c36b85e11df90ed61ce83b6876704bc3648147079a0f2c1d98907073a0ed43b583b78ffa1cf42bc81670d2a045431988fc876b210c292851911ee345c47e43b3876a0ecc0b643b5871e1b240a383cd079613e43b587870e7a0b2409b816687671464292838f07661d0c0b38115026e0b243c38e0f0752345c204893887671e3c24a43ab865218ba1c2c6c9028e3eec690873d0c3a0b641c2851903b2212a1d4c92b124600ce0198d5685930d9c7dc412f8d92051c1e683cb0a3a0dcc27c876b0e5e1e1c3f6873d1c5e1d4436c8ea701fa19ec16483a9025e3ee485c88fc87533eec0b3838f120d0b2607e81311f76235c16488ec874b0dcc1e3894d106a126404e885e870b0fe442943818bd23f621abc5e908890d161fc85b0867b0dd47674305820a2772179c1fd068a0a3c11886c5008a005a177c42d070e1a7c2c981490a521b3428b86c7030217d425d801b022639e469d8407002d0b7e3a88f93180d0b661e583cd0ed50afe2048786854b0d840808ed48547149c6b48e2901fa1fd42aa8f7284ff148c37042758b520be480a425384de11ca123c3a304ea0cbc7d2420d867a0834497424384e20f0c033423783b62c7a112c13d197908062f4823683b314e42508796801b003426c41d7801a12720c7c00d031d075600688f2801f003400741c9801a07220e5c00d0755071e00682de835b00341004199801a0b620c3c00d0549061600682a2830700340cc4181801a094a0b8c00d048d057600682428227003411240cf801a0762020c00d03ad00e600681d4806f00340e54023801a071a00fc00d0f6d007600680408037003401c4017801a008a00ac1310276330a006c00d02de00540c0818502ba0e0c1179091001a005c28486591b42408200bc00d019e20a2006c01502ba06140c3800d019e0bcc1c290910bc200a42b686ef102a20bc40483a51065003600a815d002e00340b581ac801b154c2b2801b0d2600540ae85610ab600dc48188c1077e0c9c63d8dbd066600341ab881510d60e8c454801d0ea5003600a800d003e0edc08981011a8100de00d8017002a0574249838302e242442f08183006e253a0c1c1831c560e020c1ccc11d6e14642564037906222142c388d28037005c00a815d030a061c0c08e0b06fa))))) (q (q (q (ReplayFast.packedGroup 6 0x3a3c216818b07c6044c25d865e831714e4747863501aa10b425785250292000428b84bb0a0e02ac1f58e8081db09f437a80e915ca2f8455781f5014e0dc4216853914d603242578525170214d424285010fda187416782e91806178480e8b1481d31bd413e80e9006a029c53584a9170214d45bb8519028e1b2429c863501da2abc27785f3013e1fb43f98e131c1e1d7c3d58fbb1e523e642bc81170232030c062859b092210ac22684f9042a1f0c33581f7116d03b65358b8116ee14640a4838304e607f41e687ed0f263f3c58a83b7168903a613e86f516ee12a401a80a715ca3e7c5578a6b019214640a388f90d922e0429a870f1f9e352439e8743168a1a5c34d87ef10061e4c7cc8b150c3a189c0c58b6d0a121b542f7843b0efe1e043b587a307e212d430b8c03021e03a408b80ed0152005c1fe848f0f7e34c2284c5390cf6300c08790a1059d062e01a8b1505123e7c557851911f20cb40c8874907ee19ec36a85ef0315141e28284bb022513ce3aa80bb1b8e3a8a26cca6b16fa029c5728fa71701084e3f786c919823adc2798212896309cc2be44678fd63dfc55e427d84fa05d2231c1fd04e6376a18ec31d18250ed61da86d8879b384c6ed8f1b07462d121a0cacd153224645574309953217dc55742db8656141a13ecbb702de029c16d8bb5020a2a14598836d04fa2ecc1dc83c51f4e2bf42b581fd1bb633743f68819174231bc0d8802284fb04145988a8504fa0c2457e81fd074215f45d0851902050c260828b31150a1c3c39e87ef0f2614645f08ba085b72ed454282db201a3f3c5ac42db958e0dc454280a7020a2cc457e81f506820a145ac839f07860b6a179ca8916023e9c5dc42bfa01a0afa16dc39d028e1b2c38780c903ea352434a8248857f3f3c5ae42199f9e2aa20eec79315b5055e34e8a5e814b178405240ff819e0bca077d0591d4d029e0538974819b13b427a868f1f5a13542f08aea814f276407f899501de27547cd88050e22029c4e9816b08f626e2065c5310c1e392421680b518de133423340a793b203fc4ca80ef13aa3e6c4028711073a257c05390271371029e05382bf13ad029e07f899513b203bc4ea8f9b10061d0c79480cb019a201438887fd0fde1cc43128d21061208244118e9913720f3401a83730a3a38bc0ab881901d600bc05340ef8a1200d418489d901fe265429a839d0d96051c41181dd137215d42ce83670f0e1e247098e0f1f763ca437286e7019a166c120862705b61d64077866d0432257c5f089c90a32330478385730a921e4c3814219806a38a47ec82190ae640120eec3cd01fe26544ec8535073a0dcc2318e131c1e3ca4373824103ba0b6c4d54463861209f41bb89d90e5e1fb42288e2f09b238a47ec809301fa268433d85e1096236bc11a41dd83ba12c4283430993b203fc4ca8535073a261c18489b90ece1e1c7098e0f1e521b9c7cd80c30c3a2754231850993ae1bac4e944638ece1e243f784ef139214444e9430981fe26544c381f513b20e740a3850913aa3e6c31287fd100234843b2811504960684231899513b2261c365839f07a62684822828307860c22284c5090dda275a284c98701fe26544ec850913aa17ac7cd87fd0fde3f641e642db873a1b2c0a38e131c1e0b6c3bd4509930e0f341b880ff132a07d44ec839d0d96051c61089c90a12384c707877b05b60a0c4d5839f065e0c32284c72f0fda114439a8fd88a0f0dd414485470795140e0d38f9489b340241e6c3cd12bd118e08d89aa88af05ac379440985120cb414f43b783fa0e8c71a8cdd187e0f440dd80ce83bb3c644d040ff93b214d41ce81dd134203fc4dc8361075e1e1c7098e0f1f763ca437286e7022a030c34a861d0d3a404c4d542cd83fa09bc31042bf8dde274a07fc3cd01fd08361d081fd0207376c7f440ff806a07744d0823b13b20e74411895f06d6274c10689b9075e1e1c3c48e130e623eec79484851392146c261909301fe040c0024219806a0dac1d787890e6214744e0859508a238bc2e880850e0e118a106c9d312be07744d08f190dde275a0eec9d90a6a0e74106814906fe274c29281dd13ae1b347e789ab07460a2471a8d6d06be261c0f9820302d626e423d832906c61e1c3c4900b043218bc707875d0186187408a86e50d2a393c0dd81b9033200dc0c385e1059a062422b41dd8a6a0e740b589b90aea0d9c09c87870f1226ac7098e0f0fde0e8c1448fbb0dca1b9c08a86950c3a0c4c0dc8c0319d602ac4e484ef1032261c4ea81fd04e6185c0ee420d93b214d41ce895f076e261c4e9820d13ae1bbc4dc905f0ece0afc4e4420d876e261c14b8535104630844e4820d13721bc44ea87ad08121fb2106c0350a3a0dbc29a839d0d96051c3b3859513821e1c2f885e5041a384c707877b1f761b9437380ef05b619a42cd9004876f00d411d839d104613644dc8365075e1e1c3c48e130e623eec79483b713a612144e484c3014203ac00243b788a2424c4eb851b076e272226cc27100ce12c61958fcf13550f360b589d287971cf43fe85791f761a5408a856283bf127c151403583be053c01a816e879312dc82843c7897a24f21abc38d062d077e01a8947006a24b401a8175006a244c42a81df12820784467832707920f141e183f91b65077e01a887d006a1b4c37b8913078e0f141e1882b020a) (q (ReplayFast.packedGroup 6 0x49c19984c6819b0ca41d887890f521d743c38e1309320e1c54581490d9a09f45af8ea7021e033213ec3a31c6a0a24566835f06c607de0f98216813303b4053809915fe0ca41d88bbb0f0e3fb4543409981320c24053409981da029c0fb829f057e3e9c457807b8a6a1264194847b20161e1c3c680c7018a384c70787270e1a3eec373857904fa045c311861f0d2e0d040ee807b0132039a15fca470c4a07dc24c847b0f0e1e34707870d0dc61adc324429f83ee2c0c0538a8b0192126419483b101ca1e1c709826d826a0592076ca6b02ea13645c08b7716fa029c1db8aaf1f9e2d145b684a508122c541b483a3073a17b429a84991aca187404f80ed018606bc133826d03e60d5410b829f0ec20efc3c282be876f2df45c08b77093240cc5c08b450d561a742a0826f1b910ed6219801c82e310b4338817081c340c4070438586521392057c0af002d0c265d38a7b1f4e2bca179c5ed08950afe1eb8448842f027c2f682168547182c2fd801a84fb16fc2f3864a849b1f5443f418b87463e120a9cbbb0d3a2d6a09cc1dd068103a63988e0c81c3055c54540b188ea1092018c03101c200c40588a89057e2ef2058c0e900622c040538a8902720e9c058816d177a14d42fb8be106c62b2a074c03101d2029a09cc03116fe00c413e80a70de203a61798bbc816300c405880e196fe2a241c780a701c22ef429a83bb16ba03a456587670f0e384c7078f29070a3eea074c0310a6a0eec8198b5c81c32a2458080c90f662ef205ac24d1cf902c6018827d01621bc45dc40b180622e94053827d15122ef4058816b145e146c04e863d093202d456580bd0a9a17b415140b581da030c1d081fd04e2113c6ed861d0e461cbc69080e7025a054a058c6f105e500d629a838f040214641b3859513820ebc2f785e30f0e383c6ab8f990b36199c1da4031814e00c413e80b501d204e405287670f121cc43f5878701c209f429c8031006a02d40748139014a1d9c3c487ef0f0e384c184818b1d1e18d406180b10bc233042d683b6816307640a4842d094214841f78cc7016200042838f5e876f076406980d5029212842908eb70e2e19ec5288bf5038e141c0168f5e86130e9c31e86f483172eec2428a8682732b342ba818b0f0d03a60538031016a00d41848139072208ec1b383af0f0e384c074863d0c6a0edc5e38a7b1e52030c7d443b787220d9c1d787871c1e2af444f8a3b0a323e642bc8595138217442cd86670bde0ed631587d3076d03a61c88367014e0ebc3c487ef0f0e383c709813901d2206455e8a7b07823ca41c2cf990af20c4608a80c3070904e61b38311178e2d4c09c8a7a86232aa409c8a3a86132e9c5e38acc849b1cc444e40e1946212144f940b584fa00c401a80e1016a124a109c6cf1d3502d605a81490a4214e4250821309d2060436786c6842731bc2b5851101aa008a070c03104fa00d41d383cd01c205b20ffca7b062e27ca070c273014a07f41b383af0f0e03845d38a7b0272376c1d18b5281c318d425480a5070609cc28c85951382178436283d1015e19ec29c85250292141c0ad90a10a2d02961c8838f151500d6018827d01c20f8c01a80a5148e07dc1b381ff075d029625783a71d321e1c0c580a5042605b2052c42d0622024c0528678842707d40538e990f0e1d8c2168539071a12bc10982cf0c3a09340648a70842707d474c8789071a14841b382e9180617842ca821309da17dc528403587c60384018827d006a2a64523855103ff1e1c2428b02806b12840538035061207fc4f989ff0bd60faa184c0a71d321e1c3b18e13085a128429c81f715922a1c0fa80c91b320934276861d0b2a0b3c22c41ff9d321e243f781f706ce0e9c0ff8a3b15660ed418441ff9d321e243ae81f50bd61eec10983eb03fd0f8e070803107c60e9c5f0816c876b13b41da43e380620f361d386f4806b1abc74c4005806a00121dbc0350ef90d0601a878083bb00d438240e1806203840ee80a7079a14640fb83a70b2a2f1c1a0907683bb0e9c34c81dc83ff024c6018a5083bb0d9c0ff8a0b15e6291c28c83291f721e243f781dd19823c1c08785e10cf622420ffc1f7014e0edc05381ff13e6246451841ff8a3216542f089c10cf60f8c48c81ff213229421f1c5190b2a17844e0867b03fe426459a40e18062029c07080e907c62bcc55e85eb14f60fae1b380c920210f8e28c85e9178e16541c68a9881d32e8c5e38ac881c3029c074836703ee0f8c5168ba3150e2bfc28c80c903fe0ebc59987870f1a300c70987270126059409a80e087c707dc1b383af0f121fbc40c83cd95e60ede53d8919174d07de1c7838d148d03a605380e90a3a029c1f18fff1d32317c1c68789164e27042ca83290e6219ec2f08d531c5e024c07e87e081d32e8c1ab8afe806303a401881f6831728ec2428acc806309f41db803108ca062c1a9ca71090a2e52018c27d0de200c210cc5e90db900c605383b706a60f341f587f908ce3f3c78c87310e721fdc7ec8031079608643f48b5a86a7029c1db83e308760f343878fa70e7a0d4c5d1443b814e0edc1f5cbbb1ffe2e9a1f1caff1ffe2bca1e6ca871ffe29ea1dbc27d0de228b405389f314623e9c5058fcf201a285a151c3c519ed07de074816c831712ac15140e984fa05ac07440ed9b4a3ca2074c27d0dea03a407684af0a72) (ReplayFast.packedGroup 6 0x145456240c5818a07ea2b6c56d13e228e22e3c6351f8d16ce7a885b31f8916c60a685b0856f0e8c0dc82b68b4f06ec15b43e38aae03321dfc4bb077d0b1e29d842d07c507b613382630b4e07b20e1c1c3058d10c62e385cb0035080e10184308c5712dc7364629878a39ea174c42d094614ec1db82cf080600e601c82e88c4f0f146da45578292127a24ec5571fed07a6216849c807f07a401f8f44893f088c0008495893e12542e2462380763bba2c3c3670b0d0c366cd830c802b00546968135197918862d7801a8c33182c34582288c1b0e2c372460986de3e722e9cea701de1cf435a876f07d115a66aa8800885f10bc00e43c78d0e0f1a0bfc5d30c8d0286194830e808b0e1c2988f81008900160a3836507221b2c42b8789183a14d41b2851b0722215c6a984ff0ad21e1c05080eb1c2600140b4417d82fa05fc3bd45f5893217d2303c73b0e1d180e28f84d284570dcc1154465832239042328adf11d1155629a85548bfb3b9c81445f58f3a13b43ec45f1894a3ac22f7c5530571093634e824c830b11f40c245e78cf60aca2f2c617004637d400b45e3822a101a2e9c61d1cbd170e1968cd28b7f0cac68c45b18406162a2d6c36306c22a9a14dc68f0535085604f85ed0c9608547b680e68b3b16144b5431d871e0c722cdcf610c3116561b1836112fd164e51f85f315250fee3cd83fb0175162e1d18ece81472554051896681ff00b407f458786c62b5a2c2c32b00cd022e29d83f90116398a2bec5f31785022e0458e05181115862948509032e15822b6c09f20f505de1fc81768acb17a42f68a408aa71b342b184350a5205240cb8403080a00742a941779c1e384c29d8faf1f7615e4286817681a303444b280a3131d0fee29483fa89fb012c27e43eb834e0faa10cc51904310a9619182a4843b00b410e44538a1a114a2b1c14920990fa61b583e8867b0e7c19e42fb85f64152129c1fd04a5019e138806688c30e5c23044ff871e18ba229c4ff08a5031e73180c70b5e06722b0c08f040d156e08a85c48aab0e741fc853b1c26383c0b48167018604547318d890c3a3e2c275455380460eaa1bec0eb000903a61be80e88a970e343b34549894e398a28acad50bd22b5a022c19f009201143cd403d807600f207fc1fd01fd1206240903089f300a428a8df081d31fbc07444638b561382074cdef01d1065e3688196818f0fe429d84f91cc636246868462818b031c06281dc890314ec24083e281ff06e407f811d06bd063e13883cf0372063a1d2c27103fa0ddc1d2454780d639d2293c02908aa14562f0814281ff0a440dd80fe8a171aa420184e282f712dc0bd8efe8a131b342948d948a0f193c7e845038a9e3952280c19111d2390227dc4b7113613ec04144fd9c6e133437044fb80ca01a46d344e9897a13a203bc1b5024201fc200807689f30fe427d44d98152056c07dc11f01f5123629d848f091a3d4421984d889d31a8c30244e783de079c2c28d7089b316bc31d417b82f6134a263cf010022131a1d2c771074a08c2263d02b024512d6036806303dd0896831813f044912be2a58d0888e714ec1fc84b71b4e06f477f4467826e330a079c14b01e511960c88c8b1c81118e7d9863a88b33b7c035840509cd08d611a858b045d1126109829e8877144c7e3800087d7005c0548090825f15c409790a487d30a140808e4487c70d0408943d189fa21321e6c37d12150f061fc8514877f04242e441ff8d2207fa1ddc4b709c201cc78643b7885a128c24543a5808a3b5a1a9c3e7083d0d060a58ace86270e3c827431180d639ca16cc32906420b62184c121023e005a179c19104f6382a16cc32716190afe7d88eeb08e50ade1448312853f18342fe801a817f1a9435180be84fb0ffc2e3841e83ff0fa485e40af83fa09bc057403d807a1e6a0fcc2a3045102be1c18676815302a405741ad8746118a0abc0cf032a06b20a9c4a705b103b603d80310dde05bc066c031019a1bb403d40cd80f605ac0538bb7020a2a14066900d176e2cc4542835d16b103860838503004503365db8bb315fa3e9c542407b806205d4375807a816b3fe43cc40a5890a1e1c23d407b82da02940ba807b006210b4250847b0f0e0d4c1ef8ea9198e1b7c0ad84d4814b05b403d81750062029c5c08a6b16fa3e9c572853905dd026672781bb03f101ee03d8099150e03b41948bbb07621e1c707857902a60ca45438bbb2016030c1d880e10f0d01ee0188175013203b405380a500f6289c1b28ba707220ebc3c38e0f1c260ca40ff85351e3618bc79485791f320c445a9407b814e00c40ba80ed0132029405a8391062e213c03d89f2816b02d451840a5819a029453d85351f9e0ca423d82b716a61e1c06180e19c26383c7dd83a51f31029606686cb014a126413e84a5053e0ca41d8878701c2051c03d817d02fe23241b0877a81c30ca41d8878d0e1a1e243d487871c1e12640ab8499014a0afc35b864b0c9217b430e80e114750afe24c86e31aae187427a84ed206228ec04f82f282af055c35583331bcd0a7e7d6868f1806043c23d85e1012613543c483d70f52112213eca71121e01ea066cba709320ca41d887890f1a1ea4393870d172a1294066827d051e2b3404f85ed0892039c32583d700f216f4214428f87460e1c0a486cd03fa185c1af828f0226094a13eca8b16be))) (q (q (ReplayFast.packedGroup 6 0x5ac50a423986e6071c5a189a7169608e45a382e70e721fdc1c086f1169908e65a88a5b07b62d2a0e3cb51038e0ec43c38b490792296a0e3c3a71d7101c60e68d11039e3aac08a81a105ea344403885b3038e08e426d84df1e0239cc32985330a3e065c34490b909a2163400d453387860cca11cc3150b26189a0e3c1c705ea01c468881a1022a14cc34a823914b6197c5a84239862a08e43bc87770e861e2c2db83951f76059c27682df164a0cc43f28b748b6f0f0c43f8a66838f0bd403885b3038234440d08115062a3c04091853300321a5431381c713de28942db8a14838f05ac1999015038d189e5398b99169616de29a8c511d4d16ce68885b90b6e16ca299c115062a048c07b84e10a6614dc5398b4b1d4e1cfc3bb859304710fbe31383ef16121b4c4cb82e30de50fbe524814915ce2bf416585190d5d0b8e1f78a490dda2c1c14b82e302922bf435f87ed02ee2bb235fc7930a32111457a46af893e2bd2313cf1914190b8e56e8a0d0dda3c6458342318d3a0e5c365831b050a383c3b982310ef61b8c1718a49078a07cc7d045bf8786189a2b4c3750b7d0e6e1cd85690dd11a4e3498174811f023c1af46938d2619fc3768a8e87d31ccc1f446a3813e29f2349c69302e91a7e7e78b3a8d2719fc3768bc11f9e2d8a343c395028e1dec0f9900e8cff2efc33f8b611f9e2a3233fc1750de606ac5468bbf01da05bc33f900d160919fe25b80c91a921a5429d855309c119e61aa8cee893b12747ab4677954213bc59446719b9619046e6466da0862afa335cbc10de22f0a11fc521085a08fa330c2771d85152e104854b1f82026c50d459f8b3e3daa2a5c54b1f810b1619882c48c97147c6ca460183560a6c5cd8f9f156d03d615c80f51b4d150e1c185428bf32c7c3408b968b272e6434e8b4a8a97027404f856489cb1b2c3648bc08753056c8598186807f00fc6dc432d8bc218fc749822885c30cb4613414586e60b840a24005861e00120a2c5350d960512170c53505c10b5e6ee8de3087e33fa15ec58d04fd0a6e53f8baf05363f3c5ab429b97520acc5bc8a7f05ae2eb415e8baf05b60a6a16bcba905661bbc5bc42bd85662de40c98ba90dde2eb40b58f1914510ace5d18baf14fe14d425b8ba90a6e06ac19484e51f9e1bf457b8b570f0e15448198ac0853705ac51441ab835625e20f6c3910f2106ae05381ed137606ac14d89e113b605ac32541ed93b614dc0f640998746026214dc9db014e14dc14d89bb03db06ac25b83a913c506ae0d589af1f9e278a0d5c19313c606ac4dd89db03da0a6e37789da83db278416d82bc835706ac4c5819313c60acc4b1824d135e0a240f6829b13c106ae4f182b312c609344d7819313b610244cc854b0bf206ac4e642b38566064c16b89db13c6029c29b8329059241743c342b393b60acc0c942d78d1e2782159c2b3014d0af60b5896283db3d644dd82db135e07b43a188031bf907b678d89ae82d307440f64145828a17a40b4424f874614d41c78409035e2a741b08323209e0af427f82d70f0e093c08a8e0f1c7a404a2bec3a700f515964f38a07092627ec2b28a031f9e27e44ab8fa7201a27da020c4a5008115963788a0087df041456e40b58942148405a83ee8a2b338c09e8cfe8913199c28b435b86b604fc09e8cba86b7331409d8d2e83f707ec1ad85ed0a290d6e2be8bae8693159451c85eb1501050e2c98a7e800f052c1e28113005217840a48007113204747c68142823b226408e835b069200a42f084888bc70d6401682c4815b25dc4d689a313be02b433045a797562b4c7cf8bc086fb0864657902482fb17a45ec416986e60e045ec83070fda00bc709817d02ce0df40b4436f87461a942d34193832629521a2c3510f11064e1a2819284370dbc10d43458bc628441a28b328bc72cdc0b58192868b2cdc59f86ef167a2cdc0eac39d0a6a0d443fe873d0af2059c34a85e283272cfc58b83290a6a2c5c1c78b3707621e1c7098e0f02ce355c08a8695080e2cca020c53506890046008903104de075433583830c0100461378253010e00440a483830cda064c0ca80408cdb004422bc4570de90046008860186ee05b20eac63520610046129808704de07f4008909503271784300802900810046137903104a606bc0fe80870022002c76b901f03aa064c6bc857f03d519ae0fe903d1c9519a62bf8d788ccf1b3c368801a8cc71c24746465f9f7e3eea32ec65d0e2a37a435d8dfe8cbb19ec35a87150d8237aa32dcf8f157517f658f8a73169617f45cc46558a5605ea328ccd11b6a037c679443b81ba347a1dbc383034e02a4117430d8d7a1b046db427384e618d438942bd871e0af41d7423f8a72145a05bc391016d08c618d823e81ff10b479f4039829218d401c40cf82921112055c3830292033a020c1fd0746084c02080aa819f15ac31a80ab84e607f41d182130c8e06ec07f80cf046100e629d8df901aa0edc251852f085a10ec1a084030a2e02ac25e803884830904186444983fa09c41bb87711be21122327c5630199192e78c89628a9318d42a4412580ca0492323c2731cb118ee1148637899a1e6a27ec52909a613f4267463387463c922b0c35b0ac118be1c18c32857f14ac15f40e18c2e0382062ce13028e0e7479480c50ef514562f58bb088d33aa423486df2185034606889d083f7) (ReplayFast.packedGroup 6 0x28404a81c7063e1a7405b811d06ca21fc0f6878909da1cc402c8970816f071c34e831f01420e444b88a6f093211ec3c387890f16383c3d4870b1da61b943718a4509ea13b430e832d0896024c04f879b216628dc13787130045025668980a10a4600041d38095074606bc05b811d02920e1c4b88a6f06520ec43c4878d00f61d74393870d022e059c51b836302a9059e057848104a5055624c8217042a07cc1764117874625c419483b10f161c2c3c487a90f0e383c1d3807b093206bc1c885c3149a0d8408b869503da1b8c27a84ed0c3a0cb4818844b013e28da08bc4071a2502de050839112e20c5c5374095814225c41c88d13014211ec3c38e0f074e01ec04a811d148a189411186e2812b0e4418b809481433f3c0e380b7014226440198ae8816f40cc29a8391074610240d780b7022e1e1c7098e0f2032059c2bc83551e4102de18a8325016e2a7209cc297046e14941bf814900020e9c03d8537021e12dc25641179f7240a41b18a9c81cb039406286ef02a903960628155022e03944e24117818a0554378811681cb09140ea80e4822f045c06281550272093c55c8ab71ffe0392127c0c502aa147c17382450a6e12dc37e872f04da093c12a80e484db0ddc21c858506560b0c68c8aef021e3dfc08e424fa01a2b6208bc53502aa031421c82e7048a14dc25b86fd0dde1fb428f8d991f4e1cf45cd8601022e14643c9819306ee047419582c31e4509163778030818b0b9c0aa813904721fb43c380c5048a40a44da8fa716e21bac8218b72848b08e43978245130626744da82e101fa043c261811c848b14d40648d490d2a01ec29b83bb070a2c4c556816d09b2300a062c155027208e43c380c515c626443098a97062604747958ad8818b04e40008245049e03145898aad1fa638d2062c43900661024062424f85a2260c4ce80eb136909160aa813904721e1c8149033155908e629a839d1c26383c7dd86e503ef045434a81ad880e01ea0aac1390a6a2ad411b89c3052e05545b786fb06260d842fe85f70f0e06b45764155938608dc29a832702aa2e5c28c87930fda384c7078f291b323e64061856715d905564e184390dda19fc2598154827304e43fe873d0f1207dc11b902916de0f14104c535138636645768dfd048a06bc0e341f782721cf47dd81150ffa14d41ce86e50d2a101c01886ef00f504e621c87310bfe04743f784ef0272384c3c381f7041208e411b89c32052027c5b7832706ba071c127879b1fb608dc1b489c30eba0e743658147065e40345768edf019207d48228211053a341a127c7310bfe04743f784ef0272384c3c381f7047208dc1ae81c70e86200c5c7810d0d9a193c2a9853b086a0c247708f1e847304e470987870e6217fc08e87ef09de07dc3a188030a6a0e7437280cd04471a542f741f7873a2e5c0b5876716e504e609c81f70fde13bc5cd8f2901861cc42ff811d0a5610e429a8223138a3664577816b0c6a12a45b9850504721ee4591423986261e1c1e48b9284472e5c11b85f3208107de09c8f2901861cc42ff811d0a6a1b4c0fb86930cfe270c6cc8d9115d907de7dd8115019a077629b85531b4d04e639885ff023a1fbc2778139100a1c44845843903ba07dc0b58b7283ef00047dd81151e36071c08c83870a5605240668537096e1a9428b83b509f9077631e843916de08dc4e1817f89660c9c0aac4990b7d04e67dd81151e52030c7cc85790c3a1a5408c8b97171e154c6654119880e033208bcb9106a22e6a075c1c7000238d40a48f590239031658f819315b22a74375801080b30e441b2814f1cfa2e1c0628059075d031673e80eb018a1e22075c575171503165c58b87074e025e1a8807a812b2e1c1d38b8d00f614dc25b86fd14dd01663c48731023a39f45c687890e62047473e90930dd60acc04a80971f560d940aa89090f0e29bc3658e0f1c260d947948fbb0af23e647d3824d00b203ac34b861f0202077414380c481cb05ac08e408580662e32017c36707220eb43c38e0f1f3214d47098bf309fe1e243f787311c5e3f6471484510ae619f401787450232045c042869b0ba204e2051c56d014625ca019c63d074e1bd431e83a70df60ca41d887871c2603947dd811500f614d4707803281cb0e3c19483b10f0e384c24c817f018603920bfc32903ee0ec43c5872d0f1a1c343c487a90eba1e1c709838f062e04741c386cd093205fc11185e10cb608a47f582530cf606240c881c705562c920fbc32907621e1c709838f09322bc406480e584da03920bfc11b038e045424c83a304a606bc2e181f71576196c2d6817f042d07de1c78317023a05240fb824e8447059c0b284f509da112c04980d91eee1e6a0fbc53509320e3c1b185ed0aa202dc70b8d650f12030c30e875d03ee0baa0dcca77040229ba08eca1d023a288c50f86ef144a27bc50c847b07921e1a08eca1d0da6256c11c8a21023a15942f581b9143602f42a6854b093233dc2dd8d02837308e4510811d0aca17ac000849314320f140148222823b124c50c8a1f144a08e44ad89ef14423e9c50483a1000209c466e82f5094210b47e781c70372047432542f593de256c7d38a09092628641d0827103fa376c3f68001143613e48128a0f067a0b9e7e781c68473287c24986f11431071e0e38b43169608e43778b4e8473071c5a18b4b0472)) (q (ReplayFast.packedGroup 6 0x25605080590052047404b900900d2025401940a180b200a408e80972012271204bc085133a00a408e8059010a2c8c22880690066026c54e86f116422c947d387f915b102563788b9b1f4e2e7a042c08500d20cac1cf80330a3e0164014811d00020254717845105b603f40498b950ad203ec29b84b7058618ac2a083c5138e13ec22a87eb18720cf455d906b034d025601986ef1726025c5c5862b0129025e01986ef01ca2e7a04ac0330dde2e7c3788b9b172612dc29b80010a3e15040ff89c51f4e2bbc03382c71e9603fc72d81a4810b01a402c8033005204740e3808501fa38bc3778094810b02141228032810b01a40e383950066147c02c8029023a42e425b868f012a1474228822b01261cf408d81650066147c29b81c700d213ec0428541078a1ac204acfcf173d02167e789c680d300cc03486f114e901a60348a770052047402c8451012638bc07e9009149a25c43f48a37066209e428040698dde00ca02cc0330dde01a439c87f70e5e383c0198029023a1bc40428e291fb219ec2f0809500b22c945ce87ad15760f0c1e2845a812b00a408e8e290de2293453a87ad146e090c3788a7514f229146a786250d6a1b8a02cc0690e6200cc014811d03aa016458e4085973e01a43988b2300b229da034c0850e721fdc3978e0f006600a408e86ef1c8e2e6c5cf8069038e29dc2bc8f991f361a5430e824715dd01a67098068810b1bc401940699e3629da005c00b206d01667e78058806700a40b7402f8a5e09ac346833880530254019802916ea00a4017803382d600a45b7806915da0e841e28a73170e08dc0198519010a2ad40fe8103173102164e181050da617e438d87ed1c26383c1048b98806700a45b78033010a19fa034c0330cfe01a45c340858dda2e5a034c02916de29cc4e182370dda2e5c28c8607173100ce01981db00662c7c4e18033170e00a45b7863d02fd00ce0b5803280b30f2c0e340338052299c014803315c601647d38b7480b300a44da4033805200cc4da4035896e42da019c149006600d40148a6700b2000429285390a82021404b8069162638d40e3811b014218746908b748143123c202803080d300a45b58b730a320db481287f30f5601a4014861d0ab22dd2034c4990c7a1244282848f085642dc03482191a52036466c4097810a150401a802916d62dcc02c8383012e2c4c05080e12175028629c80010a4a024c054837d08560d047648e8b0921025e01a863d00b215ac0fe80010a4a0ea42a18e1f05a5021601a802916d62dcc31e80590ad614e41c180010a4a035401190bb012602a40428b131c3e3632042c37d08560d04018405980522dac24c8b73155a027c1b884ef0e021fcc30e87270f5614e40718219018610ac2a08490806b00a401a4033805200cc01ac6ef005e2dd2019c16b00522dac2f48b72805f299c01480c516d500a6017803515e20e346898033000200a45cf8e9904021e245c68471085a0162014c02f138e00cc04280351a26148c000802f15e20e34250842d0052367c049864f023a0a947d68b24810b021453c40298bc200bc01a8b95006618f41d3860f050200a424f40598c9e0472019c02f1a262e74019811d0dd600bc01a8af1172a344c5cf83451d3100ce019802f173a033c5ca4033805e29e40198059023a00bc05b8b95071e0ca40178d1301422e3404b8d130a32179c41d40b7805e2e72050c38f006a00bc6898af1164a413c3c38e131b3213b416580978dd62e7a02cc03300b200d4017835715e101660178b8c806b01640178097006a2e7404289c6806b00bc01a80a1173d025e0178035173e344c5ca8537074e0bbc0b64035874e05b401a802f012e2e345e389c6812f00bc04b8b9d00722e5204bc0010292344c0178b950a6e01641c780350402414c5c68b25193e0dfc087845280b300bc53c4035805e2aec019802f074e29e40b68d13005e2e5429b8001029214941c184b70a2e10b421a8453010a008c1398b9c8067271c017c033006a01640178bc714de10b404b811d0002193a019c035006628da04bc0350066016401783910a3a1cdc51b4035805e016401983911a26246404b811d0a3a0f6c39b8ab1112e00d204bc02f1a26016448c8033012e225c2ba80350f0e121455840979a260e443b387871c26383c7dd8579022a1a5408c405980b2344c1d38391006638fc1d78787047229da019c0b7005e01640198b2314ee14d404b811d1c6617dc577824d01d5025e019805914ee02dc59180010292025c5778e3505cd025e02c803314ee14d41c2802e8067025c08e81171042025c08e811706ce02dc01780331642293425885350bee2b6208bc367016e00bc08b88c51636293429a85f70069045e04b81390239025e68983a70766025c3c440b79eb204741b0802f00b200cc05b8b9b14ee14d42fb831d15de02ac0e340b787223d6408e904f0f121fbc01980b714ea2f848218a6e816f0d8405b8d12805f016468989c506ce00bc4b880b78722413c3c38e0f06460e9c29a857903ee13fa017c99d00b2271440b897102720ca4017811c814b1bac0d5405980660e9c02c80a11712031453a40a18dd6344a02cc0331a261bac53a80a51a2500ce249805900650256000842d0c9d01661d3855700f500ce02c8095006602845374033872200cc0dc40958722271410089be80b3) (ReplayFast.packedGroup 6 0x4fc6998d73008635dc0068d830d6e1ad479b8d7b1b021e940e783c31b46359c79386a0801b010c0988cc9027634cc0068d7b03721092006c131199204fc6b981351a96003413a8d80801b01440218d770262332409a8d4b027e35cc0e78d670b4a0fd43d28da30f42399c17c813b1a663c3c6ba841707ee17340d4823b0aba35fc789805b19ce003468740438262332409a8d4b027634cc078813f1ae6010c6c184df05f204a2021c131199230ac3418051027634cc09a8d4b027e35cc039804319ce009c35b8d7b081a10446ba83f7087e037c1ec8ec500f901460988cc900a2014c02a80571a1e352c6b38d77011235cc23a8070811304c466480551ace015c6bb85b900a6352c36086bb1b023a846c1404381e2010c0d18017011206140914131833e069c0148151083635ec35e86b71b02360c26682f91a6604c46a5419f805205442078d77037a34cc0988d4b083635ec2cb83f10f4a368c0cf81a700e2359c03086bd0d6e36046c18ee31afe06a402d823b0f82343a0dec02902a2106c6bd81b98d7a13346c041a78052054420d81a71af505460cf83f7005235d40dc84151af61b0c2b786bd0d6e35cc6c08d831e2207346a58d670b3204c469982c10d7235f421e86450b8205443e541b98052067c20f8d7703ca07446b98f531acd067e014841d1af6067c0d3c6c31ae5067e014841d1af610646ba84131aee165c0e68d6700c21adc6c1819f07ea1af43ab87a11b020b447338ee31b3a35fc699863f05821ae46be419f8052104c6bb8061083a35ec20c8d750ade165c69c41998a6e327a005c15b0015061617882b0830708e43c3417f8de2025a0b8c16b012d059e11d8e3882c3160c6b841558cde188200fc5af003d05463d8849a82870dd416240258cce0092081c5290205016e02d859e8273193433440e381c6066209bc34b0bc5047633382dc820f0e5408d810709da174a083c3e90d6a0b7a07bc3970d3a383c7798230806700cc27684f70db208c43f6409183fa0ddc1d0835e80eb0d240a1404d820e39ac07b8139005a01343298663081606fc2dc8075038a164404b853901220474248850d0bae006c1488435002e04dc0de83030396087c0cf41378522164402686050d1213340cf87210602087a048c107026e3f942c88137012204e404b8539009a147c32980f70382071423e81710306197209bc091009a00b432986630baa07a2048c139012e14e42c8804d0a3e00b432981071cd603dc0e085b900ea071409b85dd0bb63ecc26484bb002e024432e802d043a0bf40b080bc826f006c25c8f3a820f03dc09c802d009a194c331840b0b22041c0a88096820f00b42c8804d0ca6198c205813901ee04dc0aa81c5012e14e4083822d09e5041e07b82330272025c29c8591009a147c0168653037e03dc09b81c10b7201d400b84bb0a2e175c00d81670686421c146819f02da041c31741679ce209a437f834705190556329807508be080c04b80170a72094426081d70a2104de09c8097005a164402681c50ca606fc331813901ee04dc20581518a3e14e40c241378816047633281ab1b86054433840f7805a0134329811d026e00b40268653038216442dc8025022e00b40268653023a03dc3298075002e1d1c04684b709b9047609c851f012d045e08e811682a3370c32186451ba104f66da843b19a104e6016804d0ca6198c0e085910b7200940df81c5027204f40a88224827b04f4016804d0ca607042c885b9004a06fc66881351ab104f609c802d009a194c33181c10b2216e401281bf038a04f409f8cbd01fe05460ad81a307be1f3405e4139805a01343298663081607042c885b9004a06fc61c847f044904de2628f5e823b04dc1ad40f781ee3d7a06ec75b01ba32e466f4119865226da08bc35b026204d465f41038d0a2ffa07fc13f08cd03ee21881f081eb10a401440eb8882110a072ce37057a0fb2071c523015903861f78b0681bb037406d8cb481b3109c01440cf85ae33ec21e8cfc818b108c01440ad820a025e04b817481430dfc78a83b6812f25dc04b80ad13be03840b789df012e033c33f80ad0292031418286cd067a07cc050897706560e7c3128d21022a3a54669869503420e6a067c097018a1bb418240c593be25dc04b80ad018a033c06c80e18812265a06cc09702de300c044837f015a0a241958d27021e03340a4823b093e34d41e680ba819f025c056832b02de0dfc0a4833d021e178a062c6d30de502fe1ee82ac815b277c4bb8fcf1359028629a8976812f05d4050867f02de268c0a486ed13ba033404b87930a3211144e540979346028433f86ed13ba0db436489df12ee025c4cb8399028e02b41cf87ed1c26383c7cc832f04823ca204bc09713bd028631e858f02de02b437980a1016f186430b852b0292033432784b70aa6065c29d8435061213ac05f85e4814305bc4bb89df0a6a18f4379858f1346051c056839f06f205244c48369012e265c26b828306be1584053409792ee4034056409580461aca042c3b9077a0d7a034ca3d14a60c9c0854033872e1832014c033005205b202cc4a9091d00ce01986ef010a01a402c80330052047404b836b20121d44080832709e2146c0a88b8b0126028410d8ab906ee025457783a104e207f43b88455045e062410f828305521db434381c71726112429b8e8301e9)))) (q (q (ReplayFast.packedGroup 6 0x5200ec0290622171200ac0790029003603c817280171b340a486ef00160f1400e823b0742008436f800d0c1602440fe80d501a600ac054829303f206040d98264805714c404a400d8dde1bb433f80ad01c60f1437780ad008a00341e1801d0476008436f85e100161bb433f853106f236f42bd806d00c600ac0468da9007e106c20e84151b6216fc2a28db2811b0744186406d8dde00741e283c3015a011400586cd029233440f38259010a0bec017c1350c5100761e2800b0dde1bb433f80ad011a1b7c00e80a5008a00bc7d38ad30786038c0858edf00c601b2052c6ef0dda19fc00580cb015a02c424c86cd01c602942df408d8a620de404686e0816329f45d58fa715e9023605b808d0dde02b4376867f01c60f0c2fd800b01960f1429883790162058c76f825700d902c629886cd0292056c328847908de186c28b8ef1097210c4058408d80161b3404640b780161b3405b808d80c6035c046864e816f0f0c005906f078a1bbc376867f015a1b341f18dc701c61944052c46f0c9d002e1e286ef0dda002c00e80a5019202b4529867f047604041148a91019629f424c8625064e36ec5428a910a621b340a48ee50a12065c05b846d02aa298434e8dc8814b1bbc05686ed014a19fa080c6ef0dda002c00e867f015a00bc06480a4805f294c1e2802e814b0f141e180e31a3d002e00586ef01961784376867f015a1b3407180a5152229f424c81010fae02dc53041018dde02b429886cd029229242df844f0122063c236847704b90296005860b0dde02b4376867f01c604b405280c9020104b61e283c31a3d040637786cd0201029637786ed0cfe002c3058fa7014904060a48b090ad6113c04883cf02320a4c0c040a58dde0de40528101074215ac22783cf03fa06048168119815e06c400b41019f9e2b82052c6cd016d002e37780ad008a1784376867f078a0034076855701c602941e18f97054e002c04980db02e6186c20e830c814b1bbc376867f015a0292071c327014b2cec52980891f4e403456e40998ed23ca2039c14d0296005a02dc0cf1cad015602a817f035501561b980370a3617a440c87f50e4a01542ac80a5013200dc28d83730bd201542ac88190fe61d7c304805b00e63c644b540a5806e146c1b985e90ab220643f68e0f12da0e5c7a44055814e0154312861d006e0dcc40c87f50e4a17a428d814f012e2f64183907d12d203f40498377089e1dc40fe827107421d44003822f12d642e415a821e813325a40a78bd920fa04042ce4055806e0e740a2403793a225cc02a89cf006e3f3c4d44037825a267c01b89b702e2257416d897280ab00dc4db86ef012d00de1d3811913a200dc4ae897306ca0e9c04b81831f7100de096899f012e05244b9832913a23f3c4d48055139e1b3401b87871f720d8c4c286eb1c6a06ac1878992806f04b44cf832913a201544e786cd12e63f3c4d48289014e14d41bf81491c26383c7dd8f291aae3e6408a80c30d2a18741e380a50b62162c15b820506de02640c380371d96038a052c9d112e6025c1948055139e264c18780a480ab25cc1d38055012d04b609689b712e6025c09889d0825b025c0b5895d1e321bbc4e7407384f20cc4039405b931e04b44c08329012e259c02d80551319016e4b3812d13020ca4053809704721e1c7dc859503c2016a098c183205104b604b812d014e259c4c7809702d607542b2412d8dde2632094c395067503de1718b0881d7129c01440618f36132c16c83331b6601846d440e79db61f6a070ceff033a12fc08984590f361bd2005ccf3001634f2015cf4f005502c607a80b10965037e1038c091d45036e6798db501b6347a030c0870b4a01840b380d6819f172c014409b890e0312036c06d03cd023e047851680d30b5c07580ce80b70d941b185648077128c02d849e804300840ba801d80d200ec11483c5013603b475f868b0d0a00740c081bb0d4a0f0c319409b8cfe02b40228149012e0f0c044802f028e41246df8369001a0c9c62d8db9021617b4107820b0fba34f414e877b0eb21c8c3fe873d01da026c24f8baa81373e647dd8641025a039a044cb110d3e294a034c0ad00760524010867f02ea2c2456e8a9b078a29247e7832715fa2b841978db90bda1aba01dc1750d9a00ec5248b091f9e02dc570403b84520e1c0a48ebf0d9a0f141d080910ce606540c086ad003500ce34e868106da00ca017c3c3147a037c54785eb005e1a046e9402f947a037c54785eb06d219ec36b87f30ebe00bc0498f7b007500be51e80df151e17ac044829719ee026c4fa8379005e01a206fc089147a0dec29680df052e10b473084cd0dfe096c08582a10019037e548808906f614b451e8369052e024c01d81f51fe6189421680df0f2a1ff4400875d0eca1c34108824b0312068419f81e70b7a192424b80290836420a06fc42d15221b2c27680ed0a12052462c815913e9022651e8a7d0d4617b467b803b0bea2a4201dc3c500760c9c6dc403b94920f1451e8369052e17ac2f68a8f14fa0dec296867b0112405c01d4089952229840b7839701ee0c6c34e87e307160cb4371403b874206bc468833f03ce160401d816900c607a404140738f8a1192038c54101b1016e84681a480af1b7c1e8405583060b22029c15b022d014659d86811781010e0708adc801b00a40988cc90276) (q (ReplayFast.packedGroup 6 0x4ac000406d85720002030c6a70001016685c800080a714dc00040518dd60002027c6f1000101363778000809312ac000404589420002021c53f000100ee29e800080671494000402f8a46000200ec521000100560008015036206bc00e80cd005e32640198e73097a06cc80a826f015e32c401d83b7009a1a9a01dc015035e00bc64c81b3202a3b6a019c001070607f485d80a91a6e40b426f826104be0162017c0cd003a00540d881af005e00cc0d9838302ad00ce0008383217602a425f86cf0ac63bfc229402f800214dc7398f0c805700041fc8870804f1294000401d802a06c4057800d070607f40a4801d004e1434287835f04be0fac25f807a804f000400a81af001a06c40d9802b19321aac29b9015004e138c76d8122804f00540d786ab001a137c01386f48057000401581270a6e13841fc80288057000415d807a803b00540d7800d036606c41c181fd069a0d6417d801d01e615ac08c401d80020e0c85d80a905261aa40d64015803a0034199802f002a00ac01985cd08ad00ce00e800d066600bc015826f002a0e0c0fe803b09ce099470f8659006500fe2a080008077000400e802f001a0ccc08b826f03ce31bc746852509ce099c2d183928073000429281491ebe32c2019cf471c9500be00a801d015e03340178fdd00ca03c432a8082805f033405784b7025d00560008015003a0334137800d004e3f74017822901e200f403280830a821bac07083f91dc60184133402f9fba03c436f83aa804f03340ee8000802b0004017801d001a0ccc16c82cd070608ec03d8015015e09bc0f38021057216a4354901502063b6c13f81e302460e4c12b804f027a36cc1f987a51b461c642418ccd19e2009c03e4021a17e000200ac001002a03642528020805f000400e800d06661bac0178f2f005500be00e800d066600bc2d5802a805f0004014801d001a0ccc1c180af04de15ac1fe85f1002e049c35580531c960a8c36f902e805709bc0f7402180020e0c30b80e4803b0a3c1d184570c6a191a00ac4250051004e0388000801b05ac000c001012d002e06785ce800305d400a8013020a0f1400e839f00160cbc010802b02de003400080f70c6a403401c81af1f5201445698b3b175600fc193809f1a023c0c66b4001802a05d41e2801d00560084197800b073e010c009823b0192000401983550a7635246a386950c3a0c2c04580df1d3e06dc0da84330bbd000601080c9073208ec00a8175003a05bc1bc8fc90056051c00584e5073e004c0828213005e0004042828300761c3c6a3873d0c3a01140248ad1208a2ce2024c7ef0026041433b90450cd9011629782e8807705d400a8013078a00ce01d85a6805f0084064823b002a05d41e2801d02de00ac197800b0086004c019861d0aee05746a383e10b4d00ae005803080432a140828a5300561a040098175002a0c9c00e83c5004200ec53e4021802a05d41e2802b002628f40b7800d065e002c1cf81051f3e292431a81af1f52062c01f80d30cf2335c184808100510076082808900422a4400e8a608043005431e86930da600c4021802116ca00bc3f68555005100be0ba801500262aac31e8693078a13bc01d8b548043005431e86930da605d40b780310a760414044836d004200341bc8149050a00bc08d80450d2a1cac0a080fd0a5612dc77f84d109a6114c0c684c8808703ac00a403f91a23f9c19f402b951e002e0ba800b02dd004e0ba802b02de00541bb83c501560cbc00980cd007e00a425385cd006612d4283403f820a05d4529801500560c9c0b783c5065e00a4253807709b2036a009c01502ea00ac0b7800b020a02ac02180c901d60f1419780131676351c30e80cd005200ce29d8e6307f2173425a8ef6802700ac00a817502de002c08280ab00863fcc1e2832f00660324272800d073e3f241bb803f00a20c9c6de8cd11a3e00a4040807f00263b1c1db821320ad00fe1b680c9028e05d4015816f001a0e7c1bb83c50e1e02646a4873d01261a543f782491a564102019c01502ea00ac0b7800b020a02ac021863d0cd614d438780cd0e8600a440181528057005431e869302ea04140b7808917c200cc01f802b02ea005431e8693020a02240b78be1007e0a1434a80cd06da0034010811b008a1cac0a080fd0a56185c25b84d309a23bfc6fb404582361b4c364810502ea0f1411e804307421a1a01fc175002a18f4349810501120f145308b5516ca14643c987ed1c261c3c1068ae08067005431e8693005e29845aa8b650a3204cc3c9402f802a18f4349817500560c64077877509da336a015c0331521007600a863d0d2605d47e78032802b05bc01f8174801b0f1400a801d024e0f0c03c811702b60034017401d80f20cbc022801d001b01e4015815f001a03fa022c32f00f200bc022800d02be0892022c32f00f20072006c01506f2003416a8162807f002c3794021864e0c84588401582d604141e28029002a01e41978021007e01140d78472808b079c0f780491f4500fe19783c5005701e41124021802a0084014816b078a04140058655073e0de40a4815b096e171477f8f8905fe1a9411a866706bd008603c83c50786003400ec15b044900561e28015078600740ad800d827e003200ec16b005204140058654802b05ac01481050016007400a8393097e0afc77f4015878a) (ReplayFast.packedGroup 6 0xc41fc8067014a021c76e83c519e901a605b814f00bf00c4138809d074207f41bb802707f2017c047826305ee0bec1af405f84e207f41bb83a50006029c11a805e80cf01040354011816e025c04d872f1c2601a401881770022053c04180b50252019c06184c7011d01a60188e13004e05dc1fc80a5018601a41cc8165022a008205bc14f013d002e00580ec816b00bc0838082815b06440a140ab965e284c04d802e80c710dc0554009886a10cc780800907ca016c04281e1002a018c05d863a81531b3402d40858f8202a201dc03b0109001e00380ac806b001c01a40018abe000203ac00700e902ce09e80008163194400040af800e07ea054c0070169029e01d8d6a814b001c24640a181ba000204ec5270001026e7ff8000812f3dfc00040939f4e0002048c7e900010236064800081130274000408789320002041c00716cd01c60038b8280d7001c5e14069800e2c2a031c0070c29017e0038610808b001c2a64039800e021a01bc00714c500be0038192803f001c5194005800e0a6a000c0a70052007c00280010071007e00f800d000a01340228013014d0016003801f006e06ac002804d13ca17a400683c3078a25941838f190126034423289a4800b26f4000c0a7007600bc25b80050806138435289b300be00044b64005800a017e1d3805b800e1bd2002c3a702da00ec1d380050d9a12dc0218149070e145c02d83b51e79016e00384b70bae022479a805a800b00bc4b689b30003001c00f802f06520e9c01b81ab000a00044ac81e11335014601d84b70a163c32017c3a700f6014401782d10926001c25b81e1002a00a42b887c1016900be1948029074e01ec02882d109260784199803b000e1b3401784b70292145c1c3801f006e009c0488435088e15c42818f010c2a02ec79e863700d10146003801f035600dc05f897b1f9e2792027c3df00921b3465b827d085e025a01cc04112dd007e00580a680270104014400b892a00a2004c007096e3abc0058012800f03b4003865704ee018c01440078106013c7e9805100521734075801f001201ac01c8f010a8e1f040578311016200ac28980b300b2178405b8191014219ec71883150712017c00383670e523ada003c05f001200a400f80eb007202bc289804f1fa6014403583110166151c3e085cd016200ac05b8e3107123c04041819101420c540388093088e1a541eb85e10856045424f80070082299404684ed014a1e9c17287ae811b00ec03580510012007c01c80290b9a017c003804114ca3c043e080b1005602dc0418311016606440508315088e1a541fc84b703da0cdc2304007800e00a202fc0090052007c0758039015e144c0278fd300a201ac18880b30a8e1f042e680b1005602dc718838900b219ec038809307ae17842158115093e030c046805f14da01045c2405f8a32017a046c029009e3f4c24f8a6900822dea02fc04f0daa1fb43f98e130f5605942268a68807300ec03584b70012007c0108f0d00be00e2004c01f0012026c01485cd0056018c318808c8137020c77a40098052002425f811f0ae100260d7801f0106044c01485cd01d6002404080f51d2207aa046c03b009e3f4c021802907ca12dc24440838052173407584010151007e00f85490051007e03580290b9a03ac1fc8083011e00ac031809b0c5a02341a9801f086a017418480e6816f00ec2c4804f1fa6010c028802907be12dc2cd40478076011c22e80b8816b009c06340b3808605ea058c0eb0cc1026e013819c8133013433540918086065a047c0271c5902260218fb4810f033451640338066150a042c14d011d020e0138eaa80ef133c26a84bb200101ae027816c80c700ec07583f90782398c77b81210f810176040807f002d01061ce8040803b12ec04c40078afa0ca41d3806b022a030c028816d000e0cd419b836106ce161c5a08a9504f603040cd819102ca39041db873f09b212fc3bb8eff19aa2da2003c3a7022a01440358fd30652030c0038a9512fa11ec3c487ef093e2a0c5e3851908d6290c3c985e101820bcc52c40079f720e3c6744003810e003400182950172011c07a8003001a0a540278edd017a013404380b9008e0e9402e801d103a001c0fe8f090afe07241e1808505f6045a02ec03b1ad605e4062401d8272026a001c00d003a000c02e80630c463b7c31c80b080bb000c243801d08be10840144003803a10b4006803b00ee0b3c03783a1000e020c31180030112013402e83bd078a0f0c2ec8d6d031639d408b4089803a117c03b800d007610b416780830c4603d2041c3a100de08841138e8301610076216800d00760074041804701120b3c0068083003a011c0448edf00c6121c06c81e902c1022600383d50226024407c808881630e841bb80b301820a7c8168112815f171c3e040ad895e04742a640ab8076145a054c07f01b102962268a80813f01340b6406786ee09c40fe822f005a1dc42f083a1055e019a02ac03b091501164be897b00aa255200ec01d008a1e6202dc4e90035014e01d804309f500d602980348017014c005805b08c501e625b8098804b008403c85b5004900d60218034800304c400040998b42000204bc199000102563018000811b3b24000408b8c960002044c23f0001020e05a800080830104000407d8be2000203cc407000101de0ec800080e3))) (q (q (ReplayFast.packedGroup 4 0x1a4419581d307a6049438f8019029612ec00e83bf001a02b409b8007008e003e05180750a29002e07684470013014c076400580021a6400789ed00b6002c014800902b60012005c001001e00a402d869913da01ec0f08a4b064e002a007c16d029200a402d807b009e003a004c04907be172402b84d4800b0f7c02484688003000401480cd00820f8c006805b001e0024002832703c22c62004c00d0012016a007c00d00b60ca4005c0050013002401e8033009601f2004c00d00b602a42b185c503c210d400a83090109001600680a9004e158c2e28447086a002c1fd40018002027c0184001800a0004014809f008205b40138a35092a28ac1e280870bd2027401a8dc4800b000400280390026007a002c00d029201ec00283290052009c1fc80a9092a111c04585c5086a002c03c83e70011002e7a3810f021a008c007829900ca0282004c3090011001603d801300e10006014800b016e1a640008495006100060028089029e02f4022802700be02bc6818001010e0262002c00500be2ec40488ac48017002c05b80290d32004402fc0410061004603380b70022017c78c8afb165e02341cc83c3078a03a439e81650ab600c2033c05f1e32053c3fc82430155017e05b8011029e017c0028af901262ec2008c027016e053c044801100d2) (ReplayFast.packedGroup 3 0x2ca004c00d0009001e0038009000a002c26a87bd012a428402c840f08360f0c32e867500a9002e004807f000e002c38f80f11ce6018427483e5081e0054036400b8012010c03f808100e60014003800d07860ef4007800b00ee0f9401280ec801f03b402880610a9e0092005c28903860f4a003c00100220024003800b0cde001419880130d22003400a801902120a2c1df901f015a01140074015896e010c03f808100e6017400a801b0cce018a00ac3ff0d4a048c0104011800a01340038009000a002c008834f0055001e0058007093a004e026800480230134775400780020024002800b0d560e7c337804d0512)) (q (ReplayFast.packedGroup 2 0x2994014809b03be2972001c005078a00fc1e18007000639cc07f400b801604440848043000a0ee41e283c306ea01340038289005200c425b800d002e00ec36786d1005a03ea006c12108020082005c001000a013407e800d078600fc1e28003064e00bc52b89e9005205f40ef8a4e8007001c00280b10006) (ReplayFast.packedGroup 1 0x5078a00141e18001000e0892000c005078a00fc1e18007001603b40018001064202cc188806f00410006000800500160024026803713d6))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok25292 : (runProg 6 (evenMask 217) (s25292,get4 s25292 0) p25292).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H1_R1_H3_R1_H2_R1_H2_R1.H3 := by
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
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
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
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z249 := (m.upC 5 0 [4, 7, 13] (by decide))
  have Z258 := (m.upC 5 0 [7, 1, 13] (by decide))
  have Z260 := (m.upC 5 0 [7, 1, 37] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z265 := (m.upC 5 0 [1, 13, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z283 := (m.upC 5 1 [4, 21, 37] (by decide))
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
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z342 := (m.upC 6 1 [4, 22, 38] (by decide))
  have Z345 := (m.upC 6 1 [2, 22, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z357 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z360 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z465 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z476 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z503 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z505 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z517 := (m.upC 10 0 [11, 14, 2] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z561 := (m.lowC 10 1 [11, 8, 14, 26, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z563 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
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
  have Z618 := (m.sepC 12 (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z696 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z708 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z709 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z710 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z711 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z745 := (m.lowC 14 0 [15, 12, 10, 6, 30] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z819 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z824 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z825 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z826 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z827 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z828 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z829 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z840 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z846 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z849 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z850 := (m.upC 16 0 [24, 0, 48] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z872 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z875 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z876 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z905 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z953 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z958 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z968 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1017 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1020 := (m.upC 19 1 [18, 23, 27] (by decide))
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
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1051 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1057 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1076 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1082 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1083 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1102 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1105 := (m.upC 21 0 [20, 5, 53] (by decide))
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
  have Z1133 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1134 := (m.upC 21 1 [23, 17, 53] (by decide))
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
  have Z1161 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1164 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1165 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1166 := (m.upC 22 0 [18, 30, 54] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1169 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1170 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1172 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1178 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1180 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1181 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1183 := (m.upC 22 1 [23, 30, 54] (by decide))
  have Z1184 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1186 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1187 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1190 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1191 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1192 := (m.upC 22 1 [18, 30, 54] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1197 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1200 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1228 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1229 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1231 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1232 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1234 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1238 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1240 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1242 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1245 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1251 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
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
  have Z1309 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1310 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1315 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1316 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1321 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1322 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1323 := (m.upC 25 0 [27, 9, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1328 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1335 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1336 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1341 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1342 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1343 := (m.upC 25 1 [24, 9, 57] (by decide))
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
  have Z1375 := (m.upC 26 0 [24, 18, 58] (by decide))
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
  have Z1390 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1392 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1393 := (m.upC 26 1 [27, 30, 58] (by decide))
  have Z1394 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1395 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1396 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1400 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1401 := (m.upC 26 1 [24, 18, 58] (by decide))
  have Z1402 := (m.upC 26 1 [24, 10, 58] (by decide))
  have Z1403 := (m.upC 26 1 [30, 18, 10] (by decide))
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
  have Z1416 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1417 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1419 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1420 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1423 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1425 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1426 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1429 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1432 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1441 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1444 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1450 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1462 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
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
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1567 := (m.upC 30 0 [28, 22, 14] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1648 := (m.upC 31 1 [29, 15, 63] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1651 := (m.upC 31 1 [27, 15, 63] (by decide))
  have Z1652 := (m.upC 31 1 [23, 15, 63] (by decide))
  have Z1669 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1675 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1679 := (m.upC 32 0 [40, 48, 0] (by decide))
  have Z1695 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1701 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1705 := (m.upC 32 1 [40, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1798 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1810 := (m.upC 34 1 [38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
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
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1912 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1917 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1927 := (m.upC 37 0 [36, 39, 53] (by decide))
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
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1967 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2006 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2008 := (m.upC 38 1 [39, 34, 46] (by decide))
  have Z2009 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2011 := (m.upC 38 1 [39, 46, 54] (by decide))
  have Z2012 := (m.upC 38 1 [39, 46, 6] (by decide))
  have Z2013 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2015 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2020 := (m.upC 38 1 [34, 46, 54] (by decide))
  have Z2021 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2023 := (m.upC 38 1 [46, 54, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2026 := (m.lowC 38 1 [39, 36, 34, 54, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2046 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2051 := (m.lowC 39 0 [38, 37, 35, 47, 55] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2057 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2059 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2061 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2062 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2064 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2068 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2073 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2170 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2172 := (m.upC 41 1 [40, 57, 9] (by decide))
  have Z2179 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2182 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2184 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2252 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2261 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2262 := (m.upC 43 0 [35, 59, 11] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2297 := (m.upC 44 0 [45, 46] (by decide))
  have Z2299 := (m.upC 44 0 [45, 36] (by decide))
  have Z2300 := (m.upC 44 0 [45, 60] (by decide))
  have Z2301 := (m.upC 44 0 [45, 12] (by decide))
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
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2410 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2419 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2471 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2477 := (m.upC 47 1 [45, 63, 15] (by decide))
  have Z2481 := (m.upC 47 1 [39, 63, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50] (by decide))
  have Z2494 := (m.upC 48 0 [49, 16] (by decide))
  have Z2497 := (m.upC 48 0 [50, 32] (by decide))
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
  have Z2639 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2660 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2661 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2664 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2667 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2670 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2673 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2675 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2694 := (m.upC 52 0 [54, 48, 20] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2713 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2714 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2719 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2720 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2742 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2743 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2746 := (m.upC 53 0 [55, 49, 37] (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2751 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2752 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2763 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2764 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2768 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2769 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2770 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2772 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2773 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2774 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2775 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2776 := (m.upC 53 1 [55, 37, 21] (by decide))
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
  have Z2789 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2791 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2792 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2796 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2802 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2809 := (m.lowC 54 0 [55, 52, 50, 62, 22] (by decide))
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
  have Z2843 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2846 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2852 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2864 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2865 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2866 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2867 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2868 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2871 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2873 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2874 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2875 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2877 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2878 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2881 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2883 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2884 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2886 := (m.upC 55 1 [63, 39, 23] (by decide))
  have Z2889 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2895 := (m.upC 56 0 [57, 58, 48] (by decide))
  have Z2902 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2907 := (m.upC 56 0 [58, 48, 40] (by decide))
  have Z2908 := (m.upC 56 0 [58, 48, 24] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2927 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2933 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2947 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2959 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2964 := (m.upC 57 0 [61, 49, 25] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2982 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z2989 := (m.upC 57 1 [61, 49, 41] (by decide))
  have Z2990 := (m.upC 57 1 [61, 49, 25] (by decide))
  have Z2991 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [49, 41, 25] (by decide))
  have Z2994 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3000 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3003 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3004 := (m.upC 58 0 [59, 62, 50] (by decide))
  have Z3006 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3012 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3025 := (m.lowC 58 0 [56, 62, 50, 42, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3045 := (m.upC 58 1 [50, 42, 26] (by decide))
  have Z3046 := (m.lowC 58 1 [59, 56, 62, 50, 42] (by decide))
  have Z3047 := (m.lowC 58 1 [59, 56, 62, 50, 26] (by decide))
  have Z3048 := (m.lowC 58 1 [59, 56, 62, 42, 26] (by decide))
  have Z3049 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
  have Z3050 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3051 := (m.lowC 58 1 [56, 62, 50, 42, 26] (by decide))
  have Z3054 := (m.upC 59 0 [58, 57, 51] (by decide))
  have Z3055 := (m.upC 59 0 [58, 57, 43] (by decide))
  have Z3060 := (m.upC 59 0 [58, 51, 43] (by decide))
  have Z3061 := (m.upC 59 0 [58, 51, 27] (by decide))
  have Z3062 := (m.upC 59 0 [58, 43, 27] (by decide))
  have Z3066 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3067 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3068 := (m.upC 59 0 [57, 43, 27] (by decide))
  have Z3072 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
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
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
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
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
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
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3679 := (m.bitC 37 5 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3771 := (m.bitC 48 3 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3855 := (m.bitC 58 3 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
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
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3978 := (m.poolC true [7, 13] [16] 1 0 (by decide))
  have Z3982 := (m.poolC true [7, 14] [16] 1 0 (by decide))
  have Z3983 := (m.poolC true [7, 14] [32] 0 0 (by decide))
  have Z3990 := (m.poolC true [7, 21] [16] 1 0 (by decide))
  have Z3994 := (m.poolC true [7, 22] [16] 1 0 (by decide))
  have Z3998 := (m.poolC true [7, 25] [16] 1 0 (by decide))
  have Z4002 := (m.poolC true [7, 26] [16] 1 0 (by decide))
  have Z4006 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4009 := (m.poolC true [7, 35] [16] 0 0 (by decide))
  have Z4010 := (m.poolC true [7, 35] [16] 1 0 (by decide))
  have Z4011 := (m.poolC true [7, 35] [32] 0 0 (by decide))
  have Z4012 := (m.poolC true [7, 35] [32] 0 1 (by decide))
  have Z4014 := (m.poolC true [7, 37] [16] 1 0 (by decide))
  have Z4016 := (m.poolC true [7, 37] [32] 0 1 (by decide))
  have Z4025 := (m.poolC true [7, 42] [16] 0 0 (by decide))
  have Z4026 := (m.poolC true [7, 42] [16] 1 0 (by decide))
  have Z4027 := (m.poolC true [7, 42] [32] 0 0 (by decide))
  have Z4030 := (m.poolC true [7, 47] [16] 1 0 (by decide))
  have Z4031 := (m.poolC true [7, 47] [32] 0 0 (by decide))
  have Z4032 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4034 := (m.poolC true [7, 55] [16] 1 0 (by decide))
  have Z4042 := (m.poolC true [7, 61] [16] 1 0 (by decide))
  have Z4046 := (m.poolC true [7, 62] [16] 1 0 (by decide))
  have Z4047 := (m.poolC true [7, 62] [32] 0 0 (by decide))
  have Z4122 := (m.poolC true [13, 14] [16] 1 0 (by decide))
  have Z4123 := (m.poolC true [13, 14] [32] 0 0 (by decide))
  have Z4124 := (m.poolC true [13, 14] [32] 0 1 (by decide))
  have Z4130 := (m.poolC true [13, 21] [16] 1 0 (by decide))
  have Z4142 := (m.poolC true [13, 26] [16] 1 0 (by decide))
  have Z4146 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4147 := (m.poolC true [13, 31] [32] 0 0 (by decide))
  have Z4150 := (m.poolC true [13, 35] [16] 1 0 (by decide))
  have Z4151 := (m.poolC true [13, 35] [32] 0 0 (by decide))
  have Z4152 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4155 := (m.poolC true [13, 37] [32] 0 0 (by decide))
  have Z4156 := (m.poolC true [13, 37] [32] 0 1 (by decide))
  have Z4165 := (m.poolC true [13, 42] [16] 0 0 (by decide))
  have Z4166 := (m.poolC true [13, 42] [16] 1 0 (by decide))
  have Z4167 := (m.poolC true [13, 42] [32] 0 0 (by decide))
  have Z4171 := (m.poolC true [13, 47] [32] 0 0 (by decide))
  have Z4172 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4182 := (m.poolC true [13, 61] [16] 1 0 (by decide))
  have Z4186 := (m.poolC true [13, 62] [16] 1 0 (by decide))
  have Z4187 := (m.poolC true [13, 62] [32] 0 0 (by decide))
  have Z4188 := (m.poolC true [13, 62] [32] 0 1 (by decide))
  have Z4194 := (m.poolC true [14, 21] [16] 1 0 (by decide))
  have Z4198 := (m.poolC true [14, 22] [16] 1 0 (by decide))
  have Z4202 := (m.poolC true [14, 25] [16] 1 0 (by decide))
  have Z4203 := (m.poolC true [14, 25] [32] 0 0 (by decide))
  have Z4206 := (m.poolC true [14, 26] [16] 1 0 (by decide))
  have Z4210 := (m.poolC true [14, 31] [16] 1 0 (by decide))
  have Z4211 := (m.poolC true [14, 31] [32] 0 0 (by decide))
  have Z4215 := (m.poolC true [14, 35] [32] 0 0 (by decide))
  have Z4216 := (m.poolC true [14, 35] [32] 0 1 (by decide))
  have Z4218 := (m.poolC true [14, 37] [16] 1 0 (by decide))
  have Z4219 := (m.poolC true [14, 37] [32] 0 0 (by decide))
  have Z4230 := (m.poolC true [14, 42] [16] 1 0 (by decide))
  have Z4231 := (m.poolC true [14, 42] [32] 0 0 (by decide))
  have Z4234 := (m.poolC true [14, 47] [16] 1 0 (by decide))
  have Z4235 := (m.poolC true [14, 47] [32] 0 0 (by decide))
  have Z4236 := (m.poolC true [14, 47] [32] 0 1 (by decide))
  have Z4238 := (m.poolC true [14, 55] [16] 1 0 (by decide))
  have Z4239 := (m.poolC true [14, 55] [32] 0 0 (by decide))
  have Z4246 := (m.poolC true [14, 61] [16] 1 0 (by decide))
  have Z4247 := (m.poolC true [14, 61] [32] 0 0 (by decide))
  have Z4248 := (m.poolC true [14, 61] [32] 0 1 (by decide))
  have Z4250 := (m.poolC true [14, 62] [16] 1 0 (by decide))
  have Z4251 := (m.poolC true [14, 62] [32] 0 0 (by decide))
  have Z4314 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4316 := (m.poolC true [21, 22] [32] 0 1 (by decide))
  have Z4318 := (m.poolC true [21, 25] [16] 1 0 (by decide))
  have Z4326 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4329 := (m.poolC true [21, 35] [16] 0 0 (by decide))
  have Z4332 := (m.poolC true [21, 35] [32] 0 1 (by decide))
  have Z4334 := (m.poolC true [21, 37] [16] 1 0 (by decide))
  have Z4336 := (m.poolC true [21, 37] [32] 0 1 (by decide))
  have Z4345 := (m.poolC true [21, 42] [16] 0 0 (by decide))
  have Z4346 := (m.poolC true [21, 42] [16] 1 0 (by decide))
  have Z4362 := (m.poolC true [21, 61] [16] 1 0 (by decide))
  have Z4366 := (m.poolC true [21, 62] [16] 1 0 (by decide))
  have Z4370 := (m.poolC true [22, 25] [16] 1 0 (by decide))
  have Z4378 := (m.poolC true [22, 31] [16] 1 0 (by decide))
  have Z4382 := (m.poolC true [22, 35] [16] 1 0 (by decide))
  have Z4386 := (m.poolC true [22, 37] [16] 1 0 (by decide))
  have Z4397 := (m.poolC true [22, 42] [16] 0 0 (by decide))
  have Z4398 := (m.poolC true [22, 42] [16] 1 0 (by decide))
  have Z4399 := (m.poolC true [22, 42] [32] 0 0 (by decide))
  have Z4402 := (m.poolC true [22, 47] [16] 1 0 (by decide))
  have Z4404 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4406 := (m.poolC true [22, 55] [16] 1 0 (by decide))
  have Z4414 := (m.poolC true [22, 61] [16] 1 0 (by decide))
  have Z4418 := (m.poolC true [22, 62] [16] 1 0 (by decide))
  have Z4419 := (m.poolC true [22, 62] [32] 0 0 (by decide))
  have Z4426 := (m.poolC true [25, 31] [16] 1 0 (by decide))
  have Z4427 := (m.poolC true [25, 31] [32] 0 0 (by decide))
  have Z4429 := (m.poolC true [25, 35] [16] 0 0 (by decide))
  have Z4434 := (m.poolC true [25, 37] [16] 1 0 (by decide))
  have Z4445 := (m.poolC true [25, 42] [16] 0 0 (by decide))
  have Z4446 := (m.poolC true [25, 42] [16] 1 0 (by decide))
  have Z4450 := (m.poolC true [25, 47] [16] 1 0 (by decide))
  have Z4451 := (m.poolC true [25, 47] [32] 0 0 (by decide))
  have Z4452 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4462 := (m.poolC true [25, 61] [16] 1 0 (by decide))
  have Z4466 := (m.poolC true [25, 62] [16] 1 0 (by decide))
  have Z4467 := (m.poolC true [25, 62] [32] 0 0 (by decide))
  have Z4470 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4474 := (m.poolC true [26, 35] [16] 1 0 (by decide))
  have Z4475 := (m.poolC true [26, 35] [32] 0 0 (by decide))
  have Z4490 := (m.poolC true [26, 42] [16] 1 0 (by decide))
  have Z4491 := (m.poolC true [26, 42] [32] 0 0 (by decide))
  have Z4492 := (m.poolC true [26, 42] [32] 0 1 (by decide))
  have Z4496 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4506 := (m.poolC true [26, 61] [16] 1 0 (by decide))
  have Z4508 := (m.poolC true [26, 61] [32] 0 1 (by decide))
  have Z4510 := (m.poolC true [26, 62] [16] 1 0 (by decide))
  have Z4511 := (m.poolC true [26, 62] [32] 0 0 (by decide))
  have Z4514 := (m.poolC true [31, 35] [16] 1 0 (by decide))
  have Z4515 := (m.poolC true [31, 35] [32] 0 0 (by decide))
  have Z4516 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4518 := (m.poolC true [31, 37] [16] 1 0 (by decide))
  have Z4519 := (m.poolC true [31, 37] [32] 0 0 (by decide))
  have Z4529 := (m.poolC true [31, 42] [16] 0 0 (by decide))
  have Z4530 := (m.poolC true [31, 42] [16] 1 0 (by decide))
  have Z4531 := (m.poolC true [31, 42] [32] 0 0 (by decide))
  have Z4534 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4538 := (m.poolC true [31, 55] [16] 1 0 (by decide))
  have Z4546 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4550 := (m.poolC true [31, 62] [16] 1 0 (by decide))
  have Z4551 := (m.poolC true [31, 62] [32] 0 0 (by decide))
  have Z4553 := (m.poolC true [35, 37] [16] 0 0 (by decide))
  have Z4554 := (m.poolC true [35, 37] [16] 1 0 (by decide))
  have Z4555 := (m.poolC true [35, 37] [32] 0 0 (by decide))
  have Z4565 := (m.poolC true [35, 42] [16] 0 0 (by decide))
  have Z4566 := (m.poolC true [35, 42] [16] 1 0 (by decide))
  have Z4571 := (m.poolC true [35, 47] [32] 0 0 (by decide))
  have Z4575 := (m.poolC true [35, 55] [32] 0 0 (by decide))
  have Z4583 := (m.poolC true [35, 61] [32] 0 0 (by decide))
  have Z4584 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4586 := (m.poolC true [35, 62] [16] 1 0 (by decide))
  have Z4587 := (m.poolC true [35, 62] [32] 0 0 (by decide))
  have Z4588 := (m.poolC true [35, 62] [32] 0 1 (by decide))
  have Z4598 := (m.poolC true [37, 42] [16] 1 0 (by decide))
  have Z4599 := (m.poolC true [37, 42] [32] 0 0 (by decide))
  have Z4603 := (m.poolC true [37, 47] [32] 0 0 (by decide))
  have Z4606 := (m.poolC true [37, 55] [16] 1 0 (by decide))
  have Z4618 := (m.poolC true [37, 62] [16] 1 0 (by decide))
  have Z4619 := (m.poolC true [37, 62] [32] 0 0 (by decide))
  have Z4675 := (m.poolC true [42, 47] [32] 0 0 (by decide))
  have Z4676 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4678 := (m.poolC true [42, 55] [16] 1 0 (by decide))
  have Z4686 := (m.poolC true [42, 61] [16] 1 0 (by decide))
  have Z4687 := (m.poolC true [42, 61] [32] 0 0 (by decide))
  have Z4690 := (m.poolC true [42, 62] [16] 1 0 (by decide))
  have Z4691 := (m.poolC true [42, 62] [32] 0 0 (by decide))
  have Z4694 := (m.poolC true [47, 55] [16] 1 0 (by decide))
  have Z4696 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4702 := (m.poolC true [47, 61] [16] 1 0 (by decide))
  have Z4703 := (m.poolC true [47, 61] [32] 0 0 (by decide))
  have Z4704 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4706 := (m.poolC true [47, 62] [16] 1 0 (by decide))
  have Z4707 := (m.poolC true [47, 62] [32] 0 0 (by decide))
  have Z4708 := (m.poolC true [47, 62] [32] 0 1 (by decide))
  have Z4718 := (m.poolC true [55, 62] [16] 1 0 (by decide))
  have Z4719 := (m.poolC true [55, 62] [32] 0 0 (by decide))
  have Z4730 := (m.poolC true [61, 62] [16] 1 0 (by decide))
  have Z4731 := (m.poolC true [61, 62] [32] 0 0 (by decide))
  have Z4732 := (m.poolC true [61, 62] [32] 0 1 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [7, 13, 26] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [7, 13, 37] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [7, 13, 42] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 55] [] 0 0 (by decide))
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
  have Z4800 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 21, 37] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [7, 21, 42] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 21, 62] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [7, 22, 37] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [7, 22, 42] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [7, 22, 47] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [7, 25, 26] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [7, 25, 35] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [7, 25, 37] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [7, 25, 42] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [7, 25, 47] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [7, 25, 62] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [7, 26, 35] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [7, 26, 37] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [7, 26, 42] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [7, 26, 47] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [7, 26, 55] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [7, 26, 61] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 26, 62] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [7, 31, 37] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [7, 31, 42] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 62] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [7, 35, 42] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 35, 62] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [7, 37, 42] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [7, 37, 47] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [7, 37, 55] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 37, 61] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 37, 62] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [7, 42, 47] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [7, 42, 55] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [7, 42, 61] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [7, 42, 62] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [7, 47, 62] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 55, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 61, 62] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 14, 25] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 14, 26] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 14, 31] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [13, 14, 35] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 14, 37] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 14, 42] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [13, 22, 35] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [13, 22, 42] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [13, 42, 61] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [14, 21, 35] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [14, 21, 42] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [14, 21, 55] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [14, 21, 61] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [14, 22, 35] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [14, 22, 42] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 47] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [14, 25, 31] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [14, 25, 35] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [14, 25, 37] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [14, 25, 42] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 47] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [14, 25, 55] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [14, 25, 61] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [14, 25, 62] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [14, 26, 35] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [14, 26, 37] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [14, 26, 42] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 47] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [14, 26, 55] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [14, 26, 61] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [14, 31, 35] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [14, 31, 37] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [14, 31, 42] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [14, 31, 61] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [14, 35, 37] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [14, 35, 42] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [14, 35, 47] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [14, 35, 55] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [14, 35, 61] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [14, 35, 62] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [14, 37, 42] [] 0 0 (by decide))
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
  have Z5312 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [21, 22, 35] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [21, 22, 42] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [21, 35, 61] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [21, 42, 61] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [22, 25, 35] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [22, 25, 42] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [22, 31, 35] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [22, 31, 42] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [22, 35, 37] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [22, 35, 42] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [22, 35, 47] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [22, 35, 61] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [22, 35, 62] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [22, 37, 42] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [22, 37, 55] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [22, 37, 61] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [22, 37, 62] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [22, 42, 47] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [22, 42, 55] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [22, 42, 61] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [22, 42, 62] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [22, 55, 62] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [25, 35, 61] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [26, 35, 61] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [26, 42, 61] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [31, 42, 61] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [31, 42, 62] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [31, 61, 62] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [35, 37, 61] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [35, 42, 61] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [35, 42, 62] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [35, 47, 61] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 61, 62] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [37, 42, 61] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [37, 42, 62] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [37, 55, 61] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [42, 55, 61] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [42, 61, 62] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5874 := (m.poolC false [3] [12, 60] 0 1 (by decide))
  have Z5935 := (m.poolC false [53] [12, 60] 1 0 (by decide))
  have Z5938 := (m.poolC false [54] [12, 60] 0 1 (by decide))
  have Z5956 := (m.poolC false [3, 5] [60] 0 1 (by decide))
  have Z5960 := (m.poolC false [3, 6] [60] 0 1 (by decide))
  have Z5968 := (m.poolC false [3, 10] [60] 0 1 (by decide))
  have Z5976 := (m.poolC false [3, 17] [60] 0 1 (by decide))
  have Z5980 := (m.poolC false [3, 18] [60] 0 1 (by decide))
  have Z5982 := (m.poolC false [3, 23] [12] 1 0 (by decide))
  have Z5984 := (m.poolC false [3, 23] [60] 0 1 (by decide))
  have Z5988 := (m.poolC false [3, 27] [60] 0 1 (by decide))
  have Z5996 := (m.poolC false [3, 34] [60] 0 1 (by decide))
  have Z6000 := (m.poolC false [3, 39] [60] 0 1 (by decide))
  have Z6008 := (m.poolC false [3, 51] [60] 0 1 (by decide))
  have Z6010 := (m.poolC false [3, 53] [12] 1 0 (by decide))
  have Z6012 := (m.poolC false [3, 53] [60] 0 1 (by decide))
  have Z6016 := (m.poolC false [3, 54] [60] 0 1 (by decide))
  have Z6024 := (m.poolC false [3, 58] [60] 0 1 (by decide))
  have Z6048 := (m.poolC false [5, 17] [60] 0 1 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6054 := (m.poolC false [5, 23] [12] 1 0 (by decide))
  have Z6056 := (m.poolC false [5, 23] [60] 0 1 (by decide))
  have Z6080 := (m.poolC false [5, 51] [60] 0 1 (by decide))
  have Z6082 := (m.poolC false [5, 53] [12] 1 0 (by decide))
  have Z6122 := (m.poolC false [6, 23] [12] 1 0 (by decide))
  have Z6123 := (m.poolC false [6, 23] [60] 0 0 (by decide))
  have Z6124 := (m.poolC false [6, 23] [60] 0 1 (by decide))
  have Z6128 := (m.poolC false [6, 27] [60] 0 1 (by decide))
  have Z6148 := (m.poolC false [6, 51] [60] 0 1 (by decide))
  have Z6150 := (m.poolC false [6, 53] [12] 1 0 (by decide))
  have Z6172 := (m.poolC false [9, 10] [60] 0 1 (by decide))
  have Z6178 := (m.poolC false [9, 17] [12] 1 0 (by decide))
  have Z6180 := (m.poolC false [9, 17] [60] 0 1 (by decide))
  have Z6184 := (m.poolC false [9, 18] [60] 0 1 (by decide))
  have Z6186 := (m.poolC false [9, 23] [12] 1 0 (by decide))
  have Z6190 := (m.poolC false [9, 27] [12] 1 0 (by decide))
  have Z6192 := (m.poolC false [9, 27] [60] 0 1 (by decide))
  have Z6194 := (m.poolC false [9, 33] [12] 1 0 (by decide))
  have Z6212 := (m.poolC false [9, 51] [60] 0 1 (by decide))
  have Z6214 := (m.poolC false [9, 53] [12] 1 0 (by decide))
  have Z6224 := (m.poolC false [9, 57] [60] 0 1 (by decide))
  have Z6240 := (m.poolC false [10, 17] [60] 0 1 (by decide))
  have Z6244 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6246 := (m.poolC false [10, 23] [12] 1 0 (by decide))
  have Z6248 := (m.poolC false [10, 23] [60] 0 1 (by decide))
  have Z6252 := (m.poolC false [10, 27] [60] 0 1 (by decide))
  have Z6260 := (m.poolC false [10, 34] [60] 0 1 (by decide))
  have Z6272 := (m.poolC false [10, 51] [60] 0 1 (by decide))
  have Z6274 := (m.poolC false [10, 53] [12] 1 0 (by decide))
  have Z6288 := (m.poolC false [10, 58] [60] 0 1 (by decide))
  have Z6352 := (m.poolC false [17, 18] [60] 0 1 (by decide))
  have Z6354 := (m.poolC false [17, 23] [12] 1 0 (by decide))
  have Z6356 := (m.poolC false [17, 23] [60] 0 1 (by decide))
  have Z6358 := (m.poolC false [17, 27] [12] 1 0 (by decide))
  have Z6360 := (m.poolC false [17, 27] [60] 0 1 (by decide))
  have Z6362 := (m.poolC false [17, 33] [12] 1 0 (by decide))
  have Z6368 := (m.poolC false [17, 34] [60] 0 1 (by decide))
  have Z6380 := (m.poolC false [17, 51] [60] 0 1 (by decide))
  have Z6382 := (m.poolC false [17, 53] [12] 1 0 (by decide))
  have Z6384 := (m.poolC false [17, 53] [60] 0 1 (by decide))
  have Z6388 := (m.poolC false [17, 54] [60] 0 1 (by decide))
  have Z6390 := (m.poolC false [17, 57] [12] 1 0 (by decide))
  have Z6392 := (m.poolC false [17, 57] [60] 0 1 (by decide))
  have Z6396 := (m.poolC false [17, 58] [60] 0 1 (by decide))
  have Z6402 := (m.poolC false [18, 23] [12] 1 0 (by decide))
  have Z6404 := (m.poolC false [18, 23] [60] 0 1 (by decide))
  have Z6408 := (m.poolC false [18, 27] [60] 0 1 (by decide))
  have Z6416 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6420 := (m.poolC false [18, 39] [60] 0 1 (by decide))
  have Z6428 := (m.poolC false [18, 51] [60] 0 1 (by decide))
  have Z6430 := (m.poolC false [18, 53] [12] 1 0 (by decide))
  have Z6432 := (m.poolC false [18, 53] [60] 0 1 (by decide))
  have Z6436 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6444 := (m.poolC false [18, 58] [60] 0 1 (by decide))
  have Z6450 := (m.poolC false [23, 27] [12] 1 0 (by decide))
  have Z6451 := (m.poolC false [23, 27] [60] 0 0 (by decide))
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
  have Z6481 := (m.poolC false [23, 57] [12] 0 0 (by decide))
  have Z6482 := (m.poolC false [23, 57] [12] 1 0 (by decide))
  have Z6484 := (m.poolC false [23, 57] [60] 0 1 (by decide))
  have Z6486 := (m.poolC false [23, 58] [12] 1 0 (by decide))
  have Z6488 := (m.poolC false [23, 58] [60] 0 1 (by decide))
  have Z6496 := (m.poolC false [27, 33] [60] 0 1 (by decide))
  have Z6500 := (m.poolC false [27, 34] [60] 0 1 (by decide))
  have Z6502 := (m.poolC false [27, 39] [12] 1 0 (by decide))
  have Z6504 := (m.poolC false [27, 39] [60] 0 1 (by decide))
  have Z6512 := (m.poolC false [27, 51] [60] 0 1 (by decide))
  have Z6514 := (m.poolC false [27, 53] [12] 1 0 (by decide))
  have Z6516 := (m.poolC false [27, 53] [60] 0 1 (by decide))
  have Z6520 := (m.poolC false [27, 54] [60] 0 1 (by decide))
  have Z6522 := (m.poolC false [27, 57] [12] 1 0 (by decide))
  have Z6524 := (m.poolC false [27, 57] [60] 0 1 (by decide))
  have Z6528 := (m.poolC false [27, 58] [60] 0 1 (by decide))
  have Z6550 := (m.poolC false [33, 53] [12] 1 0 (by decide))
  have Z6582 := (m.poolC false [34, 53] [12] 1 0 (by decide))
  have Z6596 := (m.poolC false [34, 58] [60] 0 1 (by decide))
  have Z6608 := (m.poolC false [39, 51] [60] 0 1 (by decide))
  have Z6610 := (m.poolC false [39, 53] [12] 1 0 (by decide))
  have Z6624 := (m.poolC false [39, 58] [60] 0 1 (by decide))
  have Z6654 := (m.poolC false [51, 53] [12] 1 0 (by decide))
  have Z6656 := (m.poolC false [51, 53] [60] 0 1 (by decide))
  have Z6660 := (m.poolC false [51, 54] [60] 0 1 (by decide))
  have Z6674 := (m.poolC false [53, 54] [12] 1 0 (by decide))
  have Z6678 := (m.poolC false [53, 57] [12] 1 0 (by decide))
  have Z6682 := (m.poolC false [53, 58] [12] 1 0 (by decide))
  have Z6684 := (m.poolC false [53, 58] [60] 0 1 (by decide))
  have Z6704 := (m.poolC false [57, 58] [60] 0 1 (by decide))
  have Z6719 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 6, 23] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 6, 27] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 10, 23] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 27, 57] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 53, 58] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 6, 27] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 58] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 23, 57] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 27, 57] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 53, 58] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [6, 9, 27] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [6, 10, 17] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [6, 10, 23] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [6, 17, 18] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [6, 17, 23] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [6, 17, 27] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 17, 34] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [6, 17, 39] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [6, 17, 51] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [6, 17, 57] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [6, 17, 58] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [6, 18, 23] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [6, 23, 27] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [6, 23, 57] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [6, 23, 58] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [6, 27, 39] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [6, 39, 53] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [6, 53, 58] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [9, 10, 23] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [9, 10, 34] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [9, 23, 53] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [9, 23, 57] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [9, 27, 54] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [9, 27, 58] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [9, 53, 58] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [10, 17, 18] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [10, 17, 27] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [10, 17, 33] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [10, 17, 34] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [10, 17, 39] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [10, 17, 51] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [10, 23, 27] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [10, 23, 33] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [10, 23, 57] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [10, 23, 58] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [10, 27, 54] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [10, 53, 58] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [17, 18, 57] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 58] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 23, 54] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [17, 23, 57] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 23, 58] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 27, 58] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 33, 57] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 33, 58] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 39, 54] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [17, 39, 57] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 39, 58] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [17, 51, 58] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 53, 58] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [18, 23, 57] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 23, 58] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 53, 58] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [23, 27, 53] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [23, 27, 54] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [23, 27, 57] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 27, 58] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [23, 39, 53] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [23, 39, 54] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [23, 39, 58] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [23, 51, 53] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [23, 51, 54] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [23, 51, 58] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [23, 53, 54] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [23, 53, 57] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [23, 53, 58] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [23, 54, 57] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [23, 54, 58] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [27, 33, 53] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [27, 39, 53] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [27, 39, 54] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [27, 39, 58] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [27, 51, 57] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [27, 51, 58] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [27, 53, 54] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [27, 53, 58] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [27, 57, 58] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [33, 53, 57] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 53, 58] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [34, 53, 58] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [39, 53, 58] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [51, 53, 58] [] 0 0 (by decide))
  have Z7840 := (m.poolC false [51, 57, 58] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [53, 54, 58] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [53, 57, 58] [] 0 0 (by decide))
  intro h12 h24 h44 h60 h64 h72 h76 h79 h80 h84 h103 h106 h124 h127 h128
  have u12 := posOk (f:=f) (i:=12) ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mpr h12)
  have u24 := negOk (f:=f) (i:=24) (fun eq => h24 ((cell (p:=z) (x:=23) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := posOk (f:=f) (i:=44) ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mpr h44)
  have u60 := posOk (f:=f) (i:=60) ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mpr h60)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u72 := negOk (f:=f) (i:=72) (fun eq => h72 ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u79 := negOk (f:=f) (i:=79) (fun eq => h79 ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mp eq))
  have u80 := posOk (f:=f) (i:=80) ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mpr h80)
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u103 := posOk (f:=f) (i:=103) ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mpr h103)
  have u106 := posOk (f:=f) (i:=106) ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mpr h106)
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := posOk (f:=f) (i:=128) ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mpr h128)
  have u1 := Z1
  have u65 := Z2
  have u16 := (R u80 Z777 80)
  have u20 := (R u84 Z989 84)
  have u29 := Z1466
  have u93 := Z1467
  have u39 := (R u103 Z1977 103)
  have u42 := (R u106 Z2136 106)
  have u108 := (R u44 Z2242 44)
  have u43 := (R u60 (R u44 (R u12 Z2252 12) 44) 60)
  have u48 := (R u60 (R u44 (R u12 Z2261 12) 44) 60)
  have u36 := (R u60 (R u44 (R u12 Z2262 12) 44) 60)
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have good : Claims4 f s25292 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3884,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨(R u93 Z1077 93),(R Z5097 u48 48),(R u93 Z1077 93),(R u93 Z1077 93)⟩,⟨Z1800,Z6172,Z1800,Z1800⟩,⟨Z2773,Z7844,Z2773,Z2773⟩⟩,⟨⟨(R u84 Z183 84),(R Z4238 u79 79),(R u84 Z183 84),(R u84 Z183 84)⟩,⟨(R Z1251 u72 72),(R Z5283 u79 79),(R Z1251 u72 72),(R Z1251 u72 72)⟩,⟨(R u103 Z2019 103),Z6496,(R u103 Z2019 103),(R u103 Z2019 103)⟩,(R u60 Z2959 60)⟩,⟨⟨(R u12 Z471 12),Z4538,(R u12 Z471 12),(R u12 Z471 12)⟩,⟨Z1403,(R Z5575 u43 43),Z1403,Z1403⟩,⟨(R u109 Z2316 109),Z6989,(R u109 Z2316 109),(R u109 Z2316 109)⟩,Z3320⟩,⟨⟨(R u113 (R u65 Z866 65) 113),(R Z4802 u72 72),(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨(R u93 Z1533 93),(R (R Z5742 u43 43) u127 127),(R u93 Z1533 93),(R u93 Z1533 93)⟩,⟨(R u113 Z2550 113),(R Z7509 u24 24),(R u113 Z2550 113),(R u113 Z2550 113)⟩,Z3595⟩⟩,⟨⟨⟨(R u65 Z32 65),(R Z4016 u72 72),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z1131,(R Z5153 u36 36),Z1131,Z1131⟩,⟨(R Z1866 u108 108),Z6260,(R Z1866 u108 108),(R Z1866 u108 108)⟩,Z2791⟩,⟨⟨Z265,(R Z4346 u43 43),Z265,Z265⟩,⟨Z1321,(R Z5438 u48 48),Z1321,Z1321⟩,⟨(R u103 Z2058 103),Z6624,(R u103 Z2058 103),(R u103 Z2058 103)⟩,(R Z3025 u43 43)⟩,⟨⟨Z558,(R Z4598 u43 43),Z558,Z558⟩,⟨(R u60 (R u12 Z1423 12) 60),(R Z5613 u36 36),(R u60 (R u12 Z1423 12) 60),(R u60 (R u12 Z1423 12) 60)⟩,⟨(R u109 Z2357 109),(R Z7110 u24 24),(R u109 Z2357 109),(R u109 Z2357 109)⟩,Z3385⟩,⟨⟨Z936,(R (R Z4832 u43 43) u72 72),Z936,Z936⟩,⟨(R u93 Z1581 93),(R (R Z5802 u43 43) u48 48),(R u93 Z1581 93),(R u93 Z1581 93)⟩,⟨(R u49 Z2589 49),Z7543,(R u49 Z2589 49),(R u49 Z2589 49)⟩,Z3644⟩⟩,⟨⟨⟨(R u65 Z65 65),Z4146,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z1164,(R Z5220 u79 79),Z1164,Z1164⟩,⟨Z1940,Z6392,Z1940,Z1940⟩,Z2843⟩,⟨⟨(R Z299 u72 72),Z4426,(R Z299 u72 72),(R Z299 u72 72)⟩,⟨Z1349,Z5477,Z1349,Z1349⟩,⟨(R u109 Z2128 109),Z6766,(R u109 Z2128 109),(R u109 Z2128 109)⟩,(R u60 (R u44 Z3068 44) 60)⟩,⟨⟨(R (R u12 Z586 12) u16 16),(R Z4703 u48 48),(R (R u12 Z586 12) u16 16),(R (R u12 Z586 12) u16 16)⟩,⟨(R u29 Z1483 29),(R Z5652 u127 127),(R u29 Z1483 29),(R u29 Z1483 29)⟩,⟨(R u128 (R u80 Z2481 80) 128),(R Z7235 u24 24),(R u128 (R u80 Z2481 80) 128),(R u128 (R u80 Z2481 80) 128)⟩,Z3464⟩,⟨⟨(R u84 Z1017 84),(R (R (R Z4862 u36 36) u43 43) u72 72),(R u84 Z1017 84),(R u84 Z1017 84)⟩,⟨(R u128 Z1650 128),(R (R Z5868 u48 48) u127 127),(R u128 Z1650 128),(R u128 Z1650 128)⟩,⟨(R (R Z2651 u20 20) u36 36),(R Z7652 u24 24),(R (R Z2651 u20 20) u36 36),(R (R Z2651 u20 20) u36 36)⟩,Z3771⟩⟩,⟨⟨⟨(R u1 Z104 1),(R Z4194 u79 79),(R u1 Z104 1),(R u1 Z104 1)⟩,⟨Z1192,(R (R Z5253 u48 48) u79 79),Z1192,Z1192⟩,⟨Z1971,(R Z6456 u24 24),Z1971,Z1971⟩,(R u128 Z2884 128)⟩,⟨⟨(R (R Z374 u16 16) u24 24),(R Z4491 u43 43),(R (R Z374 u16 16) u24 24),(R (R Z374 u16 16) u24 24)⟩,⟨Z1381,(R Z5527 u48 48),Z1381,Z1381⟩,⟨(R Z2236 u108 108),(R Z6905 u24 24),(R Z2236 u108 108),(R Z2236 u108 108)⟩,Z3209⟩,⟨⟨(R u80 Z711 80),(R (R Z4763 u48 48) u72 72),(R u80 Z711 80),(R u80 Z711 80)⟩,⟨(R u29 Z1501 29),(R Z5698 u48 48),(R u29 Z1501 29),(R u29 Z1501 29)⟩,⟨(R u113 Z2517 113),Z7345,(R u113 Z2517 113),(R u113 Z2517 113)⟩,Z3533⟩,⟨⟨(R u84 Z1033 84),(R Z4899 u72 72),(R u84 Z1033 84),(R u84 Z1033 84)⟩,⟨Z1750,Z6010,Z1750,Z1750⟩,⟨Z2734,Z7706,Z2734,Z2734⟩,Z3855⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R (R Z3982 u72 72) u79 79),(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z1095,(R Z5105 u36 36),Z1095,Z1095⟩,⟨Z1815,(R Z6186 u24 24),Z1815,Z1815⟩,Z2777⟩,⟨⟨(R u65 Z226 65),(R Z4248 u79 79),(R u65 Z226 65),(R u65 Z226 65)⟩,⟨(R u93 Z1281 93),(R (R Z5301 u43 43) u79 79),(R u93 Z1281 93),(R u93 Z1281 93)⟩,⟨(R u103 Z2023 103),Z6512,(R u103 Z2023 103),(R u103 Z2023 103)⟩,(R u106 Z2982 106)⟩,⟨⟨(R u106 Z495 106),(R Z4553 u36 36),(R u106 Z495 106),(R u106 Z495 106)⟩,⟨Z1407,(R (R Z5580 u48 48) u127 127),Z1407,Z1407⟩,⟨(R u109 Z2320 109),Z7054,(R u109 Z2320 109),(R u109 Z2320 109)⟩,Z3328⟩,⟨⟨Z883,(R (R Z4808 u48 48) u72 72),Z883,Z883⟩,⟨Z1553,(R Z5757 u36 36),Z1553,Z1553⟩,⟨(R u113 Z2554 113),Z7514,(R u113 Z2554 113),(R u113 Z2554 113)⟩,Z3615⟩⟩,⟨⟨⟨(R u1 Z37 1),(R (R Z4030 u48 48) u72 72),(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z1138,Z5161,Z1138,Z1138⟩,⟨(R Z1870 u108 108),Z6352,(R Z1870 u108 108),(R Z1870 u108 108)⟩,Z2809⟩,⟨⟨Z281,Z4378,Z281,Z281⟩,⟨Z1328,(R Z5448 u43 43),Z1328,Z1328⟩,⟨(R u103 Z2064 103),Z6674,(R u103 Z2064 103),(R u103 Z2064 103)⟩,(R (R Z3047 u124 124) u127 127)⟩,⟨⟨(R Z562 u76 76),(R Z4618 u127 127),(R Z562 u76 76),(R Z562 u76 76)⟩,⟨(R u60 (R u12 Z1432 12) 60),(R Z5620 u48 48),(R u60 (R u12 Z1432 12) 60),(R u60 (R u12 Z1432 12) 60)⟩,⟨(R u109 (R u106 Z2361 106) 109),Z7147,(R u109 (R u106 Z2361 106) 109),(R u109 (R u106 Z2361 106) 109)⟩,Z3397⟩,⟨⟨(R Z959 u20 20),(R Z4840 u72 72),(R Z959 u20 20),(R Z959 u20 20)⟩,⟨(R (R Z1627 u16 16) u24 24),(R Z5807 u48 48),(R (R Z1627 u16 16) u24 24),(R (R Z1627 u16 16) u24 24)⟩,⟨(R u113 Z2603 113),(R Z7567 u24 24),(R u113 Z2603 113),(R u113 Z2603 113)⟩,Z3672⟩⟩,⟨⟨⟨(R u65 Z69 65),(R Z4152 u36 36),(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R Z1169 u24 24),(R (R Z5230 u48 48) u79 79),(R Z1169 u24 24),(R Z1169 u24 24)⟩,⟨Z1947,Z6408,Z1947,Z1947⟩,(R (R Z2865 u24 24) u64 64)⟩,⟨⟨Z308,(R Z4445 u43 43),Z308,Z308⟩,⟨Z1356,(R Z5495 u43 43),Z1356,Z1356⟩,⟨(R u106 Z2179 106),(R Z6794 u24 24),(R u106 Z2179 106),(R u106 Z2179 106)⟩,(R u45 (R u29 Z3115 29) 45)⟩,⟨⟨(R u109 (R u93 Z654 93) 109),(R (R Z4708 u48 48) u127 127),(R u109 (R u93 Z654 93) 109),(R u109 (R u93 Z654 93) 109)⟩,⟨(R u93 Z1487 93),(R (R Z5666 u36 36) u43 43),(R u93 Z1487 93),(R u93 Z1487 93)⟩,⟨(R u49 Z2505 49),Z7307,(R u49 Z2505 49),(R u49 Z2505 49)⟩,Z3495⟩,⟨⟨(R u84 Z1021 84),(R (R Z4870 u43 43) u72 72),(R u84 Z1021 84),(R u84 Z1021 84)⟩,⟨(R u49 (R u1 Z1675 1) 49),Z5938,(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u84 Z2667 84),(R Z7665 u24 24),(R u84 Z2667 84),(R u84 Z2667 84)⟩,Z3794⟩⟩,⟨⟨⟨(R u65 Z118 65),(R Z4206 u79 79),(R u65 Z118 65),(R u65 Z118 65)⟩,⟨Z1198,(R Z5259 u79 79),Z1198,Z1198⟩,⟨Z1976,(R Z6464 u24 24),Z1976,Z1976⟩,(R u49 Z2902 49)⟩,⟨⟨Z406,Z4508,Z406,Z406⟩,⟨Z1385,(R Z5542 u36 36),Z1385,Z1385⟩,⟨(R Z2240 u108 108),Z6948,(R Z2240 u108 108),(R Z2240 u108 108)⟩,Z3237⟩,⟨⟨(R Z748 u16 16),(R (R Z4770 u72 72) u79 79),(R Z748 u16 16),(R Z748 u16 16)⟩,⟨(R u29 Z1505 29),(R Z5707 u127 127),(R u29 Z1505 29),(R u29 Z1505 29)⟩,⟨Z2522,Z7490,Z2522,Z2522⟩,Z3560⟩,⟨⟨(R u84 Z1037 84),(R Z5060 u79 79),(R u84 Z1037 84),(R u84 Z1037 84)⟩,⟨(R u106 Z1755 106),Z6048,(R u106 Z1755 106),(R u106 Z1755 106)⟩,⟨Z2748,Z7720,Z2748,Z2748⟩,Z3866⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R Z3998 u72 72),(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R Z1116 u24 24),Z5123,(R Z1116 u24 24),(R Z1116 u24 24)⟩,⟨Z1850,Z6212,Z1850,Z1850⟩,Z2781⟩,⟨⟨Z244,Z4316,Z244,Z244⟩,⟨(R u93 Z1293 93),(R (R (R Z5306 u48 48) u79 79) u127 127),(R u93 Z1293 93),(R u93 Z1293 93)⟩,⟨(R u103 Z2027 103),Z6522,(R u103 Z2027 103),(R u103 Z2027 103)⟩,(R u106 Z2992 106)⟩,⟨⟨(R u106 Z505 106),(R (R Z4566 u36 36) u43 43),(R u106 Z505 106),(R u106 Z505 106)⟩,⟨Z1411,(R Z5593 u48 48),Z1411,Z1411⟩,⟨(R u109 Z2324 109),Z7084,(R u109 Z2324 109),(R u109 Z2324 109)⟩,Z3339⟩,⟨⟨(R u84 Z920 84),(R (R Z4816 u36 36) u72 72),(R u84 Z920 84),(R u84 Z920 84)⟩,⟨(R u29 Z1557 29),(R (R Z5775 u36 36) u43 43),(R u29 Z1557 29),(R u29 Z1557 29)⟩,⟨(R u113 Z2558 113),Z7520,(R u113 Z2558 113),(R u113 Z2558 113)⟩,Z3619⟩⟩,⟨⟨⟨(R u1 Z41 1),(R Z4042 u72 72),(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z1143,(R (R Z5182 u43 43) u127 127),Z1143,Z1143⟩,⟨(R u109 Z1906 109),Z6360,(R u109 Z1906 109),(R u109 Z1906 109)⟩,(R u103 Z2819 103)⟩,⟨⟨Z291,(R Z4398 u43 43),Z291,Z291⟩,⟨Z1336,(R Z5464 u36 36),Z1336,Z1336⟩,⟨Z2073,Z6704,Z2073,Z2073⟩,(R Z3051 u127 127)⟩,⟨⟨(R u44 (R u12 Z569 12) 44),(R Z4678 u43 43),(R u44 (R u12 Z569 12) 44),(R u44 (R u12 Z569 12) 44)⟩,⟨(R u84 Z1450 84),(R (R Z5638 u43 43) u48 48),(R u84 Z1450 84),(R u84 Z1450 84)⟩,⟨(R u109 Z2365 109),Z7179,(R u109 Z2365 109),(R u109 Z2365 109)⟩,Z3452⟩,⟨⟨(R u84 Z968 84),(R Z4847 u72 72),(R u84 Z968 84),(R u84 Z968 84)⟩,⟨(R (R (R Z1631 u16 16) u24 24) u64 64),(R Z5816 u127 127),(R (R (R Z1631 u16 16) u24 24) u64 64),(R (R (R Z1631 u16 16) u24 24) u64 64)⟩,⟨(R u113 Z2613 113),(R Z7633 u24 24),(R u113 Z2613 113),(R u113 Z2613 113)⟩,Z3691⟩⟩,⟨⟨⟨(R u1 Z89 1),(R Z4166 u43 43),(R u1 Z89 1),(R u1 Z89 1)⟩,⟨Z1180,(R (R Z5241 u43 43) u79 79),Z1180,Z1180⟩,⟨Z1956,Z6430,Z1956,Z1956⟩,(R u128 Z2871 128)⟩,⟨⟨(R Z323 u39 39),(R Z4452 u48 48),(R Z323 u39 39),(R Z323 u39 39)⟩,⟨Z1360,(R Z5501 u48 48),Z1360,Z1360⟩,⟨(R (R u106 Z2184 106) u108 108),(R Z6818 u24 24),(R (R u106 Z2184 106) u108 108),(R (R u106 Z2184 106) u108 108)⟩,(R u109 (R u93 Z3151 93) 109)⟩,⟨⟨(R Z692 u16 16),(R Z4731 u127 127),(R Z692 u16 16),(R Z692 u16 16)⟩,⟨(R u93 Z1491 93),(R (R Z5671 u36 36) u127 127),(R u93 Z1491 93),(R u93 Z1491 93)⟩,⟨(R u113 Z2509 113),Z7311,(R u113 Z2509 113),(R u113 Z2509 113)⟩,Z3501⟩,⟨⟨(R u84 Z1025 84),(R (R Z4875 u72 72) u127 127),(R u84 Z1025 84),(R u84 Z1025 84)⟩,⟨(R u113 (R u65 Z1701 65) 113),Z5976,(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u49 Z2682 49),(R Z7678 u24 24),(R u49 Z2682 49),(R u49 Z2682 49)⟩,Z3818⟩⟩,⟨⟨⟨(R u65 Z128 65),(R (R Z4216 u36 36) u79 79),(R u65 Z128 65),(R u65 Z128 65)⟩,⟨Z1229,(R (R (R Z5271 u36 36) u43 43) u79 79),Z1229,Z1229⟩,⟨(R u103 Z2008 103),(R Z6476 u24 24),(R u103 Z2008 103),(R u103 Z2008 103)⟩,(R u113 Z2927 113)⟩,⟨⟨(R u65 Z434 65),(R Z4515 u36 36),(R u65 Z434 65),(R u65 Z434 65)⟩,⟨Z1392,(R (R Z5550 u36 36) u127 127),Z1392,Z1392⟩,⟨(R u45 Z2300 45),Z6960,(R u45 Z2300 45),(R u45 Z2300 45)⟩,(R u128 Z3310 128)⟩,⟨⟨(R u80 (R (R Z826 u76 76) u79 79) 80),(R (R (R Z4774 u36 36) u72 72) u79 79),(R u80 (R (R Z826 u76 76) u79 79) 80),(R u80 (R (R Z826 u76 76) u79 79) 80)⟩,⟨(R u29 Z1509 29),(R Z5713 u36 36),(R u29 Z1509 29),(R u29 Z1509 29)⟩,⟨(R u49 Z2526 49),Z7499,(R u49 Z2526 49),(R u49 Z2526 49)⟩,Z3566⟩,⟨⟨(R u84 Z1041 84),(R Z5064 u79 79),(R u84 Z1041 84),(R u84 Z1041 84)⟩,⟨(R (R (R Z1786 u36 36) u39 39) u43 43),Z6080,(R (R (R Z1786 u36 36) u39 39) u43 43),(R (R (R Z1786 u36 36) u39 39) u43 43)⟩,⟨Z2752,Z7730,Z2752,Z2752⟩,Z3875⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),(R (R Z4010 u36 36) u72 72),(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z1120,(R Z5138 u36 36),Z1120,Z1120⟩,⟨Z1857,Z6244,Z1857,Z1857⟩,Z2785⟩,⟨⟨Z260,(R Z4332 u36 36),Z260,Z260⟩,⟨Z1309,(R Z5425 u43 43),Z1309,Z1309⟩,⟨Z2046,Z6582,Z2046,Z2046⟩,(R u60 Z3003 60)⟩,⟨⟨(R u12 Z517 12),(R Z4584 u36 36),(R u12 Z517 12),(R u12 Z517 12)⟩,⟨(R u12 Z1416 12),(R Z5607 u127 127),(R u12 Z1416 12),(R u12 Z1416 12)⟩,⟨(R u45 Z2337 45),Z7092,(R u45 Z2337 45),(R u45 Z2337 45)⟩,Z3359⟩,⟨⟨(R u84 Z924 84),(R Z4822 u72 72),(R u84 Z924 84),(R u84 Z924 84)⟩,⟨(R u29 Z1567 29),(R (R (R Z5782 u36 36) u48 48) u127 127),(R u29 Z1567 29),(R u29 Z1567 29)⟩,⟨(R u49 Z2579 49),Z7531,(R u49 Z2579 49),(R u49 Z2579 49)⟩,Z3635⟩⟩,⟨⟨⟨(R u1 Z45 1),(R Z4123 u79 79),(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z1147,(R Z5213 u79 79),Z1147,Z1147⟩,⟨Z1924,Z6382,Z1924,Z1924⟩,(R u103 Z2832 103)⟩,⟨⟨(R Z295 u72 72),Z4406,(R Z295 u72 72),(R Z295 u72 72)⟩,⟨Z1345,(R Z5471 u36 36),Z1345,Z1345⟩,⟨(R u109 (R u106 Z2115 106) 109),Z6737,(R u109 (R u106 Z2115 106) 109),(R u109 (R u106 Z2115 106) 109)⟩,(R u60 Z3061 60)⟩,⟨⟨(R u12 Z579 12),(R (R Z4691 u43 43) u127 127),(R u12 Z579 12),(R u12 Z579 12)⟩,⟨(R u29 Z1470 29),(R Z5645 u48 48),(R u29 Z1470 29),(R u29 Z1470 29)⟩,⟨(R u109 (R u103 Z2410 103) 109),Z7207,(R u109 (R u103 Z2410 103) 109),(R u109 (R u103 Z2410 103) 109)⟩,Z3458⟩,⟨⟨Z979,(R (R Z4853 u43 43) u72 72),Z979,Z979⟩,⟨(R u128 (R u80 Z1642 80) 128),(R Z5858 u43 43),(R u128 (R u80 Z1642 80) 128),(R u128 (R u80 Z1642 80) 128)⟩,⟨(R u113 Z2617 113),(R Z7638 u24 24),(R u113 Z2617 113),(R u113 Z2617 113)⟩,Z3756⟩⟩,⟨⟨⟨(R u1 Z99 1),Z4182,(R u1 Z99 1),(R u1 Z99 1)⟩,⟨Z1186,(R (R Z5246 u79 79) u127 127),Z1186,Z1186⟩,⟨Z1966,(R Z6450 u24 24),Z1966,Z1966⟩,(R u128 Z2877 128)⟩,⟨⟨Z354,Z4470,Z354,Z354⟩,⟨Z1375,(R Z5511 u36 36),Z1375,Z1375⟩,⟨(R (R u106 Z2188 106) u108 108),Z6858,(R (R u106 Z2188 106) u108 108),(R (R u106 Z2188 106) u108 108)⟩,(R Z3181 u64 64)⟩,⟨⟨Z696,(R Z4756 u72 72),Z696,Z696⟩,⟨(R u93 Z1495 93),(R (R Z5693 u43 43) u48 48),(R u93 Z1495 93),(R u93 Z1495 93)⟩,⟨(R u113 Z2513 113),(R Z7332 u24 24),(R u113 Z2513 113),(R u113 Z2513 113)⟩,Z3524⟩,⟨⟨(R u84 Z1029 84),(R (R (R Z4893 u43 43) u72 72) u127 127),(R u84 Z1029 84),(R u84 Z1029 84)⟩,⟨(R (R Z1734 u36 36) u42 42),Z5988,(R (R Z1734 u36 36) u42 42),(R (R Z1734 u36 36) u42 42)⟩,⟨(R u113 Z2714 113),(R Z7683 u24 24),(R u113 Z2714 113),(R u113 Z2714 113)⟩,Z3827⟩⟩,⟨⟨⟨Z141,(R (R Z4231 u43 43) u79 79),Z141,Z141⟩,⟨(R u84 Z1238 84),(R (R (R Z5276 u36 36) u79 79) u127 127),(R u84 Z1238 84),(R u84 Z1238 84)⟩,⟨(R u103 Z2012 103),(R Z6482 u24 24),(R u103 Z2012 103),(R u103 Z2012 103)⟩,Z2942⟩,⟨⟨(R u65 Z452 65),(R Z4529 u43 43),(R u65 Z452 65),(R u65 Z452 65)⟩,⟨Z1396,Z5557,Z1396,Z1396⟩,⟨(R u45 Z2312 45),(R Z6979 u24 24),(R u45 Z2312 45),(R u45 Z2312 45)⟩,(R u128 (R Z3314 u127 127) 128)⟩,⟨⟨(R u49 (R u1 Z840 1) 49),(R (R Z4780 u72 72) u79 79),(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨(R u93 Z1529 93),Z5721,(R u93 Z1529 93),(R u93 Z1529 93)⟩,⟨(R u49 Z2530 49),(R Z7504 u24 24),(R u49 Z2530 49),(R u49 Z2530 49)⟩,Z3578⟩,⟨⟨(R u29 Z1057 29),Z5090,(R u29 Z1057 29),(R u29 Z1057 29)⟩,⟨(R u103 Z1796 103),(R Z6124 u24 24),(R u103 Z1796 103),(R u103 Z1796 103)⟩,⟨Z2768,Z7789,Z2768,Z2768⟩,Z3880⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z11 1),Z3885,(R u1 Z11 1),(R u1 Z11 1)⟩,⟨(R u93 Z1082 93),Z5098,(R u93 Z1082 93),(R u93 Z1082 93)⟩,⟨(R u103 Z1808 103),Z6178,(R u103 Z1808 103),(R u103 Z1808 103)⟩,⟨Z2774,Z7846,Z2774,Z2774⟩⟩,⟨⟨(R (R Z189 u72 72) u76 76),(R Z4239 u79 79),(R (R Z189 u72 72) u76 76),(R (R Z189 u72 72) u76 76)⟩,⟨Z1254,(R (R Z5284 u79 79) u127 127),Z1254,Z1254⟩,⟨(R u103 Z2020 103),Z6500,(R u103 Z2020 103),(R u103 Z2020 103)⟩,Z2964⟩,⟨⟨Z476,Z4546,Z476,Z476⟩,⟨Z1404,(R (R Z5576 u43 43) u127 127),Z1404,Z1404⟩,⟨(R u109 Z2317 109),Z7011,(R u109 Z2317 109),(R u109 Z2317 109)⟩,Z3321⟩,⟨⟨(R u113 (R u65 Z872 65) 113),(R (R Z4803 u36 36) u72 72),(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨(R u93 Z1534 93),(R Z5749 u127 127),(R u93 Z1534 93),(R u93 Z1534 93)⟩,⟨(R u113 Z2551 113),(R Z7510 u24 24),(R u113 Z2551 113),(R u113 Z2551 113)⟩,Z3596⟩⟩,⟨⟨⟨(R u65 Z34 65),(R (R Z4025 u43 43) u72 72),(R u65 Z34 65),(R u65 Z34 65)⟩,⟨Z1133,(R Z5155 u36 36),Z1133,Z1133⟩,⟨Z1867,Z6272,Z1867,Z1867⟩,Z2792⟩,⟨⟨Z267,Z4362,Z267,Z267⟩,⟨Z1322,Z5439,Z1322,Z1322⟩,⟨(R u103 Z2059 103),Z6654,(R u103 Z2059 103),(R u103 Z2059 103)⟩,Z3041⟩,⟨⟨(R (R Z559 u76 76) u79 79),(R Z4599 u43 43),(R (R Z559 u76 76) u79 79),(R (R Z559 u76 76) u79 79)⟩,⟨(R u12 Z1425 12),(R Z5615 u36 36),(R u12 Z1425 12),(R u12 Z1425 12)⟩,⟨(R u109 Z2358 109),(R Z7115 u24 24),(R u109 Z2358 109),(R u109 Z2358 109)⟩,Z3392⟩,⟨⟨Z953,(R (R Z4833 u48 48) u72 72),Z953,Z953⟩,⟨(R u93 Z1590 93),(R Z5803 u43 43),(R u93 Z1590 93),(R u93 Z1590 93)⟩,⟨(R u49 Z2590 49),Z7544,(R u49 Z2590 49),(R u49 Z2590 49)⟩,Z3649⟩⟩,⟨⟨⟨(R u65 Z66 65),Z4147,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z1165,(R (R Z5221 u79 79) u127 127),Z1165,Z1165⟩,⟨Z1943,Z6396,Z1943,Z1943⟩,Z2846⟩,⟨⟨Z300,Z4427,Z300,Z300⟩,⟨Z1353,Z5479,Z1353,Z1353⟩,⟨(R u106 Z2170 106),(R Z6767 u24 24),(R u106 Z2170 106),(R u106 Z2170 106)⟩,(R u60 (R u44 Z3072 44) 60)⟩,⟨⟨Z618,(R Z4704 u48 48),Z618,Z618⟩,⟨(R u93 Z1484 93),(R Z5653 u36 36),(R u93 Z1484 93),(R u93 Z1484 93)⟩,⟨(R u49 Z2490 49),Z7244,(R u49 Z2490 49),(R u49 Z2490 49)⟩,Z3465⟩,⟨⟨(R u84 Z1018 84),(R (R (R Z4863 u36 36) u48 48) u72 72),(R u84 Z1018 84),(R u84 Z1018 84)⟩,⟨(R u128 (R u80 Z1651 80) 128),(R Z5871 u127 127),(R u128 (R u80 Z1651 80) 128),(R u128 (R u80 Z1651 80) 128)⟩,⟨Z2660,(R Z7661 u24 24),Z2660,Z2660⟩,Z3773⟩⟩,⟨⟨⟨(R u65 Z115 65),(R Z4198 u79 79),(R u65 Z115 65),(R u65 Z115 65)⟩,⟨Z1195,(R Z5254 u79 79),Z1195,Z1195⟩,⟨Z1972,(R Z6458 u24 24),Z1972,Z1972⟩,(R u128 Z2886 128)⟩,⟨⟨(R (R Z377 u16 16) u24 24),(R Z4492 u43 43),(R (R Z377 u16 16) u24 24),(R (R Z377 u16 16) u24 24)⟩,⟨Z1382,(R Z5532 u36 36),Z1382,Z1382⟩,⟨(R Z2237 u108 108),Z6912,(R Z2237 u108 108),(R Z2237 u108 108)⟩,(R Z3233 u64 64)⟩,⟨⟨Z722,(R Z4764 u72 72),Z722,Z722⟩,⟨(R u29 Z1502 29),(R Z5700 u48 48),(R u29 Z1502 29),(R u29 Z1502 29)⟩,⟨(R u113 Z2518 113),Z7349,(R u113 Z2518 113),(R u113 Z2518 113)⟩,Z3536⟩,⟨⟨(R u84 Z1034 84),(R (R Z4900 u72 72) u127 127),(R u84 Z1034 84),(R u84 Z1034 84)⟩,⟨Z1751,Z6012,Z1751,Z1751⟩,⟨Z2742,Z7707,Z2742,Z2742⟩,Z3858⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R (R Z3983 u72 72) u79 79),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z1102,(R Z5109 u43 43),Z1102,Z1102⟩,⟨Z1845,Z6190,Z1845,Z1845⟩,Z2778⟩,⟨⟨(R u65 Z232 65),(R (R Z4250 u79 79) u127 127),(R u65 Z232 65),(R u65 Z232 65)⟩,⟨(R u93 Z1286 93),(R (R (R Z5302 u43 43) u79 79) u127 127),(R u93 Z1286 93),(R u93 Z1286 93)⟩,⟨(R u103 Z2024 103),Z6514,(R u103 Z2024 103),(R u103 Z2024 103)⟩,(R u106 Z2989 106)⟩,⟨⟨Z502,(R Z4554 u36 36),Z502,Z502⟩,⟨Z1408,(R Z5583 u127 127),Z1408,Z1408⟩,⟨(R u109 Z2321 109),(R Z7056 u24 24),(R u109 Z2321 109),(R u109 Z2321 109)⟩,Z3333⟩,⟨⟨(R Z905 u20 20),(R Z4809 u72 72),(R Z905 u20 20),(R Z905 u20 20)⟩,⟨(R u29 Z1554 29),(R Z5759 u36 36),(R u29 Z1554 29),(R u29 Z1554 29)⟩,⟨(R u113 Z2555 113),Z7516,(R u113 Z2555 113),(R u113 Z2555 113)⟩,Z3616⟩⟩,⟨⟨⟨(R u1 Z38 1),(R (R Z4031 u48 48) u72 72),(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z1139,(R Z5164 u127 127),Z1139,Z1139⟩,⟨Z1871,(R Z6354 u24 24),Z1871,Z1871⟩,(R Z2810 u39 39)⟩,⟨⟨Z282,(R Z4382 u36 36),Z282,Z282⟩,⟨Z1329,(R Z5449 u48 48),Z1329,Z1329⟩,⟨Z2067,Z6678,Z2067,Z2067⟩,(R (R Z3048 u124 124) u127 127)⟩,⟨⟨(R (R Z563 u76 76) u79 79),(R Z4619 u127 127),(R (R Z563 u76 76) u79 79),(R (R Z563 u76 76) u79 79)⟩,⟨Z1440,Z5621,Z1440,Z1440⟩,⟨(R u109 (R u106 Z2362 106) 109),Z7165,(R u109 (R u106 Z2362 106) 109),(R u109 (R u106 Z2362 106) 109)⟩,Z3432⟩,⟨⟨(R Z960 u20 20),(R (R Z4843 u43 43) u72 72),(R Z960 u20 20),(R Z960 u20 20)⟩,⟨(R (R Z1628 u24 24) u64 64),(R (R Z5810 u48 48) u127 127),(R (R Z1628 u24 24) u64 64),(R (R Z1628 u24 24) u64 64)⟩,⟨(R u113 Z2604 113),(R Z7575 u24 24),(R u113 Z2604 113),(R u113 Z2604 113)⟩,Z3675⟩⟩,⟨⟨⟨(R u65 Z70 65),Z4155,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R Z1170 u24 24),(R Z5236 u79 79),(R Z1170 u24 24),(R Z1170 u24 24)⟩,⟨Z1948,Z6416,Z1948,Z1948⟩,(R (R Z2866 u24 24) u64 64)⟩,⟨⟨Z314,(R Z4446 u43 43),Z314,Z314⟩,⟨Z1357,(R Z5497 u43 43),Z1357,Z1357⟩,⟨(R u106 Z2180 106),Z6798,(R u106 Z2180 106),(R u106 Z2180 106)⟩,(R u45 (R u29 Z3121 29) 45)⟩,⟨⟨(R u109 (R u93 Z663 93) 109),(R Z4718 u127 127),(R u109 (R u93 Z663 93) 109),(R u109 (R u93 Z663 93) 109)⟩,⟨(R u93 Z1488 93),(R (R Z5667 u36 36) u48 48),(R u93 Z1488 93),(R u93 Z1488 93)⟩,⟨(R u113 Z2506 113),(R Z7308 u24 24),(R u113 Z2506 113),(R u113 Z2506 113)⟩,Z3496⟩,⟨⟨(R u84 Z1022 84),(R (R Z4871 u48 48) u72 72),(R u84 Z1022 84),(R u84 Z1022 84)⟩,⟨(R u49 (R u1 Z1678 1) 49),Z5956,(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u84 Z2670 84),(R Z7673 u24 24),(R u84 Z2670 84),(R u84 Z2670 84)⟩,Z3795⟩⟩,⟨⟨⟨(R u65 Z125 65),(R Z4210 u79 79),(R u65 Z125 65),(R u65 Z125 65)⟩,⟨Z1199,(R (R Z5262 u43 43) u79 79),Z1199,Z1199⟩,⟨(R u103 Z2004 103),(R Z6470 u24 24),(R u103 Z2004 103),(R u103 Z2004 103)⟩,(R u49 Z2907 49)⟩,⟨⟨(R u1 Z408 1),(R Z4510 u127 127),(R u1 Z408 1),(R u1 Z408 1)⟩,⟨Z1388,(R (R Z5545 u36 36) u43 43),Z1388,Z1388⟩,⟨Z2241,Z6950,Z2241,Z2241⟩,(R u128 Z3304 128)⟩,⟨⟨(R u80 Z819 80),(R (R Z4771 u72 72) u79 79),(R u80 Z819 80),(R u80 Z819 80)⟩,⟨(R u29 Z1506 29),(R Z5708 u36 36),(R u29 Z1506 29),(R u29 Z1506 29)⟩,⟨(R u49 Z2523 49),Z7493,(R u49 Z2523 49),(R u49 Z2523 49)⟩,Z3561⟩,⟨⟨(R u84 Z1038 84),(R Z5061 u79 79),(R u84 Z1038 84),(R u84 Z1038 84)⟩,⟨(R u106 Z1756 106),Z6052,(R u106 Z1756 106),(R u106 Z1756 106)⟩,⟨Z2749,Z7721,Z2749,Z2749⟩,Z3868⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R Z4002 u72 72),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R Z1117 u24 24),(R Z5126 u127 127),(R Z1117 u24 24),(R Z1117 u24 24)⟩,⟨Z1851,Z6214,Z1851,Z1851⟩,Z2782⟩,⟨⟨Z247,Z4318,Z247,Z247⟩,⟨(R u93 Z1299 93),(R Z5308 u79 79),(R u93 Z1299 93),(R u93 Z1299 93)⟩,⟨(R u103 Z2028 103),Z6524,(R u103 Z2028 103),(R u103 Z2028 103)⟩,(R Z2994 u124 124)⟩,⟨⟨(R Z506 u76 76),(R (R Z4571 u36 36) u48 48),(R Z506 u76 76),(R Z506 u76 76)⟩,⟨Z1412,(R Z5598 u36 36),Z1412,Z1412⟩,⟨(R u109 Z2325 109),Z7086,(R u109 Z2325 109),(R u109 Z2325 109)⟩,Z3351⟩,⟨⟨(R u84 Z921 84),(R Z4817 u72 72),(R u84 Z921 84),(R u84 Z921 84)⟩,⟨(R u29 Z1564 29),(R (R Z5777 u36 36) u43 43),(R u29 Z1564 29),(R u29 Z1564 29)⟩,⟨Z2575,Z7523,Z2575,Z2575⟩,Z3620⟩⟩,⟨⟨⟨(R u1 Z42 1),(R (R Z4046 u72 72) u127 127),(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z1144,(R Z5189 u127 127),Z1144,Z1144⟩,⟨(R u109 (R u103 Z1911 103) 109),Z6362,(R u109 (R u103 Z1911 103) 109),(R u109 (R u103 Z1911 103) 109)⟩,Z2820⟩,⟨⟨Z292,(R Z4399 u43 43),Z292,Z292⟩,⟨Z1341,(R (R Z5467 u36 36) u43 43),Z1341,Z1341⟩,⟨(R Z2082 u72 72),(R Z6719 u24 24),(R Z2082 u72 72),(R Z2082 u72 72)⟩,(R u60 Z3054 60)⟩,⟨⟨(R u12 Z573 12),(R Z4686 u43 43),(R u12 Z573 12),(R u12 Z573 12)⟩,⟨(R (R Z1462 u76 76) u124 124),(R Z5639 u43 43),(R (R Z1462 u76 76) u124 124),(R (R Z1462 u76 76) u124 124)⟩,⟨Z2382,(R Z7203 u24 24),Z2382,Z2382⟩,Z3454⟩,⟨⟨(R u84 Z969 84),(R (R Z4848 u72 72) u127 127),(R u84 Z969 84),(R u84 Z969 84)⟩,⟨(R (R (R Z1632 u16 16) u24 24) u64 64),(R (R Z5853 u43 43) u48 48),(R (R (R Z1632 u16 16) u24 24) u64 64),(R (R (R Z1632 u16 16) u24 24) u64 64)⟩,⟨(R u113 Z2614 113),(R Z7634 u24 24),(R u113 Z2614 113),(R u113 Z2614 113)⟩,Z3703⟩⟩,⟨⟨⟨(R u1 Z90 1),(R Z4167 u43 43),(R u1 Z90 1),(R u1 Z90 1)⟩,⟨Z1181,(R (R Z5242 u48 48) u79 79),Z1181,Z1181⟩,⟨Z1957,Z6432,Z1957,Z1957⟩,Z2873⟩,⟨⟨(R u103 Z342 103),Z4462,(R u103 Z342 103),(R u103 Z342 103)⟩,⟨Z1368,(R (R Z5502 u48 48) u127 127),Z1368,Z1368⟩,⟨(R (R u106 Z2185 106) u108 108),(R Z6821 u24 24),(R (R u106 Z2185 106) u108 108),(R (R u106 Z2185 106) u108 108)⟩,Z3158⟩,⟨⟨(R Z693 u16 16),(R Z4732 u127 127),(R Z693 u16 16),(R Z693 u16 16)⟩,⟨(R u93 Z1492 93),(R Z5674 u43 43),(R u93 Z1492 93),(R u93 Z1492 93)⟩,⟨(R u113 Z2510 113),Z7312,(R u113 Z2510 113),(R u113 Z2510 113)⟩,Z3503⟩,⟨⟨(R u84 Z1026 84),(R (R (R Z4889 u43 43) u48 48) u72 72),(R u84 Z1026 84),(R u84 Z1026 84)⟩,⟨(R u113 (R u65 Z1704 65) 113),Z5980,(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u49 Z2694 49),(R Z7679 u24 24),(R u49 Z2694 49),(R u49 Z2694 49)⟩,Z3821⟩⟩,⟨⟨⟨(R u65 Z129 65),(R Z4218 u79 79),(R u65 Z129 65),(R u65 Z129 65)⟩,⟨Z1231,(R (R (R Z5272 u36 36) u48 48) u79 79),Z1231,Z1231⟩,⟨(R u103 Z2009 103),(R Z6478 u24 24),(R u103 Z2009 103),(R u103 Z2009 103)⟩,(R u113 Z2928 113)⟩,⟨⟨(R u65 Z440 65),(R Z4516 u36 36),(R u65 Z440 65),(R u65 Z440 65)⟩,⟨Z1393,(R Z5553 u43 43),Z1393,Z1393⟩,⟨(R u45 Z2301 45),(R Z6971 u24 24),(R u45 Z2301 45),(R u45 Z2301 45)⟩,(R u128 (R (R Z3311 u124 124) u127 127) 128)⟩,⟨⟨(R u80 (R (R Z827 u72 72) u79 79) 80),(R (R Z4775 u72 72) u79 79),(R u80 (R (R Z827 u72 72) u79 79) 80),(R u80 (R (R Z827 u72 72) u79 79) 80)⟩,⟨(R u29 Z1510 29),(R Z5715 u36 36),(R u29 Z1510 29),(R u29 Z1510 29)⟩,⟨(R u49 Z2527 49),(R Z7501 u24 24),(R u49 Z2527 49),(R u49 Z2527 49)⟩,Z3572⟩,⟨⟨Z1042,(R (R Z5067 u43 43) u79 79),Z1042,Z1042⟩,⟨(R (R (R Z1787 u36 36) u39 39) u43 43),Z6082,(R (R (R Z1787 u36 36) u39 39) u43 43),(R (R (R Z1787 u36 36) u39 39) u43 43)⟩,⟨Z2754,Z7733,Z2754,Z2754⟩,Z3877⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),(R (R Z4011 u36 36) u72 72),(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R Z1121 u24 24),(R Z5148 u36 36),(R Z1121 u24 24),(R Z1121 u24 24)⟩,⟨Z1860,(R Z6246 u24 24),Z1860,Z1860⟩,Z2786⟩,⟨⟨Z261,Z4334,Z261,Z261⟩,⟨Z1310,(R Z5426 u48 48),Z1310,Z1310⟩,⟨(R (R (R Z2051 u36 36) u39 39) u48 48),Z6596,(R (R (R Z2051 u36 36) u39 39) u48 48),(R (R (R Z2051 u36 36) u39 39) u48 48)⟩,(R u60 Z3004 60)⟩,⟨⟨(R u12 Z518 12),(R (R Z4586 u36 36) u127 127),(R u12 Z518 12),(R u12 Z518 12)⟩,⟨(R u60 Z1417 60),(R Z5608 u36 36),(R u60 Z1417 60),(R u60 Z1417 60)⟩,⟨(R u45 Z2338 45),Z7093,(R u45 Z2338 45),(R u45 Z2338 45)⟩,Z3372⟩,⟨⟨Z926,(R Z4826 u72 72),Z926,Z926⟩,⟨(R u29 Z1568 29),(R Z5784 u36 36),(R u29 Z1568 29),(R u29 Z1568 29)⟩,⟨(R u49 Z2586 49),Z7533,(R u49 Z2586 49),(R u49 Z2586 49)⟩,Z3639⟩⟩,⟨⟨⟨(R u65 Z62 65),(R Z4124 u79 79),(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z1148,(R (R Z5216 u43 43) u79 79),Z1148,Z1148⟩,⟨Z1927,Z6384,Z1927,Z1927⟩,(R Z2835 u127 127)⟩,⟨⟨(R Z296 u72 72),Z4414,(R Z296 u72 72),(R Z296 u72 72)⟩,⟨Z1346,(R (R Z5472 u36 36) u127 127),Z1346,Z1346⟩,⟨(R u109 (R u106 Z2116 106) 109),Z6748,(R u109 (R u106 Z2116 106) 109),(R u109 (R u106 Z2116 106) 109)⟩,(R u60 (R u44 Z3062 44) 60)⟩,⟨⟨(R u44 (R u12 Z580 12) 44),(R Z4694 u48 48),(R u44 (R u12 Z580 12) 44),(R u44 (R u12 Z580 12) 44)⟩,⟨(R u29 Z1473 29),(R (R Z5646 u48 48) u127 127),(R u29 Z1473 29),(R u29 Z1473 29)⟩,⟨(R u109 (R u103 Z2419 103) 109),Z7209,(R u109 (R u103 Z2419 103) 109),(R u109 (R u103 Z2419 103) 109)⟩,Z3460⟩,⟨⟨Z980,(R Z4855 u72 72),Z980,Z980⟩,⟨(R u80 Z1646 80),(R (R Z5859 u43 43) u127 127),(R u80 Z1646 80),(R u80 Z1646 80)⟩,⟨Z2626,(R Z7639 u24 24),Z2626,Z2626⟩,Z3763⟩⟩,⟨⟨⟨(R u1 Z100 1),(R Z4186 u127 127),(R u1 Z100 1),(R u1 Z100 1)⟩,⟨Z1187,(R (R Z5248 u36 36) u79 79),Z1187,Z1187⟩,⟨Z1967,(R Z6451 u24 24),Z1967,Z1967⟩,Z2878⟩,⟨⟨Z357,(R Z4474 u36 36),Z357,Z357⟩,⟨Z1376,(R Z5515 u43 43),Z1376,Z1376⟩,⟨Z2230,Z6876,Z2230,Z2230⟩,(R Z3182 u64 64)⟩,⟨⟨(R u80 Z708 80),(R (R Z4758 u36 36) u72 72),(R u80 Z708 80),(R u80 Z708 80)⟩,⟨(R u93 Z1496 93),(R Z5694 u43 43),(R u93 Z1496 93),(R u93 Z1496 93)⟩,⟨(R u113 Z2514 113),(R Z7333 u24 24),(R u113 Z2514 113),(R u113 Z2514 113)⟩,Z3527⟩,⟨⟨(R u84 Z1030 84),(R (R Z4894 u48 48) u72 72),(R u84 Z1030 84),(R u84 Z1030 84)⟩,⟨(R Z1735 u36 36),Z5996,(R Z1735 u36 36),(R Z1735 u36 36)⟩,⟨(R u113 Z2719 113),Z7689,(R u113 Z2719 113),(R u113 Z2719 113)⟩,Z3829⟩⟩,⟨⟨⟨(R u12 Z152 12),(R (R Z4234 u48 48) u79 79),(R u12 Z152 12),(R u12 Z152 12)⟩,⟨(R u84 Z1240 84),(R (R Z5279 u43 43) u79 79),(R u84 Z1240 84),(R u84 Z1240 84)⟩,⟨(R u103 Z2013 103),(R Z6484 u24 24),(R u103 Z2013 103),(R u103 Z2013 103)⟩,Z2946⟩,⟨⟨Z455,(R Z4530 u43 43),Z455,Z455⟩,⟨Z1400,(R Z5558 u127 127),Z1400,Z1400⟩,⟨(R u109 Z2313 109),Z6982,(R u109 Z2313 109),(R u109 Z2313 109)⟩,(R u128 (R (R Z3315 u124 124) u127 127) 128)⟩,⟨⟨(R u49 (R u1 Z846 1) 49),(R (R Z4782 u72 72) u79 79),(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨(R u93 Z1530 93),(R Z5724 u127 127),(R u93 Z1530 93),(R u93 Z1530 93)⟩,⟨(R u49 Z2531 49),(R Z7506 u24 24),(R u49 Z2531 49),(R u49 Z2531 49)⟩,Z3589⟩,⟨⟨Z1065,Z5091,Z1065,Z1065⟩,⟨(R u103 Z1797 103),Z6128,(R u103 Z1797 103),(R u103 Z1797 103)⟩,⟨Z2769,Z7810,Z2769,Z2769⟩,Z3881⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z18 1),Z3886,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R u93 Z1083 93),Z5100,(R u93 Z1083 93),(R u93 Z1083 93)⟩,⟨(R u103 Z1809 103),Z6180,(R u103 Z1809 103),(R u103 Z1809 103)⟩,Z2775⟩,⟨⟨(R u1 Z195 1),(R Z4246 u79 79),(R u1 Z195 1),(R u1 Z195 1)⟩,⟨(R u29 Z1255 29),(R (R (R Z5298 u43 43) u48 48) u79 79),(R u29 Z1255 29),(R u29 Z1255 29)⟩,⟨(R u103 Z2021 103),Z6502,(R u103 Z2021 103),(R u103 Z2021 103)⟩,(R u106 Z2978 106)⟩,⟨⟨Z491,(R Z4550 u127 127),Z491,Z491⟩,⟨Z1405,(R Z5577 u48 48),Z1405,Z1405⟩,⟨(R u109 Z2318 109),Z7029,(R u109 Z2318 109),(R u109 Z2318 109)⟩,Z3325⟩,⟨⟨(R u113 (R u65 Z875 65) 113),(R Z4804 u72 72),(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨(R u93 Z1535 93),(R Z5752 u127 127),(R u93 Z1535 93),(R u93 Z1535 93)⟩,⟨(R u113 Z2552 113),Z7512,(R u113 Z2552 113),(R u113 Z2552 113)⟩,Z3613⟩⟩,⟨⟨⟨Z35,(R (R Z4026 u43 43) u72 72),Z35,Z35⟩,⟨Z1134,(R (R Z5156 u36 36) u127 127),Z1134,Z1134⟩,⟨(R Z1868 u108 108),Z6274,(R Z1868 u108 108),(R Z1868 u108 108)⟩,Z2796⟩,⟨⟨Z269,(R Z4366 u127 127),Z269,Z269⟩,⟨Z1323,Z5441,Z1323,Z1323⟩,⟨(R u103 Z2061 103),Z6656,(R u103 Z2061 103),(R u103 Z2061 103)⟩,Z3045⟩,⟨⟨(R (R Z560 u76 76) u79 79),(R Z4603 u48 48),(R (R Z560 u76 76) u79 79),(R (R Z560 u76 76) u79 79)⟩,⟨(R u60 Z1426 60),(R (R Z5616 u36 36) u127 127),(R u60 Z1426 60),(R u60 Z1426 60)⟩,⟨(R u109 Z2359 109),(R Z7116 u24 24),(R u109 Z2359 109),(R u109 Z2359 109)⟩,Z3393⟩,⟨⟨(R Z957 u20 20),(R (R Z4837 u72 72) u127 127),(R Z957 u20 20),(R Z957 u20 20)⟩,⟨(R (R Z1604 u79 79) u127 127),(R Z5805 u43 43),(R (R Z1604 u79 79) u127 127),(R (R Z1604 u79 79) u127 127)⟩,⟨(R u49 Z2591 49),Z7555,(R u49 Z2591 49),(R u49 Z2591 49)⟩,Z3651⟩⟩,⟨⟨⟨(R u65 Z67 65),(R Z4150 u36 36),(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z1166,(R (R Z5225 u36 36) u79 79),Z1166,Z1166⟩,⟨Z1945,(R Z6402 u24 24),Z1945,Z1945⟩,Z2852⟩,⟨⟨Z302,(R Z4429 u36 36),Z302,Z302⟩,⟨Z1354,(R Z5480 u127 127),Z1354,Z1354⟩,⟨(R u106 Z2171 106),Z6768,(R u106 Z2171 106),(R u106 Z2171 106)⟩,(R (R u60 Z3074 60) u64 64)⟩,⟨⟨(R u45 (R u29 Z628 29) 45),(R (R Z4706 u48 48) u127 127),(R u45 (R u29 Z628 29) 45),(R u45 (R u29 Z628 29) 45)⟩,⟨(R u93 Z1485 93),(R Z5657 u43 43),(R u93 Z1485 93),(R u93 Z1485 93)⟩,⟨(R u49 Z2494 49),Z7246,(R u49 Z2494 49),(R u49 Z2494 49)⟩,Z3488⟩,⟨⟨(R u84 Z1019 84),(R (R Z4866 u36 36) u72 72),(R u84 Z1019 84),(R u84 Z1019 84)⟩,⟨(R u128 (R u80 Z1652 80) 128),Z5874,(R u128 (R u80 Z1652 80) 128),(R u128 (R u80 Z1652 80) 128)⟩,⟨(R u84 Z2661 84),(R Z7662 u24 24),(R u84 Z2661 84),(R u84 Z2661 84)⟩,Z3774⟩⟩,⟨⟨⟨(R u65 Z116 65),(R Z4202 u79 79),(R u65 Z116 65),(R u65 Z116 65)⟩,⟨Z1196,(R Z5256 u79 79),Z1196,Z1196⟩,⟨Z1974,(R Z6460 u24 24),Z1974,Z1974⟩,Z2889⟩,⟨⟨(R (R Z378 u16 16) u24 24),(R Z4496 u48 48),(R (R Z378 u16 16) u24 24),(R (R Z378 u16 16) u24 24)⟩,⟨Z1383,(R Z5536 u43 43),Z1383,Z1383⟩,⟨(R Z2238 u108 108),Z6946,(R Z2238 u108 108),(R Z2238 u108 108)⟩,(R Z3234 u64 64)⟩,⟨⟨(R Z745 u16 16),(R (R Z4767 u72 72) u127 127),(R Z745 u16 16),(R Z745 u16 16)⟩,⟨(R u29 Z1503 29),(R (R Z5701 u48 48) u127 127),(R u29 Z1503 29),(R u29 Z1503 29)⟩,⟨(R u113 Z2519 113),Z7390,(R u113 Z2519 113),(R u113 Z2519 113)⟩,Z3540⟩,⟨⟨(R u84 Z1035 84),(R (R Z4903 u72 72) u127 127),(R u84 Z1035 84),(R u84 Z1035 84)⟩,⟨(R u106 Z1752 106),Z6016,(R u106 Z1752 106),(R u106 Z1752 106)⟩,⟨Z2743,Z7708,Z2743,Z2743⟩,Z3860⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R Z3990 u72 72),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z1105,(R Z5110 u48 48),Z1105,Z1105⟩,⟨Z1847,Z6192,Z1847,Z1847⟩,Z2779⟩,⟨⟨(R u65 Z233 65),(R (R Z4251 u79 79) u127 127),(R u65 Z233 65),(R u65 Z233 65)⟩,⟨(R u93 Z1287 93),(R (R Z5303 u48 48) u79 79),(R u93 Z1287 93),(R u93 Z1287 93)⟩,⟨(R u103 Z2025 103),Z6516,(R u103 Z2025 103),(R u103 Z2025 103)⟩,Z2990⟩,⟨⟨(R u106 Z503 106),(R Z4555 u36 36),(R u106 Z503 106),(R u106 Z503 106)⟩,⟨Z1409,Z5587,Z1409,Z1409⟩,⟨(R u109 Z2322 109),Z7082,(R u109 Z2322 109),(R u109 Z2322 109)⟩,Z3335⟩,⟨⟨(R Z906 u20 20),(R Z4811 u72 72),(R Z906 u20 20),(R Z906 u20 20)⟩,⟨(R u29 Z1555 29),(R (R Z5760 u36 36) u127 127),(R u29 Z1555 29),(R u29 Z1555 29)⟩,⟨(R u113 Z2556 113),Z7517,(R u113 Z2556 113),(R u113 Z2556 113)⟩,Z3617⟩⟩,⟨⟨⟨(R u1 Z39 1),(R (R Z4032 u48 48) u72 72),(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z1140,(R Z5179 u43 43),Z1140,Z1140⟩,⟨(R u109 (R u103 Z1899 103) 109),(R Z6356 u24 24),(R u109 (R u103 Z1899 103) 109),(R u109 (R u103 Z1899 103) 109)⟩,(R u103 Z2816 103)⟩,⟨⟨Z283,Z4386,Z283,Z283⟩,⟨Z1330,(R Z5454 u36 36),Z1330,Z1330⟩,⟨Z2068,Z6682,Z2068,Z2068⟩,(R Z3049 u124 124)⟩,⟨⟨(R u12 Z567 12),(R (R Z4675 u43 43) u48 48),(R u12 Z567 12),(R u12 Z567 12)⟩,⟨(R u84 Z1441 84),Z5623,(R u84 Z1441 84),(R u84 Z1441 84)⟩,⟨(R u109 Z2363 109),(R Z7176 u24 24),(R u109 Z2363 109),(R u109 Z2363 109)⟩,Z3434⟩,⟨⟨Z962,(R (R Z4844 u48 48) u72 72),Z962,Z962⟩,⟨(R (R Z1629 u16 16) u64 64),Z5812,(R (R Z1629 u16 16) u64 64),(R (R Z1629 u16 16) u64 64)⟩,⟨(R u113 Z2605 113),(R Z7576 u24 24),(R u113 Z2605 113),(R u113 Z2605 113)⟩,Z3677⟩⟩,⟨⟨⟨(R u65 Z71 65),Z4156,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R Z1172 u24 24),(R (R Z5237 u36 36) u79 79),(R Z1172 u24 24),(R Z1172 u24 24)⟩,⟨Z1949,Z6420,Z1949,Z1949⟩,Z2867⟩,⟨⟨Z317,(R Z4450 u48 48),Z317,Z317⟩,⟨Z1358,(R (R Z5498 u43 43) u127 127),Z1358,Z1358⟩,⟨(R u106 Z2182 106),Z6807,(R u106 Z2182 106),(R u106 Z2182 106)⟩,(R u109 (R u93 Z3141 93) 109)⟩,⟨⟨(R u109 (R u93 Z664 93) 109),(R Z4719 u127 127),(R u109 (R u93 Z664 93) 109),(R u109 (R u93 Z664 93) 109)⟩,⟨(R u93 Z1489 93),(R Z5668 u36 36),(R u93 Z1489 93),(R u93 Z1489 93)⟩,⟨(R u113 Z2507 113),Z7309,(R u113 Z2507 113),(R u113 Z2507 113)⟩,Z3498⟩,⟨⟨(R u84 Z1023 84),(R Z4872 u72 72),(R u84 Z1023 84),(R u84 Z1023 84)⟩,⟨(R u49 (R u1 Z1679 1) 49),Z5960,(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u84 Z2673 84),(R Z7674 u24 24),(R u84 Z2673 84),(R u84 Z2673 84)⟩,Z3799⟩⟩,⟨⟨⟨(R u65 Z126 65),(R Z4211 u79 79),(R u65 Z126 65),(R u65 Z126 65)⟩,⟨Z1200,(R Z5266 u79 79),Z1200,Z1200⟩,⟨(R u103 Z2006 103),(R Z6472 u24 24),(R u103 Z2006 103),(R u103 Z2006 103)⟩,(R u49 Z2908 49)⟩,⟨⟨(R u1 Z415 1),(R Z4511 u127 127),(R u1 Z415 1),(R u1 Z415 1)⟩,⟨Z1389,(R (R Z5546 u36 36) u48 48),Z1389,Z1389⟩,⟨(R u45 Z2297 45),Z6953,(R u45 Z2297 45),(R u45 Z2297 45)⟩,(R u128 Z3305 128)⟩,⟨⟨(R u80 (R (R (R Z824 u72 72) u76 76) u79 79) 80),(R (R Z4772 u72 72) u79 79),(R u80 (R (R (R Z824 u72 72) u76 76) u79 79) 80),(R u80 (R (R (R Z824 u72 72) u76 76) u79 79) 80)⟩,⟨(R u29 Z1507 29),(R (R Z5711 u36 36) u43 43),(R u29 Z1507 29),(R u29 Z1507 29)⟩,⟨(R u49 Z2524 49),Z7495,(R u49 Z2524 49),(R u49 Z2524 49)⟩,Z3563⟩,⟨⟨(R u84 Z1039 84),(R Z5062 u79 79),(R u84 Z1039 84),(R u84 Z1039 84)⟩,⟨Z1761,(R Z6054 u24 24),Z1761,Z1761⟩,⟨Z2750,Z7723,Z2750,Z2750⟩,Z3873⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R Z4006 u72 72),(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R Z1118 u24 24),(R Z5128 u36 36),(R Z1118 u24 24),(R Z1118 u24 24)⟩,⟨Z1854,Z6224,Z1854,Z1854⟩,Z2783⟩,⟨⟨Z249,Z4326,Z249,Z249⟩,⟨Z1304,(R (R Z5312 u79 79) u127 127),Z1304,Z1304⟩,⟨(R u103 Z2029 103),Z6528,(R u103 Z2029 103),(R u103 Z2029 103)⟩,Z2999⟩,⟨⟨Z512,(R Z4575 u36 36),Z512,Z512⟩,⟨Z1413,(R Z5602 u43 43),Z1413,Z1413⟩,⟨(R u109 Z2326 109),Z7087,(R u109 Z2326 109),(R u109 Z2326 109)⟩,Z3352⟩,⟨⟨(R u84 Z922 84),(R (R Z4820 u43 43) u72 72),(R u84 Z922 84),(R u84 Z922 84)⟩,⟨(R u29 Z1565 29),(R (R (R Z5778 u36 36) u43 43) u127 127),(R u29 Z1565 29),(R u29 Z1565 29)⟩,⟨(R u49 Z2576 49),Z7528,(R u49 Z2576 49),(R u49 Z2576 49)⟩,Z3632⟩⟩,⟨⟨⟨(R u1 Z43 1),(R (R Z4047 u72 72) u127 127),(R u1 Z43 1),(R u1 Z43 1)⟩,⟨Z1145,(R Z5192 u127 127),Z1145,Z1145⟩,⟨(R u109 (R u103 Z1912 103) 109),Z6368,(R u109 (R u103 Z1912 103) 109),(R u109 (R u103 Z1912 103) 109)⟩,(R u103 Z2823 103)⟩,⟨⟨Z293,(R Z4402 u48 48),Z293,Z293⟩,⟨Z1342,(R (R Z5468 u36 36) u48 48),Z1342,Z1342⟩,⟨(R (R Z2107 u42 42) u43 43),Z6720,(R (R Z2107 u42 42) u43 43),(R (R Z2107 u42 42) u43 43)⟩,(R u60 (R u44 Z3055 44) 60)⟩,⟨⟨(R u44 (R u12 Z574 12) 44),(R Z4687 u43 43),(R u44 (R u12 Z574 12) 44),(R u44 (R u12 Z574 12) 44)⟩,⟨(R u29 Z1468 29),(R (R Z5642 u43 43) u127 127),(R u29 Z1468 29),(R u29 Z1468 29)⟩,⟨(R u45 Z2398 45),Z7204,(R u45 Z2398 45),(R u45 Z2398 45)⟩,Z3455⟩,⟨⟨(R u84 Z970 84),(R (R Z4849 u36 36) u72 72),(R u84 Z970 84),(R u84 Z970 84)⟩,⟨(R u80 Z1638 80),(R (R Z5855 u43 43) u48 48),(R u80 Z1638 80),(R u80 Z1638 80)⟩,⟨(R u113 Z2615 113),(R Z7635 u24 24),(R u113 Z2615 113),(R u113 Z2615 113)⟩,Z3733⟩⟩,⟨⟨⟨(R u1 Z91 1),(R Z4171 u48 48),(R u1 Z91 1),(R u1 Z91 1)⟩,⟨Z1183,(R Z5243 u79 79),Z1183,Z1183⟩,⟨Z1962,Z6436,Z1962,Z1962⟩,(R u128 Z2874 128)⟩,⟨⟨(R u103 Z345 103),(R Z4466 u127 127),(R u103 Z345 103),(R u103 Z345 103)⟩,⟨Z1369,(R Z5505 u127 127),Z1369,Z1369⟩,⟨(R (R u106 Z2186 106) u108 108),Z6831,(R (R u106 Z2186 106) u108 108),(R (R u106 Z2186 106) u108 108)⟩,(R Z3179 u64 64)⟩,⟨⟨(R Z694 u16 16),(R (R Z4751 u72 72) u79 79),(R Z694 u16 16),(R Z694 u16 16)⟩,⟨(R u93 Z1493 93),(R Z5675 u48 48),(R u93 Z1493 93),(R u93 Z1493 93)⟩,⟨(R u113 Z2511 113),Z7314,(R u113 Z2511 113),(R u113 Z2511 113)⟩,Z3505⟩,⟨⟨(R u84 Z1027 84),(R (R Z4890 u43 43) u72 72),(R u84 Z1027 84),(R u84 Z1027 84)⟩,⟨(R u113 (R u65 Z1705 65) 113),(R Z5982 u24 24),(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u113 Z2708 113),(R Z7680 u24 24),(R u113 Z2708 113),(R u113 Z2708 113)⟩,Z3823⟩⟩,⟨⟨⟨(R u65 Z130 65),(R Z4219 u79 79),(R u65 Z130 65),(R u65 Z130 65)⟩,⟨(R u84 Z1232 84),(R (R Z5273 u36 36) u79 79),(R u84 Z1232 84),(R u84 Z1232 84)⟩,⟨(R u103 Z2010 103),(R Z6480 u24 24),(R u103 Z2010 103),(R u103 Z2010 103)⟩,(R u113 Z2933 113)⟩,⟨⟨(R u65 Z446 65),Z4518,(R u65 Z446 65),(R u65 Z446 65)⟩,⟨Z1394,(R Z5554 u48 48),Z1394,Z1394⟩,⟨(R u45 Z2303 45),(R Z6974 u24 24),(R u45 Z2303 45),(R u45 Z2303 45)⟩,(R u128 (R (R Z3312 u124 124) u127 127) 128)⟩,⟨⟨(R u80 (R (R (R Z828 u72 72) u76 76) u79 79) 80),(R (R (R Z4778 u43 43) u72 72) u79 79),(R u80 (R (R (R Z828 u72 72) u76 76) u79 79) 80),(R u80 (R (R (R Z828 u72 72) u76 76) u79 79) 80)⟩,⟨(R u93 Z1527 93),(R (R Z5716 u36 36) u127 127),(R u93 Z1527 93),(R u93 Z1527 93)⟩,⟨(R u49 Z2528 49),(R Z7502 u24 24),(R u49 Z2528 49),(R u49 Z2528 49)⟩,Z3574⟩,⟨⟨(R u29 Z1044 29),(R (R Z5068 u48 48) u79 79),(R u29 Z1044 29),(R u29 Z1044 29)⟩,⟨(R (R Z1788 u36 36) u39 39),(R Z6122 u24 24),(R (R Z1788 u36 36) u39 39),(R (R Z1788 u36 36) u39 39)⟩,⟨Z2763,Z7760,Z2763,Z2763⟩,Z3878⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),(R (R Z4012 u36 36) u72 72),(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z1127,(R (R Z5151 u36 36) u43 43),Z1127,Z1127⟩,⟨Z1863,(R Z6248 u24 24),Z1863,Z1863⟩,Z2787⟩,⟨⟨Z262,Z4336,Z262,Z262⟩,⟨Z1315,(R Z5433 u36 36),Z1315,Z1315⟩,⟨(R (R (R Z2052 u36 36) u39 39) u48 48),Z6608,(R (R (R Z2052 u36 36) u39 39) u48 48),(R (R (R Z2052 u36 36) u39 39) u48 48)⟩,(R u60 Z3006 60)⟩,⟨⟨Z524,(R (R Z4587 u36 36) u127 127),Z524,Z524⟩,⟨(R u12 Z1419 12),(R (R Z5611 u36 36) u43 43),(R u12 Z1419 12),(R u12 Z1419 12)⟩,⟨(R u45 Z2339 45),(R Z7095 u24 24),(R u45 Z2339 45),(R u45 Z2339 45)⟩,Z3373⟩,⟨⟨Z927,(R (R Z4828 u36 36) u72 72),Z927,Z927⟩,⟨(R u29 Z1569 29),(R (R Z5785 u36 36) u127 127),(R u29 Z1569 29),(R u29 Z1569 29)⟩,⟨(R u49 Z2587 49),Z7540,(R u49 Z2587 49),(R u49 Z2587 49)⟩,Z3641⟩⟩,⟨⟨⟨(R u65 Z63 65),Z4130,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨Z1160,(R (R Z5217 u48 48) u79 79),Z1160,Z1160⟩,⟨Z1936,Z6388,Z1936,Z1936⟩,Z2840⟩,⟨⟨(R Z297 u72 72),(R Z4418 u127 127),(R Z297 u72 72),(R Z297 u72 72)⟩,⟨Z1347,(R Z5475 u43 43),Z1347,Z1347⟩,⟨(R u109 Z2121 109),(R Z6752 u24 24),(R u109 Z2121 109),(R u109 Z2121 109)⟩,(R u60 (R u44 Z3066 44) 60)⟩,⟨⟨(R u44 (R u12 Z581 12) 44),(R Z4696 u48 48),(R u44 (R u12 Z581 12) 44),(R u44 (R u12 Z581 12) 44)⟩,⟨(R u29 Z1474 29),Z5648,(R u29 Z1474 29),(R u29 Z1474 29)⟩,⟨(R u128 (R u80 Z2471 80) 128),(R Z7227 u24 24),(R u128 (R u80 Z2471 80) 128),(R u128 (R u80 Z2471 80) 128)⟩,Z3462⟩,⟨⟨Z988,(R (R Z4858 u72 72) u127 127),Z988,Z988⟩,⟨(R u128 (R u80 Z1648 80) 128),(R (R Z5862 u43 43) u127 127),(R u128 (R u80 Z1648 80) 128),(R u128 (R u80 Z1648 80) 128)⟩,⟨Z2628,(R Z7640 u24 24),Z2628,Z2628⟩,Z3767⟩⟩,⟨⟨⟨(R u1 Z102 1),(R Z4187 u127 127),(R u1 Z102 1),(R u1 Z102 1)⟩,⟨Z1190,(R Z5249 u79 79),Z1190,Z1190⟩,⟨Z1968,(R Z6452 u24 24),Z1968,Z1968⟩,(R u128 Z2881 128)⟩,⟨⟨Z360,(R Z4475 u36 36),Z360,Z360⟩,⟨Z1378,(R Z5516 u48 48),Z1378,Z1378⟩,⟨Z2233,(R Z6889 u24 24),Z2233,Z2233⟩,Z3183⟩,⟨⟨(R u80 Z709 80),(R Z4759 u72 72),(R u80 Z709 80),(R u80 Z709 80)⟩,⟨(R u93 Z1497 93),(R Z5696 u43 43),(R u93 Z1497 93),(R u93 Z1497 93)⟩,⟨(R u113 Z2515 113),(R Z7340 u24 24),(R u113 Z2515 113),(R u113 Z2515 113)⟩,Z3528⟩,⟨⟨(R u84 Z1031 84),(R (R Z4896 u48 48) u72 72),(R u84 Z1031 84),(R u84 Z1031 84)⟩,⟨(R (R Z1736 u36 36) u42 42),Z6000,(R (R Z1736 u36 36) u42 42),(R (R Z1736 u36 36) u42 42)⟩,⟨(R u113 Z2720 113),Z7692,(R u113 Z2720 113),(R u113 Z2720 113)⟩,Z3830⟩⟩,⟨⟨⟨(R (R Z164 u20 20) u36 36),(R (R Z4235 u48 48) u79 79),(R (R Z164 u20 20) u36 36),(R (R Z164 u20 20) u36 36)⟩,⟨Z1242,(R (R Z5280 u48 48) u79 79),Z1242,Z1242⟩,⟨(R u103 Z2015 103),(R Z6486 u24 24),(R u103 Z2015 103),(R u103 Z2015 103)⟩,(R u60 Z2947 60)⟩,⟨⟨Z459,(R Z4531 u43 43),Z459,Z459⟩,⟨Z1401,(R (R Z5572 u43 43) u48 48),Z1401,Z1401⟩,⟨(R u109 Z2314 109),Z6984,(R u109 Z2314 109),(R u109 Z2314 109)⟩,Z3317⟩,⟨⟨(R u49 (R u1 Z849 1) 49),(R (R (R Z4783 u72 72) u79 79) u127 127),(R u49 (R u1 Z849 1) 49),(R u49 (R u1 Z849 1) 49)⟩,⟨(R u93 Z1531 93),(R Z5739 u43 43),(R u93 Z1531 93),(R u93 Z1531 93)⟩,⟨(R u49 Z2532 49),(R Z7507 u24 24),(R u49 Z2532 49),(R u49 Z2532 49)⟩,Z3591⟩,⟨⟨(R u93 Z1070 93),Z5093,(R u93 Z1070 93),(R u93 Z1070 93)⟩,⟨(R u103 Z1798 103),Z6148,(R u103 Z1798 103),(R u103 Z1798 103)⟩,⟨Z2770,Z7835,Z2770,Z2770⟩,Z3882⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z19 65),(R Z3978 u72 72),(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z1091,(R Z5101 u127 127),Z1091,Z1091⟩,⟨(R u103 Z1810 103),Z6184,(R u103 Z1810 103),(R u103 Z1810 103)⟩,Z2776⟩,⟨⟨(R u65 Z221 65),(R Z4247 u79 79),(R u65 Z221 65),(R u65 Z221 65)⟩,⟨Z1278,(R (R Z5299 u43 43) u79 79),Z1278,Z1278⟩,⟨(R u103 Z2022 103),Z6504,(R u103 Z2022 103),(R u103 Z2022 103)⟩,Z2979⟩,⟨⟨(R u106 Z492 106),(R Z4551 u127 127),(R u106 Z492 106),(R u106 Z492 106)⟩,⟨Z1406,(R Z5579 u48 48),Z1406,Z1406⟩,⟨(R u109 Z2319 109),Z7042,(R u109 Z2319 109),(R u109 Z2319 109)⟩,Z3327⟩,⟨⟨(R u113 (R u65 Z876 65) 113),(R (R Z4807 u43 43) u72 72),(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨(R u93 Z1536 93),(R (R Z5756 u36 36) u48 48),(R u93 Z1536 93),(R u93 Z1536 93)⟩,⟨(R u113 Z2553 113),Z7513,(R u113 Z2553 113),(R u113 Z2553 113)⟩,Z3614⟩⟩,⟨⟨⟨(R u1 Z36 1),(R (R Z4027 u43 43) u72 72),(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z1137,(R Z5159 u43 43),Z1137,Z1137⟩,⟨(R Z1869 u108 108),Z6288,(R Z1869 u108 108),(R Z1869 u108 108)⟩,Z2802⟩,⟨⟨Z270,Z4370,Z270,Z270⟩,⟨Z1327,(R Z5442 u127 127),Z1327,Z1327⟩,⟨(R u103 Z2062 103),Z6660,(R u103 Z2062 103),(R u103 Z2062 103)⟩,(R (R Z3046 u124 124) u127 127)⟩,⟨⟨(R (R Z561 u76 76) u79 79),Z4606,(R (R Z561 u76 76) u79 79),(R (R Z561 u76 76) u79 79)⟩,⟨(R u60 (R u12 Z1429 12) 60),(R Z5619 u43 43),(R u60 (R u12 Z1429 12) 60),(R u60 (R u12 Z1429 12) 60)⟩,⟨(R u109 (R u106 Z2360 106) 109),Z7120,(R u109 (R u106 Z2360 106) 109),(R u109 (R u106 Z2360 106) 109)⟩,Z3395⟩,⟨⟨(R Z958 u20 20),(R (R Z4839 u36 36) u72 72),(R Z958 u20 20),(R Z958 u20 20)⟩,⟨Z1606,(R (R Z5806 u43 43) u127 127),Z1606,Z1606⟩,⟨(R u113 Z2602 113),Z7559,(R u113 Z2602 113),(R u113 Z2602 113)⟩,Z3671⟩⟩,⟨⟨⟨(R u65 Z68 65),(R Z4151 u36 36),(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z1167,(R (R Z5229 u43 43) u79 79),Z1167,Z1167⟩,⟨Z1946,(R Z6404 u24 24),Z1946,Z1946⟩,(R (R Z2864 u24 24) u64 64)⟩,⟨⟨Z305,Z4434,Z305,Z305⟩,⟨Z1355,(R (R Z5494 u43 43) u48 48),Z1355,Z1355⟩,⟨(R u106 Z2172 106),Z6770,(R u106 Z2172 106),(R u106 Z2172 106)⟩,Z3105⟩,⟨⟨(R u45 (R u29 Z634 29) 45),(R (R Z4707 u48 48) u127 127),(R u45 (R u29 Z634 29) 45),(R u45 (R u29 Z634 29) 45)⟩,⟨(R u93 Z1486 93),(R Z5663 u36 36),(R u93 Z1486 93),(R u93 Z1486 93)⟩,⟨(R u49 Z2497 49),Z7285,(R u49 Z2497 49),(R u49 Z2497 49)⟩,Z3489⟩,⟨⟨(R u84 Z1020 84),(R (R (R Z4867 u36 36) u72 72) u127 127),(R u84 Z1020 84),(R u84 Z1020 84)⟩,⟨(R u49 (R u1 Z1669 1) 49),Z5935,(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u84 Z2664 84),(R Z7663 u24 24),(R u84 Z2664 84),(R u84 Z2664 84)⟩,Z3793⟩⟩,⟨⟨⟨(R u65 Z117 65),(R Z4203 u79 79),(R u65 Z117 65),(R u65 Z117 65)⟩,⟨Z1197,(R (R Z5258 u36 36) u79 79),Z1197,Z1197⟩,⟨Z1975,(R Z6462 u24 24),Z1975,Z1975⟩,(R u49 Z2895 49)⟩,⟨⟨(R (R Z379 u16 16) u24 24),Z4506,(R (R Z379 u16 16) u24 24),(R (R Z379 u16 16) u24 24)⟩,⟨Z1384,(R Z5537 u48 48),Z1384,Z1384⟩,⟨(R Z2239 u108 108),(R Z6947 u24 24),(R Z2239 u108 108),(R Z2239 u108 108)⟩,(R Z3235 u64 64)⟩,⟨⟨(R Z747 u16 16),(R (R Z4769 u72 72) u79 79),(R Z747 u16 16),(R Z747 u16 16)⟩,⟨(R u29 Z1504 29),(R Z5704 u127 127),(R u29 Z1504 29),(R u29 Z1504 29)⟩,⟨(R u113 Z2521 113),(R Z7489 u24 24),(R u113 Z2521 113),(R u113 Z2521 113)⟩,Z3542⟩,⟨⟨(R u84 Z1036 84),(R Z5058 u79 79),(R u84 Z1036 84),(R u84 Z1036 84)⟩,⟨(R u106 Z1753 106),Z6024,(R u106 Z1753 106),(R u106 Z1753 106)⟩,⟨Z2746,Z7710,Z2746,Z2746⟩,Z3861⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R Z3994 u72 72),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z1114,(R Z5117 u36 36),Z1114,Z1114⟩,⟨Z1848,Z6194,Z1848,Z1848⟩,Z2780⟩,⟨⟨(R u65 Z239 65),Z4314,(R u65 Z239 65),(R u65 Z239 65)⟩,⟨(R u93 Z1292 93),(R (R Z5305 u48 48) u79 79),(R u93 Z1292 93),(R u93 Z1292 93)⟩,⟨(R u103 Z2026 103),Z6520,(R u103 Z2026 103),(R u103 Z2026 103)⟩,(R u106 Z2991 106)⟩,⟨⟨(R u106 Z504 106),(R (R Z4565 u36 36) u43 43),(R u106 Z504 106),(R u106 Z504 106)⟩,⟨Z1410,(R Z5592 u43 43),Z1410,Z1410⟩,⟨(R u109 Z2323 109),(R Z7083 u24 24),(R u109 Z2323 109),(R u109 Z2323 109)⟩,Z3337⟩,⟨⟨(R Z907 u20 20),(R (R Z4812 u72 72) u127 127),(R Z907 u20 20),(R Z907 u20 20)⟩,⟨(R u29 Z1556 29),(R (R (R Z5774 u36 36) u43 43) u48 48),(R u29 Z1556 29),(R u29 Z1556 29)⟩,⟨(R u113 Z2557 113),Z7519,(R u113 Z2557 113),(R u113 Z2557 113)⟩,Z3618⟩⟩,⟨⟨⟨(R u1 Z40 1),(R Z4034 u72 72),(R u1 Z40 1),(R u1 Z40 1)⟩,⟨Z1142,(R Z5181 u43 43),Z1142,Z1142⟩,⟨(R u109 Z1905 109),Z6358,(R u109 Z1905 109),(R u109 Z1905 109)⟩,Z2817⟩,⟨⟨Z290,(R Z4397 u43 43),Z290,Z290⟩,⟨Z1335,(R Z5458 u43 43),Z1335,Z1335⟩,⟨Z2070,Z6684,Z2070,Z2070⟩,(R (R Z3050 u124 124) u127 127)⟩,⟨⟨(R u12 Z568 12),(R (R Z4676 u43 43) u48 48),(R u12 Z568 12),(R u12 Z568 12)⟩,⟨(R u84 Z1444 84),(R Z5624 u127 127),(R u84 Z1444 84),(R u84 Z1444 84)⟩,⟨(R u109 Z2364 109),Z7177,(R u109 Z2364 109),(R u109 Z2364 109)⟩,Z3451⟩,⟨⟨(R u84 Z967 84),(R Z4845 u72 72),(R u84 Z967 84),(R u84 Z967 84)⟩,⟨(R (R (R Z1630 u16 16) u24 24) u64 64),(R Z5813 u127 127),(R (R (R Z1630 u16 16) u24 24) u64 64),(R (R (R Z1630 u16 16) u24 24) u64 64)⟩,⟨(R u113 Z2612 113),Z7625,(R u113 Z2612 113),(R u113 Z2612 113)⟩,Z3679⟩⟩,⟨⟨⟨Z88,(R Z4165 u43 43),Z88,Z88⟩,⟨Z1178,(R Z5238 u79 79),Z1178,Z1178⟩,⟨Z1950,Z6428,Z1950,Z1950⟩,(R u128 Z2868 128)⟩,⟨⟨Z321,(R Z4451 u48 48),Z321,Z321⟩,⟨Z1359,(R Z5499 u48 48),Z1359,Z1359⟩,⟨(R (R u106 Z2183 106) u108 108),Z6809,(R (R u106 Z2183 106) u108 108),(R (R u106 Z2183 106) u108 108)⟩,(R u109 (R u93 Z3150 93) 109)⟩,⟨⟨Z671,(R Z4730 u127 127),Z671,Z671⟩,⟨(R u93 Z1490 93),(R Z5670 u36 36),(R u93 Z1490 93),(R u93 Z1490 93)⟩,⟨(R u113 Z2508 113),Z7310,(R u113 Z2508 113),(R u113 Z2508 113)⟩,Z3500⟩,⟨⟨(R u84 Z1024 84),(R Z4874 u72 72),(R u84 Z1024 84),(R u84 Z1024 84)⟩,⟨(R u113 (R u65 Z1695 65) 113),Z5968,(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R Z2675 u124 124),(R Z7676 u24 24),(R Z2675 u124 124),(R Z2675 u124 124)⟩,Z3800⟩⟩,⟨⟨⟨(R u65 Z127 65),(R (R Z4215 u36 36) u79 79),(R u65 Z127 65),(R u65 Z127 65)⟩,⟨(R u84 Z1228 84),(R (R Z5268 u36 36) u79 79),(R u84 Z1228 84),(R u84 Z1228 84)⟩,⟨(R u103 Z2007 103),(R Z6474 u24 24),(R u103 Z2007 103),(R u103 Z2007 103)⟩,(R u113 Z2921 113)⟩,⟨⟨(R u1 Z420 1),(R Z4514 u36 36),(R u1 Z420 1),(R u1 Z420 1)⟩,⟨Z1390,(R Z5549 u36 36),Z1390,Z1390⟩,⟨(R u45 Z2299 45),Z6957,(R u45 Z2299 45),(R u45 Z2299 45)⟩,(R u128 Z3306 128)⟩,⟨⟨(R u80 (R (R (R Z825 u72 72) u76 76) u79 79) 80),(R (R Z4773 u72 72) u79 79),(R u80 (R (R (R Z825 u72 72) u76 76) u79 79) 80),(R u80 (R (R (R Z825 u72 72) u76 76) u79 79) 80)⟩,⟨(R u29 Z1508 29),(R (R Z5712 u36 36) u48 48),(R u29 Z1508 29),(R u29 Z1508 29)⟩,⟨(R u49 Z2525 49),Z7498,(R u49 Z2525 49),(R u49 Z2525 49)⟩,Z3564⟩,⟨⟨(R u84 Z1040 84),(R (R Z5063 u36 36) u79 79),(R u84 Z1040 84),(R u84 Z1040 84)⟩,⟨Z1765,(R Z6056 u24 24),Z1765,Z1765⟩,⟨Z2751,Z7725,Z2751,Z2751⟩,Z3874⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),(R (R Z4009 u36 36) u72 72),(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R Z1119 u24 24),(R Z5132 u43 43),(R Z1119 u24 24),(R Z1119 u24 24)⟩,⟨Z1856,Z6240,Z1856,Z1856⟩,Z2784⟩,⟨⟨Z258,(R Z4329 u36 36),Z258,Z258⟩,⟨Z1307,(R Z5421 u36 36),Z1307,Z1307⟩,⟨Z2030,Z6550,Z2030,Z2030⟩,(R u60 Z3000 60)⟩,⟨⟨(R u12 Z513 12),(R Z4583 u36 36),(R u12 Z513 12),(R u12 Z513 12)⟩,⟨Z1414,Z5604,Z1414,Z1414⟩,⟨(R u109 Z2328 109),Z7089,(R u109 Z2328 109),(R u109 Z2328 109)⟩,Z3357⟩,⟨⟨(R u84 Z923 84),(R (R Z4821 u48 48) u72 72),(R u84 Z923 84),(R u84 Z923 84)⟩,⟨(R u29 Z1566 29),(R (R Z5781 u36 36) u48 48),(R u29 Z1566 29),(R u29 Z1566 29)⟩,⟨(R u49 Z2578 49),Z7529,(R u49 Z2578 49),(R u49 Z2578 49)⟩,Z3633⟩⟩,⟨⟨⟨(R u1 Z44 1),(R Z4122 u79 79),(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z1146,(R (R Z5212 u36 36) u79 79),Z1146,Z1146⟩,⟨(R u109 Z1917 109),Z6380,(R u109 Z1917 109),(R u109 Z1917 109)⟩,(R u103 Z2829 103)⟩,⟨⟨(R Z294 u72 72),(R Z4404 u48 48),(R Z294 u72 72),(R Z294 u72 72)⟩,⟨Z1343,(R Z5469 u36 36),Z1343,Z1343⟩,⟨(R u109 (R u106 Z2110 106) 109),(R Z6736 u24 24),(R u109 (R u106 Z2110 106) 109),(R u109 (R u106 Z2110 106) 109)⟩,(R u60 (R u44 Z3060 44) 60)⟩,⟨⟨(R u44 (R u12 Z575 12) 44),(R (R Z4690 u43 43) u127 127),(R u44 (R u12 Z575 12) 44),(R u44 (R u12 Z575 12) 44)⟩,⟨(R u29 Z1469 29),(R Z5643 u48 48),(R u29 Z1469 29),(R u29 Z1469 29)⟩,⟨(R u109 Z2409 109),Z7205,(R u109 Z2409 109),(R u109 Z2409 109)⟩,Z3456⟩,⟨⟨(R u84 Z971 84),(R Z4850 u72 72),(R u84 Z971 84),(R u84 Z971 84)⟩,⟨(R u80 Z1640 80),(R (R (R Z5856 u43 43) u48 48) u127 127),(R u80 Z1640 80),(R u80 Z1640 80)⟩,⟨(R u113 Z2616 113),(R Z7637 u24 24),(R u113 Z2616 113),(R u113 Z2616 113)⟩,Z3735⟩⟩,⟨⟨⟨(R u1 Z92 1),(R Z4172 u48 48),(R u1 Z92 1),(R u1 Z92 1)⟩,⟨Z1184,(R Z5245 u79 79),Z1184,Z1184⟩,⟨Z1963,Z6444,Z1963,Z1963⟩,(R u128 Z2875 128)⟩,⟨⟨(R (R Z347 u72 72) u79 79),(R Z4467 u127 127),(R (R Z347 u72 72) u79 79),(R (R Z347 u72 72) u79 79)⟩,⟨Z1370,(R Z5508 u127 127),Z1370,Z1370⟩,⟨(R u106 Z2187 106),Z6836,(R u106 Z2187 106),(R u106 Z2187 106)⟩,(R Z3180 u64 64)⟩,⟨⟨(R Z695 u16 16),(R Z4753 u72 72),(R Z695 u16 16),(R Z695 u16 16)⟩,⟨(R u93 Z1494 93),Z5676,(R u93 Z1494 93),(R u93 Z1494 93)⟩,⟨(R u113 Z2512 113),Z7323,(R u113 Z2512 113),(R u113 Z2512 113)⟩,Z3506⟩,⟨⟨(R u84 Z1028 84),(R (R Z4892 u43 43) u72 72),(R u84 Z1028 84),(R u84 Z1028 84)⟩,⟨Z1712,(R Z5984 u24 24),Z1712,Z1712⟩,⟨(R u113 Z2713 113),(R Z7682 u24 24),(R u113 Z2713 113),(R u113 Z2713 113)⟩,Z3826⟩⟩,⟨⟨⟨Z139,(R (R Z4230 u43 43) u79 79),Z139,Z139⟩,⟨(R u84 Z1234 84),(R (R Z5275 u36 36) u79 79),(R u84 Z1234 84),(R u84 Z1234 84)⟩,⟨(R u103 Z2011 103),(R Z6481 u24 24),(R u103 Z2011 103),(R u103 Z2011 103)⟩,(R u113 Z2934 113)⟩,⟨⟨(R u65 Z447 65),Z4519,(R u65 Z447 65),(R u65 Z447 65)⟩,⟨Z1395,Z5555,Z1395,Z1395⟩,⟨(R u45 Z2305 45),(R Z6977 u24 24),(R u45 Z2305 45),(R u45 Z2305 45)⟩,(R u128 (R (R Z3313 u124 124) u127 127) 128)⟩,⟨⟨(R u80 (R (R Z829 u72 72) u76 76) 80),(R (R (R Z4779 u48 48) u72 72) u79 79),(R u80 (R (R Z829 u72 72) u76 76) 80),(R u80 (R (R Z829 u72 72) u76 76) 80)⟩,⟨(R u93 Z1528 93),(R Z5719 u43 43),(R u93 Z1528 93),(R u93 Z1528 93)⟩,⟨(R u49 Z2529 49),(R Z7503 u24 24),(R u49 Z2529 49),(R u49 Z2529 49)⟩,Z3575⟩,⟨⟨(R u29 Z1051 29),Z5088,(R u29 Z1051 29),(R u29 Z1051 29)⟩,⟨(R (R Z1789 u36 36) u43 43),(R Z6123 u24 24),(R (R Z1789 u36 36) u43 43),(R (R Z1789 u36 36) u43 43)⟩,⟨Z2764,Z7761,Z2764,Z2764⟩,Z3879⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),(R Z4014 u72 72),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z1128,(R (R Z5152 u36 36) u48 48),Z1128,Z1128⟩,⟨(R Z1865 u108 108),Z6252,(R Z1865 u108 108),(R Z1865 u108 108)⟩,Z2789⟩,⟨⟨Z263,(R Z4345 u43 43),Z263,Z263⟩,⟨Z1316,Z5434,Z1316,Z1316⟩,⟨(R u103 Z2057 103),Z6610,(R u103 Z2057 103),(R u103 Z2057 103)⟩,Z3012⟩,⟨⟨Z554,(R (R Z4588 u36 36) u127 127),Z554,Z554⟩,⟨(R u60 Z1420 60),(R (R Z5612 u36 36) u48 48),(R u60 Z1420 60),(R u60 Z1420 60)⟩,⟨(R u109 (R u106 Z2356 106) 109),(R Z7107 u24 24),(R u109 (R u106 Z2356 106) 109),(R u109 (R u106 Z2356 106) 109)⟩,Z3382⟩,⟨⟨Z934,(R Z4829 u72 72),Z934,Z934⟩,⟨(R u93 Z1580 93),(R (R Z5788 u36 36) u127 127),(R u93 Z1580 93),(R u93 Z1580 93)⟩,⟨(R u49 Z2588 49),Z7542,(R u49 Z2588 49),(R u49 Z2588 49)⟩,Z3642⟩⟩,⟨⟨⟨(R u65 Z64 65),Z4142,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨Z1161,(R Z5218 u79 79),Z1161,Z1161⟩,⟨Z1937,Z6390,Z1937,Z1937⟩,Z2841⟩,⟨⟨Z298,(R Z4419 u127 127),Z298,Z298⟩,⟨Z1348,(R Z5476 u48 48),Z1348,Z1348⟩,⟨(R u109 Z2122 109),Z6753,(R u109 Z2122 109),(R u109 Z2122 109)⟩,(R u60 Z3067 60)⟩,⟨⟨(R u44 (R u12 Z585 12) 44),(R Z4702 u48 48),(R u44 (R u12 Z585 12) 44),(R u44 (R u12 Z585 12) 44)⟩,⟨(R u29 Z1477 29),(R Z5649 u127 127),(R u29 Z1477 29),(R u29 Z1477 29)⟩,⟨(R u128 (R u80 Z2477 80) 128),(R Z7233 u24 24),(R u128 (R u80 Z2477 80) 128),(R u128 (R u80 Z2477 80) 128)⟩,Z3463⟩,⟨⟨(R u84 Z1016 84),(R (R Z4859 u36 36) u72 72),(R u84 Z1016 84),(R u84 Z1016 84)⟩,⟨(R u80 Z1649 80),(R (R Z5865 u48 48) u127 127),(R u80 Z1649 80),(R u80 Z1649 80)⟩,⟨(R u60 Z2639 60),(R Z7641 u24 24),(R u60 Z2639 60),(R u60 Z2639 60)⟩,Z3769⟩⟩,⟨⟨⟨(R u1 Z103 1),(R Z4188 u127 127),(R u1 Z103 1),(R u1 Z103 1)⟩,⟨Z1191,(R (R Z5252 u43 43) u79 79),Z1191,Z1191⟩,⟨Z1969,(R Z6454 u24 24),Z1969,Z1969⟩,(R u128 Z2883 128)⟩,⟨⟨Z366,(R Z4490 u43 43),Z366,Z366⟩,⟨Z1380,(R Z5526 u43 43),Z1380,Z1380⟩,⟨Z2235,Z6890,Z2235,Z2235⟩,(R u128 Z3195 128)⟩,⟨⟨(R u80 Z710 80),(R (R Z4762 u43 43) u72 72),(R u80 Z710 80),(R u80 Z710 80)⟩,⟨(R u93 Z1499 93),(R (R Z5697 u43 43) u127 127),(R u93 Z1499 93),(R u93 Z1499 93)⟩,⟨(R u113 Z2516 113),(R Z7341 u24 24),(R u113 Z2516 113),(R u113 Z2516 113)⟩,Z3531⟩,⟨⟨(R u84 Z1032 84),(R (R (R Z4897 u48 48) u72 72) u127 127),(R u84 Z1032 84),(R u84 Z1032 84)⟩,⟨(R u106 Z1749 106),Z6008,(R u106 Z1749 106),(R u106 Z1749 106)⟩,⟨Z2731,Z7697,Z2731,Z2731⟩,Z3854⟩⟩,⟨⟨⟨(R u84 Z177 84),(R (R Z4236 u48 48) u79 79),(R u84 Z177 84),(R u84 Z177 84)⟩,⟨(R u84 Z1245 84),(R Z5281 u79 79),(R u84 Z1245 84),(R u84 Z1245 84)⟩,⟨(R u103 Z2016 103),(R Z6488 u24 24),(R u103 Z2016 103),(R u103 Z2016 103)⟩,Z2953⟩,⟨⟨Z465,(R Z4534 u48 48),Z465,Z465⟩,⟨Z1402,(R Z5573 u43 43),Z1402,Z1402⟩,⟨(R u109 Z2315 109),Z6987,(R u109 Z2315 109),(R u109 Z2315 109)⟩,Z3319⟩,⟨⟨(R u49 (R u1 Z850 1) 49),(R Z4800 u72 72),(R u49 (R u1 Z850 1) 49),(R u49 (R u1 Z850 1) 49)⟩,⟨(R u93 Z1532 93),(R Z5741 u43 43),(R u93 Z1532 93),(R u93 Z1532 93)⟩,⟨(R u113 Z2549 113),(R Z7508 u24 24),(R u113 Z2549 113),(R u113 Z2549 113)⟩,Z3594⟩,⟨⟨(R u93 Z1076 93),(R Z5096 u43 43),(R u93 Z1076 93),(R u93 Z1076 93)⟩,⟨Z1799,Z6150,Z1799,Z1799⟩,⟨Z2772,Z7840,Z2772,Z2772⟩,Z3883⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p25292 ok25292)
