import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H4_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1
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
private def s22645 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 1144031966183538774) (lf 57349) (lf 57349)) (node (lf 57728185999397) (lf 9127026696) (lf 57728185999397) (lf 57728185999397)) (node (lf 13758980235) (lf 8781478923887937257494) (lf 13758980235) (lf 13758980235)) (lf 7315726417)) (node (node (lf 79790579942186610048679940) (lf 17046683664) (lf 79790579942186610048679940) (lf 79790579942186610048679940)) (node (lf 131403384971407) (lf 138002669371472) (lf 131403384971407) (lf 131403384971407)) (node (lf 14430134419) (lf 8707610890496253411364) (lf 14430134419) (lf 14430134419)) (lf 1153061709118619870)) (node (node (lf 46732801155093) (lf 8264961085922410414108) (lf 46732801155093) (lf 46732801155093)) (node (lf 1515577) (lf 828737101985218568) (lf 1515577) (lf 1515577)) (node (lf 6510338135) (lf 114361557975096) (lf 6510338135) (lf 6510338135)) (lf 3359055)) (node (node (lf 18143888187405) (lf 9371954890327439704108) (lf 18143888187405) (lf 18143888187405)) (node (lf 17181409456) (lf 6789140486433576091660) (lf 17181409456) (lf 17181409456)) (lf 15369543845) (lf 1335312))) (node (node (node (lf 1335443) (lf 10200743952) (lf 1335443) (lf 1335443)) (node (lf 128104984289417) (lf 1130494775464869902) (lf 128104984289417) (lf 128104984289417)) (node (lf 130305886822541) (lf 1044926379994693664) (lf 130305886822541) (lf 130305886822541)) (lf 13724904574675183108148)) (node (node (lf 11476770955) (lf 7527046284777389129752) (lf 11476770955) (lf 11476770955)) (node (lf 16308936883) (lf 1130531062973005892) (lf 16308936883) (lf 16308936883)) (node (lf 1761367) (lf 129753378816036) (lf 1761367) (lf 1761367)) (lf 3211529)) (node (node (lf 117110136348821) (lf 94569274638376) (lf 117110136348821) (lf 117110136348821)) (node (lf 12416639145) (lf 91268592222216) (lf 12416639145) (lf 12416639145)) (node (lf 12986944728738600452128) (lf 129755526299716) (lf 12986944728738600452128) (lf 12986944728738600452128)) (lf 3539291)) (node (node (lf 1818766) (lf 9371954891426951331886) (lf 1818766) (lf 1818766)) (node (lf 125907840344261) (lf 129751768203276) (lf 125907840344261) (lf 125907840344261)) (lf 16577781959) (lf 774708756574732316))) (node (node (node (lf 10000375941) (lf 918828887084204048) (lf 10000375941) (lf 10000375941)) (node (lf 1417261) (lf 137999849668640) (lf 1417261) (lf 1417261)) (node (lf 12322920488879407022094) (lf 1044936275599491104) (lf 12322920488879407022094) (lf 12322920488879407022094)) (lf 17114783959)) (node (node (lf 112711552966797) (lf 109961363914776) (lf 112711552966797) (lf 112711552966797)) (node (lf 103916265447573) (lf 1071971068778758224) (lf 103916265447573) (lf 103916265447573)) (node (lf 761931) (lf 107763280150566) (lf 761931) (lf 761931)) (lf 3326245)) (node (node (lf 14429642899) (lf 8265060171711282511912) (lf 14429642899) (lf 14429642899)) (node (lf 516123) (lf 1153022668803866632) (lf 516123) (lf 516123)) (node (lf 1925349) (lf 134154378182736) (lf 1925349) (lf 1925349)) (lf 3342697)) (node (node (lf 99517413531813) (lf 123157382692916) (lf 99517413531813) (lf 99517413531813)) (node (lf 1035937878814244998) (lf 8781713106670514438158) (lf 1035937878814244998) (lf 1035937878814244998)) (lf 15906726059) (lf 1008898686447255592))) (node (node (node (lf 11208302727) (lf 1144013269854748688) (lf 11208302727) (lf 11208302727)) (node (lf 8707709974640019669132) (lf 1130537657895387172) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 6510223433) (lf 1098992666072973344) (lf 6510223433) (lf 6510223433)) (lf 140753999134904)) (node (node (lf 44532435656719) (lf 6641602571436743295004) (lf 44532435656719) (lf 44532435656719)) (node (lf 93696104730989123407855654) (lf 8559919828922833928200) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 2056395) (lf 1062950678941237304) (lf 2056395) (lf 2056395)) (lf 3473719)) (node (node (lf 10330428900450345598996) (lf 9371756731943835041836) (lf 10330428900450345598996) (lf 10330428900450345598996)) (node (lf 1548469) (lf 9076870015751124008968) (lf 1548469) (lf 1548469)) (lf 7852597349) (lf 3359103)) (node (node (lf 100617059377319) (lf 117661435084876) (lf 100617059377319) (lf 100617059377319)) (node (lf 110514274869385) (lf 7674674278363839266836) (lf 110514274869385) (lf 110514274869385)) (lf 909419) (lf 13087703092)))) (node (node (node (node (lf 1106053) (lf 1144037459110920259) (lf 1106053) (lf 1106053)) (node (lf 101716705222823) (lf 1130534357481406472) (lf 101716705222823) (lf 101716705222823)) (node (lf 59928820162629) (lf 96768029392928) (lf 59928820162629) (lf 59928820162629)) (lf 7986913395)) (node (node (lf 79791760605869320014209028) (lf 6641530511643681980440) (lf 79791760605869320014209028) (lf 79791760605869320014209028)) (node (lf 1071953480082866318) (lf 138004682637422) (lf 1071953480082866318) (lf 1071953480082866318)) (node (lf 12544308438262509879316) (lf 1044931881579905060) (lf 12544308438262509879316) (lf 12544308438262509879316)) (lf 2105599)) (node (node (lf 117108257235091) (lf 8265060165114212745244) (lf 117108257235091) (lf 117108257235091)) (node (lf 31339638497305) (lf 1062924286098145288) (lf 31339638497305) (lf 31339638497305)) (node (lf 8523604055) (lf 1153035866164822072) (lf 8523604055) (lf 8523604055)) (lf 3375445)) (node (node (lf 85837127663781805736280076) (lf 7527091332868290822190) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (node (lf 581699) (lf 936845488912203788) (lf 581699) (lf 581699)) (lf 7047274567) (lf 756694357796782104))) (node (node (node (lf 872488965) (lf 819740897712504848) (lf 872488965) (lf 872488965)) (node (lf 8560118005452542083208) (lf 1130531059349127182) (lf 8560118005452542083208) (lf 8560118005452542083208)) (node (lf 8707854109071898132620) (lf 107763951239200) (lf 8707854109071898132620) (lf 8707854109071898132620)) (lf 16443547861)) (node (node (lf 1155085) (lf 9371720692151699734552) (lf 1155085) (lf 1155085)) (node (lf 1482805) (lf 13288128539) (lf 1482805) (lf 1482805)) (node (lf 12617996332616565440534) (lf 1153049058962374692) (lf 12617996332616565440534) (lf 12617996332616565440534)) (lf 3408145)) (node (node (lf 7822230220957885309074) (lf 9371729708147047514152) (lf 7822230220957885309074) (lf 7822230220957885309074)) (node (lf 1515701) (lf 1153012773199069192) (lf 1515701) (lf 1515701)) (node (lf 141302345474257) (lf 17181474884) (lf 141302345474257) (lf 141302345474257)) (lf 3440993)) (node (node (lf 53328528777233) (lf 100067638165556) (lf 53328528777233) (lf 53328528777233)) (node (lf 8412670172896167502018) (lf 96766552965134) (lf 8412670172896167502018) (lf 8412670172896167502018)) (lf 1908841) (lf 954852741669879836))) (node (node (node (lf 13221666949) (lf 1144008871808172048) (lf 13221666949) (lf 13221666949)) (node (lf 11068532865973856010252) (lf 138001997414432) (lf 11068532865973856010252) (lf 11068532865973856010252)) (node (lf 663629) (lf 936856480001851424) (lf 663629) (lf 663629)) (lf 16577650871)) (node (node (lf 918828892453707914) (lf 9371900836136794882072) (lf 918828892453707914) (lf 918828892453707914)) (node (lf 134702322458773) (lf 16846274670) (lf 134702322458773) (lf 134702322458773)) (node (lf 1007711) (lf 8781587019075087368230) (lf 1007711) (lf 1007711)) (lf 3326247)) (node (node (lf 7896026202252887867526) (lf 117659019165736) (lf 7896026202252887867526) (lf 7896026202252887867526)) (node (lf 94905178124558540946620442) (lf 114358336749576) (lf 94905178124558540946620442) (lf 94905178124558540946620442)) (node (lf 1925351) (lf 1153051260938453072) (lf 1925351) (lf 1925351)) (lf 3408241)) (node (node (lf 99517413499013) (lf 109963377180726) (lf 99517413499013) (lf 99517413499013)) (node (lf 44535120453701) (lf 828743699054985236) (lf 44535120453701) (lf 44535120453701)) (lf 1941613) (lf 963864889196724268))) (node (node (node (lf 13355835527) (lf 918844280247222288) (lf 13355835527) (lf 13355835527)) (node (lf 61026049777679) (lf 1130504672680280102) (lf 61026049777679) (lf 61026049777679)) (node (lf 123709085556937) (lf 15972810784) (lf 123709085556937) (lf 123709085556937)) (lf 2056315)) (node (node (lf 44532435656713) (lf 94568469331996) (lf 44532435656713) (lf 44532435656713)) (node (lf 93696104730988573316399126) (lf 1152999579059339272) (lf 93696104730988573316399126) (lf 93696104730988573316399126)) (node (lf 6510321741) (lf 13288996934) (lf 6510321741) (lf 6510321741)) (lf 3359035)) (node (node (lf 101715094462613) (lf 100067101294636) (lf 101715094462613) (lf 101715094462613)) (node (lf 12685058205) (lf 666609712812425228) (lf 12685058205) (lf 12685058205)) (lf 7852564549) (lf 3473791)) (node (node (lf 8486322024707362447522) (lf 123159530176596) (lf 8486322024707362447522) (lf 8486322024707362447522)) (node (lf 128107132035269) (lf 1153035863748902932) (lf 128107132035269) (lf 128107132035269)) (lf 8523735087) (lf 13087719478)))) (node (node (node (node (lf 1597573) (lf 702645106632753168) (lf 1597573) (lf 1597573)) (node (lf 128104447402121) (lf 138000521592844) (lf 128104447402121) (lf 128104447402121)) (node (lf 100344237589254090412032012) (lf 1044925280483049504) (lf 100344237589254090412032012) (lf 100344237589254090412032012)) (lf 16577880275)) (node (node (lf 110512261243017) (lf 6346436649659320827928) (lf 110512261243017) (lf 110512261243017)) (node (lf 11879702701) (lf 1130533261190987832) (lf 11879702701) (lf 11879702701)) (node (lf 121510330671253) (lf 101166076067876) (lf 121510330671253) (lf 121510330671253)) (lf 3285391)) (node (node (lf 86321931657349) (lf 116558702215196) (lf 86321931657349) (lf 86321931657349)) (node (lf 1405154423310975000) (lf 792723703497785352) (lf 1405154423310975000) (lf 1405154423310975000)) (node (lf 1843423) (lf 8707908139066776682552) (lf 1843423) (lf 1843423)) (lf 3408215)) (node (node (lf 120956816359564) (lf 8265060175009817395246) (lf 120956816359564) (lf 120956816359564)) (node (lf 1630403) (lf 7674674273965792755724) (lf 1630403) (lf 1630403)) (lf 6912794663) (lf 810737553325326360))) (node (node (node (lf 4630618117) (lf 10469212176) (lf 4630618117) (lf 4630618117)) (node (lf 3154485291) (lf 1130493676355878932) (lf 3154485291) (lf 3154485291)) (node (lf 7449747527) (lf 127555160834080) (lf 7449747527) (lf 7449747527)) (lf 2023543)) (node (node (lf 24740957888517) (lf 95667712540696) (lf 24740957888517) (lf 24740957888517)) (node (lf 64324987297813) (lf 1130534361642156102) (lf 64324987297813) (lf 64324987297813)) (node (lf 135804116066455) (lf 1062946280223637542) (lf 135804116066455) (lf 135804116066455)) (lf 3375389)) (node (node (lf 1237015) (lf 98967321215016) (lf 1237015) (lf 1237015)) (node (lf 12416524441) (lf 1062946278210371592) (lf 12416524441) (lf 12416524441)) (node (lf 140752589668560) (lf 8781587036667273412678) (lf 140752589668560) (lf 140752589668560)) (lf 3539297)) (node (node (lf 1351843) (lf 9371846808334429126708) (lf 1351843) (lf 1351843)) (node (lf 8412670172895966150788) (lf 9529720846) (lf 8412670172895966150788) (lf 8412670172895966150788)) (lf 15638257833) (lf 10469531676))) (node (node (node (lf 1543577607) (lf 1008901980485435408) (lf 1543577607) (lf 1543577607)) (node (lf 97318390243469) (lf 262171) (lf 97318390243469) (lf 97318390243469)) (node (lf 794705) (lf 13288128544) (lf 794705) (lf 794705)) (lf 16577896633)) (node (node (lf 3154255887) (lf 9371954879332323426328) (lf 3154255887) (lf 3154255887)) (node (lf 9002839869819446395028) (lf 1130533264412213352) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 1810643) (lf 8707908129171172032550) (lf 1810643) (lf 1810643)) (lf 3359023)) (node (node (lf 18143619768329) (lf 8264925065921484406828) (lf 18143619768329) (lf 18143619768329)) (node (lf 1466539) (lf 127552476479496) (lf 1466539) (lf 1466539)) (node (lf 1990891) (lf 17181868148) (lf 1990891) (lf 1990891)) (lf 3195253)) (node (node (lf 8412490009117514285188) (lf 117659958689846) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 44535120453641) (lf 1071938082556870676) (lf 44535120453641) (lf 44535120453641)) (lf 130307497500845) (lf 13087637548))) (node (node (node (lf 1122313) (lf 13690830864) (lf 1122313) (lf 1122313)) (node (lf 11142328850567594819598) (lf 1130533259983028262) (lf 11142328850567594819598) (lf 11142328850567594819598)) (node (lf 15034097864) (lf 1062977062656868384) (lf 15034097864) (lf 15034097864)) (lf 2056427)) (node (node (lf 10035389081661512712200) (lf 95667980976156) (lf 10035389081661512712200) (lf 10035389081661512712200)) (node (lf 135802102669463) (lf 8707529810309797806088) (lf 135802102669463) (lf 135802102669463)) (node (lf 6241755165) (lf 16376004724) (lf 6241755165) (lf 6241755165)) (lf 3547567)) (node (node (lf 84122707067016) (lf 112161729380396) (lf 84122707067016) (lf 84122707067016)) (node (lf 8523341871) (lf 8707529812508821061644) (lf 8523341871) (lf 8523341871)) (lf 16443580645) (lf 107212584452112)) (node (node (lf 1384489) (lf 139653010145376) (lf 1384489) (lf 1384489)) (node (lf 1044949476249747652) (lf 17181081620) (lf 1044949476249747652) (lf 1044949476249747652)) (lf 1144045712696983726) (lf 13690830915)))) (node (node (node (node (lf 1597575) (lf 819738698689216528) (lf 1597575) (lf 1597575)) (node (lf 101716168319113) (lf 1130533258238197772) (lf 101716168319113) (lf 101716168319113)) (node (lf 130306155323589) (lf 882796790993436704) (lf 130306155323589) (lf 130306155323589)) (lf 2007157)) (node (node (lf 7379454317793297612932) (lf 8264898033328603856920) (lf 7379454317793297612932) (lf 7379454317793297612932)) (node (lf 1466419) (lf 1130512371275055172) (lf 1466419) (lf 1466419)) (node (lf 1098999269653364884) (lf 107763145932836) (lf 1098999269653364884) (lf 1098999269653364884)) (lf 3449251)) (node (node (lf 117108257235077) (lf 139648446742556) (lf 117108257235077) (lf 117108257235077)) (node (lf 12416639157) (lf 8707601867903835865096) (lf 12416639157) (lf 12416639157)) (node (lf 1843297) (lf 108864805060676) (lf 1843297) (lf 1843297)) (lf 3359067)) (node (node (lf 14966513807) (lf 116559910174766) (lf 14966513807) (lf 14966513807)) (node (lf 46734412161093) (lf 8707800028486463782924) (lf 46734412161093) (lf 46734412161093)) (lf 15638257831) (lf 10201096216))) (node (node (node (lf 9463472261) (lf 819747494782369808) (lf 9463472261) (lf 9463472261)) (node (lf 11745452171) (lf 1130537656821645332) (lf 11745452171) (lf 11745452171)) (node (lf 7449665551) (lf 17181311008) (lf 7449665551) (lf 7449665551)) (lf 17114783987)) (node (node (lf 112711552835723) (lf 9371756720948718764056) (lf 112711552835723) (lf 112711552835723)) (node (lf 101716973740181) (lf 13959299099) (lf 101716973740181) (lf 101716973740181)) (node (lf 1108003719927611542) (lf 8560118003799113007142) (lf 1108003719927611542) (lf 1108003719927611542)) (lf 3522845)) (node (node (lf 12282175639) (lf 100066832859176) (lf 12282175639) (lf 12282175639)) (node (lf 516157) (lf 101164197019656) (lf 516157) (lf 516157)) (node (lf 827427) (lf 135253218738246) (lf 827427) (lf 827427)) (lf 3178857)) (node (node (lf 1351717) (lf 7896161325630509187124) (lf 1351717) (lf 1351717)) (node (lf 98531217821732469624815622) (lf 7674674275065304383502) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (lf 1049465172316979368) (lf 878301994170105896))) (node (node (node (lf 2617434119) (lf 900818886352863248) (lf 2617434119) (lf 2617434119)) (node (lf 6936768500368374268044) (lf 138000521789476) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 5436448841) (lf 1107994367903711264) (lf 5436448841) (lf 5436448841)) (lf 17248985321)) (node (node (lf 9346855575561) (lf 7527028272577902870556) (lf 9346855575561) (lf 9346855575561)) (node (lf 31339772698647) (lf 1130538762775740532) (lf 31339772698647) (lf 31339772698647)) (node (lf 1827019) (lf 1153055656166457382) (lf 1827019) (lf 1827019)) (lf 3391797)) (node (node (lf 31338296188949) (lf 7822230229749414133804) (lf 31338296188949) (lf 31338296188949)) (node (lf 1548349) (lf 17180983304) (lf 1548349) (lf 1548349)) (lf 1990819) (lf 3449251)) (node (node (lf 30239724216359) (lf 112163608428616) (lf 30239724216359) (lf 30239724216359)) (node (lf 57729259970569) (lf 6789149498030877360148) (lf 57729259970569) (lf 57729259970569)) (lf 130307833036972) (lf 13087653934))) (node (node (node (lf 13745036271621) (lf 1144030862041055248) (lf 13745036271621) (lf 13745036271621)) (node (lf 97318524477583) (lf 140754334040102) (lf 97318524477583) (lf 97318524477583)) (node (lf 14430150867) (lf 792724804888477732) (lf 14430150867) (lf 14430150867)) (lf 14093884496544902398014)) (node (node (lf 945853788350218387) (lf 98966515908636) (lf 945853788350218387) (lf 945853788350218387)) (node (lf 828762948696850582) (lf 8781325793804024987656) (lf 828762948696850582) (lf 828762948696850582)) (node (lf 14832804045) (lf 1099008063262589036) (lf 14832804045) (lf 14832804045)) (lf 3375437)) (node (node (lf 237595) (lf 9371900847131911159852) (lf 237595) (lf 237595)) (node (lf 17248493745) (lf 882782497342226444) (lf 17248493745) (lf 17248493745)) (lf 15906676933) (lf 109964249595920)) (node (node (lf 31338833174537) (lf 138000521560072) (lf 31338833174537) (lf 31338833174537)) (node (lf 1044949476249731208) (lf 891795194289324054) (lf 1044949476249731208) (lf 1044949476249731208)) (lf 1144045712696983726) (lf 14228676692))))) (node (node (node (node (node (lf 286727) (lf 15033720928) (lf 286727) (lf 286727)) (node (lf 57727112224777) (lf 16845438984) (lf 57727112224777) (lf 57727112224777)) (node (lf 15772246155) (lf 8781587010278994346006) (lf 15772246155) (lf 15772246155)) (lf 202317522370664)) (node (node (lf 79791760605864921497911300) (lf 6198808653873847435288) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (node (lf 131403384938639) (lf 2056368) (lf 131403384938639) (lf 131403384938639)) (node (lf 1744981) (lf 1153012775078117412) (lf 1744981) (lf 1744981)) (lf 1153061709118554334)) (node (node (lf 46732801187861) (lf 100066027552796) (lf 46732801187861) (lf 46732801187861)) (node (lf 31339772813353) (lf 936823494652723208) (lf 31339772813353) (lf 31339772813353)) (node (lf 794719) (lf 8560226100085774745656) (lf 794719) (lf 794719)) (lf 3408207)) (node (node (lf 85835946946058649289785356) (lf 139649520484396) (lf 85835946946058649289785356) (lf 85835946946058649289785356)) (node (lf 17181376688) (lf 8707601870102859120652) (lf 17181376688) (lf 17181376688)) (lf 1892455) (lf 548880))) (node (node (node (lf 1597587) (lf 1143997876691730448) (lf 1597587) (lf 1597587)) (node (lf 128105521160329) (lf 1130511268139532302) (lf 128105521160329) (lf 128105521160329)) (node (lf 8707854109071898132676) (lf 1071947978161569824) (lf 8707854109071898132676) (lf 8707854109071898132676)) (lf 1675403389523623988)) (node (node (lf 11476787339) (lf 7822194189957278826520) (lf 11476787339) (lf 11476787339)) (node (lf 12282388627) (lf 1130533261996294212) (lf 12282388627) (lf 12282388627)) (node (lf 65426781003847) (lf 135250937036836) (lf 65426781003847) (lf 65426781003847)) (lf 3260681)) (node (node (lf 117110136283269) (lf 7379481348182792060968) (lf 117110136283269) (lf 117110136283269)) (node (lf 12416639129) (lf 8560036922513145774088) (lf 12416639129) (lf 12416639129)) (node (lf 1585320401457250336) (lf 130855037943876) (lf 1585320401457250336) (lf 1585320401457250336)) (lf 3318163)) (node (node (lf 14899396750) (lf 139649654702126) (lf 14899396750) (lf 14899396750)) (node (lf 125907571875973) (lf 17181016076) (lf 125907571875973) (lf 125907571875973)) (lf 16577781927) (lf 810737553593761820))) (node (node (node (lf 11074117765) (lf 954857684640038928) (lf 11074117765) (lf 11074117765)) (node (lf 59926403915789) (lf 16845766688) (lf 59926403915789) (lf 59926403915789)) (node (lf 12322920488879004368910) (lf 1062950674377408544) (lf 12322920488879004368910) (lf 12322920488879004368910)) (lf 17114783927)) (node (node (lf 774704907278172292) (lf 112160387203096) (lf 774704907278172292) (lf 774704907278172292)) (node (lf 101716973625493) (lf 15570108443) (lf 101716973625493) (lf 101716973625493)) (node (lf 1007709) (lf 108862791794726) (lf 1007709) (lf 1007709)) (lf 3162407)) (node (node (lf 12282159239) (lf 112161460944936) (lf 12282159239) (lf 12282159239)) (node (lf 417835) (lf 107761266884616) (lf 417835) (lf 417835)) (node (lf 1990885) (lf 17181573200) (lf 1990885) (lf 1990885)) (lf 3195245)) (node (node (lf 95119098552453) (lf 9371954894725486215220) (lf 95119098552453) (lf 95119098552453)) (node (lf 8486466154191170060422) (lf 82473304375316) (lf 8486466154191170060422) (lf 8486466154191170060422)) (lf 16040943819) (lf 11275624488))) (node (node (node (lf 13355786375) (lf 918834384642424848) (lf 13355786375) (lf 13355786375)) (node (lf 8707709976289488437388) (lf 1130538757407031332) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 53331750363153) (lf 140751447654432) (lf 53331750363153) (lf 53331750363153)) (lf 135256306679992)) (node (node (lf 18143082815497) (lf 7379472334386467536924) (lf 18143082815497) (lf 18143082815497)) (node (lf 93696104730989123407855638) (lf 8707493781512778776584) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 1126021967398977738) (lf 140749837828152) (lf 1126021967398977738) (lf 1126021967398977738)) (lf 3178809)) (node (node (lf 10330428900450345598984) (lf 7527091331768779194412) (lf 10330428900450345598984) (lf 10330428900450345598984)) (node (lf 1548461) (lf 1153052355618258952) (lf 1548461) (lf 1548461)) (lf 7047258181) (lf 3383707)) (node (node (lf 100617059360903) (lf 123158993305676) (lf 100617059360903) (lf 100617059360903)) (node (lf 128107132035271) (lf 101165002326036) (lf 128107132035271) (lf 128107132035271)) (lf 1040495) (lf 900827140072210486)))) (node (node (node (node (lf 1138821) (lf 17046986878) (lf 1138821) (lf 1138821)) (node (lf 97318121824393) (lf 140754333794312) (lf 97318121824393) (lf 97318121824393)) (node (lf 44535388872717) (lf 828752495148040224) (lf 44535388872717) (lf 44535388872717)) (lf 16577896691)) (node (node (lf 92919001325703) (lf 7526974227183351070744) (lf 92919001325703) (lf 92919001325703)) (node (lf 1071953480082833550) (lf 138005219508342) (lf 1071953480082833550) (lf 1071953480082833550)) (node (lf 134704470319301) (lf 1062946280089419812) (lf 134704470319301) (lf 134704470319301)) (lf 17249067233)) (node (node (lf 99516339626131) (lf 112160655638556) (lf 99516339626131) (lf 99516339626131)) (node (lf 1405154423445291048) (lf 1071931485487104008) (lf 1405154423445291048) (lf 1405154423445291048)) (node (lf 1040479) (lf 127555697705016) (lf 1040479) (lf 1040479)) (lf 3391829)) (node (node (lf 85837127663780156267462668) (lf 8264961095818015064110) (lf 85837127663780156267462668) (lf 85837127663780156267462668)) (node (lf 614467) (lf 11812306956) (lf 614467) (lf 614467)) (lf 7047274535) (lf 774708756306296856))) (node (node (node (lf 1409359877) (lf 918820090991050768) (lf 1409359877) (lf 1409359877)) (node (lf 8560118009301034123400) (lf 1130533258372415502) (lf 8560118009301034123400) (lf 8560118009301034123400)) (node (lf 8707854107422429315212) (lf 108863462883360) (lf 8707854107422429315212) (lf 8707854107422429315212)) (lf 16443547829)) (node (node (lf 24740957921293) (lf 6715398552731947221016) (lf 24740957921293) (lf 24740957921293)) (node (lf 31339638464533) (lf 16845946950) (lf 31339638464533) (lf 31339638464533)) (node (lf 12618104422856248672278) (lf 828759099599945766) (lf 12618104422856248672278) (lf 12618104422856248672278)) (lf 3457297)) (node (node (lf 7822230218758660702340) (lf 6715425583125804515368) (lf 7822230218758660702340) (lf 7822230218758660702340)) (node (lf 101716973658265) (lf 828759097586679816) (lf 101716973658265) (lf 101716973658265)) (node (lf 1153045214564942032) (lf 8781713136357328388164) (lf 1153045214564942032) (lf 1153045214564942032)) (lf 3473761)) (node (node (lf 53328528744465) (lf 9371765743541136310324) (lf 53328528744465) (lf 53328528744465)) (node (lf 7822338331541218279556) (lf 882783596853854222) (lf 7822338331541218279556) (lf 7822338331541218279556)) (lf 7047028777) (lf 954870333855924252))) (node (node (node (lf 13221798021) (lf 819750793317302288) (lf 13221798021) (lf 13221798021)) (node (lf 97318390292645) (lf 114354578259995) (lf 97318390292645) (lf 97318390292645)) (node (lf 5436448785) (lf 13153894432) (lf 5436448785) (lf 5436448785)) (lf 9372058511608756486326)) (node (node (lf 918828892453707908) (lf 8265105198911463276568) (lf 918828892453707908) (lf 918828892453707908)) (node (lf 6936804533563976614036) (lf 16846323828) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 680011) (lf 127554489745446) (lf 680011) (lf 680011)) (lf 3391789)) (node (node (lf 1253401) (lf 123156577386536) (lf 1253401) (lf 1253401)) (node (lf 1548467) (lf 8707800026287440527368) (lf 1548467) (lf 1548467)) (node (lf 1990887) (lf 1153055658985029712) (lf 1990887) (lf 1990887)) (lf 3457393)) (node (node (lf 125906229502117) (lf 8265060179407863906358) (lf 125906229502117) (lf 125906229502117)) (node (lf 57729259987013) (lf 936830091722489876) (lf 57729259987013) (lf 57729259987013)) (lf 7315497005) (lf 1008900885470511148))) (node (node (node (lf 11208417415) (lf 13422362640) (lf 11208417415) (lf 11208417415)) (node (lf 11142328850567594852390) (lf 1130511269750145062) (lf 11142328850567594852390) (lf 11142328850567594852390)) (node (lf 123159329734856) (lf 16375513120) (lf 123159329734856) (lf 123159329734856)) (lf 1040507)) (node (node (lf 10035389073414974177288) (lf 9371720694350722990108) (lf 10035389073414974177288) (lf 10035389073414974177288)) (node (lf 101717107957927) (lf 666607513789169672) (lf 101717107957927) (lf 101717107957927)) (node (lf 6510321693) (lf 13960085584) (lf 6510321693) (lf 6510321693)) (lf 3391803)) (node (node (lf 101715094462601) (lf 109962706092076) (lf 101715094462601) (lf 101715094462601)) (node (lf 12684992669) (lf 6789068428839538032652) (lf 12684992669) (lf 12684992669)) (lf 7852564517) (lf 3506559)) (node (node (lf 8486285992611741450374) (lf 139652204838996) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 114912455598217) (lf 127553281785876) (lf 114912455598217) (lf 114912455598217)) (lf 140203773485231) (lf 963880284506996808)))) (node (node (node (node (lf 1138823) (lf 756688302966505488) (lf 1138823) (lf 1138823)) (node (lf 101716705222821) (lf 1130511268005314572) (lf 101716705222821) (lf 101716705222821)) (node (lf 100344827885064449117683724) (lf 140748494503968) (lf 100344827885064449117683724) (lf 100344827885064449117683724)) (lf 16577880243)) (node (node (lf 756688309476966532) (lf 6420223625954293252120) (lf 756688309476966532) (lf 756688309476966532)) (node (lf 11879702697) (lf 1130534360702631992) (lf 11879702697) (lf 11879702697)) (node (lf 134704470204565) (lf 8560118002699601379364) (lf 134704470204565) (lf 134704470204565)) (lf 3293443)) (node (node (lf 99516339658901) (lf 9371900838335818137628) (lf 99516339658901) (lf 99516339658901)) (node (lf 12416639157) (lf 6789140484234552836104) (lf 12416639157) (lf 12416639157)) (node (lf 17114587351) (lf 1153049060304551992) (lf 17114587351) (lf 17114587351)) (lf 3424599)) (node (node (lf 120958896808084) (lf 112161863598126) (lf 120958896808084) (lf 120958896808084)) (node (lf 1663171) (lf 8560117989505461846028) (lf 1663171) (lf 1663171)) (lf 16040927463) (lf 900827138058944536))) (node (node (node (lf 2483200005) (lf 1144000075715018768) (lf 2483200005) (lf 2483200005)) (node (lf 11745468587) (lf 1130494775867523092) (lf 11745468587) (lf 11745468587)) (node (lf 5436399631) (lf 129754184122400) (lf 5436399631) (lf 5436399631)) (lf 69826975162455)) (node (node (lf 42334217805837) (lf 9371729699350954491928) (lf 42334217805837) (lf 42334217805837)) (node (lf 93089501971846011145191444) (lf 1130538759688732742) (lf 93089501971846011145191444) (lf 93089501971846011145191444)) (node (lf 1108007568553951430) (lf 140749300875302) (lf 1108007568553951430) (lf 1108007568553951430)) (lf 3391773)) (node (node (lf 47832447000599) (lf 9371756729744811786280) (lf 47832447000599) (lf 47832447000599)) (node (lf 1515689) (lf 140749300629512) (lf 1515689) (lf 1515689)) (node (lf 140752589652176) (lf 9076734941847163109446) (lf 140752589652176) (lf 140752589652176)) (lf 3195235)) (node (node (lf 1368227) (lf 7822338320538517733428) (lf 1368227) (lf 1368227)) (node (lf 1630279) (lf 1044913185855111182) (lf 1630279) (lf 1630279)) (lf 15638241481) (lf 13087506460))) (node (node (node (lf 2617319431) (lf 11677319184) (lf 2617319431) (lf 2617319431)) (node (lf 130304007577765) (lf 2056224) (lf 130304007577765) (lf 130304007577765)) (node (lf 6510223377) (lf 1044943972181000224) (lf 6510223377) (lf 6510223377)) (lf 17249001705)) (node (node (lf 11745222795) (lf 139648178307096) (lf 11745222795) (lf 11745222795)) (node (lf 9002857885867424645268) (lf 1130534363923857512) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 1810635) (lf 1153049059096592422) (lf 1810635) (lf 1810635)) (lf 3408175)) (node (node (lf 31338296188951) (lf 95669054717996) (lf 31338296188951) (lf 31338296188951)) (node (lf 2056371) (lf 130851011411976) (lf 2056371) (lf 2056371)) (node (lf 1925315) (lf 8781713156148537688168) (lf 1925315) (lf 1925315)) (lf 3277173)) (node (node (lf 8412526037914533249156) (lf 123157516910646) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 57729259986953) (lf 140747420729364) (lf 57729259986953) (lf 57729259986953)) (lf 130307833233612) (lf 1144008874291871788))) (node (node (node (lf 13745036271623) (lf 1144026463994478608) (lf 13745036271623) (lf 13745036271623)) (node (lf 97318524510375) (lf 1130534359494672422) (lf 97318524510375) (lf 97318524510375)) (node (lf 123159329734856) (lf 140753058463776) (lf 123159329734856) (lf 123159329734856)) (lf 2089087)) (node (node (lf 10134659219) (lf 9371729701549977747484) (lf 10134659219) (lf 10134659219)) (node (lf 100617327796375) (lf 8781316786604770230280) (lf 100617327796375) (lf 100617327796375)) (node (lf 15101305045) (lf 16510222454) (lf 15101305045) (lf 15101305045)) (lf 3195205)) (node (node (lf 101165338640532) (lf 7896161321232462676012) (lf 101165338640532) (lf 101165338640532)) (node (lf 12685090993) (lf 738667307118886924) (lf 12685090993) (lf 12685090993)) (lf 15638241477) (lf 92369915805712)) (node (node (lf 31338833174565) (lf 137999849668635) (lf 31338833174565) (lf 31338833174565)) (node (lf 936859236700815496) (lf 1153051256911921172) (lf 936859236700815496) (lf 936859236700815496)) (lf 131407344877742) (lf 13691805772)))) (node (node (node (node (lf 1204363) (lf 918817891967762448) (lf 1204363) (lf 1204363)) (node (lf 128105521160357) (lf 1130534357749841932) (lf 128105521160357) (lf 128105521160357)) (node (lf 114912724033677) (lf 891803990382395424) (lf 114912724033677) (lf 114912724033677)) (lf 64329148440629)) (node (node (lf 900812294652502150) (lf 92369177608216) (lf 900812294652502150) (lf 900812294652502150)) (node (lf 3691421747) (lf 1130517868833275972) (lf 3691421747) (lf 3691421747)) (node (lf 1098995421161226388) (lf 108862657576996) (lf 1098995421161226388) (lf 1098995421161226388)) (lf 3482023)) (node (node (lf 117110136316053) (lf 6641602578033813061672) (lf 117110136316053) (lf 117110136316053)) (node (lf 12416639145) (lf 1153011673687425032) (lf 12416639145) (lf 12416639145)) (node (lf 1585320401457348688) (lf 114362363281476) (lf 1585320401457348688) (lf 1585320401457348688)) (lf 3391835)) (node (node (lf 1228942) (lf 9371900848231422787630) (lf 1228942) (lf 1228942)) (node (lf 97926681079912863791333380) (lf 8781587004781436207116) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (lf 16577847527) (lf 13087473688))) (node (node (node (lf 10000343173) (lf 1008898681950502928) (lf 10000343173) (lf 10000343173)) (node (lf 15772016811) (lf 1130538756333289492) (lf 15772016811) (lf 15772016811)) (node (lf 12322920488879407054918) (lf 891813885987192864) (lf 12322920488879407054918) (lf 12322920488879407054918)) (lf 16577880279)) (node (node (lf 95118293049477) (lf 7527091320773662916632) (lf 95118293049477) (lf 95118293049477)) (node (lf 99517816152213) (lf 16846028880) (lf 99517816152213) (lf 99517816152213)) (node (lf 1108007568553853078) (lf 8707691956389057855526) (lf 1108007568553853078) (lf 1108007568553853078)) (lf 3178789)) (node (node (lf 14429659287) (lf 7527172394363048755240) (lf 14429659287) (lf 14429659287)) (node (lf 499755) (lf 8560117987306438590472) (lf 499755) (lf 499755)) (node (lf 942183) (lf 17181491270) (lf 942183) (lf 942183)) (lf 3211625)) (node (node (lf 29140078370853) (lf 8265096207105371308084) (lf 29140078370853) (lf 29140078370853)) (node (lf 127008023060679) (lf 8781478919489890746382) (lf 127008023060679) (lf 127008023060679)) (lf 1925227) (lf 900812295390167080))) (node (node (node (lf 4765048839) (lf 954862082686615568) (lf 4765048839) (lf 4765048839)) (node (lf 8707709976289488486564) (lf 1130504672546062372) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 6510223437) (lf 13959299104) (lf 6510223437) (lf 6510223437)) (lf 16443580601)) (node (node (lf 18143082831885) (lf 8264898035527627112476) (lf 18143082831885) (lf 18143082831885)) (node (lf 65424767508519) (lf 5460866824533992112136) (lf 65424767508519) (lf 65424767508519)) (node (lf 2056415) (lf 936849889374634040) (lf 2056415) (lf 2056415)) (lf 3424565)) (node (node (lf 31337759285257) (lf 7896017206044386557996) (lf 31337759285257) (lf 31337759285257)) (node (lf 4094074925) (lf 8707908112678497615880) (lf 4094074925) (lf 4094074925)) (lf 1597603) (lf 3187075)) (node (node (lf 88859811120685952419553314) (lf 123158724870216) (lf 88859811120685952419553314) (lf 88859811120685952419553314)) (node (lf 57729796874249) (lf 91269397528596) (lf 57729796874249) (lf 57729796874249)) (lf 1067481769849749676) (lf 819754099167117364))) (node (node (node (lf 22541666230281) (lf 14362001424) (lf 22541666230281) (lf 22541666230281)) (node (lf 131403519221927) (lf 138001058758712) (lf 131403519221927) (lf 131403519221927)) (node (lf 16309199059) (lf 6789149506826970382372) (lf 16309199059) (lf 16309199059)) (lf 14093884496544365527102)) (node (node (lf 1220629) (lf 9371756723147742019612) (lf 1220629) (lf 1220629)) (node (lf 1107986675685277862) (lf 738665108095631368) (lf 1107986675685277862) (lf 1107986675685277862)) (node (lf 14832803997) (lf 1108019660563857524) (lf 14832803997) (lf 14832803997)) (lf 3391821)) (node (node (lf 221203) (lf 8265105209906579554348) (lf 221203) (lf 221203)) (node (lf 12617973936) (lf 936825693675978764) (lf 12617973936) (lf 12617973936)) (lf 15906676901) (lf 112163272884240)) (node (node (lf 57728185999399) (lf 1130511267736879112) (lf 57728185999399) (lf 57728185999399)) (node (lf 630859) (lf 10066591766) (lf 630859) (lf 630859)) (lf 7449976937) (lf 14362632278))))) (node (node (node (node (node (lf 548871) (lf 15033172035) (lf 548871) (lf 548871)) (node (lf 57728185999369) (lf 1130531058946473992) (lf 57728185999369) (lf 57728185999369)) (node (lf 1053954476615417994) (lf 17181098006) (lf 1053954476615417994) (lf 1053954476615417994)) (lf 202317522370640)) (node (node (lf 79791760605869319544422404) (lf 6346382606463792283672) (lf 79791760605869319544422404) (lf 79791760605869319544422404)) (node (lf 792729753094504590) (lf 138004279984232) (lf 792729753094504590) (lf 792729753094504590)) (node (lf 64327135043605) (lf 828759099465728036) (lf 64327135043605) (lf 64327135043605)) (lf 1148555360443678942)) (node (node (lf 86321931657363) (lf 109961632350236) (lf 86321931657363) (lf 86321931657363)) (node (lf 31339772813337) (lf 9127067656) (lf 31339772813337) (lf 31339772813337)) (node (lf 8523620447) (lf 8707800052675719594040) (lf 8523620447) (lf 8523620447)) (lf 3457359)) (node (node (lf 85837127537679366701088780) (lf 8264952088618760306734) (lf 85837127537679366701088780) (lf 85837127537679366701088780)) (node (lf 1597507) (lf 6789149493632830849036) (lf 1597507) (lf 1597507)) (lf 7449944167) (lf 1597456))) (node (node (node (lf 7158066364012550996100) (lf 756690501989793808) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 6789194545579406164104) (lf 1130512367651176462) (lf 6789194545579406164104) (lf 6789194545579406164104)) (node (lf 8117504253868195217548) (lf 140748628738080) (lf 8117504253868195217548) (lf 8117504253868195217548)) (lf 16443662549)) (node (node (lf 13624270987) (lf 8264916047727113371672) (lf 13624270987) (lf 13624270987)) (node (lf 16308953267) (lf 1130534361507938372) (lf 16308953267) (lf 16308953267)) (node (lf 65426780905495) (lf 17181212708) (lf 65426780905495) (lf 65426780905495)) (lf 3293449)) (node (node (lf 6641530511650192507012) (lf 8264925063722461151272) (lf 6641530511650192507012) (lf 6641530511650192507012)) (node (lf 12416622761) (lf 8707610875103090622472) (lf 12416622761) (lf 12416622761)) (node (lf 1585320401323032608) (lf 134153572876356) (lf 1585320401323032608) (lf 1585320401323032608)) (lf 3375457)) (node (node (lf 18143888220177) (lf 7379517383576880857140) (lf 18143888220177) (lf 18143888220177)) (node (lf 125908377247941) (lf 8781713105571002810380) (lf 125908377247941) (lf 125908377247941)) (lf 15503777959) (lf 900827138327379996))) (node (node (node (lf 13221601413) (lf 1008900880973791248) (lf 13221601413) (lf 13221601413)) (node (lf 11068316684945203691532) (lf 101163324604448) (lf 11068316684945203691532) (lf 11068316684945203691532)) (node (lf 1712209) (lf 140749836845088) (lf 1712209) (lf 1712209)) (lf 16577781975)) (node (node (lf 918820095354028164) (lf 8265096191712208519192) (lf 918820095354028164) (lf 918820095354028164)) (node (lf 134702591025317) (lf 16846225512) (lf 134702591025317) (lf 134702591025317)) (node (lf 761883) (lf 8560226090190170095654) (lf 761883) (lf 761883)) (lf 3211559)) (node (node (lf 14429642887) (lf 8265096200508301541416) (lf 14429642887) (lf 14429642887)) (node (lf 352283) (lf 8560172030501967134728) (lf 352283) (lf 352283)) (node (lf 1876163) (lf 8707908152260916215888) (lf 1876163) (lf 1876163)) (lf 3285391)) (node (node (lf 99517145063557) (lf 139650057355316) (lf 99517145063557) (lf 99517145063557)) (node (lf 1035945575395639430) (lf 747678904554356756) (lf 1035945575395639430) (lf 1035945575395639430)) (lf 16040943787) (lf 810742501865848876))) (node (node (node (lf 10134610055) (lf 1008906378532012048) (lf 10134610055) (lf 10134610055)) (node (lf 1433647) (lf 140754334023716) (lf 1433647) (lf 1433647)) (node (lf 5436416017) (lf 15570108448) (lf 5436416017) (lf 5436416017)) (lf 140753999036600)) (node (node (lf 44531361882121) (lf 7527046286976412385308) (lf 44531361882121) (lf 44531361882121)) (node (lf 93696104703966975552176150) (lf 6789041405042750504968) (lf 93696104703966975552176150) (lf 93696104703966975552176150)) (node (lf 1810525) (lf 13154779204) (lf 1810525) (lf 1810525)) (lf 3211577)) (node (node (lf 10330428900450345582600) (lf 7822239236948668891180) (lf 10330428900450345582600) (lf 10330428900450345582600)) (node (lf 1548445) (lf 1153055654153191432) (lf 1548445) (lf 1548445)) (lf 7047258149) (lf 3408255)) (node (node (lf 127005875364007) (lf 139651667968076) (lf 127005875364007) (lf 127005875364007)) (node (lf 114912455614601) (lf 8707691946493453205524) (lf 114912455614601) (lf 114912455614601)) (lf 8523735087) (lf 12215148598)))) (node (node (node (node (lf 1204357) (lf 17046683715) (lf 1204357) (lf 1204357)) (node (lf 128104984289447) (lf 1130484879725854732) (lf 128104984289447) (lf 128104984289447)) (node (lf 59928820162573) (lf 891802890870751264) (lf 59928820162573) (lf 59928820162573)) (lf 16443662547)) (node (node (lf 110511187370119) (lf 8264843990133075312664) (lf 110511187370119) (lf 110511187370119)) (node (lf 1071952929991475342) (lf 1130512370469748792) (lf 1071952929991475342) (lf 1071952929991475342)) (node (lf 117112149942421) (lf 1107982276363206692) (lf 117112149942421) (lf 117112149942421)) (lf 2105569)) (node (node (lf 117108525670547) (lf 7896161312436369653788) (lf 117108525670547) (lf 117108525670547)) (node (lf 11511025036863824265240) (lf 140746615422984) (lf 11511025036863824265240) (lf 11511025036863824265240)) (node (lf 15101321431) (lf 129754720993336) (lf 15101321431) (lf 15101321431)) (lf 3424597)) (node (node (lf 103914386137229) (lf 100067235512366) (lf 103914386137229) (lf 103914386137229)) (node (lf 680003) (lf 1062946278478807052) (lf 680003) (lf 680003)) (lf 7986798663) (lf 878296495538143256))) (node (node (node (lf 2483101701) (lf 954848888546885648) (lf 2483101701) (lf 2483101701)) (node (lf 8560118009301034107016) (lf 1130534357884059662) (lf 8560118009301034107016) (lf 8560118009301034107016)) (node (lf 8707854109071898083468) (lf 114361021104160) (lf 8707854109071898083468) (lf 8707854109071898083468)) (lf 16443416757)) (node (node (lf 42333143965709) (lf 7895990173451506008088) (lf 42333143965709) (lf 42333143965709)) (node (lf 64325255864357) (lf 1130531063107223622) (lf 64325255864357) (lf 64325255864357)) (node (lf 12618104422856248573974) (lf 11812519974) (lf 12618104422856248573974) (lf 12618104422856248573974)) (lf 3522833)) (node (node (lf 7822230220957683957892) (lf 7379508369780556333096) (lf 7822230220957683957892) (lf 7822230220957683957892)) (node (lf 12416622761) (lf 936845488643768328) (lf 12416622761) (lf 12416622761)) (node (lf 123709958095056) (lf 114362497499206) (lf 123709958095056) (lf 123709958095056)) (lf 3490145)) (node (node (lf 303139) (lf 8265042163909842763828) (lf 303139) (lf 303139)) (node (lf 8412634141899923931268) (lf 891790796242812942) (lf 8412634141899923931268) (lf 8412634141899923931268)) (lf 13282128667113555558440) (lf 1008895937198424092))) (node (node (node (lf 1105927) (lf 918829986595848208) (lf 1105927) (lf 1105927)) (node (lf 97318390292621) (lf 114357464334368) (lf 97318390292621) (lf 97318390292621)) (node (lf 663625) (lf 1062957271447273504) (lf 663625) (lf 663625)) (lf 17249001717)) (node (node (lf 1171471) (lf 117657945423896) (lf 1171471) (lf 1171471)) (node (lf 9002857885867424759972) (lf 16846340214) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 104576584825608356753915930) (lf 134151559610406) (lf 104576584825608356753915930) (lf 104576584825608356753915930)) (lf 3440941)) (node (node (lf 18143619768341) (lf 9371954888128416448552) (lf 18143619768341) (lf 18143619768341)) (node (lf 1548459) (lf 8781587002582412951560) (lf 1548459) (lf 1548459)) (node (lf 1892547) (lf 17181769832) (lf 1892547) (lf 1892547)) (lf 3482023)) (node (node (lf 6641602578041397330052) (lf 112162400469046) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 40136939708425) (lf 9932374036) (lf 40136939708425) (lf 40136939708425)) (lf 13429720636300764741676) (lf 11544059948))) (node (node (node (lf 13355901063) (lf 954875276826345488) (lf 13355901063) (lf 13355901063)) (node (lf 11142328842320922066958) (lf 1130512369261789222) (lf 11142328842320922066958) (lf 11142328842320922066958)) (node (lf 14027423944) (lf 16509747232) (lf 14027423944) (lf 14027423944)) (lf 2089211)) (node (node (lf 10035389081661512728588) (lf 7822203199355556839452) (lf 10035389081661512728588) (lf 10035389081661512728588)) (node (lf 101717107957911) (lf 81372987424776) (lf 101717107957911) (lf 101717107957911)) (node (lf 6241820749) (lf 1062963873080770640) (lf 6241820749) (lf 6241820749)) (lf 3522875)) (node (node (lf 101715094446217) (lf 7822338316140471222316) (lf 101715094446217) (lf 101715094446217)) (node (lf 4228309039) (lf 81373255860236) (lf 4228309039) (lf 4228309039)) (lf 6778560549) (lf 3539327)) (node (node (lf 8486322021408760414342) (lf 123159664394326) (lf 8486322021408760414342) (lf 8486322021408760414342)) (node (lf 128106595131529) (lf 129752305074196) (lf 128106595131529) (lf 128106595131529)) (lf 140203773452463) (lf 13423370312)))) (node (node (node (node (lf 1204359) (lf 774702701744422928) (lf 1204359) (lf 1204359)) (node (lf 97318121808009) (lf 1130512367516958732) (lf 97318121808009) (lf 97318121808009)) (node (lf 100344827939109294114947084) (lf 96768163627040) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (lf 16309182643)) (node (node (lf 900803497552822404) (lf 6641584554839210524696) (lf 900803497552822404) (lf 900803497552822404)) (node (lf 11879686313) (lf 1130537659237564472) (lf 11879686313) (lf 11879686313)) (node (lf 1098999269653364932) (lf 8707691955289546227748) (lf 1098999269653364932) (lf 1098999269653364932)) (lf 3318163)) (node (node (lf 117108525703317) (lf 117658213859356) (lf 117108525703317) (lf 117108525703317)) (node (lf 101717107974313) (lf 90169080578056) (lf 101717107974313) (lf 101717107974313)) (node (lf 1827031) (lf 8781713129760258621496) (lf 1827031) (lf 1827031)) (lf 3473751)) (node (node (lf 120958896808076) (lf 9371864819434403758126) (lf 120958896808076) (lf 120958896808076)) (node (lf 1728707) (lf 8707691942095406694412) (lf 1728707) (lf 1728707)) (lf 16577798375) (lf 1008895936929988632))) (node (node (node (lf 4630683653) (lf 783718697226534928) (lf 4630683653) (lf 4630683653)) (node (lf 11611234443) (lf 1130504671472320532) (lf 11611234443) (lf 11611234443)) (node (lf 7449747471) (lf 130853695766560) (lf 7449747471) (lf 7449747471)) (lf 69826975031351)) (node (node (lf 95118293049483) (lf 8264952076524132401176) (lf 95118293049483) (lf 95118293049483)) (node (lf 93091568025198314593337364) (lf 140750776918086) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 999917328870719638) (lf 7674674288259443916838) (lf 999917328870719638) (lf 999917328870719638)) (lf 3440925)) (node (node (lf 10268893331) (lf 7379517376979811090472) (lf 10268893331) (lf 10268893331)) (node (lf 1515673) (lf 7305739390291907379208) (lf 1515673) (lf 1515673)) (node (lf 843877) (lf 127556637229126) (lf 843877) (lf 843877)) (lf 3309923)) (node (node (lf 1400995) (lf 8265060178308352278580) (lf 1400995) (lf 1400995)) (node (lf 5839069255) (lf 1062927584633028622) (lf 5839069255) (lf 5839069255)) (lf 15638241449) (lf 774711505823563816))) (node (node (node (lf 4764803079) (lf 1144009971319816208) (lf 4764803079) (lf 4764803079)) (node (lf 103915728511117) (lf 138004682096672) (lf 103915728511117) (lf 103915728511117)) (node (lf 663569) (lf 1062958370958917664) (lf 663569) (lf 663569)) (lf 17249001657)) (node (node (lf 11745222791) (lf 6346436651858344083484) (lf 11745222791) (lf 11745222791)) (node (lf 1499191) (lf 1130534364192292972) (lf 1499191) (lf 1499191)) (node (lf 2056413) (lf 8781713119864653971494) (lf 2056413) (lf 2056413)) (lf 3440943)) (node (node (lf 31337759301641) (lf 6715425585324827770924) (lf 31337759301641) (lf 31337759301641)) (node (lf 2056363) (lf 134149546344456) (lf 2056363) (lf 2056363)) (lf 1925283) (lf 3309941)) (node (node (lf 8412526040113556504708) (lf 9371954895824997842998) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 57729796874309) (lf 792723704303091732) (lf 57729796874309) (lf 57729796874309)) (lf 130307833233580) (lf 1144021519279570988))) (node (node (node (lf 22541129293831) (lf 1008922871206674448) (lf 22541129293831) (lf 22541129293831)) (node (lf 97318524510351) (lf 1130537658029604902) (lf 97318524510351) (lf 97318524510351)) (node (lf 5839167571) (lf 140753326932000) (lf 5839167571) (lf 5839167571)) (lf 14093884496544902529118)) (node (node (lf 12013707411) (lf 7527082315773431414812) (lf 12013707411) (lf 12013707411)) (node (lf 135801968418967) (lf 6124994647185017716744) (lf 135801968418967) (lf 135801968418967)) (node (lf 15101305037) (lf 2097328) (lf 15101305037) (lf 15101305037)) (lf 3293509)) (node (node (lf 101165338640520) (lf 8265096202707324796972) (lf 101165338640520) (lf 101165338640520)) (node (lf 17248526521) (lf 747674506507845644) (lf 17248526521) (lf 17248526521)) (lf 15638241445) (lf 98966985670672)) (node (node (lf 22542605918217) (lf 2056219) (lf 22542605918217) (lf 22542605918217)) (node (lf 1044945627757707400) (lf 1153052356423565332) (lf 1044945627757707400) (lf 1044945627757707400)) (lf 139654017663150) (lf 14228414548)))) (node (node (node (node (lf 1335435) (lf 954846689523597328) (lf 1335435) (lf 1335435)) (node (lf 128104447385737) (lf 1130537656284774412) (lf 128104447385737) (lf 128104447385737)) (node (lf 130306960662733) (lf 936839987327189024) (lf 130306960662733) (lf 130306960662733)) (lf 64328208916533)) (node (node (lf 900812294652502148) (lf 9371702677753190219800) (lf 900812294652502148) (lf 900812294652502148)) (node (lf 12282405043) (lf 13153894427) (lf 12282405043) (lf 12282405043)) (node (lf 9003002017000365523092) (lf 114360215797796) (lf 9003002017000365523092) (lf 9003002017000365523092)) (lf 3383707)) (node (node (lf 99516339626117) (lf 7527046293573482151976) (lf 99516339626117) (lf 99516339626117)) (node (lf 12416639129) (lf 792724803009429512) (lf 12416639129) (lf 12416639129)) (node (lf 12986944728738600452128) (lf 8781587035567761784900) (lf 12986944728738600452128) (lf 12986944728738600452128)) (lf 3440987)) (node (node (lf 14899396750) (lf 117659421818926) (lf 14899396750) (lf 14899396750)) (node (lf 97926681115941660810297348) (lf 9002947933666353479692) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (lf 16040911047) (lf 1144021517937393688))) (node (node (node (lf 11074084997) (lf 11274616848) (lf 11074084997) (lf 11074084997)) (node (lf 15771984011) (lf 10066550806) (lf 15771984011) (lf 15771984011)) (node (lf 12322848423588385046542) (lf 936849882931986464) (lf 12322848423588385046542) (lf 12322848423588385046542)) (lf 16577880247)) (node (node (lf 112710479093893) (lf 8264961083723387158552) (lf 112710479093893) (lf 112710479093893)) (node (lf 134702322573477) (lf 1130533262801600592) (lf 134702322573477) (lf 134702322573477)) (node (lf 778333) (lf 8781478932684030279718) (lf 778333) (lf 778333)) (lf 3195173)) (node (node (lf 100615582834823) (lf 109962437656616) (lf 100615582834823) (lf 100615582834823)) (node (lf 516147) (lf 8707691939896383438856) (lf 516147) (lf 516147)) (node (lf 106994141370981130044981282) (lf 127557308317776) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (lf 3260777)) (node (node (lf 88255274378863047984037892) (lf 116560312827956) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 1035945575462789314) (lf 107761669537806) (lf 1035945575462789314) (lf 1035945575462789314)) (lf 16040960235) (lf 900827139132686376))) (node (node (node (lf 9597689991) (lf 1008905279020367888) (lf 9597689991) (lf 9597689991)) (node (lf 8707655931444491223180) (lf 16845668388) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 53331750395921) (lf 1062963868517138464) (lf 53331750395921) (lf 53331750395921)) (lf 17248886969)) (node (node (lf 18143082831881) (lf 92369446043676) (lf 18143082831881) (lf 18143082831881)) (node (lf 65424767508503) (lf 792710509358055432) (lf 65424767508503) (lf 65424767508503)) (node (lf 1728715) (lf 12349472824) (lf 1728715) (lf 1728715)) (lf 3359031)) (node (node (lf 31338296188937) (lf 8264952087519248678956) (lf 31338296188937) (lf 31338296188937)) (node (lf 4094074909) (lf 9003056017858387312648) (lf 4094074909) (lf 4094074909)) (lf 8929278100447367282850) (lf 3219847)) (node (node (lf 88859811084653856798556166) (lf 116561923440716) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 114912455614661) (lf 936845489449074708) (lf 114912455614661) (lf 114912455614661)) (lf 130307430383788) (lf 1008905283517022260))) (node (node (node (lf 40133852274697) (lf 15033171984) (lf 40133852274697) (lf 40133852274697)) (node (lf 131403519221903) (lf 138001864065092) (lf 131403519221903) (lf 131403519221903)) (node (lf 14295916691) (lf 91270471270436) (lf 14295916691) (lf 14295916691)) (lf 115457101795695841518534718)) (node (node (lf 29139004497941) (lf 7527091322972686172188) (lf 29139004497941) (lf 29139004497941)) (node (lf 1107986675685277846) (lf 747672307484590088) (lf 1107986675685277846) (lf 1107986675685277846)) (node (lf 14832738461) (lf 107764488110136) (lf 14832738461) (lf 14832738461)) (lf 3440973)) (node (node (lf 221195) (lf 117659287601196) (lf 221195) (lf 221195)) (node (lf 140750106329264) (lf 1062926485121400844) (lf 140750106329264) (lf 140750106329264)) (lf 16443547845) (lf 116553870237712)) (node (node (lf 57727112241161) (lf 1130512367248523272) (lf 57727112241161) (lf 57727112241161)) (node (lf 876619) (lf 1071939182068498454) (lf 876619) (lf 876619)) (lf 7449976913) (lf 14362001475))))) (node (node (node (node (node (lf 77978150488493595035746308) (lf 15033983072) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 97318121824421) (lf 1130533257969762312) (lf 97318121824421) (lf 97318121824421)) (node (lf 1679437) (lf 747687700647411744) (lf 1679437) (lf 1679437)) (lf 202317522337872)) (node (node (lf 79791760605869320014209030) (lf 6420169582758764707864) (lf 79791760605869320014209030) (lf 79791760605869320014209030)) (node (lf 1071953480082866342) (lf 138004548419692) (lf 1071953480082866342) (lf 1071953480082866342)) (node (lf 12544200348022960848916) (lf 11812503588) (lf 12544200348022960848916) (lf 12544200348022960848916)) (lf 17249067233)) (node (node (lf 99516071190675) (lf 7822338307344378200092) (lf 99516071190675) (lf 99516071190675)) (node (lf 31339772715033) (lf 1044909887320227848) (lf 31339772715033) (lf 31339772715033)) (node (lf 778327) (lf 8781587028970692018232) (lf 778327) (lf 778327)) (lf 3490127)) (node (node (lf 85837127663781805736280084) (lf 98967723868206) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (node (lf 565315) (lf 8560036924712169029644) (lf 565315) (lf 565315)) (lf 7986815079) (lf 139646432993296))) (node (node (node (lf 1089541) (lf 810733698323546128) (lf 1089541) (lf 1089541)) (node (lf 8560118009301034123428) (lf 16845488142) (lf 8560118009301034123428) (lf 8560118009301034123428)) (node (lf 8707800064226900869260) (lf 101166881374240) (lf 8707800064226900869260) (lf 8707800064226900869260)) (lf 16443662517)) (node (node (lf 909820592747806859) (lf 94568200896536) (lf 909820592747806859) (lf 909820592747806859)) (node (lf 8929043885775664726162) (lf 1130538759554515012) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 12618104422856248672326) (lf 8707908128071660404772) (lf 12618104422856248672326) (lf 12618104422856248672326)) (lf 3375377)) (node (node (lf 7822122132367603810436) (lf 95668786282536) (lf 7822122132367603810436) (lf 7822122132367603810436)) (node (lf 12416622745) (lf 8781397851398063046664) (lf 12416622745) (lf 12416622745)) (node (lf 141302345490641) (lf 135253084520516) (lf 141302345490641) (lf 141302345490641)) (lf 3408225)) (node (node (lf 53328528777241) (lf 8264961099116549947444) (lf 53328528777241) (lf 53328528777241)) (node (lf 117111747289221) (lf 738668406630514702) (lf 117111747289221) (lf 117111747289221)) (lf 9076870068535266164902) (lf 918820090991370268))) (node (node (node (lf 11074183301) (lf 11543085072) (lf 11074183301) (lf 11074183301)) (node (lf 11068532857727317475340) (lf 138001863180320) (lf 11068532857727317475340) (lf 11068532857727317475340)) (node (lf 6510223437) (lf 891820483057057824) (lf 6510223437) (lf 6510223437)) (lf 16577781943)) (node (node (lf 918828891447050372) (lf 116558433779736) (lf 918828891447050372) (lf 918828891447050372)) (node (lf 103915996881045) (lf 16846258284) (lf 103915996881045) (lf 103915996881045)) (node (lf 778315) (lf 8707800042780114944038) (lf 778315) (lf 778315)) (lf 3309863)) (node (node (lf 14429905047) (lf 116559507521576) (lf 14429905047) (lf 14429905047)) (node (lf 1007659) (lf 108860778528776) (lf 1007659) (lf 1007659)) (node (lf 1876131) (lf 8781713142954398154832) (lf 1876131) (lf 1876131)) (lf 3375473)) (node (node (lf 125906229469349) (lf 8265042165009354391606) (lf 125906229469349) (lf 125906229469349)) (node (lf 1646665) (lf 96766955618324) (lf 1646665) (lf 1646665)) (lf 9224444023324234301610) (lf 819749701120606252))) (node (node (node (lf 11208351879) (lf 12214255632) (lf 11208351879) (lf 11208351879)) (node (lf 25841409253391) (lf 138000521805862) (lf 25841409253391) (lf 25841409253391)) (node (lf 6510223377) (lf 15838576672) (lf 6510223377) (lf 6510223377)) (lf 140753864818872)) (node (node (lf 44532435656717) (lf 7822194192156302082076) (lf 44532435656717) (lf 44532435656717)) (node (lf 93696104730989123407757334) (lf 8707502788712033533960) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 6510321749) (lf 936857585956028486) (lf 6510321749) (lf 6510321749)) (lf 3277113)) (node (node (lf 84122774184073) (lf 8264961094718503436332) (lf 84122774184073) (lf 84122774184073)) (node (lf 12685058221) (lf 8707502790911056789516) (lf 12685058221) (lf 12685058221)) (lf 7852630117) (lf 3441023)) (node (node (lf 6715398561535624495238) (lf 117661971955796) (lf 6715398561535624495238) (lf 6715398561535624495238)) (node (lf 128106595147913) (lf 9002947938064399990804) (lf 128106595147913) (lf 128106595147913)) (lf 909359) (lf 12214362166)))) (node (node (node (node (lf 1335429) (lf 17047249022) (lf 1335429) (lf 1335429)) (node (lf 101716168335497) (lf 1130494775330652172) (lf 101716168335497) (lf 101716168335497)) (node (lf 59928551661581) (lf 11006148640) (lf 59928551661581) (lf 59928551661581)) (lf 16443662515)) (node (node (lf 110511187370117) (lf 85772107743256) (lf 110511187370117) (lf 110511187370117)) (node (lf 97318524526761) (lf 16845832248) (lf 97318524526761) (lf 97318524526761)) (node (lf 134705007206597) (lf 140749300858916) (lf 134705007206597) (lf 134705007206597)) (lf 3219847)) (node (node (lf 117110136283283) (lf 8265096193911231774748) (lf 117110136283283) (lf 117110136283283)) (node (lf 1405154423445192728) (lf 6125057697579801018376) (lf 1405154423445192728) (lf 1405154423445192728)) (node (lf 17114603743) (lf 17181376568) (lf 17114603743) (lf 17114603743)) (lf 3359063)) (node (node (lf 103364630315148) (lf 9371765740242601426990) (lf 103364630315148) (lf 103364630315148)) (node (lf 1614019) (lf 140749300662284) (lf 1614019) (lf 1614019)) (lf 7986798631) (lf 878297595049787416))) (node (node (node (lf 4630585349) (lf 1008892084880637968) (lf 4630585349) (lf 4630585349)) (node (lf 1400875) (lf 1130538755930636302) (lf 1400875) (lf 1400875)) (node (lf 5436432455) (lf 1441824) (lf 5436432455) (lf 5436432455)) (lf 1103514964915290292)) (node (node (lf 42334217707533) (lf 8264925054926368129048) (lf 42334217707533) (lf 42334217707533)) (node (lf 64325255864341) (lf 1130533262130511942) (lf 64325255864341) (lf 64325255864341)) (node (lf 135804653068487) (lf 1044931881714122790) (lf 135804653068487) (lf 135804653068487)) (lf 3424537)) (node (node (lf 7822230220957885309060) (lf 8264952085320225423400) (lf 7822230220957885309060) (lf 7822230220957885309060)) (node (lf 12416622745) (lf 1044931879700856840) (lf 12416622745) (lf 12416622745)) (node (lf 140752589668572) (lf 8560226107782356140102) (lf 140752589668572) (lf 140752589668572)) (lf 3514795)) (node (node (lf 319523) (lf 109963242962996) (lf 319523) (lf 319523)) (node (lf 8412670170696942895236) (lf 936826793187606542) (lf 8412670170696942895236) (lf 8412670170696942895236)) (lf 15638257865) (lf 10940022812))) (node (node (node (lf 1006706695) (lf 954858784151683088) (lf 1006706695) (lf 1006706695)) (node (lf 130304007577771) (lf 138002668584992) (lf 130304007577771) (lf 130304007577771)) (node (lf 5436416017) (lf 936857579513495584) (lf 5436416017) (lf 5436416017)) (lf 16577896681)) (node (node (lf 1140973579) (lf 123155503644696) (lf 1140973579) (lf 1140973579)) (node (lf 9002857885867424759956) (lf 2097403) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 1827037) (lf 17181229094) (lf 1827037) (lf 1827037)) (lf 3457325)) (node (node (lf 31337759301653) (lf 139649252048936) (lf 31337759301653) (lf 31337759301653)) (node (lf 2056381) (lf 1153035862943596552) (lf 2056381) (lf 2056381)) (node (lf 1892515) (lf 135255768875116) (lf 1892515) (lf 1892515)) (lf 3506545)) (node (node (lf 8412526040113757855906) (lf 116560447045686) (lf 8412526040113757855906) (lf 8412526040113757855906)) (node (lf 57729796874311) (lf 1062930883167911956) (lf 57729796874311) (lf 57729796874311)) (lf 130307900154029) (lf 11543273516))) (node (node (node (lf 13356032135) (lf 1008918473160097808) (lf 13356032135) (lf 13356032135)) (node (lf 11142328850567594852366) (lf 16845684774) (lf 11142328850567594852366) (lf 11142328850567594852366)) (node (lf 15034097868) (lf 2097184) (lf 15034097868) (lf 15034097868)) (lf 2056435)) (node (node (lf 10035389081661512728584) (lf 8264925057125391384604) (lf 10035389081661512728584) (lf 10035389081661512728584)) (node (lf 101717107859607) (lf 8559955857719852957704) (lf 101717107859607) (lf 101717107859607)) (node (lf 6241820701) (lf 1071971072335528016) (lf 6241820701) (lf 6241820701)) (lf 3350935)) (node (node (lf 828746454143238280) (lf 8265060173910305767468) (lf 828746454143238280) (lf 828746454143238280)) (node (lf 8523341879) (lf 8559955859918876213260) (lf 8523341879) (lf 8523341879)) (lf 15906709733) (lf 139651063988259)) (node (node (lf 8486322024707295297670) (lf 139652339056726) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 128107132035209) (lf 130851816718356) (lf 128107132035209) (lf 128107132035209)) (lf 139654017663206) (lf 1144024269602144328)))) (node (node (node (node (lf 1335431) (lf 810731499300257808) (lf 1335431) (lf 1335431)) (node (lf 128104984289445) (lf 16845471756) (lf 128104984289445) (lf 128104984289445)) (node (lf 100344827939109294114897932) (lf 828753594659684384) (lf 100344827939109294114897932) (lf 100344827939109294114897932)) (lf 9224480056519836713138)) (node (node (lf 900812293645844612) (lf 7527028270378879615000) (lf 900812293645844612) (lf 900812293645844612)) (node (lf 97318457409704) (lf 1130538758749208632) (lf 97318457409704) (lf 97318457409704)) (node (lf 990909030104334484) (lf 1153022670682914852) (lf 990909030104334484) (lf 990909030104334484)) (lf 3350935)) (node (node (lf 99516071190661) (lf 123155772080156) (lf 99516071190661) (lf 99516071190661)) (node (lf 101717107974297) (lf 8560027915313891016712) (lf 101717107974297) (lf 101717107974297)) (node (lf 2089183) (lf 9076870042139403075640) (lf 2089183) (lf 2089183)) (lf 3490135)) (node (node (lf 990895282651824268) (lf 8265096203806836424750) (lf 990895282651824268) (lf 990895282651824268)) (node (lf 1613893) (lf 1153022669072302092) (lf 1613893) (lf 1613893)) (lf 15638257863) (lf 10939990040))) (node (node (node (lf 4630814725) (lf 810740295393411088) (lf 4630814725) (lf 4630814725)) (node (lf 15772000427) (lf 16845537300) (lf 15772000427) (lf 15772000427)) (node (lf 7449698375) (lf 135251742343200) (lf 7449698375) (lf 7449698375)) (lf 13798732086116386390102)) (node (node (lf 112710479093899) (lf 98966247473176) (lf 112710479093899) (lf 112710479093899)) (node (lf 101716973740197) (lf 140754334302278) (lf 101716973740197) (lf 101716973740197)) (node (lf 1108007568553951382) (lf 101166210285606) (lf 1108007568553951382) (lf 1108007568553951382)) (lf 3473693)) (node (node (lf 10268893319) (lf 8264961092519480180776) (lf 10268893319) (lf 10268893319)) (node (lf 12416524441) (lf 7674674271766769500168) (lf 12416524441) (lf 12416524441)) (node (lf 942181) (lf 134153707094086) (lf 942181) (lf 942181)) (lf 3342691)) (node (node (lf 1466531) (lf 112162266251316) (lf 1466531) (lf 1466531)) (node (lf 5839052807) (lf 1071934784021987342) (lf 5839052807) (lf 5839052807)) (lf 15638012073) (lf 810740302842593320))) (node (node (node (lf 2617368583) (lf 819754091852234768) (lf 2617368583) (lf 2617368583)) (node (lf 130303739076749) (lf 1130494776941264932) (lf 130303739076749) (lf 130303739076749)) (node (lf 53331750395977) (lf 1071965570347876384) (lf 53331750395977) (lf 53331750395977)) (lf 16577798329)) (node (node (lf 95667109314694) (lf 6641584557038233780252) (lf 95667109314694) (lf 95667109314694)) (node (lf 31339772796967) (lf 1130537662727225452) (lf 31339772796967) (lf 31339772796967)) (node (lf 1827027) (lf 9076870032243798425638) (lf 1827027) (lf 1827027)) (lf 3457327)) (node (node (lf 18143619751945) (lf 7527082324569524437036) (lf 18143619751945) (lf 18143619751945)) (node (lf 137451571396778) (lf 135249057988616) (lf 137451571396778) (lf 137451571396778)) (lf 1990851) (lf 3211639)) (node (node (lf 1368103) (lf 139650191573046) (lf 1368103) (lf 1368103)) (node (lf 44535120437257) (lf 90169885884436) (lf 44535120437257) (lf 44535120437257)) (lf 1067481769849749676) (lf 11678277678))) (node (node (node (lf 40133315338247) (lf 14227767312) (lf 40133315338247) (lf 40133315338247)) (node (lf 131403519221931) (lf 1130538757541249062) (lf 131403519221931) (lf 131403519221931)) (node (lf 5839151123) (lf 140753461166112) (lf 5839151123) (lf 5839151123)) (lf 14093884496544902529086)) (node (node (lf 12013723795) (lf 8264952078723155656732) (lf 12013723795) (lf 12013723795)) (node (lf 135801968320663) (lf 82472499068936) (lf 135801968320663) (lf 135801968320663)) (node (lf 15101304989) (lf 1062977067220303976) (lf 15101304989) (lf 15101304989)) (lf 3162439)) (node (node (lf 101165338624136) (lf 116559775957036) (lf 101165338624136) (lf 101165338624136)) (node (lf 17248526513) (lf 96766418747404) (lf 17248526513) (lf 17248526513)) (lf 16443613413) (lf 100066497314832)) (node (node (lf 57727112241189) (lf 137997836353544) (lf 57727112241189) (lf 57727112241189)) (node (lf 1044949476249747592) (lf 747680004065984534) (lf 1044949476249747592) (lf 1044949476249747592)) (lf 139654017630382) (lf 14227767363)))) (node (node (node (node (lf 1597579) (lf 1008889885857349648) (lf 1597579) (lf 1597579)) (node (lf 101716705222793) (lf 1130538755796418572) (lf 101716705222793) (lf 101716705222793)) (node (lf 130306155323533) (lf 11140382752) (lf 130306155323533) (lf 130306155323533)) (lf 1675403390463148084)) (node (node (lf 9597722763) (lf 6715389545532692463640) (lf 9597722763) (lf 9597722763)) (node (lf 12148170899) (lf 16845930564) (lf 12148170899) (lf 12148170899)) (node (lf 1098999269653250196) (lf 127554355527716) (lf 1098999269653250196) (lf 1098999269653250196)) (lf 3178761)) (node (node (lf 117108525670533) (lf 8264916056523206393896) (lf 117108525670533) (lf 117108525670533)) (node (lf 1515703) (lf 6789149491433807593480) (lf 1515703) (lf 1515703)) (node (lf 1585320401457348640) (lf 127556503011396) (lf 1585320401457348640) (lf 1585320401457348640)) (lf 3473755)) (node (node (lf 1818774) (lf 123156980039726) (lf 1818774) (lf 1818774)) (node (lf 117111747322053) (lf 1153035863212032012) (lf 117111747322053) (lf 117111747322053)) (lf 16040911015) (lf 756694358065217564))) (node (node (node (lf 13221568645) (lf 1144006672784883728) (lf 13221568645) (lf 13221568645)) (node (lf 8633859947400709554314) (lf 16845553686) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 12322920488879407054862) (lf 12348489760) (lf 12322920488879407054862) (lf 12322920488879407054862)) (lf 17114783975)) (node (node (lf 112711552835717) (lf 100065759117336) (lf 112711552835717) (lf 112711552835717)) (node (lf 103916265447589) (lf 1071971067906097179) (lf 103916265447589) (lf 103916265447589)) (node (lf 761939) (lf 1153022670817132582) (lf 761939) (lf 761939)) (lf 3260709)) (node (node (lf 12282159251) (lf 9371846801737359360040) (lf 12282159251) (lf 12282159251)) (node (lf 516139) (lf 8781478916191355863048) (lf 516139) (lf 516139)) (node (lf 1892581) (lf 129756331606096) (lf 1892581) (lf 1892581)) (lf 3309929)) (node (node (lf 88255274414891845003001860) (lf 117659824472116) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 963880284776317062) (lf 8707800029585975410702) (lf 963880284776317062) (lf 963880284776317062)) (lf 15906726091) (lf 918841537642201128))) (node (node (node (lf 10134560903) (lf 12080021520) (lf 10134560903) (lf 10134560903)) (node (lf 8707709976289488486540) (lf 1130534359360454692) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 5436448785) (lf 1071971067906097184) (lf 5436448785) (lf 5436448785)) (lf 140753999134952)) (node (node (lf 44531361898505) (lf 6420241642551826022428) (lf 44531361898505) (lf 44531361898505)) (node (lf 93694038668630720082395158) (lf 6789032397843495747592) (lf 93694038668630720082395158) (lf 93694038668630720082395158)) (node (lf 2056403) (lf 1044936280431722552) (lf 2056403) (lf 2056403)) (lf 3424567)) (node (node (lf 10330320810210796666888) (lf 98967589650476) (lf 10330320810210796666888) (lf 10330320810210796666888)) (node (lf 4094009373) (lf 1153049057083326472) (lf 4094009373) (lf 4094009373)) (lf 7315726437) (lf 3416479)) (node (node (lf 88859811120682653817520134) (lf 9371900864724097204300) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 128106595147973) (lf 140749300727828) (lf 128106595147973) (lf 128106595147973)) (lf 1957999) (lf 12080930868))) (node (node (node (lf 40134926016521) (lf 1144037459110920208) (lf 40134926016521) (lf 40134926016521)) (node (lf 96218744414351) (lf 138001998282822) (lf 96218744414351) (lf 96218744414351)) (node (lf 16309215443) (lf 8560036937906308562980) (lf 16309215443) (lf 16309215443)) (lf 141304358887647)) (node (node (lf 46731190542357) (lf 7822239228152575868956) (lf 46731190542357) (lf 46731190542357)) (node (lf 1107986675685179542) (lf 96766150311944) (lf 1107986675685179542) (lf 1107986675685179542)) (node (lf 1826911) (lf 108863999754296) (lf 1826911) (lf 1826911)) (lf 3457357)) (node (node (lf 1286173) (lf 123156845821996) (lf 1286173) (lf 1286173)) (node (lf 17181409464) (lf 140746883858444) (lf 17181409464) (lf 17181409464)) (lf 16443547813) (lf 286736)) (node (node (lf 31338833158153) (lf 1130517864806744072) (lf 31338833158153) (lf 31338833158153)) (node (lf 15772262603) (lf 11812388886) (lf 15772262603) (lf 15772262603)) (lf 7449944145) (lf 14362894422))))))
set_option maxRecDepth 524288 in
private def p22645 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x384613c8dda97f3099406b46f584ea093c051823e8d2b18e42ae41ed836607b22c7c6950de902260d78053010f163c5fc4001810e00040444e0f870e00bc1ce4ba78b7a17ca0b4c169174d383611d83569c1706340964e09835e16440ef4e078a2e067a702c73f0b59095612a824d06ad1b9e2af85ac8bf3166c32585510bf112ee1c883e10dcd12e625c84d7097530a60378c289c0711e425b4d77871e35da6ddcdfb00aa1cfc04286a58e461a9254ac0391bd500ce0d680328eaf06bc0fc81dd152a02121dec39107790b4e03483c085a30b4c1a582d08e6701bc6dd46378a7a18dc399875d0ead380661f8dff82b62f325fdc1b1008607320a7cbcd187e053c5fd4d7d81e604922eec01b016e35f22ecc5dd0a821762367c74d0d9d37f60d289169be306ac6f84dfb8b1216b26fcc58103a9123624684e29bef027c0614df58a220682296c4f50a5937ce27b852c9ae709bc3358d729be306a44474def81e604aa6f6c09f01ad37ae04f80c69bd3363c1ab8613054d379e26d835698570a541b18c2a9877133c61d4c53821a314a3b6c68d0a6114ce06b8235013e0982298c533099e14c2376c76d06921bc43764de38a2a12ca62cc2e318af1d9c36fc7590dbd314e27d81929877035c0d04c2b86660dea296c5110a59306e04f80c48ea31d743a84c0d836a08d40124bf985b6077a5fbc0170ab91d4e1c4805b07711d1635f87450ea52eb614e8356971306cc2cf855c952b17dc34f467f8cfe17d235ec6bd0eba1a8251cc5f70e7124d611982848eb72a541558a388e1b1d6438646e7807e0eba308c55d0cde1844271439b870e0e6a357c75b0ded1a466048c3103ee3052342c2db126906f60d681bc882f038c0748b8880670aac2b28033037d104e18686c30eb61b8a1e2c0f3024d032e28b86828193032400580ca861f19b431c86890d010866287821885df104c2608416843319b43458682825f133c0d0412982520034097409d836200f42bf82c50432074a04dc09d0012026a039c06d00e50826290867b03df359c39240778522365a03ac7590d5d01ce1c884b10b420f12026c5730751000e028805300aa013c03b807300ea038c00186e7175a2fe46158c1b009a09e40d98a4903de160c2d1859f18ae08240f3819902721a1444985e9113908260268ddb18a6081c1048c0d0d2230ea0f7c04d1bb6314c0d982ef03d607bc61d820705ee303462c85650b0e0c3a373c0e300a2014c02683911bc62fdc2d283c50a2a067a177c1b305dd1a462b2830f8b5a1cf434886e7061d378e07180531bc6307c0268dc10b4a0e440a383c49bc7378c0718053009e379c60f42ef84120bbc0f64de784f22ec26f2c48b091e138a6edc1b30b3208340f54c558c5a198a627c29d05f5311e024812a976f1d043724bb38eb61ce25d3c0f302911a3e3368684800b1d143734003974e0b5407180e500ea01dc0298055009e01340018001189e2eb46158c1b04f206cc0f781e70a7e15242c1859f0b32081c62b8c53181a159400285ad188e1cec34786bd037a09041218ddb18a92e9e5d3805301c6307a5d5c2530bad2e9e16a80e301ca013c0268dc1174e30b413c8bae974f013416a8dc10b4a038c029804f174e2eac1ee8dd0974f0b5402681b30b4a07b46e080e300ea01dc0278de304f609e41068207176e2ecc0028ba69bc7038c6174de1871e06c402580249bbf10642374ddd88f2138a6edc4190bad1d561ef86c08d2b1a543aa4dd98b02012c1d64dd78e461bd23a0c75d0d791b062cb8dd08d2f03d41ab40058b0a158c0018001000a16b40578741037a1a5c3604dd584e60d5a1dfc391077d37461c883c09ae316742d2828698530e446e84c198a0a19ac2f184410cf61c166b8870497572eac61482791831374e33681ef0b3e168c3424dd18b4a0f026e7c5a303d9311e6238dc1183137360d981ee9b970dac6aa47018e021d8c392411f823e04340124dc9821204640124d5589f635526e3c4f9092d37161c883c49b870e442d283c49b8306cc2d281ee9b7f11e424e40058b0a00126dec7630e011bce3ae86f29b7716940f64db98e4a1c3e3b1870e9b6f1acc393469b8d361c12365c75f0d951c5e39787168d331a643894db589fa36ce1b281949b630d8c6c64d5d89fa3572002c0050002158c1cd85ad0de61d7439d4daf80f62c426d6cda11b5716f42ea4da9852636523b0c7610c09369e2cd85ee9b4b08cc1434da38a9615442f74da18a7e15042f74d9f8bc636646cec6070ec31d843b187469b37048c1d3849e8e971a6c3a54d998cd6142c2f186749b2f0d8c1bd4d9586620dea6c9c3271abd364605e81949b1f06d40db83569b1b08cc12f4d8b819a068234ec69d0dba0b8a359c75f0d6536260e0836704b11b663af86d89b0f0e4c1ca84e29b0b11d42554d83853a08cc1b383569b0312f46b14d7f86d2044c0c94d7d832a06441b4812a9af7046c0bb4d798272067a6bbc57d075d35d635d85f78eb61b0a2fac5f50a9217da6b9cd6d0cf535c63a68768827b04f40ba4d6f84de35b63b486d78e9a1b5a368c7630da135ae07980249ad31a9c6b3c7630ec135961bd834b05f5358e260843e9ac30c946afc36106f535760608d5b86d60652354c1790156062407686b30ebe1aa26acc4511aaf140c2904d55822a064a292c09102ed148e29284bd0a45) (q (ReplayFast.packedGroup 6 0x3c5e62b86789e2b046c24c4f138b3e07a2788cd670cf53c3e23e80f89e1b07d46574f0b8bc619ea784c33506f53c1e2bd81d281170cc404581749e0b07041664f0386c60a441c04f0188f212d2170c1d905c13bfe1fd843e9dfb046c1674efb8bca1d82762c5431d893be619a83829def1a3477ac46d0a613bce13886e18dae1b823b0c7610cf53bc637d84149cbf166c72f4eef863e0dea776c5111af13b66335863505363b62775c31f06fd3ba62d083bc9dcf1c1421d4ee58a160fec76f4ee38bd219ea770c0fd030d3b7e33d8705087d3b7623c84949db71a2c1c041218242064a76cc6ed0cf93b5e23a84a69dab18d433c4ed38d1a3b22768c29b0dd13b3e286852e9d9b0d6c27680b31d97040c0c54ec989e614ba711cda11c451c5e38b876a9d8f15fc0e74ec58aa2174a761c3131abd3b0602381cc972b07841424b8395c62e0c0ff8b949d7f15d40e74ebd839e073429f800903d53aee27b81949d7301b41df4eb7863a0dfa75ac5751d6700f40e843e3835a0ab41f14d6b80ca35aa758c59103b93abe07a82a68007021400180009d5b0d6c14d836d04623aae1a486d304dd3aa628786809cab121472a4ea78d361c623abc0670ead3a962c585ac9c3b152c70e4e938b023a4a10dc04704353a8e28a81a08c1f183c1534ea180820e3c2498025076202dc0964e0b8082382a74fc0470afe0b240e94e9d8b02012c1d84e9b847e0d5a2e2c5c5047d3a6601780848b0b16142d64e9784f20a5a714c029009e38a274ac213058a074a749c04b075d3a4613c8dec9c0b1a947024d778ae60fa40224721809235da022c0450e41086e10d85751d1f0b0c0e9475580de1d520d6c2ad03591b0603686c09d1b15b41cd42d38b2e0b4a0d6c56b03593a2e1ff85c6976f0a7417e43e3976e0c32169c3e305a53a262d281ea9d0f092c1ab405980b20b647164e7f806e0f2c73f81ac9cdf39bc39d4e858a7e3742741c53f03a13a062ba81d09cff1d0439d8dfa9cfb16040e94e7b8dda19da73cc03f07d6025a73bc58103a139d612881d09ce7017c0b580929ce300f40e64e6f8e8206b2736c11306d239ae27e819289a709f406b442d84fa37b2213c42709a610b25fcc59100b617dc5fc81dc8eaf0a0c3ab4e69863a0dea733c51f0d261c9a732c5a303d5398e24983b09cc3099414b4e5f9b46192a176c2ed02910b0602c82c09cbb13cc24b4e5b8a2e068272cc10f01f1395e2b085ac9cab15a41ce4e53807e15cc1d64e5186ca064a727c29f01f139361088061012d392615180f88ebf1d7c6424e3389f2125c26e84249bff082c030875880af158c02b872e9aef124c6bb4dd38b3216e26ddc5170345366e20080a68d8f001c3634d918ade16e2305c6670c16199260cc68d07051d8e34385308ebf32240fd8c788eb309ec3abc59f03d51d3602987568e6b0f4c6dd46a986be1aa2397c58b1c65104e02984128e5b114460c47238366374a390c38f1c9114d602c85348e3f05746ff46f189f2366a0c3c179030d06fe27e8d90835b06b40df418982f206220c5c1790315060e0bc8182830b05e40c243b987120ee20eec1af03b9076e0d781da8cef19ac33b467d8cd619f233cc66b0cf119d633586748cf719ac33d46b98de21ae2356c6f10d591c76397872c8e0f1cbc38340078e46001a37fc74d0dfd1aae3a686aa8db71d6436d46938ebe1a4a1a4c75f06911bee3af86fa8dd71d8c37546dd8ec61b7229ec7350a79133639084cc8e371c7426647198e3e1332375c71909991a4e38d84cc86931bac1a440078d26001a725c5510ba9382602d8e0885a70e441694df9836237e2019c201006501361c7804c8c2f19bc30b423f836a08fa340c66d0d011a0e336868283d706cc0f541e9836607a2202c393080907560d881d483a706c40e941cf8362073a0e8c1b103a1079e0d981e687570e3c1d543b1871e0ec22e3c6710b8d0f0e1c883c2854f06dc15341cd836207321d6c38f07590ea61c783a885ef01ac17b44b18b4212c237ac1b50de938460338e10819719b40654dc180de37026ecc38f1bb1392620d83ac9c8f0d4417d4e45804a15340f54e43826a00920efc58b035e38c40ef426380c206cc105827903d5097612e834d04c5390610f80929c7f018c6e24e3d824a2ece00d80c28d8716243618bb31bf538ee2cf85ee858307ec16046f789a212ca361c1af07121b0c37b81df07720b54250814885d70bac1ab4e398292006c06b4e378a261a3a71ac59b0b7a1572104c50504111c4e2668713095538ce0fd80871c6328e42d64e2f8126373e00580d685ef06cc17b8dce8bbb13f42ee4dc38e4e1c2e3af870a892301bc6e1448d892212321cec387073938b60d781de858306bc2c582c08deb170437a4e2b8b362e9a714c0d901051c4e38987590e39389e0348dc48e6f121c385875f0ddf1c9c28d45bf8b7e138a364c6c90a7a1bbc39b44b1872201b425883c29c4b13e424c43c18b2e0e4403183c09c47164c2dc475d844216e23a1c75d0e8538862b484850c41104e0fc82db0826021a374c7630dd20d2270fc5b50ab938762a885f28e6706cc3994e1b82ce026224fc03b0125126e24d84d1093d386632484b8875f0e3c1d74e1789f6064270ac5410be5384e1b2818e8a730be41a5837a8a6b14e429a82c185b2077a15cc2c105720d5a043c1af010d) (ReplayFast.packedGroup 6 0x804603505783b20c1c58f46778cee1da436b9042a0ab343c602905382aa2d62827c4651b39408e02f81488eb30ca43ac50138d5603ba779c6df05c9308e77982e08eb31d641b3837a8eb30d9c611829d202a4134403880305223dcc4cf89ed204627c41b885e50a12072c31e8fd105fa0bec3b4814303ae1d6436b826b14aa404a811cc2305220a741b3866d0a2e408a611d04d209e0d9c611837aa0a301840f64c23852240cc3448c2303cf079c79c806b0335308e4cf89f10bca17d4611504f86ce0dfa826c2951ac1410e2f49042a09719240a382fc83d307a46e081e700d612e2824c44f01dd410e06882709b070a740e58d830cde410a320c27d0c811c8e28b8722a08f0a7c07982caa06740cc4e950458a123f42821c29d1b0619c47ea501d8c5a4072820c62d02360b4281fcfc713d140f62cd864aa07711bc2e58c5ca07303ec08d818709de27a2790c6311e4140de22a86a88bdb145c6c3855d201e17b4146503588aa03b208bc117059540ce4a581d9133d3b8e2858ee282e301740328170a06306dc80450158ce240520e5c367039618ac1664e43826e390a817c05d012d3c3e09a8f0ea01f03548074249823a0922816c1d9182d40ae304858ea053068404f8ff4a04f01ac0f550258a2e35e2811c357034240860518ff4a03f042c08e8024a03b0b4473b849aa03707b41465019828a067a80bc4011fe91c8e39180671cb5385629f8e149fc317247f05015846e0d5a809c22f06ad40461a8834d0599403e0698024820f041c012500d87ee10641fa46178542185a2c7c58f0069402e16682cf008e074271bc62b0ccd19063208e36a0130a7c0125007821600927ffc2871ffe0a22802c23905193ff60c98ffd0329400e0218e80a003010c6fb4fff80ce07b27fec041018d3fee0ca8193008237aa7fcc0e516ed3fde15083569feb067c0d0806501ad0ade1b382b71d0d38e628b8fbb033e068432080651c713fce00d81489fe301746dd4e3f87f238fc1f84fef80c2079a7f6cfbb1f46032a7f5c2b706ad3fa628b868e9fcf17b42ae4fcb89f63f2a7f2c44b1e493f8e11b8e8a9fc311543024fdf819a396a7eec6431f7539d60218e7482430da40904fdb8236126a7ecc39f09353f5e2db86669fab157431e81e505f518f631e86470ab93f4e1b481929df702bc7ba4ea186e23bea73fc57d1d41082633582088adb15b473f45dd801617727e8c3711dc53e462808d849f0b15847c84f77888e3dda7bec1a71ef93da62858f689dc30d7477040038052000a782c3671e090bb607b82ec9dab0d7c7c24eb186de3b52748c0671d213a3601b8e8c9b2308346c84e5580b63ac201ac0351ca9048627d81209f9f0d946aa4e638afa398a73bc04b1ced3ad610e8eb49ca70fb47294df9809637e271ac6831c6a1a027c2c4f11f093f36288852e9f97064c0ca809f023d3f260f082f89dab142476a4fc789de3d6a34ac4f10d293f1631684989f8713540cb4fc18a0213ac28f4fbf942e138a7dec51f03de19e27ddc5170d0113361fd84ed09993c5626784d70c5a3c527dcc13905f13ede024848d1e351a560568188867b18fc34a42e780c2082c04b42e585ce0cf41724f6b8a0e11d47b584a89cc7012473143c187da0f027dac05f01e6059c0a44fb38b3a17ba7d8c0091ba13ebe20c85d2837b00dc2b681bc97ef00645fb4fad9f5a205c07f88269f5b040c08088109f57158c1cd4fa987ba3e9e20c8dd884af010c12b4f35808e3cd2710c04b1e69163e2c78e209f4b059c04942578af6095c0e84fa38b3617ca79ac2531e693e862ba82170b713e7e6ba81bc9d2b00e404b4e899d2a074c161849880df01bc7444f8f8c8212ca2bcc579007e0fac7c74d918b3236427cec03b02e53e6e2c985ee9f3301246be4f9780aa0ee27cac5bd17113e4e1c7839107e93e462c385ac9f1f10641d64f8d8a92176a7c5c2db12551af635e80809f13103c1ec839a9f0f16640f54f85816606227c1c5790aee12527c0c5150c92051c25b4f7f8ce2170c2714f7d89d63b820a2c141028a00927bdc5050cd605e427586929ef30e3c1c984229eef13a47924f7580f603c27b4c23101a23da27b9c515028e067a7b8c3f907e6165c6e24f6f89d606a47ad4f6d8272066a7b5c43d0d361c5209dc5150276067a7b4c3710bd235ca7b3c14303353d9627581a91eb63d8e6db851e9ec3114c2818f5f89d606a47aecf5b1b6e1482398c52301da1ab63568730849302f40cb424784920cec1234f5b86be02ac0c44f5988e2109a7abc4750911329e58c8ca703fa32027aac5510c5d3d4e2bf81d49ea3190428986809c2f045470b4f3786d23cda7a7c4750dd53d360f082fe9e971a2c79d4d6f8bd235bc33e41e98b4607a27a4c6db0a623d1e27a846c9e8b0d947a1c3350d1a0dfa7a0c3351e553cfe149837a9e7b1a342974f3b86c20c9c1bf4f3980ce079a79bc113031d3cd62bd81d097770c0c5dd4f3386c20dfa366c35b05360c0c0dd82b30d9a09220e7c57b039d3cc61b28eea9e5f18c46cc4f2d86de3c2a795c36506fd1b6e28786870a5d1b3636d86cc9e531c74793c4510a353c961fd84149e47142c3b04f21826212aa78fc1e305f13c2e2858f0a98330cd460c4ef18ed61c74223851a8e931c5c25544c78ec218142638ef10e913c7614e82ce9e3715e41d74f1985c6))) (q (ReplayFast.packedGroup 6 0x2a46da90eca1ff43c44a550fd92fe43c413581bb0eb22c7c87dcb7f17f6304a87ccfb904f23db2878c1f121e143ce05e81908d930a8c87941db835e1b240ed46118b42184280bc4d9202d43de1b28380a1eb17a422550f386423f2215ac0fb056943c613590ef86ca0ccc1bf50ed8bb231d4875c9e30b9625fa871c4f90856438c21450e98eb22702873c57b0ba51b3e3678356a1cb006c00a80d6a1c70e7c23850e1860a0b8a71ec363052a38f2768c36d1da138f63448e3c8c2b185424082a6a1bf0a9417d4c5986de3f5431a813318b1437624b84990c520eb286dc47118c542862a785550bde428286cc5df0ce9435e18282b29fab14247ea50d58202243a869c5151c0543460d881b3044d376e6ed8664a19f0c7c1be426b84d6252a225c3fb089610fa12ec5e30bce26820e1c1c3017e0972866c53f0be109ae615826aa19704cc86250c985460bf2363c3890d8d431e19082faa0ff368c1464ed9819609f472d4e5f8b2e1572705c34b05f92ece0208bb31c1538f6199837c8d8f016c3638e54986f16dc1154c358c862916344868082c3058435a46e9808238f2367c47d08f60a9a2e2c2810b8909ae135894a84e33da44bf426b922e2c7c3ac833304d6274c367868913e209c44cf82930dd204ec4f686350bc630dc72f8c348dd327044678305184d09c64e0835d02f225fc11882710d4e04ec4f646cf86661b3c861899e8d9f25fc3ac89c106ba05e4118836d04e204ec4f686a713e2032c72d85df019a41fa353c36d0bca142476c427186da25fc11889c105360d740bc88cf060a03f40c18a450d6109ae19987591382245c1ae897f163e42144f8827104d6267c14981e11aca14e431886530c92233c113822b13da03f40dc80710a12060c35886b71ace1aac367867501e217f41234271866625fc861899f04d708c484289f10eb227041ae81790bca09ac35886a70306033407e8f6d119d09ae1b8866b1ace1b44374826b0532075c825827105f535960f082931ac914e609c8538a18b0dbc31a8c591d61430e1498382867f09642bd833e9c8f15d40e9467d84e6391a19fc03d03a509c631889ed0a1219f2136c271067e09b2860c471193942fe3148666a17b0d742778103030d42ee01d8124972f2e5c5fd8c969cfb012c73e50b980ba035a85bc29106f942d60068015012542ce314855ca0ef41dc62050b18c7a188e1ca838f0929187e06f8afe8a6f188c29b861e9fcf17ac7f341278012049a857c3c5211d41ae1678047059940760098009018d360600f80110185045e0e2811685cf00e4173475986521d62585c4f90856137424e475986c20dfc3448d8106c20dec149880710061d644f885e3203a0dbc4e9829d1e3e41ac70690890c4e2c2a80ecd8106c20dec4f885e30a161154149894b0eb225fc78587610ed2172c35589e3203a39b46da88cf01523dd280ec7690d561d943598d8106c20dec22a82930eb225fc58f891701e240748444b0ba0160b3c1668da1008e024c58550ad94f6035402f819aa157133c0d08a9502ed40162a6859b200a0092835c1391f7209e48358dd4965307ec59450a9897e12aa853c239016e366a852c4791b8f0e7c6e34f1f82863c7a851c5770ba942860da81b3050d423e165908f03a1427e2ea842aa13b15ec2ea4fd58c6a19f2313c29d0c56189c7ea4e0d8ce2383284dc27f05f13c8e2f184551e4540fe23c84f9073e125281cc5490ba940761af8759207e40e480e5099828604fc0125097a12a01ac1424ff78cde3fda84ac289050a167c0f64ddd89f23772849c00901ad41f683e88ae8b8b028c2e25089a112233a48fc8a500f6247a81ac8bd00f624da6c0c3291b01092627e836904910b7616e815e82c301d40b0500782420da427e8e6d037e17748034d81a06a1a246c05035933e424c81a5007a00e3f4a849cf6913e1424630c80fb1ead423e165857f059d423603681489b0336041b4837ea1170b342bd900a9adf142c6b7508980f6252a843c03b024d291652286e8a10b1a247ee508380ba024a265c5071b7a1c3c21f84cb095542063448f3aa0fb01ec4924d81922e267c83e903501563f7c3538dbd08aa179c6c086a8a0fb245c4cf9035046202ac4f883710bca41f483fc26f0da21a9a83ec0d1133d41ee28a8147034540d63ac897e8d4f1a9c81a4b23840232ba58fc97f0156245a587cb1f161e08045914b07960e2c0460b81fd188141e609881609e1b145c6c344c788be0dc42f284c6991313bc83c4c7998f232247868b2ea0e303340764c79a0e207f41018c789dbf142c76f507981fe061a83bc1f7182d41d62378c2ca0e72ccc65981f5191d41c658881f7163941be2a685530bdd41b62cf85f08c2f02b40c240a789b202d4053447f88fe18ec3138616a0d7136c0d15069853a0be27f8c05f1fe1419e0cf8065034141961b3811d0176063a53dc09314f600ec0c7506389ae067a7e1cc15175209a461a4c079bda066a53dc03901250b5e4fc8a7b040a2a12133c2d704cd0b0e01c8094856f0d9c15b825105863f0a57ec05d1bd92bee57d81ff03f2301a57dcafd03e62bea583d06303f607e458350639842081457e42bb85760d5a830c29f06ad39ee36e86b084cf0db416d82671cf5417e5d38532a0bb066c717c05d1c5d19de1b88676a0b732fc59481ff190519de2f48676a0b3) (q (ReplayFast.packedGroup 6 0x39942b9856f0b66150c32b864f0ca60b9c14884270e8a11c2726cf9d1c99049e00a81268e8b13d43a28f3b1d9e14bc76b84d91e8210ac8598bb31d2a05da76bc6db1dd6192a625c3cd02aa34ec2588c0488b3193c2b786530b6a15cc2ba85b30cae24f476b894308b23d5c44d893d0e8a251c1cc8cfd1896057404d8b429eaf1d144a3839919fa349464c82ad1e7624c276ec4f31db91d162798f5688b3250c49e846b08b114de2e5892088b3116464e8d3f1a82346c68085cb055a0e640de87450a6d3b5e2da85b30ca63b5c49e894b08c211c46a14ed78ca6150c2ca84f51dae3bac36d8ecf0c953b5e32985730b6a16cc327893d0c6243fc4a3836112620d9446e8363124213d441e80ab123e1ac4387852f1d9e13fc4a483b51dad43fe27a8f57892a135c2974dc389ce14047ab8dc30a3943f60058009011e2e422dfcf830ba619c42df50cb8536432a87dc29506c639a287ac5171cb6067c09a900ea1e711442f18d590c0b18143a5872a8ddb19ac11886ed1fa143c61ae81868a730c7429c4d658636359230bc4f10c2d43be19b8fd69e1f04247874ee386e23b8a7bec35d1ef91b0e02d86c29e231414788851ea1db2d0c1ea8b50a1d313ac3d9418986be0622820c32f208139160d98e44a1ab1c9c29050b38026002406145a58b4a15722e3c2f7096508f611e85c69fd73ef45a18feb16a10f0e29f83c29e233c443925093881e2dea15fcc79057e2a144fc81fd14cd423e2748942a113028c1ab507f89d620c214fc00d053e043c847507d8926109265cc47d197141de03e816295ff2bfc61881fd1829407e1ec8d1a9f7b3ef468f83cd1a693fe67de8b431fd70f2c5a34fbd87a60f6468c4f8d89ce1fe278bc5710aea0b32595c36f1e2e0ba256ec4eb09d2139c48348ef8a0a3ef220bcb2b11de105c0738adc9cb30da481882cf059a06c480f4ccb89fa108a112c1b1044932e614f8e58995f15ec7594c9f8a7e3e32649c4eb09d2242a63fc4e910e131ee83b8c0a975313ac2738910820f010408342258366089259dcd2d1a7a0f4c5a44b1780c600f404b461f9752187c6164b13807a40ba15fc2bf1fd52c3e58b8b3b162607dc1018b0e96772c5c10281fb161d2c4e58981fd18f52c5e58b8b3b03e607fc5874b3b997207d459d4b17992631fc0fc8b16965f2cbc64f81f704062c8264fcb1503fa31f2597cc9f16a207d46654b2b985a3fe457f4b1d965632ac657820516392cae83e8b2f03f62caa83ec1fd03f2337a834c06500ce41a2804cd8f20120d5a82fc1d919690b861b682e09fe713a427389dc9eab14042534c4180263fca611c62521651b362e586cc97d3302c75f8c4084d709ac0d14b919b9205da12ac25521ed0ad630c82b4965b15dc7aa85d2963f2fec760818e920315bc6d546d389f606522e2c57b03a90c960358dcc85e337e40ea857b084509ae1358356839b073467a42df89f6125a15bcfdd1ea20522135c2f50da5073616f8fbb0196166c28b81cd06ca0dfc72d90671db20954192826b056e417a12acfbb06ca0dfc28b819f05e2419c72d80cb0cda1b4c1ab85c504aa063c7a8816891df105c59640e991de039c0748ade91df2e440718b3691b70aac5f441cd963e073416f836306fe3c0c1c0829506020c7c19a832920fa240447788db05360db40ec8fbb0196396c31885df019a308a58fcb1f1871417600590929fab05ac0cf4e39a16a408a6fec03d01252c7e16f81cd05223f7458f83351c712c7e77e81cc8dab0fd423846d381ee184e30982a6839b073479d89c105be073448b897f163e3eec06585171cb618c42ef8d79033e03344e9813104de267c261ced91df109be14d835d02f208c41b6826f1d561b4c36a84c30d661b2c36f818b048a0aac171426b9db20a5a0e6cdfd05be145c0cf90671cb6032c7dd875904d607c43ab8fd51db20e0c1788f510cae0524348800d03993f5616f8e5b019609ac0f887570a2e067c7dd829707063054178903285bf0b7c4f84ecb8a16034487a4c5786de18d47ea8c5705c1247e1ae84ef1d951b8627e811121e50b7e48f905d1e06267c2f2830106c60e0414a831f13a640cc37082df066a233a370c9d3053641fa16fc37118b227b428a819f034204c406682df0dc209b282ec91f1dfb0d8c1bf4d6d9ada09b25cbc62d1df9247e48f833520ba247c79d813b06fe0e0c1ac836512fe270448b8b1f13a627b40bc86a7133e0a4c4a581bb06062e5a353c2310d4d417648f831d02723adc1c1834b1f7243e414b820b02e9247e48f8dfd06ca0dfc82e907f8652270282ec91f20ba37f41b290f7052e42b41bf8301063e201c40188cf2112274c14d85e308aa31644f68515033e06840a0827d201e2d340df846e91b722640d288daa0fb22d40d288f6a0bb43bc48f8dfd9bfa233a477c8ef034a22ba480c901034a22f280cc515203140d601c816e923f247c4f84f13a0fe0a9a48fc91f06c63c4c7f7c33506fd3c4e48f8f0321e23c4c48f836321124172789c91f1e06247c1b190f106fe0c7c1358f131fde2c32789d07d206a17940ec8c771e2630927f7cfef2066309282ecb0d14f6017c82e502d86de3f52798c0fd21a93b1e181902c988b3b1c0e78bfb1bf23b04585491fa1d243f487f83651e6243b44b38303188a0cd4878891f18722c348568296a1db43c43ac81bb21f6) (ReplayFast.packedGroup 6 0x281410b89f8800719c433783911cbd00065fc80010db616a41158a8f0dc604c40f8866900560e242c4805507a6000c017856307c61cd439d87390e7e057437985f70d5e383c1cd83b909da11d41fd8507000e1c6c34c84ab01122902003c17b02fa27cc0d7800680070f4c2c48a6b038a2a9c02783d300aa162433687390e7e17dc35786a503ba38b41dc826505aa12842fc8aa50872288c0328ded1426291c0ae8002838b022451c81c4805700040158a9e838b162c027c6e713b22a8a015ca8f0dc607c42b183d9009e00ac379873b0b5a3a942b5807314ed00ae0f883d90ac600ac352873f1d4a29ba015c1f1151e00ac1ec81c5038e29d401a8a32838f014c64a896a838b158c1ec8e0f090607c43718a8f009e06c402380f314de014c4b5814b02ba04ac0e38a490ce2138426d84d507221844566404f87b2158c2c385ad0e7217dc0448a6e80570f642b1802f03e219c4337857f0056161c2d6873b0e721cfc37985f70d4a383c1cd80890906101c31781c503820b242ed8a3314e2056c5d18085141e013c6f58a20805715fc1ec85630ce2138433784db09aa06c455583910aba18442c185ad0e761cfc37986a51c1e00ac24182c90c5d00ae53b8a3b00a6056c4b54001951e1b6c2d4822b16b22fe412886e3005603cc0f88a6f00020c442af856113b22b5a188c02907a63a9439a873f02961a943618e2900ca289a128c02b09261a8a000ca8f0db616a41158bf904a20004129c15d14a50946327855f0ac2287456b82510842327a000c1f1151e1b6c2d4822b16b22fe453783d300aa0ecc32785830dc61cbc75287390e7e17dc35281dd00020344216859b0622094c1288a190bf6286a188c1f11d4a1cf40028df905520c42216c5a7143e28bc032842c805729bc64a83d30c9e160c0f8866d0e9a00ac51b474d8e6a1d342af85e704ca17d44ec8ad48d470f4c02a83b30b02012c2d486db03e219bc1d88e930c5e0fdc15482c9083628343518c9582b628da351c0850d4600141884c4b8abe1cd2602c27d0be92836014802b14192fe636d8a0297e32c6c5044b598db616a411589d9072f0e5c5ac85fb158d164603283cd0b22014c39c873f0bee1abc5fc86a51c120ee400d896b05aa12840a5814897d319b48374be18bf62a4a5d1c0290abe3e224ecc67113b12e063388b658cda3eca5accaab153e2b242ce864e963719c42fd8a0713b3094c84e496b87b23a623aacac507a6280a3a8ca0315560f3454f46e595560f2c54f46e389b6067a36dc2151505193e338866f03620e3c2c0855c8ad716242c58a6c8a6b2b1c2bc8aba895f31047fa43ff8b9621c21f1c563079637ea0b0c0ff02c232221e0c5e504110c36288819e85b3017c01d8e1a804f194c0138b810db60834667408193b234ea013c6530c9e25ac5c0802703e20f1c2ca8d291aa201644ec8b591a7600bc62584b1180a0b6467a83e31f423292013cb810ca602040138ccf04221d545b240278ca602040138b65170201661108cf4804f194c32786a11aa2009c1e384b1180a2e040f8896b00fe16541e08b59194a05540d88e931bb2120c02c82af17e20ef41c7863b095e0ffc2ae405985b20c3437180590bee14d2013c96b0ca60f1c2588c0505b22e040f8807f055a15ac1e08027075e120c02c90530619016637286e30ea217dc02c43ff87fe1232013c02700922c6c1f146a18ca62b3a040c0811702088436d4081992a194c6bb8ba317022f845f48ccf0ca6193c6a88b8112d6014c01481f10d4202040718c6e8d4300a40f886a10e8206b4652821719e932563298b5897c3194c5f0896a97d3083467a4be196b205746374b81878e2dce03f85950b712d965ac8d3b07a2350a58dcb5902b62fc2586d05b03f207cc58d49d996b20f34694475d84a239da3a9c251200518861f7875c8a7716443a940598c4214ec02c49c984ca39524d7c3b5168d25ae32b86531a1d21ae1588be08e8b302c60b81f516011b6e3298cf48adf1acc3938d5888b313d436d424189f210aa03fc6530cae343c3298575194a01fc329864f0cae16cc2da845903e60904799885f0ade0ab4666456f85ee39340ba424183fe25aa03fc5a90ca6165432786570a8616cc2ba856f0ae616d422c824100fe21ac3a2896b81362d623a2c76d16b243fc3a2846c90d7194c2d485950c9e195c2a185b30aea15bc2b985b508b20904232807f12d621ac04d8471169d25ae2388d0890d7194c32786570b6615d42b985b50ade16a42ca84590a86090423290c10ca6193c32b85b30aea15cc2da856f0b52165422c8543048201fc1c1846503e63cec4358d4b055a11cc5b28ecf19b121ae329864f0cae16cc2ba85730b6a15bc2d4859508b2150c120807f039a0e0c232886b03523cac47c486b8ca616cc6318b0d184a3b3c239424190d63ccc4d782410136230403d83091602069479589048483090477e896a84833ccc4d7886b048206ec7a089050156276474a8b73170206a418181cd1dda27224eccf33135e06ec1208c9502ea172c17b89d90e8a276c0d48afb17d1440e0dd8309190944061bf838306c60a5a87fcf5701353a568598e94992b05d417b8b19992a2c6459e81f31649325664a81ff03f2320264acc9503ea32ea7abc3631e853b5e27c849490d3118423388689a9732746a582ad1a113b3e2da859500c2)))) (q (q (ReplayFast.packedGroup 6 0x40038e770b920d541a782bf04be09ec083859e84f700040038e770b920d541a782bf04be09ec12881078002001c73e804b071e0d4c26f81b1020d09ee210827b15611086000800707c22c5a13dc2bf0b9200040038e7706aa0d3c12f800704f60f840008e7d00960e3c1a984df036210d4512810780ba027c0498de11c86041c07c42d78002001c0bd864f1cfa000c2c982d707da3a4c04d811b084109462198250857f05ec22280070c9e0b2415f83ed0006164c16bc9fd0862282215fc2d70002001c73e8445038a3a74164864f069e136c1a982bf07ee2e5c62a86470c8a37f471c853a8a6b000462a8e7c85af001c22281c51d3a000473e8581071e19c427084db09aa06c430882d682f7001c327860102f617f45428593151105ee0388445000e193c16485fd09260fdc2ce817a8927164c56443b98b4a389216bcc55057f001c2c0804b0002135426f8e888437169424c417d80e20d5415f82d682f718042fe8ad281b310c4569403188622a22003c00701b2000c53f80d9000e000c0188445092619c43368669155e17f40bd40d98062001c06c8aad0436180455740d981b205f41dc821b0ce22d9456a421b80621114249821a877317fc018417d81b200c4222849315a219a454240d9958a180401840518c022812018c00715760ee401880d9155a014450240d9800627f41f7827a80630ee455d800702fa2ab4018865d156d00c600385630b5e001c5468575006219c433781b10aba036453f8575000e2a6400085351cea1efc2078a1481b300040d8866f0ce215d42ae8007153207e453f8a6d0a6a384473a8a25142a103c06c877a8ac700d400085631f4229fa2b1ca8d06a616542cc8ab30b5a29b20bec3b902f90f9602f8fa487730ee40038aaa87730ee45c08ac887732aec2fd803084f700f400084db042f40bc10b809680a300040284031800e00c455789d914fd05ee7cd8ab08063000c2c386710cda3ecc01889d9158d00c60d8803104f605ec2bd8a8684f7000453381fd082601461f28b16806329f40188563006a16145444031806a000439d86f3150e095c50880311f56101c10d40078b1e19c433686851f361a140038a850cda301435040078d0a1a8c13d80070926086c02883b30002180453881fd140e16441dc46a3800e124c10d8601150d167e33883550cda17bc2fa859f05091a862198a288d0b10c456446698ce215ec5d54591807a01741f8809680a3001c02884930ce216448738aa28b23001c0288a9b0b22180455045918aea001c0288a9b0ce219bc0d885fd154a164c5f4855c8b1f001c55d453b80ba068a028c00700a22aea10dc67121cd0146003849304361024205853b00a116262188ad48a7700042ba853b04ae39d4543453b8aea19c42e98a1887c7136c16c819e877310cc51540518002001c1d9803500a1086e000800709261efc01a893b076619c433781b107e215d410d405187e224f2003c03500020f8c2c7859107722a7c5478acd000e08140fd8a0314de2a0c2d18dff04c62b2421c8a26800f2a3c56689f50ac216243348e570e761ce439f86f30bee1abc352800700a228dc501853b14de01842d18e650ce219b42f78ac90872289c13c8a828a77016c16081df0a7628fc16a84a11f6917e6102893c80a316240178e0f00a23e5c1cd84750a0e0fec27687128b230f8c5668acb0c9a2b3a2c7c3e3159a19545674437886e1baa2c1c1ab0a390f8e54f83b90b1e160c00084db03422c4c26d81a1033e00045648a030eae29bc0fe859107c50ee61dc8ac48b5b0bec0fc86848b1f160c1dc83b3006a00043368ac5153e2b241fa803d0b5a027456586091b4216940e98a370552163a2d6c563006a19c43368a8f0b5a38ec53745ad80b61cba13dc6710cda09ec83644138826281a2d2c0471d1d161e56889d91509160e1dc8ac50bf62b1c4ec8a82877315d41dc85af0cda19c42f78ac9036219bc2ae85e30b0502260fc80888b0719b4407456b927e1794491441393b227e21dcc46d0a6a2a0a10dc5af0ab9084e33885d2806b0ee401a864f0b2a16640008e7d05520f1c74982130842086c5668a0314a62a3c537815d082500d610980350ea114d600084e109aa27643a9842a8927000427084d5084a095c211442d9556280c1e88aba8843135426f8fc487730ee410980350eaa2ab21dcc0350426280c1e98aaa859307146ec4251886228b2109c21300ba136c10bc05f0345084e000803d078e025a0d7c1af0d8d071e5558ac5079e14d201ac3c7000200d458b81c6840f000c54241c58002138426a8e210eba10a201ac17d038a0f6c103864f0b3a2b242c080010bf600d47108ac6840f2e0455285fb1546276453e41c7838a27ec327859d14120f1c0018a050bfe27fc327859d1412000473b8581000628141aa834f1f52011458d825e838b05f41ec81b1038a0f1c0e3866f0ce20e442ae859d14122c6c4fc41c780022c5a0e2c17d07b20f1c7428063140505f65628003836215d4001405180a205544b5417b8ce219bc1c885a4809f19c43368e3a806b19c45438faf150100ae2ff8a88800300041038a82800f0f2c01a40018002084c5414001800e000456240078b6206c42ba8003042e001c338866f0c9e157453f84db0cda0d4c26f8a9f079a1a8417d8a8b0b6e1fbc3f1863509661faa003c0010db6) (q (ReplayFast.packedGroup 6 0x317217cc46f18bd0b7e73a8b0e85af0e3c1ca82de85930c4c1be42c586c20a7418982ce857f0a7418982f885070ca479942819b6e148a13dc3711e21088e5678d86843b2bec3a2421383de146a0bec21d03a500de0f9803680b305f43b1817d08b20162108cb3101c62e320e2c0db01ba2b8a06ccae701c62d9a02cc05908da0fbc008817d01b2007c062866d0f0a07141098b7f04221fca109c011003e03141098e5b0032007c06b8ed9171d084e3c28019003e038c06d8ae901ae3b645994211815a1eca06cc4f701b1081e1488db082fb154c2a685ef00b216a40138211088a084c3f6880f0fe60fbc28585e30f0a09ec1408223040e05f2140ca09038909ee63b8b6304470374303844b0e0e1d3a109c2110aa615342f7802707260e5427a84690fde178c2888ac909c50846296880f0bc60e3c2a9854d0bde1514008801f0ba61fcc2248d471a3a103c5cd8df3018905f60e28c7680b301642a285570d1a1444297837f09e60d84044c62f0ccd016602c8089013b009c3f64089866a0e4400c8011071e39041fa405987220064008838f00b20fd419a83330125021e04e8ce880b30cd401387790652009c3c983330f7a15342a280190022074c346831f03da1a440d290f70f4900de16d87b8805f13dc2974027871e009c13d82c5006e00bc1108088806f00dc13d802700b2084a01bc27b004e084c1118211043a088416281f1071e19643298ce519ba321c6568cf119e600dc02d817d010d084e109838f058a0f1c14083cb177a154c2a6838f050617bc21c8d22850711b423884f501b1084e109828185920f1c15f8d4c8427006400f80d7058a0f2c164838f078e084c69182830501084e109838f058a0f2c2fd8d2084270f1c16b841f04250c46267819285af0c4416b841d04f6009c1e38393072a0e14271851108e10e162a98545069e0d540008ac50baa088412c4311858a0f1c1c8838f07961b941c78471038a34a2164c391071e1b9456242138a8a084c16442d78aa615142e942c988e6071477a42c587220e3c68c827b004e0b1469683d51a6a088467442818ab6154c2a68545004600640088557003e11c423680d70bde13d414085ec858b0e4455583c71a760afe0e2847084f7004400c83c7012e009a044cceb07923392017c02f1a360f2c69e402f879e0f2468f4027878e15342a28391071e09ec7de85b9071e0e4413d8fbd004e0b1413d8391071e33fc1e68cfc804f07c41c7839104f63ef41e3854d005e0f340138d27059208347d08cc11932022401686c50e8206b415f8d24859309ec01783cd071e3392013c27b071e0e440138fbc805f0e3c1c8827b1f7a009c1c7839104f63ef401782bf1a6d00be1c88d3904f60e3c68c802f0a9a3ef41e381f119d208347d08cc3193605f404442c58cba020213dc391071e09ec7fc82bf16a109ee1c889af0ffe15341c88b55168e09ec2a98395058a2d5c25985130bde2d4c304858d0ad20e142f1876f0bc218da162c38f07223fe40138b50857f1964040417b8a2605ea13dc38f1685094e233878484a3404c395421b8cb2188a103c5530a9a17bc2f18a54838b0e4c1ca85270a52138a0becd75035905ee1c883951f1d05ae1c8838f0b6e02441fa4155881a3132083c5e318d1039635c84cc81b319b42878d86813b33cc2528bfe80a316f42e08288809705ac811403581ba30ba018c3651f9500ae6188201184d00a620c85770752123c24585bf0a4e11aa003c5bd219a174a001c0370739000600080031575000600080071cfa00a43168001000e39f401482c5151e3a7c7498e9d07d60fa41ee841b0832280c5628aab158e283464a8205189500a600080071cfa0ca4003802b1d260fa4562800700563a4c1f483eb0c9e00a420986630b360142014c00700563a7420d84191d260f741f4864f006208145658aab142e158401482530e6900c654880310cc500ae547800700560f741f483eb069e000473e8353059e043c08d864f006a2a0c3ae8ac5140608142d1889b02aa2b2c5558a6f142e28fc2b08310806b001c01583e90a6900ae00080071cfa0d3c1a982cf0236193c7d3802b158a012c62a8001013600d42fc80070c9e166c0008e771f4e0d541a78581008a2fc412f40518bf62822025cac515223154018c59b17c100ae00080071cfa0d3c1a982cf023639dc7d383550b02011412f809b0c9e00d4547866d1406124c01582910ad500ae2cc81f914dd000e0188001000e000c327859b0b4201440258e210055012e2c48aae8007000c02580310b5214d40034083877612ca001c04b0006001c2c0800109aa137c04e821a809711140038e9d038a2a0a018c003000e00c41f6800100a22b447108a848063000c2108445000e000473e804b1d260b240188a7f0106046c04c805d0b3e0942041c34f06a618b41674031800e3a4c6ec80030002160426f809d0771000e00180310106081c53f4083800600c453f80070c9e167401540038062014400380011c422abc001839715a100c60288445000e193c00083b300620b2471085890b260fda018c671000e0e3c337858100622e24327859900560362018c9f901ca015402880070c9e000473e80350cda2a1c5338257142200a40188a85005605f4041869f0bee27242fa40318b2600c2072c051000203945438257142101460bd82d700a2) (ReplayFast.packedGroup 6 0x2b1c35d85f703ba17ec13285f515910abe10081f714d101561c98acf158a2a0c02a82210cb20b641f182ae88432a3c1568aca85b32b145678a8300aa088432983930cb20b641a98001069e0b3411182e786a60bec5478a6f08422b3216cc00106a60d3c166822106aa138426a859905ce41446c885b904c20bf42b982d908560abc563842d936e172c4af405580aa280a210c1f31f150e3e008863105b60bec3ed842080ab000452e8ac515062b3c1c98433041a01541c78653159a194c565835305f600041a782cd151e29bc15682db13490e3e5628659159d01565628a83159e0e4c21981f1071e1d442168d770cb200b427084db09aa137c5478acb1556294c7df81ad00aa057407186bc871f2b145418acf072610cc2da866f0b2e19c41c744338002297421984db03fe07d45348e11034110ce32c800106a60d3c1668a8f15960ab449842af800210cc52d8a61055e28c2219c75b055a0ac451a44218b62387a1dcc05f01290e4e567837915050e4650183db15750e3e5fb8dd0867300ec02f816701290be62298d56848f06ec123424d802215ec7ca420f9e521daa0bdc70d0df90166284866b08ea139c28d87251ace1c3c33c8675094e0d0421b403788ce148a013c64902f5008e2828461003f084c7e84019899e3fd2008c78500b2201c013820f101e006401b8d5d002200dc1b1844b0a9a007c148823300ee3bbc1998ffe8033178c008805908960be2008c01100b2201c0d5879a802301644038019004e00440d487b28023112c01b801102d6007e02c880708ce43a440781890fb1006602c8807004e00dc225801102d60d8c00c801f1e1230ec01b844b002205ac1b180230032155c6bf8db3180e093409c82a706ae2b2440785e50fb10b5e03d80ee84830c4c627423f8a0a3f420c4c3710781004601b8363089615340088291046636a42898ffe802300dc2a680230032004400f8dcd21f639120b5c2911b4900de0b58059006e062429a8806831310cc2228059100e08fc16b84eb0aa615142ea87d1099a3b540c487f30152090216bc0370f6508fe02c8807004e0b5c11f87f885af05ac3cd423f80b2201c01b842108661114281851d0e4e1acc3928d670f66322419c835f1e161f5210dc29307e500de00c816b05ae004411f821b00460d9427e819302560ca46af82930a8a07441bf8393071e154c2ea842b015200dc1dc8059100e10cc2228515072205240cd8785019a1e6c1cac1ab0e610e465d6867d0c9a404211fc2d702d6086c01b83b909fa0d942a980230032004400f823f01ae064c095851503362eb40a442d780b211bc219421b872a0b5c27d821b003205ac0088093086601641c8838f0da90e5600c816b00220b5c049843309f60d9402c8391071e0dfc23883f50cb6188a16bc36509f60e541998f3f0032007c06b82d6872b05ac02c8807072a0ccc1bd8293094a06ac3c244a58f1a1e743b88f690f1d0b5e225839118d2314421c8bb084a71d7c29381f3164505ae0b5843300b2154c2a6854500320e4c1c7825303d607b47b68d7904f2133c2948d810ac5094e09d82530866111402c88070ab6154c2a28393071e0b5c18e8f6d1f7235e409c856b019a0d2c2678eb70c9a129423790b102ea10ac03880a90a7603ac3c2453b9f1a14ec355872b0a350b5e21980590aa615142c082d71b021754120846e8b0301644038f8d08661114129813b0a76146c3928d67101e1fa475887fe8ad70c7409c82fe8a5b09e42964563a13e11ba2b0c3710dd914ee2828501100105ae0b5843300b211c2249c5051d4110ce24985530a8a0e4c1c784330baa332a29ac7b3034e1e6a296ce0b1cd114a61b28e688927154c2a285d7041e124c69f420f80b21144403403780b2201c01b84d50aa615142ea8f790a5100de26d81a100b2154c2a285d5006e0d541a784db09aa112c00c8393071e007c296842b1b02035c2388f93033e064c0b38a7b05260a1c107837a8a5b0164237409d86e217a40688ede806f00dc04e83ef0f0a294c51380dd1405088e0008a5c806f136c26a8019003e14b470880d70526088c00083790ca629741a982fb159a29bc01b8a8e8a5b0d3c296865d06f514b626d84d5044514a62a985450bb611442498abc84b70d5412d4527995607dc66f4513863a01da164c3610591133635987271aad08261b782088503069c1408f7c88170d8c7844409881610245be44a58aa615142ea44938fa2172c3f9424187260e3c120448f86c63b6a245cc4921263172235c6050a45096e000825a830b03ec05481848897154c2a682530bdd10d614889348867154c2a2838f1b02175421343f386ca0dea129c059100e009e0118019004e145c34482b682f70c847a6402782f6009c129816b0ef206a420987a484a71a2419a83831db244020bdc3f302f61ffc28084130f6613ac129851d0e4e1acc840843287e7104c3d98519071e1fe41cb87e104a60fcc27c839487e71fcc21a86b70d561fcc01387ed07220e3c3c280ad01e201c423783f2886b0d7434a878488671ecc85e87e0884313ac27387aa883f116c43444138d123d02207c6ff0e550ade15b819e881b1c0428d43cd834e0f321f4c4eb03521aa21e6c51d1b6e3df21dcc4fd1b0d05860998160873b04e45db43978c5a3f6a1cac66d1e190b5e08a82d6870b1124792437d88de))) (q (ReplayFast.packedGroup 6 0xf9c2594099836606c45428a5903ee299a010c1b3036208941088d8f06c20d941ba82fb0042196c199808101320e3a010c1b303620ccc040838f0042026615286908043005c0078333013200841b983ed178e1e5c3ef849b0ac615f217dc2111b1e0dd477c4021801e00840b6812484231f34112837b06ca0d8410883eb070606c40d9825303e217242a78547001e06dc00e85b90ca60fb41f782fb0fca12c40618426896306c4258842c87d70d641b0836507061f7c3e190d10f5e05e40d981b70d1a1a2432988031016431c28287e5053615842a987d6844b08941f5838306ca0d84199854c871f008400781250f3e1edc3c487c101fa0e3c5e3454d8ada3be40d981b10a9a41cc3c4456d801e008477c812517bd153661c815716650fae1c08225836a06dc1ab837506ca0d840d981b703620894129821d0d12194c17d83eb02ea04c42a687c50f8e1f4c181829b218a04ec3e4454d83621f7c3f284b183760c0c64243eb801e0084092858f0f2d08961ba82250f850e3e3cf81a70f110dce0408ef9054b0a941f587a2854b0a94010800f024a06c42a642a58aee1e82108cd8f06c20d9410882a506e60dd41c784b10ada1e840408ef90aef1f2c0d3878a8adb003c01081b101023be4092854d8a9a1f043ca87ad037603f45ea454d8ada069c2a6879e8adb1e242a6c1bb0362323a258c37506ca0d843d180811df20fae3ee81a70f210e3e6c7836104220ccc1b9c1b3036e06c41c18775071e1dcc1b9825306061ddc32982fa871f1dd42aa8547036606dc0d890d10baa19646708cf9055a194c64090c71a9e0b6c3bb43738aaa151c2ea8ce084230844152c5550a8e175461942119b1e0d94007801d01860d840d981b1010215341088b8d191632c40738ced06e60e3c67b81f7054a0ccc868438f87de3d642394373836632c40d88c8b0aaa003c00b8559036e0fac73c8095066233841c190d10cb233e41568653071e353a15bc36306ad02062b687970ada15dc2a385590b0a18bc007802102560adc1d782b70d1a153c2a381b3001e005c0d8853106e60ccc2dc80990cbe16242588b2f01010dce2a785470706199c310858e856f1a340078017003a161c0498511056e3fd429790a109aa363c1b9858f8b1e2ce40ac8aec8b1f1c7c0ab8be28b1316240a8815717851626576814d15ed161e1998fd68b0b14447694577804215b4007858506ca04942888ed30aed16160da81b70b0213541ab45818d1a3f322bec0fd0f5115de3ef856d0f2e1fd40808bcc856f1a1c00b80210a220ada2b6c68d066a3f3460c85310a9e151c2ac84cf0ada14d40bb86210ccd15ce3438f4881b3071406c40818f761a34040456d801e008427984f7025915ae3438f508acb0c842db86628a5713cc295456381fe04043d1455d80fa05922adc4690a5512d625984b50c6204c478c455788d214c22a9c2932141031e007801d018639ac063454d8aaa151c2ea42a58f6a02ac3cf428985364382126c23305120dac1ab82a3054a093405a80bb004915162248efe8a7702bc05688ea87ff0ffc42340ef81de1ab429045359da618ba294c507089e149e1da844088c7118c29144e1852635820c9c36509ee3aec24c8192838f068483381c6899b14041f1421b8666086a1aac01b002a0d52252c3fb1496399a217c66b085e10c434987650ce9126618684371be9093611982851b1a093412c44618a1e1a2c340405389323e6424a402d805a07d40298f9f1c59112e047808d004910de04f8041002110ce3218ea8884316f42ce805487c7139c28f43d988ea1404254435386a60d3c00082cb0c5d00460088d6a8063004401843b9802243d21c9c01120310e4600890fc86ab004472c433d802240c219cc01117210c2e008900885cf004461142d980224262160c0111c850abe0088626848700447f342238022401a105c011201d07760088d82838f00447e541bd80220cf20d6c0110c7905f60088e34828b00440a2411f80223722042c011023d016e0088c0c80ab00442ae402580220092027c58b00a615940ff802d009e38b402a8085060a39bc75240558aca3812027c58b0aca07fc71840459ba215242024033807a05f2014c001152e298c1568ad8800b00fc1d54003800600a40028055072600041a7835314ba2a3c2b28201008a2aac6fd873b0e8200cc51b8721059a2b2c21081ad125a00b4501820b1505000e014800500aa0e4c54f8c290002297454782010aca19bc555856d1bf60aa4210873b0de61d040018e8d037a120c31785770b962b1a022cc29000900a60028055005201540028c290b522aac3aa81c70bf6013c564402998521b92002c0550b520e4c567800100b6001411481dd072229bc5478223140600041aa84e1069e136c26a835309be0f6452e8acb153e15f43908029008a0b2c51b8ac704c23efc15582431235088e00085a90452280c0008353069e1864166805b07a62974555802d084206b417386bb096217dc1608a3e83bb01542d4839300020014114893d00b7000402d82af14b5016e000820103f6295a002c05507262b3c02d82230dc60ce41578a8f14de28dc01982ab0d7e00140ee82db0c9a2b320eec30b151d016e0008a5d00aa0e4c37182af0b52135433684df151e29bc210858b0cc612c4555805b0ada2a7c01f83b902ce126451b8f1b0066) (q (ReplayFast.packedGroup 6 0x2a4057870f0f9e12a41b58131097710240ca44119c2606dc40284e90a0211741c3838d07120e2c05484110df21c3c254843d82620f8a1efc22303350f0e03183c302e304546aa86e102e10f0e2d685010fee1e0c37084e709fa0e1c1c68389071639446d980fb016e121c11184530e12066c6de80cd087905c670b834b016e3c3c111801702e2066a112c1b10335018e3cc87b10b5a089403181310a02066c1c4838b019a0f0c018877d0356114c2788522878701a402e83890786054462843c387122d1a112c5ad044a06ac3c142258b5a14041c4838d09521a6439484510a45071e1b281c680c706dc0318804829b090c7da4063844a0e1c0a68a9d044a053424184a107120f0c55480631402156c52843c3844a05341a085550a120e241e184bb07be13dc561455b89ce0e1c1c6838902a2055c2cb83d889ef139c1c3838d0bfe3c4433d81570b261d9225dc38915510f0e55483e11401053627385090cd60e1c1c6838b09ee16743848487029a399a031c063078612ea2aac4e7044a14243358387071a156c2dc84f70b3a1c242aa45b9870e2a7455c83890b720f7455445b98ab60894273850909420e1c1c6838915521cdc0a68eb91479156e11284e70a1214743928a5109ed0f8e2048e50844b08940db855b07c620240d587868b6b0a0c12a455b8ab616b60db88048ab708940d586890f0d15560a6848689e31c0421e43e38196177c7dd8631071a0e241c58507094e1c5434d8fdf088508960db838d07122014406850107c61c943878225095105ee1c3838d071605ea0dbc1b70ffa15542788389071637d42ad830c8aab1a342aa455b826203347b544f7871a0e2c33585090dd513c62c287f682f713b4208817b090d06de28681b709ee3cf20dbc1b707ce20320dbc50d0b5a13c40db81790682156c3d341b78bc6142c3358389071606dc3818d8b088513c63d884f10fe116b628684f51e7916761c683890b3900960128017074e125a2d2c3bd077e14fc00483ac8ab70e241c584490a16156c78545a3853a412a2cfc4491dbd16760db87110951165e38885938e16121a2c8c5e308aa3b7a2adc5e31dcd156627a855a8aab1114298454f8a2a3c022a3c07b0612059224dc3611759126629186ad1ee9112e6898b5f03f2334a04ec0290982027221bcee11cf60a220dbc38b071a1a4a0aac155036d10861478b94850f0a4c7e48f4d03c20d4431890d9050d0fa65b08d1703f2335a0fac3e9167207d464843e983e607e458a4125802e049409580b50da50ee60238e46871f3c2c22a8d9c8563119c1c7422b856240aa007c00f04550e4e00784368723003c2254339801e1082198c00f09310936007824c838f003c0e34193801e064a008c00f002100c6007803085cf003c1dc42d9801e0e4a160c00f07210abe0078338854b003c1734243801e0b62111c00f0581082e007849a83bb003c15741bd801e090a0d9c00f044506c6007820a835b003c0ee417d801e06f20a2c00f0359047e007817c80ab003c0a24025801e047a010c00f1cfd00760078054802f0094007c1b1002e003c0d9801d066207c41f48021054a024c2a34021804200742054021803a00822a3c65d18f11026267819e87d3007467a437386e235ca198c7c306660a9600e8d97004109a626d81a08407329c1018cd103ea2d6a101c20303ee2c920dbc40916f10556245840902a906d65868cbf192e07d45a040c783e6334a040cd13197e07dc64b402986e20dca00ec7810aaa153c0d98081100600743e180291016031c3e685ef0bc63d843d7836504d21642063c029101600743e1836305221f5c1348592805300a41b181b480531e04040880308ce00a43e6401d8f0202044018467052a1f3400e8029836a396c1b280cd07d21eba00ec7810102200c14a829300520a941bb8365003900a62a78547036615640db81a903561ebc3cb8365018e0cc409d8fcf1f7206d46c7862f0fbe1fec32587e5101618d401440818d1a0a0c040459588d21db2152c80b0aaa153c3eb85f10bca0a9200ec7af001e00743e680c301562dfa134c3790366003c6c784db14f209a40cf81f51ce6282a2c9c5550a9e06cc33985f10bca16466c784b189622a4c0f98a72818f0da408980c71e6d060e0c18afe8b131ccc2e3422b81aa034c01282d90d91089e115803d044d161e17983568afb06c4012823900b63a0c0f543118622067a2bbc0652112035a244c4ef020612222bac07f217d00360068009029115b67be8db70ac1158e2b790bc831b06345d942af86320aba1e0c45307810d4e33783528ac3069c7e04553860a432a1f2c03b07c915361b190b686ab00341aa44338d0e10ca019c5750065096e1a7825a8a1f173c7f144b18002297a134c00114c9099e13482668937168c80243ed86b61a9a1f5c3712085077618c81dc86570dc46b741178656045a1f3c6891ea1021641e84e7128e1f0c84784eb11ba13942338fcf06ca39446d9889b038e02a405b81ab0a2a145c0428949129e148c3988725019a359c7b38eb112710e5e8208e77072d06d60da81b70cda0d5a1e0c0d107d10e3e2758f5c87030d7434a43758a1e1a0a1b9c46707810bee1bc8c24854b06d40db8a5506ad08960988e068307197461c40998156060a010c021069e0e0411283330042197404c87c2844b00841a7837a8423) (ReplayFast.packedGroup 6 0xd5a313c44710e1188e2818544883f11cc20f8c5a8a970a9c2a581ec8b470c642d145d1888e21b22e7c447103500762e885cf0039156e2ad80168c43139c43b45c39e0e170a30cce7d07e91496292844a885311c42128fb70851094612885228c231c946b38d988577000415d4461816a1182302c5af0b660072300c5230d5a03c2022c04509c517de7bf850e89e311e415284f1074a3b5a2adc05b1b35118605d8054862302d418842e189ce0b8221bc4e913c90dae833805a85c313a44ef42b9888e21ca130c05b06ad05066de81da824b14547b9846106d6357409282330342067c0698055017641940c78d5b008e135413083571d8a3aba092c4610bee14540cf8141038e3a8c09d8d5d1ee614642ad860110ce214c44088710e46116c09282b9086e0fcc1708295107918060db88228ab73a8c0668d5d1ee6219c429887106de156a2ffc3710ab517de0d585f70bfd0496833836b01ae40a400581251c2517fe09d83e711a517de0d585f708c10ae628a819f0282419c832805b205236cc70984d5057117de09d8d5d116216862dc88c28b033bc411f44618276103e6f8840e882b06ac447440f9062069c41043af8bd235b47714015802a0024095401b803603d474d439988860a12177c4e90732147420782ee862302ec00b426f8b9610520dec6390379043623e810c831313a40c441db8a0603442f38544820b08cc1b585c7020a08940d88223014f029c0d04105826a0414188417d85620ebc4be81db10f6168448a817d13de09bc4ce80ab1dda27442888c190d1a160476982931e7613d44f38949137e278408186cc84df0d7c0bc85e506e208c43358df51dda03344e88eab053626fc1b08f4282fb21ec0ed83af12fa0ac42d0891502fa02ac7ef8f4b137e118431882190bbe0c34776813104de27420bec17d133916860c982b193da0ebc43d85a113de14142fb891503520ac22fbc87b03b60ebc4be89ed0b4227bc7b4899d0a0a119c2f089e10bee178c2e589d106de1d822d0c9ed10f6119c1d7897d0b42245427581a91fbe1aa22d0c41303b50ebe0ed8f57075d164e7798766875f0ebc148840b03b50ebe4f6887b03b6164c6ae8915035213ac233899d03120ebc4f7459383b60d8c2ed81db10f627841c4894913da13a4233899d0b2624540d480ad031227bc28b90251cb6274479c81d920522dd22c9c99d03b60d8c43d85930b4117ae2a18e4a8ae719845b986668747028c36784e287130d8c14a8d9486eb076433b42e789ea16020bec6871d520dd42f5817d00fe0b9c1c485730746023c1fa45fd823205ca2fcc22509ae041472445f786ca35e42eb8f6c8be302f46da45d38ba60a9a045c4fd1b6a1b8472880b7020a088c04580bc8bdb0a446c945e189fa36d43708e51016e041411182248bbb0d8c2edc2911e11170e73e842a8a4b081459443af866a420434485171c0e104c52280cb220204d47158fa31fea40a42a085c30016438c0968525075e3d622ebc4cf1ff5164e70381350a2e419c72d90250cda171c2c9805b20520d5c7098eaf0c26174e2a585510be63fa22e3c1110176384a2d0c5b913dd076e466825510f6076c0d281931229076e46682550326168448a406380c6076a29ec0630a7916fe11a8242891701f4824415582aa122a2d0c5110d1a0a0c764812917a603f407f89b88aab0a542aa43f187e2168471f428986da0a2212ac25513d916e676587051dc516d66da81bf18a602dc1218224886f3fd42ee846e84d7405413590e5054d0f36344828285c30c1c82f42558b7e0b8443d88cd08ce1a242818437137e095448a84eb079910de28b8a45061e1a2406581bd00fe0ca471b42e18b7e1a242da899d210a27441b68517148a18c443d88cd08ce06ac48a84eb0b7226fc7be8305053610dc35881310dba36ec17080cd12921aa471e897c8b73421439189d1133a21ec46683290b7238f44a4807b20ae3fc471c80931b9e36ea2dcc5b910f516fe43d88cd035627bc04e899d0ba6119c10d89490b7e26fc18485c70522357483a45c7937e25241b2897d163e06ec60485c7182516fe10d8949119a06ac19480770a4625f439586ab0b7d174e23389ef0a0a06ac1588915052213ac29087270d663df41c589be813b114c04e45c786f2302a2dfcf751df602a46da89e085632454158897c8b7b1a2478145b9922a26741e0897c8b5b0a7487c459d83760c0c64b45979bea067c09a81b08b27419479b809f0445156e2f484471dc9155618d83f289ef03342a242f385e6110e07b806b029104360868dc6871b0a441c5c3291abd0e262d084f6822b18b481f4063871216b4031838d071620342818f7b0e0604521c4c5ad0a06018c2758179071a0e241c58e5b019a1a240658fbb0bbe18fc221869b0e323d4427b8ab485d318b416242e385c607ec17444f79b8a01cc0348dba89e3191431d801c878714541e18ea28347145402a81a2895318c452240bd816e02f400b448184620dca0bdcdb507263942031c06302f61ff208ac5e3022905ee2d6817b07123a8c7b980cd0fce0dbc396441188f23e021e1c393033d0e1e8148db482f7018c0bd880c836f1a242da417b87ce1ff2085c4810282042c727411587120e2c228843a80c71ec403183c3036e0e1c1c683890f061fc4402845d0a0213a420880fb022a1fdc243817b0e12))))) (q (q (q (ReplayFast.packedGroup 6 0x1c94393872b1b7a1acc3558381071a06140ed88f2830b02b430b80ff1eea0ca44a789eb052a18b40c243818e4e1acc0d58381123110f63928d671d62219a20fc6350e910ec621e816484970d9477782951dd60c7c090829d0496419480a81cb0cbe05141d882cd176e090432c83e500de0fd420f443d82c603ec21e42e986ca3bba167c45b0b22141427484b884970a7418f81cb06c60b3c17482cb06a6092c5d64591814a05f229ec33307e506160e08671030a0b4225cc51b09471c943938d671b7a0d0633583fb0bc63664785843b09460d0434944218c6a0162052c4211186029421081ab10e1029621088c307ce10844f280a50842146425c836508a211bc10d853d215a2c0c03d89428973114425c458f80f60c1c0b144b98a0a21c464985210e4e1acc3928d6700aa12e47af890a897312e42d18f2d12c512e625c88e4896b228440d8f5f1115108625a84210a2a12d42c880a5034203342c7851908de01542e585d90c8233b22c8c4b50a2a06840668f7307f6164445f857b11a5164640c88230bc60dbc76f458f9ee6015440a889f07f60f9c454857b86de164225ac447096a06ac02a851908de17641ff8d3e896b114425a4027828e009a13fc49b04fe0afa25ac0550a32176481d853d0a2a13a40d084b5019a0be43928dbd0bc6188a29ec0550a4b176428c83ff06f90a1e18d8286847b02bc2e58fe48313172c4c140a587ce14940c480a51325062629289e4814b14940c48055014a206c7b488a0814b3a8c0668505035608f411880a506e514ee0ec88d88a4b14944d18ea3019a116c28284e90307178c0c145259d4603342748503088e179c0c1450f911206a440b44f1911e13960d48820842714141098674885f3b544c1442188ba173a13dc31f05f906260c4842104f610ba25ccee112ad108628c845108de0f9c21044b39bae14f213dc18904f619a422885e3041212ca13dc50506e217a433d87690d3609ec2608ea3019a114421f44b39ee62622217c3e71329062622384e9031210bc2e583e721e6268a217c18900aa254a0c4c189085e12cc25ac3e700aa260a259c0af08ff0344398442f83120f9c44044218bea179c62f441d8b96229a206c5cb12d10eee29d883301662122192c4b906490b1e2c7868a85770b1c15d436980aa05f2175c23308410ae61b784b484cf142c217425b8cd6099a11ec055108108ae22982b883d3114c40d4183881a12ca092c505003d04761b4811d031d029643985e510990216201823c80ab0154781805500ee145402a81250342034c052848c80ab04ec02a808518560d8c09283e7030617d425b84e504b608aa02ac08518560d8c1f38eeb0bea07a402a81250c8e139412d8d5d0c7611fc00e841c830701bc0f48e19219e192418f806b1bb50216615850f024a015461583e705d612dc04285f504b608ac2928ea306f238bc0c1425b877616bc12d4085906a20fc042827a85d70f9c615805506c6049431082eb09e23bbc0f48ea31c5e060c1bd44f1985613c4287cf7303d113c61f385f5024a0154615862105d613c41bc85250a1e35742bd8e2f1d4515ee583860508fe18e40948bc9178a07e457545259856049428c846f08a23a8c7b98e2f0cf913c609284b78a3213c2175c835107e09ee2f2827a84c3184c130425b8c8a169a0f2c23303ca096c17544b38a063bfa126c2ad10d5078e148843503c6093207cc35101f2016a1c0c9e50702271224bc03f0076125a225c16b096d10763278c7484b719bc00e825a86d705dc73183f483eb07d431f81ff03f231f20fac1f5196d031e63d80c703f64162063cc1103e63082040c081018e07ec1008c828673112c2928b4103fa32fa12ccc9d04b208040f98cc484b3340c0fb8cb4845740fc28782a4840f034419540c7818e32a20b5c6c10965015602a85f6810731245e58c9d0456318202ac0551d46034c0418077014b1454148838d04660f9c1b1831f0666195426f84b3033e0b642c480bf02d6081c12c8da30671020e02a8125052214642378453185901567518c2b027641748418ea300aa0d8c092808306f64174872851506c60c7c19482d920520dac05284171486137c20e825e81073a8c82e857b00aa14642378c1b082d01567518c2b00aa017482e813b012501561bc8ea31856190c2bd83e7024a17d482e851502763dcc0cf808303d218f428780550d161a14583821d0b66181423f81d280ab35f402a83c48c7b1464237863c8d1738045824685912600a444e4683987e2c140fc8c1e8d03133c26c842a8cfb07a461e8b0303f23072338c1c120223622305c4e91185022630580888c7f07d459046158ca60fd22bdcd5d0a3211bc31f425984be15ec12c44df89be18541ab466989d2264a053c235014d197e00083631d0d12e60378599204e3862192cdc10ca6166419284b88c9f31dc28786050bf631ca323c51908a2436a2fbc12518dd13c6228864689cb1464237845118c5123628c846f08a2316a02ac5150c5a11e481f8e2509f23b5c3788003091a17dc02a449388ce124a041c4e50a2a2ea46498479207e17dc278808305490156200805521a613c632284f08c8f11c462d46438a3211c431fc1250c7b119c62d463b825218e45e9441f8a32107a2e6c7430b99107620e84e28ab7156c05c80168c733eb4416881d01fa216a31bc66d0466) (q (ReplayFast.packedGroup 6 0x11bc8148c5d1732384c07181671695022e19a83f301160a5a030c8f903522dfc05680ab12ad006e030820f003602761b18517186a0c3c3448a450a2e19b47f6823704d50186107885f041e006c0db8519013a1284030409d87ce0952030c51904aa140447c8f6512bd00ae6f78015180d006e107801b0056357430b401b841e006c015c50f013a129a00dc20f0c2e0d942458db509fa06fc00d80b71ca20534015831f0666079c14b90f70cba31e421f402b841e0d9424586171b6a06fc05b84fd1ca205340be801b00560fcc03082291d22066c03580f3048605220a6c14d00df2bf40cd401b9bf200041b28db509fa06fc8148e5103aa3d4c26b85410036125409540618a3216a42db85b108a211c41de8061102e22e41b885e9071d018626583b51a5900ae107829707e6143c03083c100de3af40158c0880df094c7388b1c80c3083c14b83f30a1e17d475f8061087e01bc0fa8e2f1f8501be329832500de3e1c0be806b010d01861078ebf052e3cac1e08c8f19c607cc0ff8cb3166601847c3450f8a1e069c0d58826878320dc46b83c11235027642f809d1389132e42c809d1361129e2e78816867306d475f8338887f20dc44a809d1265108639384cc87d7119c35442fb85f63052107c3cd041d0c4e0518016847f08fc39242678e4a1c3c7c88876847f114c06884ca824b1144092421589d605e423a805904ce129a107c313042a083c440820f047e0e240a281e70352307c4a781d913ad08fe107813b02fa14042338f5f1305083e09d817d0a0213ac10742178e3a1c1c6b1851a842b05bc48c816f027605f410a8389028a108411f87690dae085c78a81a1019a0fac2ff882a87d716e41f5853b11f9108609d8145071205f408d82179752108441485e90c6a1144109411b864e046c3168f151af63f643788216842b05bc09d817d1b260c9c14b8831042a108622981ef9dc607bc2104215a08208546bd44218a022ea428d416f864e35fc73681131e6e05bc8554313887e0d842e688d3111e122c410850502fa0c4c3058467003d0c4e09081b31aba0c4c2288f691146108444f442b8856135c81445cd8b9a141431181211dc602743b586211e51188e2e6809d1061173609789191b6a02a444081ab08ff114c23f448b88d60292189c31320d23d9a04ec1ab013911ae27e8e510786065221fc43f025e20840d4809d0c2510fe21f88811dc61dac38e882109d6069c6ac443f8352027446981a909d60be4395874b0d561c946de80d108a60f0420385030bce0b5c2458441087e11ac30383fd0abe37ec2e6873a8c2f04bc45b456f89d615ba309c12f11a517de31a845100b1043e23e810f1c49173e04e88b8873b00e46fb41cba0ba37aa0cec91913063dbc440414586ce0cbc14e839d039640540a2416f82263cdc7e980bb016a133c111819d217205ba2dfc13120ed168e45e88d10c6a232a012c4f9004915965d3853f1b550a9615285648b3f2cf4621815717c9163e2c7859f03f60814592459f99a207e45ad458f9a222cf40fe8cba8b0743b45a4404980920eb22bece1d1c2a18ba18ac3150e2e40b22bdc00d1af90c5628483148aef07f459f41538aee05740a98af88aef2cfc0a88c008ad726844ea81d91299149e23c8052847708ec6d344ed80e6198a269c44d0a4d12be0dd8936870b088c0ba40e5919e230c0728385104237d40668f73117e0fec2bd43858ad6234a072c8c30b0a0e143468283032605f4284866b1042231c44788b708ea05e405680e5123d0e160c9868d05061444833830d1bea208446388d3111e22dc2768219186a02b4620891f0d6e134c37f848f083a0e12219c5111c0e10cc2b584ae8a0f0fec2f1859e897f141c7a7445f88be12fa2b0c1791d9a11d4072453d87ce05f2292c8bf0c6a233228ec1e10642051486f44e9869a08e47fe44c79ee622aa25fcea1097a131a246c48d015e02b4442448d902202cc40a435386a6147222ec45d11ea0404483445d81fa03fc4d9441f8a0a0dbc31a841f097e23ba097c48d035604bc438420f841e3f4220fceb10266107a217c8630156258a1d8c2bb06fb08e400b435389961c9218ac1330c6a36120c4c36706320a7478e906b059a40540e582bb028a0622167c62d0ccd0a2628b90211cb504be09781ab08ba1464128c46f18b5092e0998288825f092c128812f0a02381c0988e5b019a145c27484470a361c943448a45019618c42ef84ca84a304bc05281a7036e2452125c24b08b61492125c12f014a092c1b1866d0a2e396c7039067029203dc31b85768497421409741c984722eb20e0c29d062a070416590911e09016e02d8bac831316fc5db41859bde4324095415f86320a740e58367202a05145db813f028604c462781f100f6057c07d8f1d059618b41a981c90afa2eb2097c519059e04bc44081ab08ba17640c4837c825f04bc0d58880825f02940c2817d0a0213a428f87251b7a2204097838d049609441d881db1251094627485010a3e1ca403a87251b7a0e040ed898e84970e34125412f89d2140428f872900ea04bc128894f07630a5429e425180f60e041d88309135504be0978555129d04be22e84e90a02147c39586ab00f63dd412880a9019a04bc6d943818266163a0c2c0a51102061448c81ab02fa158439386b3085d0616440845d035613a41b485010b06) (ReplayFast.packedGroup 6 0x1404228851b0e4a1c3c2548f9080fb046c03e81b309d60a7c090841520fd0a7e03e811b0366139c46381ab10ed09fe48a8eb1123107762c98eb083670f3408d82a900fa006c1b0827f0916140c0be81b3053e06ac440843d1e4d06ce1948361053a38340ee835503650a7e22888d30a06146c144c7251ace3ac445f427f80fa103c08d412391ce06a4421407d864e048c193836102360aa41e6801b02763c246d485030b5a0e5c0be807d122209ae48c85f7120501f60d4807d10ee17dc440425591d206a4423411b8552046c00d425186de141a124c07d120508b627588e883e3068411c8de683df0a4c11641ad939e3ac44f54165812216dc0ba84ed2019046e02783271b2616b40279081009e0c9c08d81239afe39b479b81132155046e027813b0a32046c649845108de03242ec8b7b18ba0ffc0b28123120602b421741658776279208dc04f0276138408d8ba902ca048c481804f027605f40d1c50100fb219c03e8f5f12d1059602784e102362ea409d817d0a02114429087270d660672091c17d0c6a0dbc477411589ce231a087c2dd02c9013e28c804f025e07a4128404f8552006c08a82910552006c08a804f00aa18b40d681230466068c1968063021e06c20d1c3670466068c06980d503620c2c65c8001208d068e119819b00c607bc782412389f20e9c0918dbf093a00348314115822a029409781e902fa14041248121009d045602781210716013c154801b06c20ca4149829f03e206c472d82a90036013c28c832903e20454316838b05260d8414f81b10366068411284d918820524061806b21c6422c1a88288822b18b428a8115021e000c0d881a31bb907c631686f083670d8414e8f1f058a0b3483583b0809f0aa400d838d009e06cc28c846f025e07a405285030c1605f42ec85210e4a359c12481b7149e317424d86131d6207c2124c12f0c16148439386fb096a123420e8f768367013c097850303d206ca0f8c40d117506ce154801b036609d411c8233069a013c097860b0a421c9c0f881a1099e3ff20f8c2a9003608cc12441c183de0d5a0d9c04f025e07a428c846f19d5042e6b88e2680db0f4469a404f809e31ba031d0970335013e154801b009e0a7418c8f1f03660c6414e83611c1a0774162906b059a0f14000827f0335013e1e682a900361384154801b07160a4419482a900360d84027865900c642b485a8eb5210e0b42031c04f0ca631b432c82a900360e2c1b0810b00c6066c06a827903660702031c265001a310474081f120220354035806d051a095410e89010bde16ec61f8c6718a231ac60f858d0ace182416d806282170aa400d810b1d4609e40e0c683047d013e154801b07160d8402790ad216a09ac0cd8225019a09e401e803b018e053c0e0426b9c72017c7518dfd04f2031c11f404f8552006c1c5804f0336035413c81b304d50a266d6828c809f0e2c1b082a90036013c144800d188212dc0f880d500da0a820f8c1b303e10a8615083a107e90a86154801b06c2402c1a882a108860a3481e8662809f0d843158289001a0744823908d029230fc6288c65160a303c03583d3009e307a144c2a90036042c751827904d72c1c11f42558b5e388c2cc828c8493208444786b31ede229a11fc8dd107a3d84490423786fa4252107c7270d661c946b384eb1eb625a4758898283d3116c0f441f1867a42ba0e0c1c1110507be1a88398834710040d141c1902607cc448405180a2428a0c4c2391b35042e08582490362429c0d1416f8a8614fc32541078b82175203ec46710cd01862db822c8053115c177401b803600a44c38061027605f4840816f00fa051408388530cd214040d484670a421c946b389a31d622632083c16f11e101f603e88f080c304ec0be85012102018403e81450712046c0838855109e212c0afceb10c6a1d9c34c8214820f01840d4807d028a42040af898f0bea041a0afc061035213ac09d817d0a02119c29087251ace420475889a280fb214c09d817d08a614047af895280c339b44784037a1ca0c4a014c01b130e006c1e68029025e22c2014c8b110a601841b0803706d200a439387290e1601d447884eb0356268c20f898d02be0624493862d0382266201bc1ab11e200dc39386b31ede254a030c1ab080e0ca41b081211aba13f4245817d07e6266414b8e5108a636d428084e7099a11d40f880fb01521c94393872b1b860e54300870f0e161d2c066807d00f2121c0cd8569073604c43798d8507b21cec7c284390c0d00a60d580368037083c42f80610036083c0148363017f409470381350a2e419c72d866d051241741ab82610ba502e63448fee8053083c4e2806100aa006c107817d0a020cd411b851908a63a842e481ef0172324c01481a911f102e680b90e3017e02e4111806f02e908de00d8061041e01546ae8dcb02fa3fcc4e281ff88a6140400f40a78b8e029c1ef4061841e018442f41f389d606a41f5406183e6006c10781ff1c0e04c409d817d0a2e14643448a45019618c42cd85df08a640a47fa85f30aca100c11b90e300c108de2808ba9047e146a0ffc1f30826006a0f9c01b0276083c0be850103e607fc0d488e11ed223ea0ffc45311f213ac7af802912c107ce28c83650116176421681f3099e39446d98ffb08a611bc80e8c07177e31740b380dd169507ce0cf851908a6))) (q (ReplayFast.packedGroup 6 0x3a844294021804600840d14023866a007c01084f90a32046448181391af23db40ba806309ae13646fb805d21c63e0c2ea854912320144048802304d608b2028c29703d614e2011c26b0046237a010c2d5003e01f428c8335023201440518f5300420e7c04b829703ce440432c8253047d025e04885b7045237041fa40218146014480b801b0a32007c19a8119004213ac27c807d08e211440588097033605cc6fb907c812f0cd408c8f5308e23274001862906ba088c04b80a903160aac680409789f2025c21281991bc9028e028801b202e146400f833502320b5403e80dd0336067c0ba90e51bee135c26d805d004a438c76b80a30bd617142bc82a708a20d5c6a58377020d0376028801b202e146400f83350232008427c84a100fa04c409b822302123c2477c834f01ba0e7c7ec849502ce135c7b89029088a438c05885c502220596039861482230a6c0ce8635218a32341568cfa81bb0d7427584f900fa1464238845105e2327405880dd0332027c214824d17ce31840c08b9c8213146400f83350232088c02890170036008427c829702120e7c0b2842b092904261ae84eb05aa13e403e8519000611c422882f11a960ddc05880dd03320e8a06ec1a109ae389476b80fb074a062c0548096816313ac28086b321aa06a43588d671d622202028c519003e0cd408c802109d60b5428084a100fa018c09b8135044606c411c8189034202a426b84db016218947a981910212037477c82370cb207bc22880510352083c2904051803e018c16a84a100a20b3206ec519003e0cd408c8063026a06c40d084d7026e0b5403e829306ee199406e85af1b8e07b40b38339047d0426105864a81630cd400f802109d60b54280807d1c4a3b5c07d839f08a202c4784835904ce062a058c2930ae60ddc05841078a32405c0cf819b09ae37dc76b90e30832114467540dd8a3211c42288d4281630d5c2a58f128043008413f4097a1c6041c6cd4021803e02c416a84a100fa146419a811900c600840888f5300a1008601088e880c70894084817280a3146409b81351f6a06c40d084d71b8e11c42288097193a0a4c5ee82ab19b5008628c801f066a046405882d509f201f40ba8177026e04d411181b10472062420081a109ae03743148f5303220084028842308e2072c03188dd06ee16720e5c5b703dd014685180511b561524149901a81bb04c414d807d1dae37e420d8451193a35041568bb9218a2cdc61e80dd10650466005800902320e9c16082af08e200e47194191826a088c0d8860f03e104460888225021211f47124111826a3ed40d88e2509ae0682058c07d11f1008e01188e281170c0c62b401f816206dc0458111003e06444f589990b723da44b6408b8162022c088c191003e02c409d817d12ee17844ee80af07f6114c7f98111035a1d9437d826e832321dc00fc0b1048a0a840c8801f023704ec0be401f803e114c28284e70a361c946b38eb1023635e47b684cf039636ca08dc11b1319007e313801e83230a8412280b1027605f428284e70222114428d87250e4e359c6de8eb106822732088cd7902720c8c10a84cf022240d40c8401f8a0a139c00f8852848b04ec15080b102fa140412284e70456268c28d81418e4a22040a089e4848b1404273822b0a361c9439386cb053e22044c189e506ca36a41ad80af07f6253c0dd8245068a0d1c25f42a1816204ec2f086e109fa36d419a8e51016e05341c242159af204e42fc411b89ce2734223801f13ad02c6058811b12ed060e34484c2823702c443b8f61122102c609d84e70162145c0cf817d0262046a058c13b0161057e872905d025a05ca058c18302be02c4150821509d601f47b082f912e62564392872706ba359c3598eb1030e259407d8139063a05ca150c15f10ed08567b08978830704ec0af8913105a239c48682d1105a02c40c18ba905f1060e3928d671d6223fc09c8f6d1e5e048a0afc0b109ce060c2b182a1003604ec0af81391eda048c318817d0a0a13346dc821482bf01f4162815f1ec2256a0afc50500fa3d940af8954858b0b1443d42a1827601f415086b30e4e13340be42a1a17a21847e389608307060c13fc91904d623a20c1c13b02fa139c09d85030162147c3928d6704fe139c281851f02723db423a87250e1e359c48c81230c6219d47aa843100b1048e18e852d05fd02c60c181230162032428c82a1035221b42e880b308de17641ff8b98854324440c1c1831c0e04c409d851701622b741504183830624440d4887685a33da44764183830606a4058813b10f6140443882cd110219ac2b0825484d720c47b488f0830704ec0be850301622b74485826b1eda033448c845103050a7e03e89c484cf1acc37740b197520a7c0d480b1027621ec70381310a2e1404228851b0952099a166c07d10bd0b16280886102be215a058c29f035202c443b424988a2178c10940b1880e0a7c22881a9027621ec03e81a90a02146c393885f08ea1c2c244861d0c360954359891f01621dfc08184870e4a36f46b388811ef63ac41248f6d019a01642f184d307fa0e6c31984b284931404124429f92220a7c70381310276145c150c11b02f90a7e14f891084ff09fc481429f827605f4280826b1eda0c7409c84510a361c946b3891900b218c417f82fd069639a4771827911e106ce22988308237) (q (ReplayFast.packedGroup 6 0x140c05840a583aa02944f54025802a0092058c36903aa0054275851f0e4e1acc7be90f1217a18e47b288a280b301e42b680a5119100a600a88dc80470084289801e802b0164086802903220054011810701ba008420f809d08a636d429180a90e5202c403a892b0526047a0c8c0150046041c06e802101de02740be841f10ad058e03c89c4821b008c083816301ba13f40a58365021a39420b1c0150046041c42f411f86ca13f472883f3037e314c07d830120f2089200ac01508ce047c02c85230e5201d4014802301ba13f401085531ca2086c07d85471271047e08f802301ba027401041478612302a08fc0150046052c06e84fd1ca2041c1b2810d837e37bc0cd80cd1b6a02a42338730802b0054014802301ba0084077809d02fa154c43340f1a14a0ad481f401586ca0084014802301ba13f4083814b01de39446da81bf02fa00546f780bd0aa6066c0cf80f509b60d5c13a8eef10cd00ae21d83b3057100a60a0845300f2008c06e80211b6a086c05480b1129d008e0788147005606bc011816308ce00a407888a7117e0d6c14d8059035e008c01588bf06de058c28283650cd6013c14486351d62133423185210eca231c46084c50692071c0868c6d045e136c6f4402980521642078c02302c60da40d7802b08ce3574014c50502220a24290402388a2008c0108029013b0d942da402980520166077817c805300ac0d7831f06ca008c27e804f118e39440df80590c620612011c31f06ca00a401184fb005604440d78505023e148439387251b7a359c04e817d0042013c28c81c708de086c2748ffb215a066c26d8341187a065c2c38afb112d00a6010829105d1008e01581af0a0a058c18f81cb028e0c7c088811f0a421cac35587270d9600840c888c7114e1074057802901e2091c46080710046226a0e5c02105220fca0d7c0790056234a0bdc5dd003d058e410802b8042041400f402182c614140bd801b004213ac7b18f7c8043072c077817d003605ec0b1855301ba0aa40a5802b06ca314c27e8db3017a02a401081af08a6148c39586ab131a41c47b3417b804205ec0ea88ad01de221c27580791166178c2288209098d07561b4801e82f70084458817b0a02008400d8163035e114c19a81cb09d6148439287271ace1acc75890f101f605cc09c898c8397008447841af8042214a0bdc02100f214642fa817b0bc6114462f846f1aba06ba0bdc501004201e428c88b308a23f3c065899b05c211bc4ca8475149a12920b1c1d5004301e42fa80210bd231a209bc88f217a231a077c13b026d0086010814101de01e400d81cb123103be06e8db5015211fa015c4fd06ca36d472881bf0055009603c89188043008403c88d3003e0da428080790712050448c84eb02c604e418e8f6d019a114c01280ee82c701e44a7801b03ce275c0b181d905f5029605290bc828301e4440402180f200840bd88d28043050403c8d5d0042234a0a0c07905c202740be85010456050429041d580f2268a0e5c56f1ef905ee6e5801e819f0d346cd40cb9aba007a052c6b3084102760528055003d01e604e85bd00f206dc06580ce828f007c03e88b6819f01f403c885e819701f447c8f6112bd01e604e85bd00f2033c06e81a7035605ec4184079828e145c04e8265039603740bd868907ce3f7452280cb02fa18c42ef856d08a6240c29187250e1e14041828133215201e20bdce5b09fa05ec70341cb813a1a2478180cf813a060c28181b7019e051e0a3809d0b7a007c410409d8a7a027406e8517070e072c0d5801b0ada23c40d986891fba291429189030c621c9414d830506da04cc34e41cb803602740a3c3e7036e05f42b68830813b051c00d82a90139051e0db801f0036229c458888f104205e4118835b03e63d947b780cd099214043588dbb119a3b440a388be835f007c45840238526008a0cbcbfb1d82065a0b1c9d71d8e253a03cc1330a0201e2067c467111e3d7c453407985f2072c3928729019e1b74387807505ca12ac256838102c611dc03c81ae80d30efc75c80690335072e2808352834723a447c81bb11b906762678194832303744614189867e097a045c29b011505c631a81dc827b0c5c2d6413786ca122a097c5430a39047e0f480e482330d9423541118c160392084c01b1309041e0a5804e81bb052c09740b183561262051c5e3071d025e2f388f280bb0e4409e801680a33b047388176804b01c40ba402383c230da00fc0211cb6145c012905d0036381c011801f0276409403e851908de11442ec8fcf01920cd43448a451a92318c5cf85751a120ffc07181d5169e32747da88da804b060c01040238042007c28c866d0a2e419c7038135004611ec26e83350d1229140c18575023e40a4871402389f2138c20080248043046c00f8fcf0042114428c846f01921404011805103523d7c5bd80ad12e1014601084510a3211bc2ec80c907fe2e6462e802304aa02cc43840238042324c22885011062008c290872700a223a2011c021003e324c4188919066a017448181391af2135c267802304d6095202ec9191d621d9412a80518df608f4485402382ea125c0314021803e05c4011850100a2008418e813909d6007c28c811902e6018c07d801b1ec643c2028c0211eda35e426c831d0272008c0d4801f0a3204640318df721c6172422888810a02) (ReplayFast.packedGroup 6 0x34fc22a81e38892082a0e0c143027e17c40c9846e82d3080c05e414d831e06540b48408809f013c11440f79b3e06ca06ac1a10022067a00cc0b500323942060c365018206840cf80f700220d5c26a8e5081830d9426784db0d2e3942025c0c100c202d405d82d902fa00a407283650622419c26784db0a2e39442378455009605341238379049208cc06a81e303820892124c5f5046e33ba123c0770bea08dc683414d85b20c040ae80770bea08dc0a68b4c8097030422a846f00960c0403b824680970304188845508de02d405d82d900c2092461e80cd06f2066c30f8f6700950926060845508de419c5d7851701aa091e2fa823718bd091614d80fd21ad08fe1f7846c802b00542d1423d802a3cc211bc01504b908d600a856a81cb00540724231802a43aa117c0150eb108b600a9032845700544524229802a2192111c01510a1086e00a8950842f00544574215802a267a109c01513c5083e00a8916841700544374209802a262a103c015134d07fe00a89ca83ef00544e341f3802a274a0f8c01513a907be00a887483db005446241e9802a265a0f2c01513d1077600a895c83b700544da41d5802a21720e6c0151169072e00a89ba837b00544e141b3802a23420d7c015111906b600a88ce8357005442241a9802a259a0d3c01512dd068e00a8974832f005444c4191802a24ba0c2c015124905ee00a893682cb00544844163802a23da0a3c015121d050600a882e826f00544a6412b802a2512092c0151281047e00a883a8237005440f4115802a2642089c01513b5044600a887e821f00544d0410d802a2602083c015135902661af8098820b2fac5ed81f717ad03d668581f7196d03c6113800e81df0ed42268d30819f16cc2db80cf0d0e3eec32b910081bb037446a80af11b1037605580ad1239033e3438ea9037a0862065c23507bd013e00a804f131502f600a894a816f00544bd8951208a2602058c01512fd029e00a89f0802f13f405e8017019e065204ec583013a34f41eb8d1e813b0f6c80f407d8052046a031c015133e27c481986768053018c1978113005204147368f37215635fa031cf4500c501e6288859680c7016401483651b5201e458f85e100c501e62ee802880c700544bf894b037617648758ca080c300540e64059802a2702027c015009e275202ac231040d00a60c98015133e064c014404f8b72272a014c027002a104c4f88509208a17943b4869b04e200546ae80a709ee278a013c1930047005443e401f802a12bc4b3401b84620caa00ac01b003e00540d384e4803f007c2ee801b002a06a4275807911020494429402180d610d200dc015004606ac010802709e2007c2ee8015035613c409d817d003e0e2446e851911e2006c2f284930552172419a8029202e022c48181391eda05cc0ba905d21ca04b403790e2805316e44854027802a06ac28c802706ca03bc233817d005222c40278d5d00fa229c45b821b113642b458f81bb193a11c46da8d5d00fa0d9410d8b1f116e229c44d81bb193a106c27e8e51037e178c077805518a602741128525194a0594651405580fa141408a812b1bde146c10980f5051218c413d404f802a06ac077817d08ce14144618111097100a600a81ab005235747b488a6805300540d585a0804f007c6e58d5d00aa3fcc0be817b08a6141428d81ff0946264a011c021106214141b28023104203746ae8db5037e13f405b807d1ca20b6442f817d08a2154c2f188670486066c06682170ed63b8c33a88530c62027418f818480471414065817b18fe21c42c08852804300540a081ab00f2146448c88d302f6119c0658fcf01de268c2fa843713ca27ac237850302fa179c0ed847515820fec55f8ea6802b005403e804f0bda008200ac023004200542758063004e141442f88b70c2e119c7b2852112be1cac1b486ab083e26a403084350492033431882d71aca24c2013c02302c50056011801511f1009619180288047008c03180250a0a009c275851f0e4e1acc7be850509d6147c3928d67104222fc7b28eb106d2229a013c025004e008c0318015111e20c4481841f06d205f4474835b00b20054182829b06de037428287250e4e1ca46b386d900ea19e40788631120a16fc869402580c602c40124063803e0d8c2ed80208047008c031810709d6141428f87270d663df418f802110423d9403b88a6820f008c03180b180f2234c44084530501018e0138023002a008444780dd063e018c058829311ba068c62281468163009c011802500c60c7c00a888f01ba00840588d65036618c43088522816323a446e8c452205018e18f8077004101861b1829103ca01da02cc1b30a4500a609c85fd00c5009e00a80791752009c02c85050a3e1c943938d670d6600a405890bd035900a600a8059004e240c48880151752141428f87251ace3ac40ea836906de23bc14d872900ea1c9c36c86b3004204dc41888e902020c141ad8547021e157415988dd00e224140dc829306660182013c01517520164282851f0e4e1acc0138f7d004604da013c015122200a40be80151752016401185050a3e1ca403a87270d66008409b88310202151c01388dc8053005402c8911004600545d485050a3e1ca403a87270d661c943878d67004211d409b88310202151c01480a5850e3c846b2405980f20094052802500b2)))) (q (q (ReplayFast.packedGroup 6 0x34c10a402986f20182010c36500220464751801b1ff6134487b83f30022046428a819f1ee6064c1b282310bb20ccc194865d163e16240b4401b802214540cf81190326118400d846f082d006e00a80111d46033408c8f7303260a4410482510229006601d80391c25005e5848ae301ce2d2a00ac2650ce6004475180cd0a2a067c0e381191ee604ec0c983650a1617a482e9029031e37bc02783af090216e40ec81a7209a00c2008c19302fa00a40168017002200646208ff50a2e006c10b811b0366005402a822a8037005c016817d0326006c0108229044618d42f4902d062a1d9c0f786df0242092c0ea40218036005c0be8029005a00646208ff509fe04c40c9802100820822010c01b002200b40be81930bd23da40d48553062a07740908056803f03440c2401b8326005c0be8029005a00646208ff50a2e029a00cc011002e00b40be80290326066c0cf8e07099e36cc6f6806f00ce006400d83f30042012c0f881330666007a025c19302fa00a400b80111c0e0064010802d0096016a010c21703663da4115401b833603347038011002e00b40be8029032601ac01082170366005400d822a80d700640088e07002e00b40c981f100b708247b481a88043005c0cf84cf1b6601bc703817d032604cc01083790bea08dc0a98bfc8097012c0be81330032067c27f8011032618d42a98eb10ece1a646c2805702423da40ee40579ed2068a025c17d0266067c27f8e07002e064c08780418c6a154c75881090ece048434c8d8503d1008600c819300c1007e11a813700f62bd200cce07016d0046016817d00520d94008800d017612ea008c17d005235740728017005a064c1b2801f06f60a540f38021188238e400c81310452088c08f830720ae07640b88c170222055c72d801117b100660c98365003203cc06a804b0339006600c8e12804305f401480e5002e066c8418056803f05f40148d5d01ca005c0168365010a007c0378056803f0d940168085002e007c1c98018803f0d94016808502fa00a46ae80e5002e064c0d08e5b099e3944079804f0096005c016817d0052064c1118041022217a4090805a802f00b41b2801700ee08cc04280bb016a030411283110362008200bc017005a05f40148365001a06fc0cd85d7033d005e00f83650142038405b845502fa00a414990ad005a064c07481a10336133c6208db31ca23ff40798017211a01ac076827701ee037c2f181f1026e0c1c03d8ae508722cd206fc455005a064c06f81f1026e0c1c03d8b3e81bf00b40be819301be04746cf85a9161e02f206fc02d02fa064c0e8816f01be047631a81f281ef06cc00a819701ee178c1f485a902de0b7a076c01f01d2066c0d084cf1ca203cc0be8029005a31041b28ffd002e01ac09884db01c202dc22a829303260d5c14682990bbe368c153812103e6029c862902d0c6a0dbc07687671b3e065c36f82e281db0c54183812a81d3034c13a80c103610386016817d0052396c703806501a609d400680c1029102de0168193045205f4014811b0082044409085e300b50286016817d0052064c180837900c23b6408d82290222178c18a8c5903de0a6c09081d4803f00b40be802906ca0fcc042801f066642b2042c195029a133c833401f87e60ca400f405b862a07ba00fd0f707e60c04016817d0052064c0db83330cba2fec02081ad003e04340de813700f606ec588401f803e081c0c8813302e2075c63c401f8aa605ec00f8dae8083046c11481d50aa60442018c1250b720612016c031033e381c0c98041046e016c6ae84ff03360334016811103561204111402d832605f401480311c0e066c066819f09fe016c6ae8041046e02142678db3013e035c03382bf01520f8c07d82d501420774086821b016e11541b88373075e1d943b48ea101460cec1a186d90d56157c2c580ed01d6057401682b28143064c0188e07014e00c40cd819f0082381c0c9823709fe03342408214810b085c0d9848104550106018819b033e133c6d9809f07c601041b281b1018209d4777405b8062066c0cf84cf1b66027c1f1804102fa00a41b280e51ff615548418057036208cc06040578326067c23783650336133c7fd8db31c0e17d411b90e50096082c2248c5f169a0544601403182fa00a40c98365027e050c2f880310342396c26784db1b6639440208311048602845d683570b0e37bc17682f506f6016c53d8221058635941e385f5046e176404282a50b4e0f841188d4f1782354c66a8d1500ae34aa02dc143006206842678db3027e0c442f885d900b5037e6368b6102ba345a02dc13f028617c40c980310342133c6d9831104620d940be8029028600c40d084db099e36cc7288041048602841ab82ed027e17c40c9817d0052039402d824708de2ed462e80df03c5016e2378b0915ce2d2c07081e2806305f4014813f028617c407281930062384c1888a95063e08c42ec80478b3e011c584815915e1011e0ad815d179d00c618f836506f60e4c0ca84d5028600c40be80290326080c2aa849f017a016c6f7804701d21bd42c381f481d30d941c9820300b6064c09f81430be2155405e817d0052127c0e0803101ca008c0aa80e90612016202dc19509aa050c09f811d00b50556072807b045e311c58081550612076a123c15d1a19080e0c9813f028617c40e085d90462) (q (ReplayFast.packedGroup 6 0x165434680110506161401e405b80b60cd418f83290cb602e600881290af613cc293405b8b2a16dc1f280cf0b661a343308e9f0176153479580c90a220a0c6fa8531070614d42ec8e9705a6437c02d817d017203040da806a81832c6405fc0dd174102d65c180b5174902ce0598846817716dc346910080b7143402d40978bc6025a05cc3ff1632353c41f8635107102de03c9100816b178c41f40af8a520102050cd6901d5027e020806701921764118847308ca2e6204ec5e30bce2152046c09d07f20102045c4911c4e0a1203ec3b5008101de0d2822f00b100ee1fb803b0081018e7f58040806f41a401b405d9cc2000202ac649053a0b2433282411e2e08346e9404f863e192422586648083044c3b680411e8e3f32020c68d0225006600c85eb0c9500ce01981af039a040c0f64033847a01540b1402d845e008a00fc0170d120d8c2ed8023071200b400f813b02fa04dc0bd863500c5007e0168023071204dc0c28371027605f428482d5003e08dc1d784551e46028c771855f0ed21a6c2948441076e077a016c07d00460e2405a801706c604ec0168041063a39a428990251af23db400080cd21ca417411b805d002600cc0eb81eb04da14fc36881d30e8e3f8429940339eda4174872805d013e004c09c817509b2133c26b82ff006614cc32680a0806700cc73e85c308de0fc2020c02d071202d400b8363008201dc046808f0bba079c0458379046e17d4258804f06ae197c065824f0a65013e0168077011e01042ee80b500460e24046808b0bea08dc00b83790002079c05b813b06c602e40cd81350ab602bc5dd804e817308dc2fa84b1011e02340be90e504c20a9c307854303a614cc2e486630b52180c3a38d67208a029a050c08f0046133c0cc8173025a12541cf8ddf1ca6115412c408b86c60dec7ea8e7302da135c0cd8ded01f2062203bc3630bb6010400b802300ee07c410485e901a20dc41d7840b06f217d405181fb0aed01de1c481e7008202dc1b183030116076419a8237014101060168389016a005c1b180bf1c0e396c28b804102760a4411980770cba042c7ea861918f102de00b8689016a081c09d817d00460d8c0de863506ea022e0008f08805b022c05b8017027601a434480b5020e005c0be83b50046113c10381bd0c6a11c46998653005902de05a8107027605f428990250bea08dc034847101dd022e1c4808b063a144c09c8f6d20ba40bc0ba408b827605f4011838906c60cd405c8f0900ee11c400081e70bea08dc22a8d07199207ec11a85e50116411482781f6816b04ec0be8d93000202d482280a70d12005a05ac7690dae05146c98023079a17b4057823700020e242f6822d04d902be0688000814317d465e40678096019c0d340938022058a010c30900f60082042c0fd01562f1c3748b7680df0d4484d403d80de039201dcb3b007600f45a340838b96242a040cec9025101be09482c680db0a1411d828a80d714dc4a1406780ce082c059814080cf02bc055816480b71bdc29740578c72012c22e405581fe072a025c0ad015e23a2023c66b014d010e1cf83f480830bdc3ab868e807b0f3c5a8403b87b601b201cc0c7020a056407a8c90805b16ac2268d2e8053178c2f38994804f1a341414015802a09e46fa401585221db43468fcd09ea014419c823f0101000610a8291002a008c01480b1004e000401c802d00b207cc0dd8303192100b601681ad004e3db409c90f9054606c47ce8174807300b40138001002201841bb8689035a410410780a703ca02ac1af84ef027604f40be81f308aa18d4758836f1b3e1d943b386b30dbe062c07d8173059604c414c82e2805b00b4018c1a50022083a016c14b0002009c030807b005a42d404d822f06ee00e40188f731d46145413a827909be031c32982108073089401d814e8063052c04d83c700c238e40a183e5012600fc01880c70ca619641f78c6d08aa020a018c27904e609a42c3402d82960ddc4fb821d04f237540cd8ea305e500a600a80bc80030004013c379002f0184011400185220004011806106ee2c7c00b80b1017a39c47608ebf17f60164118820f188a02ac0f2810316de2dac1028ada802f008c148800117f6073c7388ebf017a163c13c80d91612310c1028c708003008c117802706c20a4473b8011002e000401480bc8003000485980431cea4004061853f0a82396c11c81c90bde406a014c001084e11c434081a104ea09e413e80291fee0aec1ab8e8b007a0af45858605006200b45c38ae103f22e4a016c279005a08140fe8b84805b0004014803d005a2b7a018c279000200a401e858f04ea0d5c15e82bb04fa08bc0718031005a17ec59f403195de2d145ae8181090a051a016c001005200f413c85a903f6163c000827904fa00a401e85fb164d00a613a90610361005e11880bd019211542378017173234147598eb501b614fc6a28bbf04c607ec663402786c23cd412b818f052232bc011822f041e06940bb81ac80432f2458090b521750056149821505260a5401082e7002200544c985d90192172c5d04021852a0a4c4a9401b89ea3f3200cc53f2071005642988f10156254a008c02700220f9c0c980a700223a8c0c980150036006401682d88037004409d811901ca064c00d8021005208c42ec80470786005e2378455002e31740718b98805b) (ReplayFast.packedGroup 6 0xc4025800908da0002025c65d00e5012600480e4803b001400e40378276026a011c36106520152002c035006e00140108091011e008c1b18059052d008e00f8fee8043006c2364005866a007c010802302760012010c3350041008e19a80230037007c00d40078192176403580bf000d00ce1ee8de2804700d4236823f004305dc00a8174802717645d0801700062da2007c033001e012c055890a801f00cc025897080030234000803a8013008401140058cca199c7748075001d000e06782a902020342000c0050b4a000c23c8031005a138c00983ad009200240004005809a0ea400283ab0a7e3ec401d4077803e01ce039803480eb1c840bb4073803611b2022c0e316d9002e00f8664800300b4000800b008901b623c806c80e315c403f866080df01bc68d8d190186347a037c06f1a5a030469e406f8176031c69a400181960002036ce5d000101960328000802b005400040678ab20002031c08100010186295800080bb16140004027804e000202cc079000100be017800080a33b740004047861a0002021cdf5000101067648000806f306400040358eda0002018c50d000100b627980008057144400040258a620002011c52f0001008627a8000803f1a340004007800e209200bc083034a0ffa008c00109b6135479e400f87ea018a000c023002e06b4010801f00560184008820f02f2003c0008689027600c40be400f80c21a240078035014e00441078025001e01c401b802d066a0dec1a6802b1ed2178c10a81f302760dbc796817d0116028c3b287690b521acc34d891f015e010c0f24037803e02c2007c011041e009400f813b02fa003c05380b1005a07cc75884550141003e09d817d066a0dec1a68011041e00ac06681a1033613fc09880a7001e03341ae81790536431431a8b2b03ae096c1428214804b007c11885d9008e00ac0bc817f013e019c0648b8d000201745be80a708be02440e285e5004a3ab40d34031801e029c1f680b08057018402c802b0d12029a015c017035a007c6c980011ed202c200bc0170d1200c41178011016a00ac0be80a70aa6003e00781f2805700c400783e70056029c79681f28057003c0a5822f0022010423c8093041e0d7403b851507ce1d943b486b30d36061c05381f3098212f422a85e3060a0a6c0154007804616140038867006e3bb40114037806e05fc094863900461a34775836307fe17645f94037804e008a003c007006e008c4388df50b0a03341288878800f008c346830d000e039419a8051002a01b40bb808f016d001e0118df5019a14448338027090600dc346887102fe052c07f812910be220428585e30a8a1c0c35986d9123e02e401981b906c63c0c5f780070a6501b62db807280a33bdc011403782fe0f3401b848300461a340288fad025201b424783ff0bb22fb2036ced90865014610c868d0eda0cd40c1910108da15f47eb40378046161443b403390e202cc418402d804602a40558db5041d00960ff800fa10a003a010d025001f00cc01080250022003c18f8411003a083c016805900460dec1b18085016100860078033005a016401184110562029c18f8011041e0004012801d208a01dc3b286b3013202c414a80210179009600b8033001e00946bc867f046e31a2019c00f0066009400f8023014e02c47b482148067003c2088011041e01f400e400f80460044107800f034a3dcc00e801f1af20c747b684db00660a747618361093604f414b8117006d00ce00780230022083c0d28f73003a3db418e801f0272409400b817d02be0994091806f000218c4734810b00da05cc06a8051031a321c5c580d3017a039c1008d9e801f00441078023001e04e400f819b019a079427790370161003e0d68011041e421401981e509de41ec066802d014e008c049835d19121ac435b84550bc6142c6b38dbd0d561aa42a28fd105ae02c41098215001e02f2019c02d210a00440538033003a05f40f28011041e00b4011809306ba142464484750d621ad46b3870f00ea41142a38215014a02f206accdd010f195404340d3821a04dc0dd81bc80ef01dc10740138a7e034c0098dd081a715041d284048107020c47440d1922203f4067c9bd01fe23e203bc0fd00ed01b618d81e11aca01b432980f0816b01dc0b14041808206b4107807d834a008a020c1ad0082058c03b8022808307940f9820f060a0d740b08c8905621ac41f38d671e5a029a00ec1ad061a05f400e868d0359007600e80e50aae005a00ec0e500fa007400dc01b002d00763468eb9008211c400e86890bc634c42fa82650002339a00ec8d3035a1164072400f851e0c8417580b503c2003c0e182270b620072039c09121de0cdc332817500e60daa032c0d700ca0c32049c0770125032e27990dc8083113402040c787aa0102061c3cf008103061e5804081770f24020408b9ae2022a05cc35d048902d62a8812e80b7380c23c816a803308cc15b401581e61a3400a801907ca059c199801121760b3c84340198032016c1fa803b08d2398a02dc68d00e6199419a83290022161409440198d1a199c19a831f065202e200ac5b7019e0f942ca805b01763d143468c190eda111432b82f70c620f942d48139050644046fa833102760ee42a6827d003202d4060801500d502d61ff80b501862c6405988248187367c43940bb8cae))) (q (ReplayFast.packedGroup 4 0x2dc2009c009000700ac00280070652007c017800100ce000c072400b8056001400f802f000e0ca4004800100ce0394001802b000a001c19980431c5e40a400083e70bea007c0178329001204a403380e50016004c04e8bf4802701142fa8bd116d20074014400b8bea2bcc575809d034a025a004c02b000e000400f80610012380c2a7865107ba0142004c02b08f2007c030802d000e0ca4000802f000a0054029806d0ca200ca003c02b003e010400f8007218600ac0108009000e007c333807700ce002c0178005004e0e0c8148b2d052a004c02b801b97a6005c5f9400980ee005402340078056007c03b800b005e001400380150035001e00582c7000e00147178042800f008400f866700160b1c011857f0056007c2a6802100ee019c0058009005e008c29f90510072001a011c01f00420a0c044402180ee002c01082c707de00d2010c02b003e01dc00a800b000a16dc017801b824e127c82a400b8056007c0028048801300ac00f800500361924005866100e2002407280670046013c02d860d0c5d00260158008803b02b403d88dc803700ac00e8009803e00bc002804300360174013837f007a018c1b1839d001e004a000c021004a012c004802100760cd404d800102fa01bc01f809500be087c043400980d20006199801f006e) (q (ReplayFast.packedGroup 1 0x440318c41001a0bb403280c5000600640078014801300ac002801f005e001c19480090252000403380e50016004c78185d9003500562ec8b69002e) (ReplayFast.packedGroup 0 0x158005003e00bc0038001063e0ca403380e50012010c023805d20ce))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok22645 : (runProg 6 (evenMask 217) (s22645,get4 s22645 0) p22645).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H4_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1.H2 := by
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
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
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
  have Z141 := (m.sepC 3 (by decide))
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z147 := (m.upC 3 0 [2, 7, 19] (by decide))
  have Z148 := (m.upC 3 0 [2, 7, 35] (by decide))
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z264 := (m.upC 5 0 [1, 13, 21] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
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
  have Z299 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z304 := (m.upC 6 0 [7, 4, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z355 := (m.upC 7 0 [6, 5, 15] (by decide))
  have Z358 := (m.upC 7 0 [6, 3, 15] (by decide))
  have Z360 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z362 := (m.upC 7 0 [6, 15, 39] (by decide))
  have Z364 := (m.upC 7 0 [5, 3, 15] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z368 := (m.upC 7 0 [5, 15, 39] (by decide))
  have Z371 := (m.upC 7 0 [3, 15, 39] (by decide))
  have Z376 := (m.lowC 7 0 [6, 5, 3, 23, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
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
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z508 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z539 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z543 := (m.upC 10 1 [11, 14, 2] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z546 := (m.upC 10 1 [11, 2, 26] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z566 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z568 := (m.upC 11 0 [10, 9, 27] (by decide))
  have Z570 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z571 := (m.upC 11 0 [10, 15, 27] (by decide))
  have Z573 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z576 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z577 := (m.upC 11 0 [9, 15, 27] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z582 := (m.upC 11 0 [15, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z637 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z638 := (m.upC 12 0 [4, 28, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z682 := (m.upC 13 0 [15, 9, 5] (by decide))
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
  have Z768 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z788 := (m.upC 15 0 [13, 11, 7] (by decide))
  have Z790 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z792 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z795 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z840 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z846 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z872 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z875 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z876 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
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
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z958 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z984 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z991 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z993 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z997 := (m.upC 19 0 [18, 27, 3] (by decide))
  have Z998 := (m.upC 19 0 [18, 27, 51] (by decide))
  have Z999 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z1003 := (m.upC 19 0 [17, 27, 3] (by decide))
  have Z1004 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z1005 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z1009 := (m.upC 19 0 [27, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1020 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1021 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1022 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1023 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1025 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1026 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1027 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1028 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1029 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1030 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1032 := (m.upC 19 1 [23, 27, 3] (by decide))
  have Z1034 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z1035 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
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
  have Z1088 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1116 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1118 := (m.lowC 21 0 [20, 23, 17, 5, 53] (by decide))
  have Z1121 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1122 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1124 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1125 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1133 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1134 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1135 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1142 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1143 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1144 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1145 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1146 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1160 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1170 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1171 := (m.lowC 22 0 [23, 20, 18, 6, 54] (by decide))
  have Z1172 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1173 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1175 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1177 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1178 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1180 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1181 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1184 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1186 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1190 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1200 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1228 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1229 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1232 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1238 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1250 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1281 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1286 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1287 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1292 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1321 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1322 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1323 := (m.upC 25 0 [27, 9, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1328 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1335 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1336 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1341 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1342 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1344 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1345 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1347 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1348 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1350 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1353 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1354 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1356 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1357 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1359 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1362 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1368 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1369 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1370 := (m.upC 26 0 [27, 10, 58] (by decide))
  have Z1381 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1382 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1384 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1385 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1386 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1388 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1389 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1394 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1396 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1400 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1402 := (m.upC 26 1 [24, 10, 58] (by decide))
  have Z1406 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1407 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1408 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1409 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1411 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1413 := (m.sepC 27 (by decide))
  have Z1415 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1416 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1421 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1427 := (m.upC 27 0 [25, 19, 11] (by decide))
  have Z1435 := (m.lowC 27 0 [26, 25, 31, 19, 59] (by decide))
  have Z1437 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1438 := (m.lowC 27 0 [26, 31, 19, 11, 59] (by decide))
  have Z1439 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1441 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1442 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1443 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1444 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1445 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1446 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1448 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1449 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1450 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1451 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1452 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1453 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1454 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1455 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1456 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1457 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1458 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1459 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1466 := (m.pinC 28 0 (by decide))
  have Z1467 := (m.pinC 28 1 (by decide))
  have Z1468 := (m.upC 28 0 [29, 30] (by decide))
  have Z1470 := (m.upC 28 0 [29, 20] (by decide))
  have Z1473 := (m.upC 28 0 [30, 24] (by decide))
  have Z1474 := (m.upC 28 0 [30, 20] (by decide))
  have Z1475 := (m.upC 28 0 [30, 12] (by decide))
  have Z1477 := (m.upC 28 0 [24, 20] (by decide))
  have Z1480 := (m.upC 28 0 [20, 12] (by decide))
  have Z1481 := (m.upC 28 0 [20, 60] (by decide))
  have Z1483 := (m.lowC 28 0 [29, 30, 24, 20, 12, 60] (by decide))
  have Z1485 := (m.upC 28 1 [29, 24] (by decide))
  have Z1486 := (m.upC 28 1 [29, 20] (by decide))
  have Z1488 := (m.upC 28 1 [29, 60] (by decide))
  have Z1493 := (m.upC 28 1 [24, 20] (by decide))
  have Z1495 := (m.upC 28 1 [24, 60] (by decide))
  have Z1497 := (m.upC 28 1 [20, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [29, 30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1505 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1508 := (m.upC 29 0 [28, 21, 13] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1531 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1645 := (m.upC 31 1 [29, 27, 63] (by decide))
  have Z1647 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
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
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1783 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1824 := (m.upC 35 0 [34, 39, 51] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1830 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1837 := (m.upC 35 0 [39, 51, 3] (by decide))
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
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1917 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1936 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1940 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1947 := (m.lowC 37 0 [36, 39, 33, 53, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1964 := (m.upC 37 1 [39, 45, 53] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1978 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1983 := (m.upC 38 0 [39, 34, 54] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1987 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z1989 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1999 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2003 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2033 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2034 := (m.upC 39 0 [38, 37, 7] (by decide))
  have Z2036 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2037 := (m.upC 39 0 [38, 35, 7] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2039 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2040 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2045 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2046 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2048 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2049 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2096 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2158 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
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
  have Z2203 := (m.upC 42 0 [40, 34, 58] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2211 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2232 := (m.upC 42 1 [46, 34, 58] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2297 := (m.upC 44 0 [45, 46] (by decide))
  have Z2298 := (m.upC 44 0 [45, 40] (by decide))
  have Z2299 := (m.upC 44 0 [45, 36] (by decide))
  have Z2300 := (m.upC 44 0 [45, 60] (by decide))
  have Z2301 := (m.upC 44 0 [45, 12] (by decide))
  have Z2303 := (m.upC 44 0 [46, 36] (by decide))
  have Z2304 := (m.upC 44 0 [46, 60] (by decide))
  have Z2306 := (m.upC 44 0 [40, 36] (by decide))
  have Z2312 := (m.lowC 44 0 [45, 46, 40, 36, 60, 12] (by decide))
  have Z2313 := (m.upC 44 1 [45, 46] (by decide))
  have Z2314 := (m.upC 44 1 [45, 40] (by decide))
  have Z2315 := (m.upC 44 1 [45, 36] (by decide))
  have Z2316 := (m.upC 44 1 [45, 60] (by decide))
  have Z2318 := (m.upC 44 1 [46, 40] (by decide))
  have Z2319 := (m.upC 44 1 [46, 36] (by decide))
  have Z2320 := (m.upC 44 1 [46, 60] (by decide))
  have Z2322 := (m.upC 44 1 [40, 36] (by decide))
  have Z2323 := (m.upC 44 1 [40, 60] (by decide))
  have Z2325 := (m.upC 44 1 [36, 60] (by decide))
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
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2384 := (m.upC 46 0 [47, 44, 38] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2393 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2396 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2469 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50] (by decide))
  have Z2492 := (m.upC 48 0 [49, 56] (by decide))
  have Z2494 := (m.upC 48 0 [49, 16] (by decide))
  have Z2496 := (m.upC 48 0 [50, 56] (by decide))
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
  have Z2523 := (m.upC 49 0 [48, 51, 53] (by decide))
  have Z2524 := (m.upC 49 0 [48, 51, 57] (by decide))
  have Z2525 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2526 := (m.upC 49 0 [48, 51, 17] (by decide))
  have Z2527 := (m.upC 49 0 [48, 53, 57] (by decide))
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
  have Z2647 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2652 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2662 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2663 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2668 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2669 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2674 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2677 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2681 := (m.sepC 52 (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2713 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2714 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2719 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2720 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2759 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2770 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2779 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2781 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2782 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2783 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2784 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2785 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2786 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2790 := (m.upC 54 0 [55, 52, 38] (by decide))
  have Z2795 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2796 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2797 := (m.upC 54 0 [55, 38, 22] (by decide))
  have Z2807 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2828 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2831 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2834 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2835 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2836 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2837 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2838 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2839 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2841 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2843 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2846 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2852 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2862 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2864 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2865 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2895 := (m.upC 56 0 [57, 58, 48] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2927 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2933 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2939 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2956 := (m.upC 57 0 [56, 41, 25] (by decide))
  have Z2966 := (m.upC 57 0 [49, 41, 25] (by decide))
  have Z2969 := (m.lowC 57 0 [56, 59, 61, 41, 25] (by decide))
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2972 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z2975 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2986 := (m.upC 57 1 [59, 49, 41] (by decide))
  have Z2987 := (m.upC 57 1 [59, 49, 25] (by decide))
  have Z2988 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z2997 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3016 := (m.upC 58 0 [62, 50, 42] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3020 := (m.lowC 58 0 [59, 56, 62, 50, 42] (by decide))
  have Z3026 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3028 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3029 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3030 := (m.upC 58 1 [59, 62, 50] (by decide))
  have Z3031 := (m.upC 58 1 [59, 62, 42] (by decide))
  have Z3032 := (m.upC 58 1 [59, 62, 26] (by decide))
  have Z3033 := (m.upC 58 1 [59, 50, 42] (by decide))
  have Z3034 := (m.upC 58 1 [59, 50, 26] (by decide))
  have Z3035 := (m.upC 58 1 [59, 42, 26] (by decide))
  have Z3051 := (m.lowC 58 1 [56, 62, 50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3079 := (m.upC 59 1 [58, 57, 63] (by decide))
  have Z3080 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3082 := (m.upC 59 1 [58, 57, 27] (by decide))
  have Z3083 := (m.upC 59 1 [58, 63, 51] (by decide))
  have Z3085 := (m.upC 59 1 [58, 63, 27] (by decide))
  have Z3087 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3089 := (m.upC 59 1 [57, 63, 51] (by decide))
  have Z3093 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3096 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3147 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3151 := (m.upC 60 1 [52, 44, 28] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3309 := (m.upC 63 1 [59, 47, 31] (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3797 := (m.bitC 51 3 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3843 := (m.bitC 57 1 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3852 := (m.bitC 58 1 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3970 := (m.poolC true [62] [16, 32] 0 1 (by decide))
  have Z3976 := (m.poolC true [7, 11] [32] 0 1 (by decide))
  have Z3986 := (m.poolC true [7, 19] [16] 1 0 (by decide))
  have Z3998 := (m.poolC true [7, 25] [16] 1 0 (by decide))
  have Z4002 := (m.poolC true [7, 26] [16] 1 0 (by decide))
  have Z4012 := (m.poolC true [7, 35] [32] 0 1 (by decide))
  have Z4016 := (m.poolC true [7, 37] [32] 0 1 (by decide))
  have Z4023 := (m.poolC true [7, 41] [32] 0 0 (by decide))
  have Z4041 := (m.poolC true [7, 61] [16] 0 0 (by decide))
  have Z4042 := (m.poolC true [7, 61] [16] 1 0 (by decide))
  have Z4043 := (m.poolC true [7, 61] [32] 0 0 (by decide))
  have Z4044 := (m.poolC true [7, 61] [32] 0 1 (by decide))
  have Z4047 := (m.poolC true [7, 62] [32] 0 0 (by decide))
  have Z4058 := (m.poolC true [11, 19] [16] 1 0 (by decide))
  have Z4062 := (m.poolC true [11, 21] [16] 1 0 (by decide))
  have Z4064 := (m.poolC true [11, 21] [32] 0 1 (by decide))
  have Z4068 := (m.poolC true [11, 22] [32] 0 1 (by decide))
  have Z4070 := (m.poolC true [11, 25] [16] 1 0 (by decide))
  have Z4084 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4102 := (m.poolC true [11, 47] [16] 1 0 (by decide))
  have Z4114 := (m.poolC true [11, 61] [16] 1 0 (by decide))
  have Z4115 := (m.poolC true [11, 61] [32] 0 0 (by decide))
  have Z4116 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4120 := (m.poolC true [11, 62] [32] 0 1 (by decide))
  have Z4126 := (m.poolC true [13, 19] [16] 1 0 (by decide))
  have Z4130 := (m.poolC true [13, 21] [16] 1 0 (by decide))
  have Z4138 := (m.poolC true [13, 25] [16] 1 0 (by decide))
  have Z4152 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4155 := (m.poolC true [13, 37] [32] 0 0 (by decide))
  have Z4162 := (m.poolC true [13, 41] [16] 1 0 (by decide))
  have Z4164 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4170 := (m.poolC true [13, 47] [16] 1 0 (by decide))
  have Z4182 := (m.poolC true [13, 61] [16] 1 0 (by decide))
  have Z4183 := (m.poolC true [13, 61] [32] 0 0 (by decide))
  have Z4184 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4254 := (m.poolC true [19, 21] [16] 1 0 (by decide))
  have Z4262 := (m.poolC true [19, 25] [16] 1 0 (by decide))
  have Z4268 := (m.poolC true [19, 26] [32] 0 1 (by decide))
  have Z4274 := (m.poolC true [19, 35] [16] 1 0 (by decide))
  have Z4276 := (m.poolC true [19, 35] [32] 0 1 (by decide))
  have Z4280 := (m.poolC true [19, 37] [32] 0 1 (by decide))
  have Z4294 := (m.poolC true [19, 47] [16] 1 0 (by decide))
  have Z4306 := (m.poolC true [19, 61] [16] 1 0 (by decide))
  have Z4318 := (m.poolC true [21, 25] [16] 1 0 (by decide))
  have Z4322 := (m.poolC true [21, 26] [16] 1 0 (by decide))
  have Z4346 := (m.poolC true [21, 42] [16] 1 0 (by decide))
  have Z4350 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4362 := (m.poolC true [21, 61] [16] 1 0 (by decide))
  have Z4363 := (m.poolC true [21, 61] [32] 0 0 (by decide))
  have Z4364 := (m.poolC true [21, 61] [32] 0 1 (by decide))
  have Z4366 := (m.poolC true [21, 62] [16] 1 0 (by decide))
  have Z4368 := (m.poolC true [21, 62] [32] 0 1 (by decide))
  have Z4414 := (m.poolC true [22, 61] [16] 1 0 (by decide))
  have Z4416 := (m.poolC true [22, 61] [32] 0 1 (by decide))
  have Z4422 := (m.poolC true [25, 26] [16] 1 0 (by decide))
  have Z4450 := (m.poolC true [25, 47] [16] 1 0 (by decide))
  have Z4462 := (m.poolC true [25, 61] [16] 1 0 (by decide))
  have Z4464 := (m.poolC true [25, 61] [32] 0 1 (by decide))
  have Z4476 := (m.poolC true [26, 35] [32] 0 1 (by decide))
  have Z4506 := (m.poolC true [26, 61] [16] 1 0 (by decide))
  have Z4507 := (m.poolC true [26, 61] [32] 0 0 (by decide))
  have Z4508 := (m.poolC true [26, 61] [32] 0 1 (by decide))
  have Z4568 := (m.poolC true [35, 42] [32] 0 1 (by decide))
  have Z4584 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4588 := (m.poolC true [35, 62] [32] 0 1 (by decide))
  have Z4615 := (m.poolC true [37, 61] [32] 0 0 (by decide))
  have Z4616 := (m.poolC true [37, 61] [32] 0 1 (by decide))
  have Z4666 := (m.poolC true [41, 61] [16] 1 0 (by decide))
  have Z4667 := (m.poolC true [41, 61] [32] 0 0 (by decide))
  have Z4668 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4686 := (m.poolC true [42, 61] [16] 1 0 (by decide))
  have Z4687 := (m.poolC true [42, 61] [32] 0 0 (by decide))
  have Z4688 := (m.poolC true [42, 61] [32] 0 1 (by decide))
  have Z4692 := (m.poolC true [42, 62] [32] 0 1 (by decide))
  have Z4702 := (m.poolC true [47, 61] [16] 1 0 (by decide))
  have Z4703 := (m.poolC true [47, 61] [32] 0 0 (by decide))
  have Z4704 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4707 := (m.poolC true [47, 62] [32] 0 0 (by decide))
  have Z4730 := (m.poolC true [61, 62] [16] 1 0 (by decide))
  have Z4731 := (m.poolC true [61, 62] [32] 0 0 (by decide))
  have Z4732 := (m.poolC true [61, 62] [32] 0 1 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [7, 11, 19] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [7, 11, 25] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [7, 11, 26] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [7, 11, 37] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [7, 11, 41] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [7, 11, 47] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 61] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [7, 11, 62] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [7, 13, 26] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [7, 13, 37] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 62] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [7, 19, 22] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [7, 19, 25] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [7, 19, 26] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [7, 19, 61] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [7, 19, 62] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 21, 37] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 21, 41] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 21, 62] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [7, 22, 26] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [7, 22, 37] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [7, 22, 41] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [7, 22, 47] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [7, 22, 61] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [7, 22, 62] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [7, 25, 26] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [7, 25, 35] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 25, 41] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [7, 25, 47] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [7, 25, 62] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [7, 26, 37] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [7, 26, 47] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [7, 26, 61] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [7, 37, 41] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [7, 37, 47] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 37, 61] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 37, 62] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [7, 41, 47] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 41, 62] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [7, 42, 61] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [7, 47, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 61, 62] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [11, 13, 22] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [11, 13, 61] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [11, 19, 22] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [11, 19, 37] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [11, 19, 61] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [11, 19, 62] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [11, 21, 61] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [11, 22, 26] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [11, 22, 42] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [11, 22, 47] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [11, 22, 61] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [11, 22, 62] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [11, 25, 61] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [11, 25, 62] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [11, 26, 61] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [11, 35, 61] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [11, 37, 61] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [11, 41, 61] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [11, 42, 61] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [11, 47, 61] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [11, 61, 62] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [13, 22, 41] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 22, 62] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 26, 61] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [13, 42, 61] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [19, 21, 61] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [19, 22, 61] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [19, 22, 62] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [19, 25, 61] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [19, 25, 62] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [19, 26, 61] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [19, 37, 61] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [19, 41, 61] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [19, 42, 61] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [19, 61, 62] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [21, 26, 61] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [21, 35, 61] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [21, 42, 61] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [22, 25, 61] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [22, 26, 37] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [22, 26, 61] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [22, 26, 62] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [22, 37, 61] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [22, 37, 62] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [22, 41, 61] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [22, 41, 62] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [22, 42, 61] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [25, 26, 61] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [25, 35, 61] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [25, 41, 61] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [25, 42, 61] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [26, 35, 61] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [26, 37, 61] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [26, 41, 61] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [26, 42, 61] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [35, 37, 61] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [35, 47, 61] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [37, 42, 61] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [41, 42, 61] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [42, 61, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5902 := (m.poolC false [18] [12, 60] 0 1 (by decide))
  have Z5926 := (m.poolC false [43] [12, 60] 0 1 (by decide))
  have Z5972 := (m.poolC false [3, 15] [60] 0 1 (by decide))
  have Z5984 := (m.poolC false [3, 23] [60] 0 1 (by decide))
  have Z5992 := (m.poolC false [3, 33] [60] 0 1 (by decide))
  have Z5996 := (m.poolC false [3, 34] [60] 0 1 (by decide))
  have Z6000 := (m.poolC false [3, 39] [60] 0 1 (by decide))
  have Z6001 := (m.poolC false [3, 43] [12] 0 0 (by decide))
  have Z6004 := (m.poolC false [3, 43] [60] 0 1 (by decide))
  have Z6008 := (m.poolC false [3, 51] [60] 0 1 (by decide))
  have Z6012 := (m.poolC false [3, 53] [60] 0 1 (by decide))
  have Z6016 := (m.poolC false [3, 54] [60] 0 1 (by decide))
  have Z6028 := (m.poolC false [3, 63] [60] 0 1 (by decide))
  have Z6036 := (m.poolC false [5, 9] [60] 0 1 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6056 := (m.poolC false [5, 23] [60] 0 1 (by decide))
  have Z6064 := (m.poolC false [5, 33] [60] 0 1 (by decide))
  have Z6068 := (m.poolC false [5, 34] [60] 0 1 (by decide))
  have Z6076 := (m.poolC false [5, 43] [60] 0 1 (by decide))
  have Z6084 := (m.poolC false [5, 53] [60] 0 1 (by decide))
  have Z6088 := (m.poolC false [5, 54] [60] 0 1 (by decide))
  have Z6092 := (m.poolC false [5, 57] [60] 0 1 (by decide))
  have Z6096 := (m.poolC false [5, 58] [60] 0 1 (by decide))
  have Z6120 := (m.poolC false [6, 18] [60] 0 1 (by decide))
  have Z6132 := (m.poolC false [6, 33] [60] 0 1 (by decide))
  have Z6136 := (m.poolC false [6, 34] [60] 0 1 (by decide))
  have Z6144 := (m.poolC false [6, 43] [60] 0 1 (by decide))
  have Z6148 := (m.poolC false [6, 51] [60] 0 1 (by decide))
  have Z6152 := (m.poolC false [6, 53] [60] 0 1 (by decide))
  have Z6156 := (m.poolC false [6, 54] [60] 0 1 (by decide))
  have Z6164 := (m.poolC false [6, 58] [60] 0 1 (by decide))
  have Z6180 := (m.poolC false [9, 17] [60] 0 1 (by decide))
  have Z6184 := (m.poolC false [9, 18] [60] 0 1 (by decide))
  have Z6192 := (m.poolC false [9, 27] [60] 0 1 (by decide))
  have Z6208 := (m.poolC false [9, 43] [60] 0 1 (by decide))
  have Z6224 := (m.poolC false [9, 57] [60] 0 1 (by decide))
  have Z6228 := (m.poolC false [9, 58] [60] 0 1 (by decide))
  have Z6265 := (m.poolC false [10, 43] [12] 0 0 (by decide))
  have Z6268 := (m.poolC false [10, 43] [60] 0 1 (by decide))
  have Z6300 := (m.poolC false [15, 18] [60] 0 1 (by decide))
  have Z6304 := (m.poolC false [15, 23] [60] 0 1 (by decide))
  have Z6307 := (m.poolC false [15, 27] [60] 0 0 (by decide))
  have Z6312 := (m.poolC false [15, 33] [60] 0 1 (by decide))
  have Z6316 := (m.poolC false [15, 34] [60] 0 1 (by decide))
  have Z6317 := (m.poolC false [15, 39] [12] 0 0 (by decide))
  have Z6319 := (m.poolC false [15, 39] [60] 0 0 (by decide))
  have Z6320 := (m.poolC false [15, 39] [60] 0 1 (by decide))
  have Z6321 := (m.poolC false [15, 43] [12] 0 0 (by decide))
  have Z6324 := (m.poolC false [15, 43] [60] 0 1 (by decide))
  have Z6336 := (m.poolC false [15, 54] [60] 0 1 (by decide))
  have Z6352 := (m.poolC false [17, 18] [60] 0 1 (by decide))
  have Z6356 := (m.poolC false [17, 23] [60] 0 1 (by decide))
  have Z6360 := (m.poolC false [17, 27] [60] 0 1 (by decide))
  have Z6376 := (m.poolC false [17, 43] [60] 0 1 (by decide))
  have Z6388 := (m.poolC false [17, 54] [60] 0 1 (by decide))
  have Z6392 := (m.poolC false [17, 57] [60] 0 1 (by decide))
  have Z6396 := (m.poolC false [17, 58] [60] 0 1 (by decide))
  have Z6400 := (m.poolC false [17, 63] [60] 0 1 (by decide))
  have Z6404 := (m.poolC false [18, 23] [60] 0 1 (by decide))
  have Z6408 := (m.poolC false [18, 27] [60] 0 1 (by decide))
  have Z6412 := (m.poolC false [18, 33] [60] 0 1 (by decide))
  have Z6416 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6424 := (m.poolC false [18, 43] [60] 0 1 (by decide))
  have Z6432 := (m.poolC false [18, 53] [60] 0 1 (by decide))
  have Z6436 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6440 := (m.poolC false [18, 57] [60] 0 1 (by decide))
  have Z6444 := (m.poolC false [18, 58] [60] 0 1 (by decide))
  have Z6448 := (m.poolC false [18, 63] [60] 0 1 (by decide))
  have Z6452 := (m.poolC false [23, 27] [60] 0 1 (by decide))
  have Z6456 := (m.poolC false [23, 33] [60] 0 1 (by decide))
  have Z6460 := (m.poolC false [23, 34] [60] 0 1 (by decide))
  have Z6464 := (m.poolC false [23, 39] [60] 0 1 (by decide))
  have Z6468 := (m.poolC false [23, 43] [60] 0 1 (by decide))
  have Z6472 := (m.poolC false [23, 51] [60] 0 1 (by decide))
  have Z6476 := (m.poolC false [23, 53] [60] 0 1 (by decide))
  have Z6480 := (m.poolC false [23, 54] [60] 0 1 (by decide))
  have Z6488 := (m.poolC false [23, 58] [60] 0 1 (by decide))
  have Z6500 := (m.poolC false [27, 34] [60] 0 1 (by decide))
  have Z6508 := (m.poolC false [27, 43] [60] 0 1 (by decide))
  have Z6516 := (m.poolC false [27, 53] [60] 0 1 (by decide))
  have Z6520 := (m.poolC false [27, 54] [60] 0 1 (by decide))
  have Z6524 := (m.poolC false [27, 57] [60] 0 1 (by decide))
  have Z6528 := (m.poolC false [27, 58] [60] 0 1 (by decide))
  have Z6536 := (m.poolC false [33, 34] [60] 0 1 (by decide))
  have Z6540 := (m.poolC false [33, 39] [60] 0 1 (by decide))
  have Z6541 := (m.poolC false [33, 43] [12] 0 0 (by decide))
  have Z6544 := (m.poolC false [33, 43] [60] 0 1 (by decide))
  have Z6548 := (m.poolC false [33, 51] [60] 0 1 (by decide))
  have Z6552 := (m.poolC false [33, 53] [60] 0 1 (by decide))
  have Z6556 := (m.poolC false [33, 54] [60] 0 1 (by decide))
  have Z6564 := (m.poolC false [33, 58] [60] 0 1 (by decide))
  have Z6573 := (m.poolC false [34, 43] [12] 0 0 (by decide))
  have Z6576 := (m.poolC false [34, 43] [60] 0 1 (by decide))
  have Z6580 := (m.poolC false [34, 51] [60] 0 1 (by decide))
  have Z6584 := (m.poolC false [34, 53] [60] 0 1 (by decide))
  have Z6588 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6596 := (m.poolC false [34, 58] [60] 0 1 (by decide))
  have Z6599 := (m.poolC false [34, 63] [60] 0 0 (by decide))
  have Z6600 := (m.poolC false [34, 63] [60] 0 1 (by decide))
  have Z6601 := (m.poolC false [39, 43] [12] 0 0 (by decide))
  have Z6604 := (m.poolC false [39, 43] [60] 0 1 (by decide))
  have Z6612 := (m.poolC false [39, 53] [60] 0 1 (by decide))
  have Z6613 := (m.poolC false [39, 54] [12] 0 0 (by decide))
  have Z6615 := (m.poolC false [39, 54] [60] 0 0 (by decide))
  have Z6629 := (m.poolC false [43, 51] [12] 0 0 (by decide))
  have Z6632 := (m.poolC false [43, 51] [60] 0 1 (by decide))
  have Z6636 := (m.poolC false [43, 53] [60] 0 1 (by decide))
  have Z6640 := (m.poolC false [43, 54] [60] 0 1 (by decide))
  have Z6644 := (m.poolC false [43, 57] [60] 0 1 (by decide))
  have Z6648 := (m.poolC false [43, 58] [60] 0 1 (by decide))
  have Z6652 := (m.poolC false [43, 63] [60] 0 1 (by decide))
  have Z6656 := (m.poolC false [51, 53] [60] 0 1 (by decide))
  have Z6660 := (m.poolC false [51, 54] [60] 0 1 (by decide))
  have Z6676 := (m.poolC false [53, 54] [60] 0 1 (by decide))
  have Z6680 := (m.poolC false [53, 57] [60] 0 1 (by decide))
  have Z6704 := (m.poolC false [57, 58] [60] 0 1 (by decide))
  have Z6714 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 6, 27] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 6, 53] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 6, 63] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 9, 54] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 10, 54] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 53] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 54] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 15, 63] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 63] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 54] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 63] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 23, 53] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 23, 63] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 27, 54] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 27, 63] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 39, 63] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 43, 54] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 43, 57] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 43, 58] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 43, 63] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 51, 57] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 51, 63] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 54, 58] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 54, 63] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 57, 63] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 6, 53] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 15, 18] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 15, 53] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 15, 63] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 23, 63] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 27, 63] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 39, 54] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [5, 39, 57] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 43, 53] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 43, 63] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 53, 54] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [6, 15, 17] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [6, 15, 33] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [6, 15, 34] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [6, 15, 43] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [6, 15, 51] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [6, 15, 53] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [6, 15, 54] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [6, 27, 39] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [6, 27, 54] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [6, 33, 43] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [6, 39, 53] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [6, 53, 54] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [9, 15, 53] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [9, 15, 54] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [9, 15, 63] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [9, 18, 43] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [9, 23, 63] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [9, 27, 53] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [9, 39, 57] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [9, 39, 63] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [9, 43, 53] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [9, 43, 54] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [9, 43, 63] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [9, 53, 63] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [9, 54, 63] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [10, 15, 18] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [10, 15, 54] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [10, 27, 54] [] 0 0 (by decide))
  have Z7373 := (m.poolC false [10, 39, 54] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [10, 43, 63] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [15, 17, 34] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [15, 17, 43] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [15, 17, 63] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 33] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [15, 18, 34] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [15, 18, 43] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [15, 18, 54] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [15, 18, 63] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [15, 23, 33] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [15, 23, 43] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [15, 23, 53] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [15, 23, 54] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [15, 23, 58] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [15, 23, 63] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 27, 53] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [15, 27, 63] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 33, 43] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 33, 53] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [15, 34, 53] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 34, 54] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 34, 58] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 39, 43] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 39, 53] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [15, 39, 54] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [15, 39, 57] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [15, 39, 63] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [15, 43, 51] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [15, 43, 53] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [15, 43, 54] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [15, 43, 57] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 43, 58] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [15, 43, 63] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 51, 53] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [15, 51, 63] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [15, 53, 63] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [15, 54, 63] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 63] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 23, 58] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 27, 63] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 43, 53] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [17, 43, 58] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [17, 43, 63] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [17, 51, 63] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [18, 23, 53] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 23, 63] [] 0 0 (by decide))
  have Z7580 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [18, 27, 53] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 27, 63] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7606 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [18, 39, 53] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [18, 39, 54] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 43, 57] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [18, 43, 63] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [18, 51, 53] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 51, 63] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [18, 53, 54] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [18, 54, 58] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [18, 57, 63] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [23, 27, 53] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [23, 27, 63] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [23, 39, 53] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [23, 39, 54] [] 0 0 (by decide))
  have Z7670 := (m.poolC false [23, 43, 57] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [23, 43, 58] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [23, 43, 63] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [23, 51, 53] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [23, 53, 57] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [23, 57, 58] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [27, 39, 53] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [27, 39, 54] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [27, 39, 63] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [27, 43, 53] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [27, 43, 63] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [27, 51, 63] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [27, 53, 54] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [27, 54, 58] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [33, 39, 54] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [33, 43, 53] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [33, 43, 54] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [33, 43, 57] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [33, 43, 58] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 43, 63] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [33, 53, 54] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [34, 39, 54] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [34, 39, 58] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [34, 43, 57] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [34, 43, 58] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [34, 43, 63] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [39, 43, 53] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [39, 43, 57] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [39, 43, 63] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [39, 53, 54] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [39, 53, 63] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [39, 57, 63] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [43, 51, 63] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [43, 53, 58] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [43, 57, 63] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [51, 53, 54] [] 0 0 (by decide))
  intro h24 h39 h44 h56 h62 h64 h72 h79 h80 h96 h103 h108 h120 h124 h126
  have u24 := negOk (f:=f) (i:=24) (fun eq => h24 ((cell (p:=z) (x:=23) (s:=0) (by decide) (by decide)).mp eq))
  have u39 := posOk (f:=f) (i:=39) ((cell (p:=z) (x:=38) (s:=0) (by decide) (by decide)).mpr h39)
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := posOk (f:=f) (i:=56) ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mpr h56)
  have u62 := negOk (f:=f) (i:=62) (fun eq => h62 ((cell (p:=z) (x:=61) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u72 := negOk (f:=f) (i:=72) (fun eq => h72 ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mp eq))
  have u79 := posOk (f:=f) (i:=79) ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mpr h79)
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := posOk (f:=f) (i:=96) ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mpr h96)
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := posOk (f:=f) (i:=124) ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mpr h124)
  have u126 := negOk (f:=f) (i:=126) (fun eq => h126 ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u29 := Z1466
  have u93 := Z1467
  have u95 := (R u96 (R u93 (R u79 Z1582 79) 93) 96)
  have u32 := (R u96 Z1606 96)
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have u60 := (R u124 Z3052 124)
  have u77 := (R u109 (R u93 (R u79 Z660 79) 93) 109)
  have good : Claims4 f s22645 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z4692,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨Z1004,(R (R Z6001 u44 44) u108 108),Z1004,Z1004⟩,⟨(R u109 Z1906 109),Z7349,(R u109 Z1906 109),(R u109 Z1906 109)⟩,(R u56 Z2852 56)⟩,⟨⟨Z162,(R (R (R Z4903 u62 62) u72 72) u126 126),Z162,Z162⟩,⟨Z1190,(R Z6464 u24 24),Z1190,Z1190⟩,⟨(R u109 Z2122 109),Z7496,(R u109 Z2122 109),(R u109 Z2122 109)⟩,(R Z3260 u95 95)⟩,⟨⟨Z475,Z5133,Z475,Z475⟩,⟨Z1413,(R Z6782 u80 80),Z1413,Z1413⟩,⟨(R u45 Z2383 45),(R (R Z7705 u44 44) u108 108),(R u45 Z2383 45),(R u45 Z2383 45)⟩,Z3680⟩,⟨⟨Z682,Z5502,Z682,Z682⟩,⟨(R u96 (R (R Z1656 u80 80) u95 95) 96),Z6948,(R u96 (R (R Z1656 u80 80) u95 95) 96),(R u96 (R (R Z1656 u80 80) u95 95) 96)⟩,(R u113 Z2558 113),(R (R (R Z4042 u62 62) u72 72) u126 126)⟩⟩,⟨⟨⟨(R u65 Z31 65),(R (R (R Z4749 u62 62) u72 72) u126 126),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z1034,Z6120,Z1034,Z1034⟩,⟨Z1969,(R Z7417 u80 80),Z1969,Z1969⟩,(R Z2970 u60 60)⟩,⟨⟨(R u65 Z226 65),Z4957,(R u65 Z226 65),(R u65 Z226 65)⟩,⟨(R u93 Z1287 93),Z6548,(R u93 Z1287 93),(R u93 Z1287 93)⟩,⟨Z2189,(R (R Z7547 u44 44) u108 108),Z2189,Z2189⟩,Z3352⟩,⟨⟨Z504,(R (R Z5325 u62 62) u126 126),Z504,Z504⟩,⟨(R u124 Z1448 124),(R (R Z6811 u44 44) u108 108),(R u124 Z1448 124),(R u124 Z1448 124)⟩,⟨(R Z2459 u64 64),(R (R Z7749 u44 44) u108 108),(R Z2459 u64 64),(R Z2459 u64 64)⟩,Z3741⟩,⟨⟨(R (R (R u79 (R Z774 u77 77) 79) u80 80) u95 95),Z5580,(R (R (R u79 (R Z774 u77 77) 79) u80 80) u95 95),(R (R (R u79 (R Z774 u77 77) 79) u80 80) u95 95)⟩,⟨Z1750,(R (R Z7017 u44 44) u108 108),Z1750,Z1750⟩,(R u113 Z2615 113),Z4130⟩⟩,⟨⟨⟨(R u65 Z66 65),(R Z4804 u72 72),(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z1095,(R Z6300 u80 80),Z1095,Z1095⟩,⟨(R u39 Z2002 39),(R Z7438 u80 80),(R u39 Z2002 39),(R u39 Z2002 39)⟩,(R u124 Z3031 124)⟩,⟨⟨Z293,(R (R Z5019 u62 62) u126 126),Z293,Z293⟩,⟨Z1345,Z6615,Z1345,Z1345⟩,⟨(R u45 Z2299 45),(R (R Z7590 u44 44) u108 108),(R u45 Z2299 45),(R u45 Z2299 45)⟩,Z3496⟩,⟨⟨(R u79 Z551 79),Z5385,(R u79 Z551 79),(R u79 Z551 79)⟩,⟨(R u29 Z1475 29),(R Z6838 u64 64),(R u29 Z1475 29),(R u29 Z1475 29)⟩,⟨(R u113 Z2507 113),(R (R Z7800 u44 44) u108 108),(R u113 Z2507 113),(R u113 Z2507 113)⟩,Z3800⟩,⟨⟨Z920,(R (R Z5645 u62 62) u126 126),Z920,Z920⟩,⟨(R Z1814 u103 103),Z7163,(R Z1814 u103 103),(R Z1814 u103 103)⟩,(R u113 Z2714 113),Z4294⟩⟩,⟨⟨⟨(R u65 Z117 65),(R Z4837 u72 72),(R u65 Z117 65),(R u65 Z117 65)⟩,⟨Z1146,Z6392,Z1146,Z1146⟩,⟨(R u56 Z2047 56),(R Z7465 u80 80),(R u56 Z2047 56),(R u56 Z2047 56)⟩,(R u124 (R Z3101 u108 108) 124)⟩,⟨⟨Z362,Z5089,Z362,Z362⟩,⟨Z1382,Z6725,Z1382,Z1382⟩,⟨(R u109 Z2325 109),(R Z7638 u24 24),(R u109 Z2325 109),(R u109 Z2325 109)⟩,Z3577⟩,⟨⟨(R Z588 u44 44),Z5442,(R Z588 u44 44),(R Z588 u44 44)⟩,⟨(R u96 (R u93 Z1527 93) 96),Z6879,(R u96 (R u93 Z1527 93) 96),(R u96 (R u93 Z1527 93) 96)⟩,(R u49 Z2524 49),Z3880⟩,⟨⟨Z967,(R (R Z5805 u62 62) u126 126),Z967,Z967⟩,⟨Z1848,Z7240,Z1848,Z1848⟩,(R u56 (R u39 Z2790 39) 56),(R (R Z4464 u62 62) u126 126)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z4707,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z1020,Z6016,Z1020,Z1020⟩,⟨Z1936,(R (R Z7399 u24 24) u80 80),Z1936,Z1936⟩,(R u49 Z2895 49)⟩,⟨⟨Z167,Z4908,Z167,Z167⟩,⟨(R Z1198 u95 95),(R Z6480 u24 24),(R Z1198 u95 95),(R Z1198 u95 95)⟩,⟨(R Z2159 u44 44),(R Z7506 u24 24),(R Z2159 u44 44),(R Z2159 u44 44)⟩,(R u124 (R u96 Z3297 96) 124)⟩,⟨⟨Z489,Z5160,Z489,Z489⟩,⟨Z1427,(R Z6788 u80 80),Z1427,Z1427⟩,⟨(R u45 Z2394 45),(R Z7711 u64 64),(R u45 Z2394 45),(R u45 Z2394 45)⟩,Z3707⟩,⟨⟨Z695,Z5523,Z695,Z695⟩,⟨(R u49 (R u1 Z1675 1) 49),(R Z6974 u24 24),(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,(R u49 Z2578 49),Z4058⟩⟩,⟨⟨⟨(R u1 Z36 1),(R Z4756 u72 72),(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z1039,Z6148,Z1039,Z1039⟩,⟨Z1974,(R (R Z7424 u24 24) u80 80),Z1974,Z1974⟩,(R u124 Z2986 124)⟩,⟨⟨Z247,Z4965,Z247,Z247⟩,⟨Z1307,(R (R Z6573 u44 44) u108 108),Z1307,Z1307⟩,⟨(R Z2211 u44 44),(R Z7556 u64 64),(R Z2211 u44 44),(R Z2211 u44 44)⟩,Z3393⟩,⟨⟨Z508,Z5339,Z508,Z508⟩,⟨(R u124 (R u96 Z1452 96) 124),(R Z6817 u64 64),(R u124 (R u96 Z1452 96) 124),(R u124 (R u96 Z1452 96) 124)⟩,⟨Z2475,(R (R (R Z7753 u44 44) u64 64) u108 108),Z2475,Z2475⟩,Z3760⟩,⟨⟨Z792,(R (R Z5596 u62 62) u126 126),Z792,Z792⟩,⟨Z1759,(R (R Z7070 u24 24) u80 80),Z1759,Z1759⟩,Z2628,Z4162⟩⟩,⟨⟨⟨(R u65 Z70 65),(R Z4812 u72 72),(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R Z1121 u24 24),(R Z6316 u80 80),(R Z1121 u24 24),(R Z1121 u24 24)⟩,⟨(R u56 (R u39 Z2033 39) 56),(R Z7445 u80 80),(R u56 (R u39 Z2033 39) 56),(R u56 (R u39 Z2033 39) 56)⟩,(R u124 Z3035 124)⟩,⟨⟨(R Z297 u72 72),Z5041,(R Z297 u72 72),(R Z297 u72 72)⟩,⟨Z1353,(R (R Z6640 u44 44) u108 108),Z1353,Z1353⟩,⟨(R u45 Z2304 45),Z7608,(R u45 Z2304 45),(R u45 Z2304 45)⟩,Z3506⟩,⟨⟨Z562,(R (R Z5406 u62 62) u126 126),Z562,Z562⟩,⟨(R u29 Z1483 29),(R (R Z6856 u44 44) u108 108),(R u29 Z1483 29),(R u29 Z1483 29)⟩,⟨(R u113 Z2511 113),(R Z7811 u64 64),(R u113 Z2511 113),(R u113 Z2511 113)⟩,Z3827⟩,⟨⟨Z926,(R (R Z5670 u62 62) u126 126),Z926,Z926⟩,⟨Z1819,(R Z7191 u80 80),Z1819,Z1819⟩,Z2734,Z4346⟩⟩,⟨⟨⟨(R u65 Z127 65),(R Z4859 u72 72),(R u65 Z127 65),(R u65 Z127 65)⟩,⟨Z1167,Z6408,Z1167,Z1167⟩,⟨Z2067,(R (R (R Z7470 u44 44) u80 80) u108 108),Z2067,Z2067⟩,Z3105⟩,⟨⟨Z371,(R (R Z5100 u62 62) u126 126),Z371,Z371⟩,⟨Z1386,(R Z6747 u64 64),Z1386,Z1386⟩,⟨(R u45 Z2331 45),(R (R (R Z7653 u24 24) u44 44) u108 108),(R u45 Z2331 45),(R u45 Z2331 45)⟩,Z3589⟩,⟨⟨Z594,(R (R Z5452 u62 62) u126 126),Z594,Z594⟩,⟨(R u93 Z1532 93),(R Z6902 u80 80),(R u93 Z1532 93),(R u93 Z1532 93)⟩,(R u49 Z2530 49),Z3884⟩,⟨⟨Z984,(R (R Z5845 u62 62) u126 126),Z984,Z984⟩,⟨Z1856,(R Z7271 u64 64),Z1856,Z1856⟩,(R u39 Z2807 39),(R (R Z4508 u62 62) u126 126)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R Z4733 u72 72),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z1025,(R Z6056 u24 24),Z1025,Z1025⟩,⟨Z1946,(R Z7405 u80 80),Z1946,Z1946⟩,(R u113 Z2933 113)⟩,⟨⟨Z187,Z4937,Z187,Z187⟩,⟨(R u96 Z1229 96),Z6516,(R u96 Z1229 96),(R u96 Z1229 96)⟩,⟨Z2180,(R (R Z7515 u44 44) u108 108),Z2180,Z2180⟩,Z3324⟩,⟨⟨Z496,(R (R Z5176 u62 62) u126 126),Z496,Z496⟩,⟨(R (R Z1439 u32 32) u60 60),(R Z6794 u24 24),(R (R Z1439 u32 32) u60 60),(R (R Z1439 u32 32) u60 60)⟩,⟨(R u109 (R u79 Z2412 79) 109),Z7718,(R u109 (R u79 Z2412 79) 109),(R u109 (R u79 Z2412 79) 109)⟩,Z3718⟩,⟨⟨(R (R Z719 u77 77) u80 80),Z5554,(R (R Z719 u77 77) u80 80),(R (R Z719 u77 77) u80 80)⟩,⟨(R u113 (R u65 Z1701 65) 113),Z6984,(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,(R u49 Z2591 49),Z4070⟩⟩,⟨⟨⟨(R u1 Z42 1),(R (R (R Z4766 u62 62) u72 72) u126 126),(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R u29 Z1044 29),Z6180,(R u29 Z1044 29),(R u29 Z1044 29)⟩,⟨(R u39 Z1983 39),(R (R Z7428 u24 24) u80 80),(R u39 Z1983 39),(R u39 Z1983 39)⟩,Z2999⟩,⟨⟨Z264,(R (R Z4977 u62 62) u126 126),Z264,Z264⟩,⟨Z1327,Z6588,Z1327,Z1327⟩,⟨Z2235,(R Z7573 u24 24),Z2235,Z2235⟩,Z3451⟩,⟨⟨Z512,(R (R Z5350 u62 62) u126 126),Z512,Z512⟩,⟨(R u96 Z1456 96),(R Z6824 u24 24),(R u96 Z1456 96),(R u96 Z1456 96)⟩,⟨(R (R Z2486 u80 80) u108 108),Z7772,(R (R Z2486 u80 80) u108 108),(R (R Z2486 u80 80) u108 108)⟩,Z3764⟩,⟨⟨(R u113 (R u65 Z866 65) 113),Z5616,(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨Z1763,(R (R (R Z7075 u44 44) u80 80) u108 108),Z1763,Z1763⟩,(R u124 Z2663 124),(R (R Z4183 u62 62) u126 126)⟩⟩,⟨⟨⟨(R u1 Z90 1),(R Z4821 u72 72),(R u1 Z90 1),(R u1 Z90 1)⟩,⟨Z1133,(R (R (R Z6321 u44 44) u80 80) u108 108),Z1133,Z1133⟩,⟨(R u56 (R u39 Z2038 39) 56),(R (R (R Z7454 u44 44) u80 80) u108 108),(R u56 (R u39 Z2038 39) 56),(R u56 (R u39 Z2038 39) 56)⟩,(R u124 Z3082 124)⟩,⟨⟨(R u39 Z310 39),Z5050,(R u39 Z310 39),(R u39 Z310 39)⟩,⟨Z1357,Z6656,Z1357,Z1357⟩,⟨(R u109 Z2314 109),Z7618,(R u109 Z2314 109),(R u109 Z2314 109)⟩,Z3536⟩,⟨⟨Z570,Z5426,Z570,Z570⟩,⟨(R u93 Z1493 93),(R (R Z6863 u44 44) u108 108),(R u93 Z1493 93),(R u93 Z1493 93)⟩,⟨(R u113 Z2515 113),(R (R (R Z7831 u44 44) u64 64) u108 108),(R u113 Z2515 113),(R u113 Z2515 113)⟩,Z3843⟩,⟨⟨Z932,(R (R Z5696 u62 62) u126 126),Z932,Z932⟩,⟨Z1825,(R Z7198 u80 80),Z1825,Z1825⟩,Z2779,(R (R Z4364 u62 62) u126 126)⟩⟩,⟨⟨⟨Z141,(R (R (R Z4874 u62 62) u72 72) u126 126),Z141,Z141⟩,⟨(R Z1173 u24 24),Z6432,(R Z1173 u24 24),(R Z1173 u24 24)⟩,⟨(R (R (R Z2081 u72 72) u103 103) u120 120),(R Z7474 u80 80),(R (R (R Z2081 u72 72) u103 103) u120 120),(R (R (R Z2081 u72 72) u103 103) u120 120)⟩,(R u109 (R u93 Z3151 93) 109)⟩,⟨⟨(R Z379 u24 24),(R (R Z5113 u62 62) u126 126),(R Z379 u24 24),(R Z379 u24 24)⟩,⟨Z1396,Z6759,Z1396,Z1396⟩,⟨(R u45 Z2338 45),(R (R (R Z7670 u24 24) u44 44) u108 108),(R u45 Z2338 45),(R u45 Z2338 45)⟩,Z3620⟩,⟨⟨(R (R Z613 u80 80) u108 108),(R (R Z5479 u62 62) u126 126),(R (R Z613 u80 80) u108 108),(R (R Z613 u80 80) u108 108)⟩,⟨(R u29 Z1568 29),Z6912,(R u29 Z1568 29),(R u29 Z1568 29)⟩,(R u113 Z2550 113),(R Z3976 u72 72)⟩,⟨⟨Z989,(R (R Z5868 u62 62) u126 126),Z989,Z989⟩,⟨(R Z1865 u108 108),(R (R (R Z7277 u44 44) u64 64) u108 108),(R Z1865 u108 108),(R Z1865 u108 108)⟩,(R Z2835 u120 120),(R (R Z4615 u62 62) u126 126)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),(R Z4739 u72 72),(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z1029,Z6084,Z1029,Z1029⟩,⟨Z1962,(R Z7413 u80 80),Z1962,Z1962⟩,Z2946⟩,⟨⟨Z191,Z4947,Z191,Z191⟩,⟨Z1254,Z6536,Z1254,Z1254⟩,⟨(R Z2185 u108 108),(R (R Z7524 u44 44) u108 108),(R Z2185 u108 108),(R Z2185 u108 108)⟩,Z3333⟩,⟨⟨Z500,(R (R Z5192 u62 62) u126 126),Z500,Z500⟩,⟨(R u124 Z1443 124),Z6801,(R u124 Z1443 124),(R u124 Z1443 124)⟩,⟨Z2435,(R (R Z7734 u44 44) u108 108),Z2435,Z2435⟩,Z3733⟩,⟨⟨(R u79 Z768 79),(R (R Z5570 u62 62) u126 126),(R u79 Z768 79),(R u79 Z768 79)⟩,⟨Z1723,Z7011,Z1723,Z1723⟩,(R u113 Z2605 113),(R (R Z4115 u62 62) u126 126)⟩⟩,⟨⟨⟨(R u65 Z62 65),(R Z4787 u72 72),(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R u93 Z1082 93),Z6224,(R u93 Z1082 93),(R u93 Z1082 93)⟩,⟨(R u39 Z1996 39),(R (R (R Z7433 u24 24) u64 64) u80 80),(R u39 Z1996 39),(R u39 Z1996 39)⟩,(R u124 Z3026 124)⟩,⟨⟨Z283,Z4990,Z283,Z283⟩,⟨Z1336,(R (R Z6601 u44 44) u108 108),Z1336,Z1336⟩,⟨(R Z2239 u108 108),Z7582,(R Z2239 u108 108),(R Z2239 u108 108)⟩,Z3458⟩,⟨⟨(R u79 Z544 79),(R (R Z5361 u62 62) u126 126),(R u79 Z544 79),(R u79 Z544 79)⟩,⟨(R u29 Z1468 29),(R (R Z6832 u44 44) u108 108),(R u29 Z1468 29),(R u29 Z1468 29)⟩,⟨(R u49 Z2494 49),(R (R Z7780 u44 44) u108 108),(R u49 Z2494 49),(R u49 Z2494 49)⟩,Z3793⟩,⟨⟨Z883,Z5632,Z883,Z883⟩,⟨Z1789,Z7120,Z1789,Z1789⟩,(R Z2677 u120 120),Z4268⟩⟩,⟨⟨⟨(R u1 Z102 1),(R Z4828 u72 72),(R u1 Z102 1),(R u1 Z102 1)⟩,⟨Z1142,(R Z6356 u24 24),Z1142,Z1142⟩,⟨(R u56 Z2042 56),(R Z7459 u80 80),(R u56 Z2042 56),(R u56 Z2042 56)⟩,(R u124 Z3089 124)⟩,⟨⟨Z354,Z5079,Z354,Z354⟩,⟨Z1368,Z6704,Z1368,Z1368⟩,⟨(R u109 Z2319 109),(R Z7631 u64 64),(R u109 Z2319 109),(R u109 Z2319 109)⟩,Z3564⟩,⟨⟨Z577,Z5436,Z577,Z577⟩,⟨Z1500,(R (R (R Z6868 u44 44) u64 64) u108 108),Z1500,Z1500⟩,(R u113 Z2519 113),Z3861⟩,⟨⟨Z941,(R (R Z5759 u62 62) u126 126),Z941,Z941⟩,⟨Z1834,Z7216,Z1834,Z1834⟩,(R (R Z2784 u120 120) u126 126),(R (R Z4416 u62 62) u126 126)⟩⟩,⟨⟨⟨Z152,(R Z4888 u72 72),Z152,Z152⟩,⟨Z1180,(R Z6448 u64 64),Z1180,Z1180⟩,⟨(R u109 Z2110 109),(R Z7489 u24 24),(R u109 Z2110 109),(R u109 Z2110 109)⟩,(R Z3234 u64 64)⟩,⟨⟨(R Z455 u77 77),(R (R Z5125 u62 62) u126 126),(R Z455 u77 77),(R Z455 u77 77)⟩,⟨(R Z1407 u95 95),Z6775,(R Z1407 u95 95),(R Z1407 u95 95)⟩,⟨(R u109 Z2360 109),(R Z7679 u24 24),(R u109 Z2360 109),(R u109 Z2360 109)⟩,Z3671⟩,⟨⟨(R u45 (R u29 Z628 29) 45),Z5493,(R u45 (R u29 Z628 29) 45),(R u45 (R u29 Z628 29) 45)⟩,⟨(R u96 Z1650 96),(R Z6936 u80 80),(R u96 Z1650 96),(R u96 Z1650 96)⟩,(R u113 Z2554 113),(R Z4012 u72 72)⟩,⟨⟨Z997,(R Z5984 u24 24),Z997,Z997⟩,⟨(R Z1870 u108 108),(R Z7298 u80 80),(R Z1870 u108 108),(R Z1870 u108 108)⟩,(R Z2839 u103 103),(R (R Z4668 u62 62) u126 126)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z10 1),(R (R Z4702 u62 62) u126 126),(R u1 Z10 1),(R u1 Z10 1)⟩,⟨Z1005,(R (R Z6004 u44 44) u108 108),Z1005,Z1005⟩,⟨(R u109 Z1917 109),Z7373,(R u109 Z1917 109),(R u109 Z1917 109)⟩,(R (R u56 (R Z2862 u24 24) 56) u64 64)⟩,⟨⟨Z164,Z4905,Z164,Z164⟩,⟨Z1193,(R (R (R Z6468 u24 24) u44 44) u108 108),Z1193,Z1193⟩,⟨Z2136,(R Z7500 u64 64),Z2136,Z2136⟩,(R Z3261 u95 95)⟩,⟨⟨Z478,(R (R Z5136 u62 62) u126 126),Z478,Z478⟩,⟨Z1415,(R Z6785 u80 80),Z1415,Z1415⟩,⟨(R u45 (R u39 Z2384 39) 45),Z7706,(R u45 (R u39 Z2384 39) 45),(R u45 (R u39 Z2384 39) 45)⟩,Z3682⟩,⟨⟨Z692,(R (R Z5508 u62 62) u126 126),Z692,Z692⟩,⟨(R u96 (R (R Z1657 u80 80) u95 95) 96),Z6954,(R u96 (R (R Z1657 u80 80) u95 95) 96),(R u96 (R (R Z1657 u80 80) u95 95) 96)⟩,Z2575,(R (R (R Z4043 u62 62) u72 72) u126 126)⟩⟩,⟨⟨⟨(R u65 Z32 65),(R Z4750 u72 72),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z1035,Z6132,Z1035,Z1035⟩,⟨Z1971,(R Z7419 u80 80),Z1971,Z1971⟩,(R (R Z2972 u60 60) u62 62)⟩,⟨⟨(R u65 Z232 65),Z4959,(R u65 Z232 65),(R u65 Z232 65)⟩,⟨(R u93 Z1292 93),Z6552,(R u93 Z1292 93),(R u93 Z1292 93)⟩,⟨Z2203,(R (R Z7550 u44 44) u108 108),Z2203,Z2203⟩,Z3355⟩,⟨⟨Z505,Z5330,Z505,Z505⟩,⟨(R u124 Z1449 124),Z6812,(R u124 Z1449 124),(R u124 Z1449 124)⟩,⟨(R (R Z2460 u44 44) u64 64),(R (R Z7750 u44 44) u108 108),(R (R Z2460 u44 44) u64 64),(R (R Z2460 u44 44) u64 64)⟩,Z3756⟩,⟨⟨(R (R u79 (R Z776 u77 77) 79) u95 95),(R (R Z5586 u62 62) u126 126),(R (R u79 (R Z776 u77 77) 79) u95 95),(R (R u79 (R Z776 u77 77) 79) u95 95)⟩,⟨Z1754,(R (R (R Z7021 u44 44) u64 64) u108 108),Z1754,Z1754⟩,(R u113 Z2616 113),Z4138⟩⟩,⟨⟨⟨(R u65 Z67 65),(R Z4806 u72 72),(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z1114,(R (R Z6304 u24 24) u80 80),Z1114,Z1114⟩,⟨(R u39 Z2003 39),(R Z7439 u80 80),(R u39 Z2003 39),(R u39 Z2003 39)⟩,(R u124 Z3032 124)⟩,⟨⟨(R Z294 u72 72),(R (R Z5027 u62 62) u126 126),(R Z294 u72 72),(R Z294 u72 72)⟩,⟨Z1347,(R (R Z6629 u44 44) u108 108),Z1347,Z1347⟩,⟨(R u45 Z2300 45),(R (R Z7598 u44 44) u108 108),(R u45 Z2300 45),(R u45 Z2300 45)⟩,Z3498⟩,⟨⟨(R u79 Z555 79),(R (R Z5388 u62 62) u126 126),(R u79 Z555 79),(R u79 Z555 79)⟩,⟨(R u29 Z1477 29),(R (R Z6841 u44 44) u108 108),(R u29 Z1477 29),(R u29 Z1477 29)⟩,⟨(R u113 Z2508 113),(R (R (R Z7802 u44 44) u64 64) u108 108),(R u113 Z2508 113),(R u113 Z2508 113)⟩,Z3811⟩,⟨⟨Z921,Z5646,Z921,Z921⟩,⟨Z1815,(R (R Z7181 u44 44) u108 108),Z1815,Z1815⟩,(R u113 Z2719 113),(R (R Z4306 u62 62) u126 126)⟩⟩,⟨⟨⟨(R u65 Z118 65),(R Z4840 u72 72),(R u65 Z118 65),(R u65 Z118 65)⟩,⟨Z1147,Z6396,Z1147,Z1147⟩,⟨Z2048,(R (R Z7467 u64 64) u80 80),Z2048,Z2048⟩,(R u124 (R Z3102 u108 108) 124)⟩,⟨⟨Z364,Z5092,Z364,Z364⟩,⟨Z1383,Z6726,Z1383,Z1383⟩,⟨(R u109 (R Z2328 u77 77) 109),(R (R Z7642 u24 24) u64 64),(R u109 (R Z2328 u77 77) 109),(R u109 (R Z2328 u77 77) 109)⟩,Z3581⟩,⟨⟨(R Z590 u44 44),Z5445,(R Z590 u44 44),(R Z590 u44 44)⟩,⟨(R u96 (R u93 Z1528 93) 96),(R Z6880 u64 64),(R u96 (R u93 Z1528 93) 96),(R u96 (R u93 Z1528 93) 96)⟩,(R u49 Z2525 49),Z3881⟩,⟨⟨Z979,(R (R Z5809 u62 62) u126 126),Z979,Z979⟩,⟨Z1850,(R (R Z7241 u44 44) u108 108),Z1850,Z1850⟩,(R u56 (R u39 Z2795 39) 56),Z4476⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R (R Z4730 u62 62) u126 126),(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z1021,(R Z6028 u64 64),Z1021,Z1021⟩,⟨Z1937,(R Z7400 u80 80),Z1937,Z1937⟩,(R u113 Z2921 113)⟩,⟨⟨Z175,Z4912,Z175,Z175⟩,⟨(R Z1199 u95 95),(R Z6488 u24 24),(R Z1199 u95 95),(R Z1199 u95 95)⟩,⟨Z2170,(R Z7507 u24 24),Z2170,Z2170⟩,(R u96 Z3300 96)⟩,⟨⟨Z491,(R (R Z5163 u62 62) u126 126),Z491,Z491⟩,⟨(R (R Z1435 u32 32) u60 60),(R Z6789 u80 80),(R (R Z1435 u32 32) u60 60),(R (R Z1435 u32 32) u60 60)⟩,⟨(R u45 (R u39 Z2396 39) 45),(R (R Z7712 u44 44) u108 108),(R u45 (R u39 Z2396 39) 45),(R u45 (R u39 Z2396 39) 45)⟩,Z3708⟩,⟨⟨Z696,Z5527,Z696,Z696⟩,⟨(R u49 (R u1 Z1678 1) 49),(R (R (R Z6975 u24 24) u44 44) u108 108),(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,(R u49 Z2579 49),Z4062⟩⟩,⟨⟨⟨(R u1 Z37 1),(R Z4759 u72 72),(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z1040,Z6152,Z1040,Z1040⟩,⟨Z1975,(R (R Z7425 u24 24) u80 80),Z1975,Z1975⟩,(R u124 Z2987 124)⟩,⟨⟨Z261,Z4967,Z261,Z261⟩,⟨Z1321,(R (R Z6576 u44 44) u108 108),Z1321,Z1321⟩,⟨(R Z2212 u44 44),(R Z7567 u24 24),(R Z2212 u44 44),(R Z2212 u44 44)⟩,Z3395⟩,⟨⟨Z509,Z5340,Z509,Z509⟩,⟨Z1453,(R Z6818 u24 24),Z1453,Z1453⟩,⟨(R Z2482 u108 108),Z7759,(R Z2482 u108 108),(R Z2482 u108 108)⟩,Z3761⟩,⟨⟨Z795,Z5597,Z795,Z795⟩,⟨Z1760,(R Z7072 u80 80),Z1760,Z1760⟩,(R u56 Z2647 56),Z4164⟩⟩,⟨⟨⟨(R u65 Z71 65),(R Z4814 u72 72),(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z1122,(R Z6317 u80 80),Z1122,Z1122⟩,⟨(R u39 Z2034 39),(R (R (R Z7446 u44 44) u80 80) u108 108),(R u39 Z2034 39),(R u39 Z2034 39)⟩,Z3051⟩,⟨⟨(R Z299 u72 72),Z5042,(R Z299 u72 72),(R Z299 u72 72)⟩,⟨Z1354,(R (R Z6644 u44 44) u108 108),Z1354,Z1354⟩,⟨(R u45 Z2306 45),(R (R Z7612 u44 44) u108 108),(R u45 Z2306 45),(R u45 Z2306 45)⟩,Z3528⟩,⟨⟨Z565,(R (R Z5410 u62 62) u126 126),Z565,Z565⟩,⟨(R u93 Z1485 93),Z6858,(R u93 Z1485 93),(R u93 Z1485 93)⟩,⟨(R u113 Z2512 113),(R Z7816 u64 64),(R u113 Z2512 113),(R u113 Z2512 113)⟩,Z3829⟩,⟨⟨Z927,Z5675,Z927,Z927⟩,⟨Z1821,(R Z7194 u80 80),Z1821,Z1821⟩,(R u56 Z2750 56),Z4350⟩⟩,⟨⟨⟨(R u65 Z128 65),(R (R (R Z4866 u62 62) u72 72) u126 126),(R u65 Z128 65),(R u65 Z128 65)⟩,⟨(R Z1170 u24 24),Z6412,(R Z1170 u24 24),(R Z1170 u24 24)⟩,⟨(R (R Z2077 u103 103) u120 120),(R (R (R Z7471 u44 44) u80 80) u108 108),(R (R Z2077 u103 103) u120 120),(R (R Z2077 u103 103) u120 120)⟩,(R u45 (R u29 Z3121 29) 45)⟩,⟨⟨(R Z376 u24 24),Z5101,(R Z376 u24 24),(R Z376 u24 24)⟩,⟨Z1388,(R Z6749 u80 80),Z1388,Z1388⟩,⟨(R u45 Z2333 45),(R (R (R Z7660 u24 24) u44 44) u108 108),(R u45 Z2333 45),(R u45 Z2333 45)⟩,Z3591⟩,⟨⟨Z599,(R (R Z5471 u62 62) u126 126),Z599,Z599⟩,⟨(R u93 Z1534 93),Z6906,(R u93 Z1534 93),(R u93 Z1534 93)⟩,(R u49 Z2531 49),Z3885⟩,⟨⟨Z985,(R (R Z5852 u62 62) u126 126),Z985,Z985⟩,⟨Z1857,(R (R Z7272 u44 44) u108 108),Z1857,Z1857⟩,Z2828,Z4568⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R Z4735 u72 72),(R u65 Z24 65),(R u65 Z24 65)⟩,⟨Z1026,Z6064,Z1026,Z1026⟩,⟨Z1947,(R (R Z7410 u64 64) u80 80),Z1947,Z1947⟩,(R u113 Z2934 113)⟩,⟨⟨(R Z188 u72 72),Z4938,(R Z188 u72 72),(R Z188 u72 72)⟩,⟨(R u96 Z1232 96),Z6520,(R u96 Z1232 96),(R u96 Z1232 96)⟩,⟨Z2182,Z7516,Z2182,Z2182⟩,Z3325⟩,⟨⟨Z497,Z5177,Z497,Z497⟩,⟨(R u96 Z1440 96),Z6795,(R u96 Z1440 96),(R u96 Z1440 96)⟩,⟨(R u109 Z2420 109),(R Z7722 u64 64),(R u109 Z2420 109),(R u109 Z2420 109)⟩,Z3719⟩,⟨⟨(R (R Z720 u77 77) u80 80),(R (R Z5557 u62 62) u126 126),(R (R Z720 u77 77) u80 80),(R (R Z720 u77 77) u80 80)⟩,⟨(R u113 (R u65 Z1704 65) 113),Z6986,(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,(R u113 Z2602 113),Z4084⟩⟩,⟨⟨⟨(R u1 Z43 1),(R Z4767 u72 72),(R u1 Z43 1),(R u1 Z43 1)⟩,⟨(R u93 Z1070 93),Z6184,(R u93 Z1070 93),(R u93 Z1070 93)⟩,⟨(R u39 Z1984 39),(R (R Z7429 u24 24) u80 80),(R u39 Z1984 39),(R u39 Z1984 39)⟩,Z3016⟩,⟨⟨Z267,Z4978,Z267,Z267⟩,⟨Z1328,Z6596,Z1328,Z1328⟩,⟨(R Z2236 u108 108),(R (R Z7577 u24 24) u64 64),(R Z2236 u108 108),(R Z2236 u108 108)⟩,Z3452⟩,⟨⟨Z522,Z5351,Z522,Z522⟩,⟨(R u124 (R u96 Z1457 96) 124),(R (R Z6828 u24 24) u64 64),(R u124 (R u96 Z1457 96) 124),(R u124 (R u96 Z1457 96) 124)⟩,⟨(R (R Z2487 u80 80) u108 108),Z7774,(R (R Z2487 u80 80) u108 108),(R (R Z2487 u80 80) u108 108)⟩,Z3767⟩,⟨⟨(R u113 (R u65 Z872 65) 113),Z5618,(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨Z1765,(R Z7076 u80 80),Z1765,Z1765⟩,(R u124 Z2668 124),(R (R Z4184 u62 62) u126 126)⟩⟩,⟨⟨⟨(R u1 Z91 1),(R (R (R Z4824 u62 62) u72 72) u126 126),(R u1 Z91 1),(R u1 Z91 1)⟩,⟨Z1134,(R (R (R Z6324 u44 44) u80 80) u108 108),Z1134,Z1134⟩,⟨(R u39 Z2039 39),(R Z7455 u80 80),(R u39 Z2039 39),(R u39 Z2039 39)⟩,(R u124 Z3083 124)⟩,⟨⟨(R u79 Z340 79),(R (R Z5056 u62 62) u126 126),(R u79 Z340 79),(R u79 Z340 79)⟩,⟨Z1359,Z6660,Z1359,Z1359⟩,⟨(R u109 Z2315 109),(R Z7622 u64 64),(R u109 Z2315 109),(R u109 Z2315 109)⟩,Z3538⟩,⟨⟨Z571,(R (R Z5429 u62 62) u126 126),Z571,Z571⟩,⟨(R u93 Z1495 93),(R (R Z6865 u44 44) u108 108),(R u93 Z1495 93),(R u93 Z1495 93)⟩,⟨(R u113 Z2516 113),Z7833,(R u113 Z2516 113),(R u113 Z2516 113)⟩,Z3847⟩,⟨⟨Z933,(R (R Z5700 u62 62) u126 126),Z933,Z933⟩,⟨Z1828,(R (R Z7201 u64 64) u80 80),Z1828,Z1828⟩,(R (R Z2781 u120 120) u126 126),Z4366⟩⟩,⟨⟨⟨Z146,(R Z4875 u72 72),Z146,Z146⟩,⟨Z1175,Z6436,Z1175,Z1175⟩,⟨(R (R Z2082 u72 72) u120 120),(R (R Z7478 u64 64) u80 80),(R (R Z2082 u72 72) u120 120),(R (R Z2082 u72 72) u120 120)⟩,Z3211⟩,⟨⟨(R u65 Z434 65),Z5114,(R u65 Z434 65),(R u65 Z434 65)⟩,⟨Z1400,Z6760,Z1400,Z1400⟩,⟨(R u109 Z2356 109),(R (R (R Z7671 u24 24) u44 44) u108 108),(R u109 Z2356 109),(R u109 Z2356 109)⟩,Z3633⟩,⟨⟨(R (R Z614 u80 80) u108 108),Z5488,(R (R Z614 u80 80) u108 108),(R (R Z614 u80 80) u108 108)⟩,⟨(R u96 Z1643 96),(R Z6932 u80 80),(R u96 Z1643 96),(R u96 Z1643 96)⟩,(R u113 Z2551 113),(R Z3986 u72 72)⟩,⟨⟨Z991,Z5902,Z991,Z991⟩,⟨(R Z1866 u108 108),(R Z7286 u64 64),(R Z1866 u108 108),(R Z1866 u108 108)⟩,(R (R Z2836 u103 103) u120 120),(R (R Z4616 u62 62) u126 126)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),(R Z4742 u72 72),(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z1030,Z6088,Z1030,Z1030⟩,⟨Z1963,(R Z7414 u80 80),Z1963,Z1963⟩,Z2956⟩,⟨⟨(R Z192 u72 72),(R (R Z4950 u62 62) u126 126),(R Z192 u72 72),(R Z192 u72 72)⟩,⟨(R u29 Z1255 29),Z6540,(R u29 Z1255 29),(R u29 Z1255 29)⟩,⟨(R Z2186 u108 108),(R (R Z7532 u44 44) u108 108),(R Z2186 u108 108),(R Z2186 u108 108)⟩,Z3335⟩,⟨⟨Z501,Z5314,Z501,Z501⟩,⟨(R u96 Z1444 96),(R Z6805 u64 64),(R u96 Z1444 96),(R u96 Z1444 96)⟩,⟨(R (R Z2456 u44 44) u64 64),(R (R Z7741 u44 44) u108 108),(R (R Z2456 u44 44) u64 64),(R (R Z2456 u44 44) u64 64)⟩,Z3735⟩,⟨⟨(R (R (R u79 (R Z771 u77 77) 79) u80 80) u95 95),Z5571,(R (R (R u79 (R Z771 u77 77) 79) u80 80) u95 95),(R (R (R u79 (R Z771 u77 77) 79) u80 80) u95 95)⟩,⟨Z1735,Z7012,Z1735,Z1735⟩,(R u113 Z2612 113),(R (R Z4116 u62 62) u126 126)⟩⟩,⟨⟨⟨(R u65 Z63 65),(R Z4794 u72 72),(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R u93 Z1083 93),Z6228,(R u93 Z1083 93),(R u93 Z1083 93)⟩,⟨(R u39 Z1998 39),(R Z7435 u80 80),(R u39 Z1998 39),(R u39 Z1998 39)⟩,(R u124 Z3028 124)⟩,⟨⟨Z290,Z4993,Z290,Z290⟩,⟨Z1341,(R (R Z6604 u44 44) u108 108),Z1341,Z1341⟩,⟨(R Z2240 u108 108),Z7583,(R Z2240 u108 108),(R Z2240 u108 108)⟩,Z3488⟩,⟨⟨(R u79 Z545 79),Z5373,(R u79 Z545 79),(R u79 Z545 79)⟩,⟨(R u29 Z1470 29),Z6833,(R u29 Z1470 29),(R u29 Z1470 29)⟩,⟨(R u49 Z2496 49),(R (R (R Z7781 u44 44) u64 64) u108 108),(R u49 Z2496 49),(R u49 Z2496 49)⟩,Z3794⟩,⟨⟨Z894,Z5633,Z894,Z894⟩,⟨Z1799,Z7124,Z1799,Z1799⟩,Z2681,Z4274⟩⟩,⟨⟨⟨(R u1 Z104 1),(R Z4831 u72 72),(R u1 Z104 1),(R u1 Z104 1)⟩,⟨Z1143,Z6360,Z1143,Z1143⟩,⟨(R u56 Z2044 56),(R (R (R Z7461 u44 44) u80 80) u108 108),(R u56 Z2044 56),(R u56 Z2044 56)⟩,(R u124 Z3093 124)⟩,⟨⟨Z355,Z5083,Z355,Z355⟩,⟨Z1369,Z6714,Z1369,Z1369⟩,⟨(R u109 Z2320 109),(R Z7635 u24 24),(R u109 Z2320 109),(R u109 Z2320 109)⟩,Z3566⟩,⟨⟨Z579,Z5437,Z579,Z579⟩,⟨(R u29 Z1505 29),Z6869,(R u29 Z1505 29),(R u29 Z1505 29)⟩,(R u113 Z2520 113),Z3866⟩,⟨⟨Z958,(R (R Z5781 u62 62) u126 126),Z958,Z958⟩,⟨Z1837,(R (R Z7220 u44 44) u108 108),Z1837,Z1837⟩,(R Z2785 u126 126),Z4422⟩⟩,⟨⟨⟨Z158,(R (R (R Z4892 u62 62) u72 72) u126 126),Z158,Z158⟩,⟨Z1181,(R Z6452 u24 24),Z1181,Z1181⟩,⟨(R u109 Z2115 109),Z7490,(R u109 Z2115 109),(R u109 Z2115 109)⟩,(R Z3235 u64 64)⟩,⟨⟨Z459,Z5126,Z459,Z459⟩,⟨(R Z1408 u95 95),(R Z6779 u80 80),(R Z1408 u95 95),(R Z1408 u95 95)⟩,⟨(R u109 Z2362 109),(R Z7685 u24 24),(R u109 Z2362 109),(R u109 Z2362 109)⟩,Z3672⟩,⟨⟨(R u45 (R u29 Z637 29) 45),Z5494,(R u45 (R u29 Z637 29) 45),(R u45 (R u29 Z637 29) 45)⟩,⟨(R u96 (R (R Z1653 u80 80) u95 95) 96),(R Z6938 u80 80),(R u96 (R (R Z1653 u80 80) u95 95) 96),(R u96 (R (R Z1653 u80 80) u95 95) 96)⟩,(R u113 Z2555 113),(R Z4016 u72 72)⟩,⟨⟨Z998,Z5992,Z998,Z998⟩,⟨(R u45 (R u39 Z1873 39) 45),(R (R (R Z7300 u44 44) u80 80) u108 108),(R u45 (R u39 Z1873 39) 45),(R u45 (R u39 Z1873 39) 45)⟩,(R u56 Z2841 56),(R (R Z4686 u62 62) u126 126)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z11 1),(R (R Z4703 u62 62) u126 126),(R u1 Z11 1),(R u1 Z11 1)⟩,⟨Z1009,Z6008,Z1009,Z1009⟩,⟨(R Z1920 u103 103),(R (R (R Z7382 u44 44) u64 64) u108 108),(R Z1920 u103 103),(R Z1920 u103 103)⟩,(R (R u56 (R Z2864 u24 24) 56) u64 64)⟩,⟨⟨Z165,Z4906,Z165,Z165⟩,⟨(R Z1195 u95 95),(R Z6472 u24 24),(R Z1195 u95 95),(R Z1195 u95 95)⟩,⟨Z2156,(R Z7501 u24 24),Z2156,Z2156⟩,(R Z3263 u95 95)⟩,⟨⟨Z486,(R (R Z5155 u62 62) u126 126),Z486,Z486⟩,⟨Z1416,(R (R (R Z6786 u44 44) u80 80) u108 108),Z1416,Z1416⟩,⟨(R u45 Z2385 45),Z7707,(R u45 Z2385 45),(R u45 Z2385 45)⟩,Z3684⟩,⟨⟨Z693,Z5516,Z693,Z693⟩,⟨Z1659,Z6960,Z1659,Z1659⟩,(R u49 Z2576 49),(R (R (R Z4044 u62 62) u72 72) u126 126)⟩⟩,⟨⟨⟨(R u65 Z34 65),(R Z4752 u72 72),(R u65 Z34 65),(R u65 Z34 65)⟩,⟨Z1036,Z6136,Z1036,Z1036⟩,⟨Z1972,(R (R Z7422 u64 64) u80 80),Z1972,Z1972⟩,(R u124 Z2975 124)⟩,⟨⟨(R u65 Z233 65),Z4961,(R u65 Z233 65),(R u65 Z233 65)⟩,⟨(R u93 Z1293 93),Z6556,(R u93 Z1293 93),(R u93 Z1293 93)⟩,⟨Z2209,(R (R (R Z7551 u44 44) u64 64) u108 108),Z2209,Z2209⟩,Z3357⟩,⟨⟨Z506,Z5335,Z506,Z506⟩,⟨(R u96 Z1450 96),Z6813,(R u96 Z1450 96),(R u96 Z1450 96)⟩,⟨(R (R Z2461 u44 44) u64 64),(R (R Z7751 u44 44) u108 108),(R (R Z2461 u44 44) u64 64),(R (R Z2461 u44 44) u64 64)⟩,Z3758⟩,⟨⟨Z788,Z5588,Z788,Z788⟩,⟨Z1755,Z7027,Z1755,Z1755⟩,(R u113 Z2617 113),Z4152⟩⟩,⟨⟨⟨(R u65 Z68 65),(R Z4808 u72 72),(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R Z1116 u24 24),(R Z6307 u80 80),(R Z1116 u24 24),(R Z1116 u24 24)⟩,⟨Z2030,(R (R Z7443 u64 64) u80 80),Z2030,Z2030⟩,(R u124 Z3033 124)⟩,⟨⟨(R Z295 u72 72),Z5037,(R Z295 u72 72),(R Z295 u72 72)⟩,⟨Z1348,(R (R Z6632 u44 44) u108 108),Z1348,Z1348⟩,⟨(R u45 Z2301 45),Z7606,(R u45 Z2301 45),(R u45 Z2301 45)⟩,Z3500⟩,⟨⟨(R u79 Z556 79),Z5398,(R u79 Z556 79),(R u79 Z556 79)⟩,⟨(R u29 Z1480 29),Z6842,(R u29 Z1480 29),(R u29 Z1480 29)⟩,⟨(R u113 Z2509 113),Z7803,(R u113 Z2509 113),(R u113 Z2509 113)⟩,Z3823⟩,⟨⟨Z923,(R (R Z5652 u62 62) u126 126),Z923,Z923⟩,⟨(R Z1817 u103 103),(R Z7189 u80 80),(R Z1817 u103 103),(R Z1817 u103 103)⟩,(R u113 Z2720 113),Z4318⟩⟩,⟨⟨⟨(R u65 Z125 65),(R Z4844 u72 72),(R u65 Z125 65),(R u65 Z125 65)⟩,⟨Z1148,(R Z6400 u64 64),Z1148,Z1148⟩,⟨(R u56 Z2049 56),(R (R (R Z7468 u44 44) u80 80) u108 108),(R u56 Z2049 56),(R u56 Z2049 56)⟩,(R u124 (R Z3103 u108 108) 124)⟩,⟨⟨Z366,Z5093,Z366,Z366⟩,⟨Z1384,Z6737,Z1384,Z1384⟩,⟨Z2329,(R (R (R Z7645 u24 24) u44 44) u108 108),Z2329,Z2329⟩,Z3582⟩,⟨⟨(R Z591 u44 44),Z5447,(R Z591 u44 44),(R Z591 u44 44)⟩,⟨(R u96 (R u93 Z1529 93) 96),(R Z6882 u64 64),(R u96 (R u93 Z1529 93) 96),(R u96 (R u93 Z1529 93) 96)⟩,(R u49 Z2526 49),Z3882⟩,⟨⟨Z980,(R (R Z5816 u62 62) u126 126),Z980,Z980⟩,⟨Z1851,Z7243,Z1851,Z1851⟩,(R u56 Z2796 56),(R (R Z4506 u62 62) u126 126)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R (R Z4731 u62 62) u126 126),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z1022,Z6036,Z1022,Z1022⟩,⟨Z1940,(R Z7402 u80 80),Z1940,Z1940⟩,(R u113 Z2927 113)⟩,⟨⟨Z176,Z4916,Z176,Z176⟩,⟨(R Z1200 u95 95),Z6500,(R Z1200 u95 95),(R Z1200 u95 95)⟩,⟨Z2171,(R Z7510 u24 24),Z2171,Z2171⟩,(R u124 (R u96 Z3309 96) 124)⟩,⟨⟨Z492,Z5172,Z492,Z492⟩,⟨(R Z1437 u60 60),(R (R Z6792 u64 64) u80 80),(R Z1437 u60 60),(R Z1437 u60 60)⟩,⟨(R u109 Z2409 109),(R (R Z7713 u44 44) u108 108),(R u109 Z2409 109),(R u109 Z2409 109)⟩,Z3710⟩,⟨⟨Z714,(R (R Z5530 u62 62) u126 126),Z714,Z714⟩,⟨(R u49 (R u1 Z1679 1) 49),(R Z6977 u24 24),(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,(R u49 Z2589 49),Z4064⟩⟩,⟨⟨⟨(R u1 Z38 1),(R Z4761 u72 72),(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z1041,Z6156,Z1041,Z1041⟩,⟨Z1976,(R (R Z7426 u24 24) u80 80),Z1976,Z1976⟩,(R u124 Z2988 124)⟩,⟨⟨Z262,Z4973,Z262,Z262⟩,⟨Z1322,Z6580,Z1322,Z1322⟩,⟨(R Z2214 u44 44),(R (R (R Z7571 u24 24) u44 44) u108 108),(R Z2214 u44 44),(R Z2214 u44 44)⟩,Z3399⟩,⟨⟨Z510,Z5342,Z510,Z510⟩,⟨(R u124 Z1454 124),(R Z6821 u24 24),(R u124 Z1454 124),(R u124 Z1454 124)⟩,⟨(R (R Z2483 u80 80) u108 108),(R (R Z7769 u44 44) u108 108),(R (R Z2483 u80 80) u108 108),(R (R Z2483 u80 80) u108 108)⟩,Z3762⟩,⟨⟨(R u49 (R u1 Z840 1) 49),Z5612,(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨Z1761,(R Z7073 u80 80),Z1761,Z1761⟩,(R Z2652 u60 60),Z4170⟩⟩,⟨⟨⟨Z88,(R Z4817 u72 72),Z88,Z88⟩,⟨Z1124,(R Z6319 u80 80),Z1124,Z1124⟩,⟨(R u56 (R u39 Z2036 39) 56),(R Z7448 u80 80),(R u56 (R u39 Z2036 39) 56),(R u56 (R u39 Z2036 39) 56)⟩,(R u124 Z3079 124)⟩,⟨⟨Z300,(R (R Z5045 u62 62) u126 126),Z300,Z300⟩,⟨Z1355,(R (R Z6648 u44 44) u108 108),Z1355,Z1355⟩,⟨(R u45 Z2312 45),(R (R Z7615 u44 44) u108 108),(R u45 Z2312 45),(R u45 Z2312 45)⟩,Z3530⟩,⟨⟨Z566,Z5411,Z566,Z566⟩,⟨(R u93 Z1486 93),Z6859,(R u93 Z1486 93),(R u93 Z1486 93)⟩,⟨(R u113 Z2513 113),(R (R (R Z7822 u44 44) u64 64) u108 108),(R u113 Z2513 113),(R u113 Z2513 113)⟩,Z3830⟩,⟨⟨Z930,(R (R Z5678 u62 62) u126 126),Z930,Z930⟩,⟨Z1822,(R (R (R Z7195 u44 44) u80 80) u108 108),Z1822,Z1822⟩,(R Z2759 u62 62),(R (R Z4362 u62 62) u126 126)⟩⟩,⟨⟨⟨(R u65 Z129 65),(R Z4869 u72 72),(R u65 Z129 65),(R u65 Z129 65)⟩,⟨(R Z1171 u24 24),Z6416,(R Z1171 u24 24),(R Z1171 u24 24)⟩,⟨(R (R (R Z2079 u72 72) u103 103) u120 120),(R (R (R Z7472 u44 44) u80 80) u108 108),(R (R (R Z2079 u72 72) u103 103) u120 120),(R (R (R Z2079 u72 72) u103 103) u120 120)⟩,(R u109 (R u93 Z3147 93) 109)⟩,⟨⟨(R Z377 u24 24),Z5108,(R Z377 u24 24),(R Z377 u24 24)⟩,⟨Z1389,(R (R Z6757 u44 44) u108 108),Z1389,Z1389⟩,⟨(R u45 Z2334 45),(R Z7662 u24 24),(R u45 Z2334 45),(R u45 Z2334 45)⟩,Z3596⟩,⟨⟨Z605,Z5474,Z605,Z605⟩,⟨(R u29 Z1564 29),(R (R Z6910 u44 44) u108 108),(R u29 Z1564 29),(R u29 Z1564 29)⟩,(R u49 Z2532 49),Z3886⟩,⟨⟨Z986,(R (R Z5855 u62 62) u126 126),Z986,Z986⟩,⟨Z1860,(R (R Z7273 u44 44) u108 108),Z1860,Z1860⟩,Z2831,(R (R Z4584 u62 62) u126 126)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R Z4736 u72 72),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z1027,Z6068,Z1027,Z1027⟩,⟨Z1948,(R (R Z7411 u24 24) u80 80),Z1948,Z1948⟩,(R u113 Z2939 113)⟩,⟨⟨(R Z189 u72 72),Z4939,(R Z189 u72 72),(R Z189 u72 72)⟩,⟨(R u96 Z1238 96),Z6524,(R u96 Z1238 96),(R u96 Z1238 96)⟩,⟨(R Z2183 u108 108),Z7517,(R Z2183 u108 108),(R Z2183 u108 108)⟩,Z3326⟩,⟨⟨Z498,(R (R Z5181 u62 62) u126 126),Z498,Z498⟩,⟨Z1441,(R (R Z6799 u44 44) u108 108),Z1441,Z1441⟩,⟨(R u109 (R u79 Z2421 79) 109),Z7723,(R u109 (R u79 Z2421 79) 109),(R u109 (R u79 Z2421 79) 109)⟩,Z3721⟩,⟨⟨(R (R Z721 u77 77) u80 80),Z5558,(R (R Z721 u77 77) u80 80),(R (R Z721 u77 77) u80 80)⟩,⟨(R u113 (R u65 Z1705 65) 113),Z6987,(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,(R u113 Z2603 113),Z4102⟩⟩,⟨⟨⟨(R u1 Z44 1),(R Z4785 u72 72),(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R u93 Z1076 93),Z6192,(R u93 Z1076 93),(R u93 Z1076 93)⟩,⟨(R u39 Z1987 39),(R (R Z7430 u24 24) u80 80),(R u39 Z1987 39),(R u39 Z1987 39)⟩,Z3018⟩,⟨⟨Z281,Z4986,Z281,Z281⟩,⟨Z1330,(R Z6599 u64 64),Z1330,Z1330⟩,⟨(R Z2237 u108 108),Z7580,(R Z2237 u108 108),(R Z2237 u108 108)⟩,Z3454⟩,⟨⟨(R u79 Z539 79),Z5353,(R u79 Z539 79),(R u79 Z539 79)⟩,⟨(R u124 (R u96 Z1458 96) 124),Z6830,(R u124 (R u96 Z1458 96) 124),(R u124 (R u96 Z1458 96) 124)⟩,⟨(R u49 Z2490 49),(R (R Z7776 u44 44) u108 108),(R u49 Z2490 49),(R u49 Z2490 49)⟩,Z3773⟩,⟨⟨(R u113 (R u65 Z875 65) 113),Z5620,(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨(R u39 Z1770 39),(R Z7077 u80 80),(R u39 Z1770 39),(R u39 Z1770 39)⟩,(R u124 Z2669 124),Z4254⟩⟩,⟨⟨⟨(R u1 Z92 1),(R Z4825 u72 72),(R u1 Z92 1),(R u1 Z92 1)⟩,⟨Z1135,(R Z6336 u80 80),Z1135,Z1135⟩,⟨(R u56 (R u39 Z2040 39) 56),(R Z7456 u80 80),(R u56 (R u39 Z2040 39) 56),(R u56 (R u39 Z2040 39) 56)⟩,(R u124 Z3085 124)⟩,⟨⟨(R u79 Z343 79),Z5073,(R u79 Z343 79),(R u79 Z343 79)⟩,⟨Z1360,Z6676,Z1360,Z1360⟩,⟨(R u109 Z2316 109),Z7623,(R u109 Z2316 109),(R u109 Z2316 109)⟩,Z3539⟩,⟨⟨Z573,Z5431,Z573,Z573⟩,⟨(R u93 Z1497 93),(R (R Z6866 u44 44) u108 108),(R u93 Z1497 93),(R u93 Z1497 93)⟩,(R u113 Z2517 113),Z3848⟩,⟨⟨Z934,Z5701,Z934,Z934⟩,⟨Z1830,(R Z7203 u24 24),Z1830,Z1830⟩,(R (R Z2782 u120 120) u126 126),Z4368⟩⟩,⟨⟨⟨Z147,(R Z4884 u72 72),Z147,Z147⟩,⟨Z1177,Z6440,Z1177,Z1177⟩,⟨(R u45 Z2084 45),(R (R Z7482 u64 64) u80 80),(R u45 Z2084 45),(R u45 Z2084 45)⟩,(R Z3232 u64 64)⟩,⟨⟨(R u65 Z440 65),Z5118,(R u65 Z440 65),(R u65 Z440 65)⟩,⟨Z1402,Z6766,Z1402,Z1402⟩,⟨(R u109 Z2357 109),(R (R (R (R Z7672 u24 24) u44 44) u64 64) u108 108),(R u109 Z2357 109),(R u109 Z2357 109)⟩,Z3639⟩,⟨⟨(R (R Z616 u80 80) u108 108),Z5489,(R (R Z616 u80 80) u108 108),(R (R Z616 u80 80) u108 108)⟩,⟨(R u96 Z1645 96),(R Z6933 u80 80),(R u96 Z1645 96),(R u96 Z1645 96)⟩,(R u113 Z2552 113),(R Z3998 u72 72)⟩,⟨⟨Z992,(R (R Z5926 u44 44) u108 108),Z992,Z992⟩,⟨(R Z1868 u108 108),(R Z7289 u64 64),(R Z1868 u108 108),(R Z1868 u108 108)⟩,(R (R Z2837 u103 103) u120 120),(R (R Z4666 u62 62) u126 126)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),(R Z4744 u72 72),(R u65 Z29 65),(R u65 Z29 65)⟩,⟨Z1031,Z6092,Z1031,Z1031⟩,⟨Z1964,(R Z7415 u80 80),Z1964,Z1964⟩,Z2966⟩,⟨⟨(R Z193 u72 72),Z4951,(R Z193 u72 72),(R Z193 u72 72)⟩,⟨(R u93 Z1281 93),(R (R Z6541 u44 44) u108 108),(R u93 Z1281 93),(R u93 Z1281 93)⟩,⟨Z2187,(R (R Z7539 u44 44) u108 108),Z2187,Z2187⟩,Z3341⟩,⟨⟨Z502,Z5318,Z502,Z502⟩,⟨(R u96 Z1445 96),(R Z6806 u24 24),(R u96 Z1445 96),(R u96 Z1445 96)⟩,⟨(R Z2457 u44 44),Z7744,(R Z2457 u44 44),(R Z2457 u44 44)⟩,Z3737⟩,⟨⟨(R (R u79 (R Z772 u77 77) 79) u80 80),(R (R Z5575 u62 62) u126 126),(R (R u79 (R Z772 u77 77) 79) u80 80),(R (R u79 (R Z772 u77 77) 79) u80 80)⟩,⟨Z1736,Z7013,Z1736,Z1736⟩,(R u113 Z2613 113),Z4120⟩⟩,⟨⟨⟨(R u65 Z64 65),(R (R (R Z4797 u62 62) u72 72) u126 126),(R u65 Z64 65),(R u65 Z64 65)⟩,⟨(R u93 Z1088 93),(R (R Z6265 u44 44) u108 108),(R u93 Z1088 93),(R u93 Z1088 93)⟩,⟨(R u39 Z1999 39),(R Z7436 u80 80),(R u39 Z1999 39),(R u39 Z1999 39)⟩,(R u124 Z3029 124)⟩,⟨⟨Z291,Z4997,Z291,Z291⟩,⟨Z1342,Z6612,Z1342,Z1342⟩,⟨(R u45 Z2297 45),Z7584,(R u45 Z2297 45),(R u45 Z2297 45)⟩,Z3489⟩,⟨⟨Z546,(R (R Z5380 u62 62) u126 126),Z546,Z546⟩,⟨(R u29 Z1473 29),Z6834,(R u29 Z1473 29),(R u29 Z1473 29)⟩,⟨(R u49 Z2505 49),(R (R Z7797 u44 44) u108 108),(R u49 Z2505 49),(R u49 Z2505 49)⟩,Z3797⟩,⟨⟨Z906,(R (R Z5636 u62 62) u126 126),Z906,Z906⟩,⟨(R Z1812 u103 103),(R (R Z7130 u44 44) u108 108),(R Z1812 u103 103),(R Z1812 u103 103)⟩,(R u113 Z2708 113),Z4276⟩⟩,⟨⟨⟨(R u65 Z115 65),(R Z4833 u72 72),(R u65 Z115 65),(R u65 Z115 65)⟩,⟨Z1144,(R (R Z6376 u44 44) u108 108),Z1144,Z1144⟩,⟨Z2045,(R Z7463 u80 80),Z2045,Z2045⟩,(R u124 Z3096 124)⟩,⟨⟨Z358,(R (R Z5086 u62 62) u126 126),Z358,Z358⟩,⟨Z1370,(R Z6719 u24 24),Z1370,Z1370⟩,⟨(R u109 Z2322 109),(R (R (R Z7636 u24 24) u44 44) u108 108),(R u109 Z2322 109),(R u109 Z2322 109)⟩,Z3572⟩,⟨⟨Z582,Z5438,Z582,Z582⟩,⟨(R u29 Z1506 29),Z6871,(R u29 Z1506 29),(R u29 Z1506 29)⟩,(R u113 Z2521 113),Z3868⟩,⟨⟨Z959,(R (R Z5800 u62 62) u126 126),Z959,Z959⟩,⟨Z1845,(R Z7230 u24 24),Z1845,Z1845⟩,(R (R Z2786 u120 120) u126 126),Z4450⟩⟩,⟨⟨⟨Z159,(R (R (R Z4896 u62 62) u72 72) u126 126),Z159,Z159⟩,⟨Z1184,(R Z6456 u24 24),Z1184,Z1184⟩,⟨(R u109 Z2116 109),(R (R Z7494 u44 44) u108 108),(R u109 Z2116 109),(R u109 Z2116 109)⟩,Z3237⟩,⟨⟨Z471,Z5129,Z471,Z471⟩,⟨(R Z1409 u95 95),(R Z6780 u80 80),(R Z1409 u95 95),(R Z1409 u95 95)⟩,⟨(R u109 Z2364 109),(R (R Z7690 u44 44) u108 108),(R u109 Z2364 109),(R u109 Z2364 109)⟩,Z3674⟩,⟨⟨(R u45 (R u29 Z638 29) 45),(R (R Z5497 u62 62) u126 126),(R u45 (R u29 Z638 29) 45),(R u45 (R u29 Z638 29) 45)⟩,⟨(R u96 (R Z1654 u95 95) 96),(R Z6941 u80 80),(R u96 (R Z1654 u95 95) 96),(R u96 (R Z1654 u95 95) 96)⟩,(R u113 Z2556 113),(R Z4023 u72 72)⟩,⟨⟨Z999,Z5996,Z999,Z999⟩,⟨(R u45 (R u39 Z1885 39) 45),(R Z7303 u80 80),(R u45 (R u39 Z1885 39) 45),(R u45 (R u39 Z1885 39) 45)⟩,(R u56 Z2843 56),(R (R Z4687 u62 62) u126 126)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z18 1),(R (R Z4704 u62 62) u126 126),(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z1016,Z6012,Z1016,Z1016⟩,⟨Z1924,(R Z7398 u80 80),Z1924,Z1924⟩,(R (R u56 (R Z2865 u24 24) 56) u64 64)⟩,⟨⟨Z166,Z4907,Z166,Z166⟩,⟨(R Z1196 u95 95),(R Z6476 u24 24),(R Z1196 u95 95),(R Z1196 u95 95)⟩,⟨(R Z2158 u44 44),(R (R (R Z7505 u24 24) u44 44) u108 108),(R Z2158 u44 44),(R Z2158 u44 44)⟩,(R u124 Z3296 124)⟩,⟨⟨Z488,Z5158,Z488,Z488⟩,⟨Z1421,(R Z6787 u80 80),Z1421,Z1421⟩,⟨(R u45 (R u39 Z2393 39) 45),Z7708,(R u45 (R u39 Z2393 39) 45),(R u45 (R u39 Z2393 39) 45)⟩,Z3686⟩,⟨⟨Z694,(R (R Z5519 u62 62) u126 126),Z694,Z694⟩,⟨(R u49 (R u1 Z1669 1) 49),Z6965,(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,(R u49 Z2577 49),(R Z4047 u72 72)⟩⟩,⟨⟨⟨Z35,(R Z4755 u72 72),Z35,Z35⟩,⟨Z1037,(R (R Z6144 u44 44) u108 108),Z1037,Z1037⟩,⟨Z1973,(R (R Z7423 u24 24) u80 80),Z1973,Z1973⟩,(R u124 Z2976 124)⟩,⟨⟨(R Z244 u77 77),(R (R Z4964 u62 62) u126 126),(R Z244 u77 77),(R Z244 u77 77)⟩,⟨Z1304,Z6564,Z1304,Z1304⟩,⟨(R Z2210 u44 44),Z7552,(R Z2210 u44 44),(R Z2210 u44 44)⟩,Z3392⟩,⟨⟨Z507,(R (R Z5338 u62 62) u126 126),Z507,Z507⟩,⟨(R u96 Z1451 96),Z6814,(R u96 Z1451 96),(R u96 Z1451 96)⟩,⟨Z2469,(R (R Z7752 u44 44) u108 108),Z2469,Z2469⟩,Z3759⟩,⟨⟨Z790,Z5593,Z790,Z790⟩,⟨Z1756,(R Z7068 u80 80),Z1756,Z1756⟩,Z2626,Z4155⟩⟩,⟨⟨⟨(R u65 Z69 65),(R (R (R Z4811 u62 62) u72 72) u126 126),(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R Z1118 u24 24),(R Z6312 u80 80),(R Z1118 u24 24),(R Z1118 u24 24)⟩,⟨(R u39 Z2032 39),(R Z7444 u80 80),(R u39 Z2032 39),(R u39 Z2032 39)⟩,(R u124 Z3034 124)⟩,⟨⟨(R Z296 u72 72),(R (R Z5040 u62 62) u126 126),(R Z296 u72 72),(R Z296 u72 72)⟩,⟨Z1350,(R (R Z6636 u44 44) u108 108),Z1350,Z1350⟩,⟨(R u45 Z2303 45),Z7607,(R u45 Z2303 45),(R u45 Z2303 45)⟩,Z3505⟩,⟨⟨(R u79 Z557 79),(R (R Z5401 u62 62) u126 126),(R u79 Z557 79),(R u79 Z557 79)⟩,⟨(R u29 Z1481 29),(R (R Z6849 u44 44) u108 108),(R u29 Z1481 29),(R u29 Z1481 29)⟩,⟨(R u113 Z2510 113),Z7808,(R u113 Z2510 113),(R u113 Z2510 113)⟩,Z3826⟩,⟨⟨Z924,Z5667,Z924,Z924⟩,⟨Z1818,(R (R Z7190 u24 24) u80 80),Z1818,Z1818⟩,Z2731,Z4322⟩⟩,⟨⟨⟨(R u65 Z126 65),(R (R (R Z4847 u62 62) u72 72) u126 126),(R u65 Z126 65),(R u65 Z126 65)⟩,⟨Z1160,(R Z6404 u24 24),Z1160,Z1160⟩,⟨(R u56 Z2050 56),(R (R (R Z7469 u44 44) u80 80) u108 108),(R u56 Z2050 56),(R u56 Z2050 56)⟩,(R u124 (R Z3104 u108 108) 124)⟩,⟨⟨Z368,Z5095,Z368,Z368⟩,⟨Z1385,Z6743,Z1385,Z1385⟩,⟨(R u45 Z2330 45),(R Z7652 u24 24),(R u45 Z2330 45),(R u45 Z2330 45)⟩,Z3585⟩,⟨⟨Z593,Z5449,Z593,Z593⟩,⟨(R u93 Z1531 93),Z6896,(R u93 Z1531 93),(R u93 Z1531 93)⟩,(R u49 Z2527 49),Z3883⟩,⟨⟨Z983,(R (R Z5841 u62 62) u126 126),Z983,Z983⟩,⟨Z1854,Z7269,Z1854,Z1854⟩,(R u56 (R u39 Z2797 39) 56),(R (R Z4507 u62 62) u126 126)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R (R Z4732 u62 62) u126 126),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z1023,Z6052,Z1023,Z1023⟩,⟨Z1943,(R (R (R Z7404 u44 44) u80 80) u108 108),Z1943,Z1943⟩,(R u113 Z2928 113)⟩,⟨⟨Z182,(R (R Z4919 u62 62) u126 126),Z182,Z182⟩,⟨Z1228,(R (R Z6508 u44 44) u108 108),Z1228,Z1228⟩,⟨Z2179,(R (R Z7511 u24 24) u64 64),Z2179,Z2179⟩,Z3320⟩,⟨⟨Z495,Z5173,Z495,Z495⟩,⟨(R (R Z1438 u32 32) u60 60),Z6793,(R (R Z1438 u32 32) u60 60),(R (R Z1438 u32 32) u60 60)⟩,⟨(R u109 Z2411 109),(R (R (R Z7717 u44 44) u64 64) u108 108),(R u109 Z2411 109),(R u109 Z2411 109)⟩,Z3716⟩,⟨⟨(R (R Z718 u77 77) u80 80),Z5531,(R (R Z718 u77 77) u80 80),(R (R Z718 u77 77) u80 80)⟩,⟨(R u113 (R u65 Z1695 65) 113),(R (R Z6981 u24 24) u64 64),(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,(R u49 Z2590 49),Z4068⟩⟩,⟨⟨⟨(R u1 Z39 1),(R Z4763 u72 72),(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z1042,Z6164,Z1042,Z1042⟩,⟨(R u39 Z1978 39),(R (R (R (R Z7427 u24 24) u44 44) u80 80) u108 108),(R u39 Z1978 39),(R u39 Z1978 39)⟩,(R Z2997 u126 126)⟩,⟨⟨Z263,Z4974,Z263,Z263⟩,⟨Z1323,Z6584,Z1323,Z1323⟩,⟨Z2232,(R Z7572 u24 24),Z2232,Z2232⟩,Z3434⟩,⟨⟨Z511,Z5347,Z511,Z511⟩,⟨(R u124 Z1455 124),(R Z6823 u24 24),(R u124 Z1455 124),(R u124 Z1455 124)⟩,⟨(R (R Z2484 u80 80) u108 108),Z7770,(R (R Z2484 u80 80) u108 108),(R (R Z2484 u80 80) u108 108)⟩,Z3763⟩,⟨⟨(R u49 (R u1 Z846 1) 49),(R (R Z5615 u62 62) u126 126),(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨Z1762,(R Z7074 u80 80),Z1762,Z1762⟩,(R u124 Z2662 124),(R (R Z4182 u62 62) u126 126)⟩⟩,⟨⟨⟨(R u1 Z89 1),(R Z4819 u72 72),(R u1 Z89 1),(R u1 Z89 1)⟩,⟨Z1125,(R Z6320 u80 80),Z1125,Z1125⟩,⟨(R u39 Z2037 39),(R Z7453 u80 80),(R u39 Z2037 39),(R u39 Z2037 39)⟩,(R u124 Z3080 124)⟩,⟨⟨(R u39 Z304 39),(R (R Z5049 u62 62) u126 126),(R u39 Z304 39),(R u39 Z304 39)⟩,⟨Z1356,(R (R (R Z6652 u44 44) u64 64) u108 108),Z1356,Z1356⟩,⟨(R u109 Z2313 109),(R (R (R Z7617 u44 44) u64 64) u108 108),(R u109 Z2313 109),(R u109 Z2313 109)⟩,Z3531⟩,⟨⟨Z568,(R (R Z5417 u62 62) u126 126),Z568,Z568⟩,⟨(R u93 Z1488 93),(R Z6862 u64 64),(R u93 Z1488 93),(R u93 Z1488 93)⟩,⟨(R u113 Z2514 113),(R (R Z7825 u44 44) u108 108),(R u113 Z2514 113),(R u113 Z2514 113)⟩,Z3831⟩,⟨⟨Z931,(R (R Z5691 u62 62) u126 126),Z931,Z931⟩,⟨Z1824,(R Z7197 u80 80),Z1824,Z1824⟩,Z2770,(R (R Z4363 u62 62) u126 126)⟩⟩,⟨⟨⟨(R u65 Z130 65),(R Z4871 u72 72),(R u65 Z130 65),(R u65 Z130 65)⟩,⟨(R Z1172 u24 24),(R (R Z6424 u44 44) u108 108),(R Z1172 u24 24),(R Z1172 u24 24)⟩,⟨(R (R (R Z2080 u72 72) u103 103) u120 120),(R (R (R (R Z7473 u44 44) u64 64) u80 80) u108 108),(R (R (R Z2080 u72 72) u103 103) u120 120),(R (R (R Z2080 u72 72) u103 103) u120 120)⟩,(R u109 (R u93 Z3150 93) 109)⟩,⟨⟨(R Z378 u24 24),Z5110,(R Z378 u24 24),(R Z378 u24 24)⟩,⟨Z1394,Z6758,Z1394,Z1394⟩,⟨(R u45 Z2336 45),(R Z7663 u24 24),(R u45 Z2336 45),(R u45 Z2336 45)⟩,Z3613⟩,⟨⟨(R Z612 u80 80),Z5476,(R Z612 u80 80),(R Z612 u80 80)⟩,⟨(R u29 Z1566 29),Z6911,(R u29 Z1566 29),(R u29 Z1566 29)⟩,(R u113 Z2549 113),Z3970⟩,⟨⟨Z988,(R (R Z5862 u62 62) u126 126),Z988,Z988⟩,⟨Z1863,(R (R Z7274 u44 44) u108 108),Z1863,Z1863⟩,(R (R Z2834 u103 103) u120 120),Z4588⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R Z4738 u72 72),(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z1028,(R (R Z6076 u44 44) u108 108),Z1028,Z1028⟩,⟨Z1950,(R Z7412 u80 80),Z1950,Z1950⟩,Z2942⟩,⟨⟨(R Z190 u72 72),Z4943,(R Z190 u72 72),(R Z190 u72 72)⟩,⟨(R (R Z1250 u72 72) u120 120),Z6528,(R (R Z1250 u72 72) u120 120),(R (R Z1250 u72 72) u120 120)⟩,⟨(R Z2184 u108 108),(R Z7521 u64 64),(R Z2184 u108 108),(R Z2184 u108 108)⟩,Z3328⟩,⟨⟨Z499,(R (R Z5185 u62 62) u126 126),Z499,Z499⟩,⟨Z1442,Z6800,Z1442,Z1442⟩,⟨(R u109 (R u79 Z2424 79) 109),Z7728,(R u109 (R u79 Z2424 79) 109),(R u109 (R u79 Z2424 79) 109)⟩,Z3722⟩,⟨⟨(R Z722 u77 77),Z5567,(R Z722 u77 77),(R Z722 u77 77)⟩,⟨Z1712,(R Z6991 u64 64),Z1712,Z1712⟩,(R u113 Z2604 113),(R (R Z4114 u62 62) u126 126)⟩⟩,⟨⟨⟨(R u1 Z45 1),(R Z4786 u72 72),(R u1 Z45 1),(R u1 Z45 1)⟩,⟨(R u93 Z1077 93),(R (R Z6208 u44 44) u108 108),(R u93 Z1077 93),(R u93 Z1077 93)⟩,⟨(R u39 Z1989 39),(R (R Z7432 u24 24) u80 80),(R u39 Z1989 39),(R u39 Z1989 39)⟩,(R Z3020 u60 60)⟩,⟨⟨Z282,(R (R Z4989 u62 62) u126 126),Z282,Z282⟩,⟨Z1335,(R Z6600 u64 64),Z1335,Z1335⟩,⟨(R Z2238 u108 108),(R (R Z7581 u44 44) u108 108),(R Z2238 u108 108),(R Z2238 u108 108)⟩,Z3455⟩,⟨⟨(R u79 Z543 79),Z5358,(R u79 Z543 79),(R u79 Z543 79)⟩,⟨(R u124 Z1459 124),Z6831,(R u124 Z1459 124),(R u124 Z1459 124)⟩,⟨(R u49 Z2492 49),(R (R Z7779 u44 44) u108 108),(R u49 Z2492 49),(R u49 Z2492 49)⟩,Z3774⟩,⟨⟨(R u113 (R u65 Z876 65) 113),(R (R Z5623 u62 62) u126 126),(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨(R u39 Z1783 39),(R Z7078 u80 80),(R u39 Z1783 39),(R u39 Z1783 39)⟩,(R u124 Z2674 124),Z4262⟩⟩,⟨⟨⟨(R u1 Z100 1),(R Z4826 u72 72),(R u1 Z100 1),(R u1 Z100 1)⟩,⟨Z1140,Z6352,Z1140,Z1140⟩,⟨Z2041,(R Z7457 u80 80),Z2041,Z2041⟩,(R u124 Z3087 124)⟩,⟨⟨(R (R Z349 u72 72) u103 103),Z5075,(R (R Z349 u72 72) u103 103),(R (R Z349 u72 72) u103 103)⟩,⟨Z1362,Z6680,Z1362,Z1362⟩,⟨(R u109 Z2318 109),Z7628,(R u109 Z2318 109),(R u109 Z2318 109)⟩,Z3540⟩,⟨⟨Z576,Z5434,Z576,Z576⟩,⟨(R (R u93 (R Z1499 u77 77) 93) u95 95),(R (R Z6867 u44 44) u108 108),(R (R u93 (R Z1499 u77 77) 93) u95 95),(R (R u93 (R Z1499 u77 77) 93) u95 95)⟩,(R u113 Z2518 113),Z3852⟩,⟨⟨Z936,(R (R Z5707 u62 62) u126 126),Z936,Z936⟩,⟨Z1831,(R (R Z7208 u44 44) u108 108),Z1831,Z1831⟩,(R Z2783 u120 120),(R (R Z4414 u62 62) u126 126)⟩⟩,⟨⟨⟨Z148,(R (R (R Z4887 u62 62) u72 72) u126 126),Z148,Z148⟩,⟨Z1178,Z6444,Z1178,Z1178⟩,⟨(R u45 Z2096 45),(R (R Z7485 u64 64) u80 80),(R u45 Z2096 45),(R u45 Z2096 45)⟩,(R Z3233 u64 64)⟩,⟨⟨(R u65 Z446 65),Z5122,(R u65 Z446 65),(R u65 Z446 65)⟩,⟨Z1406,(R (R Z6772 u44 44) u108 108),Z1406,Z1406⟩,⟨(R u109 Z2359 109),(R Z7673 u24 24),(R u109 Z2359 109),(R u109 Z2359 109)⟩,Z3642⟩,⟨⟨(R (R Z617 u80 80) u108 108),(R (R Z5492 u62 62) u126 126),(R (R Z617 u80 80) u108 108),(R (R Z617 u80 80) u108 108)⟩,⟨(R u96 Z1647 96),(R (R Z6934 u24 24) u80 80),(R u96 Z1647 96),(R u96 Z1647 96)⟩,(R u113 Z2553 113),(R Z4002 u72 72)⟩,⟨⟨Z993,(R Z5972 u80 80),Z993,Z993⟩,⟨(R Z1869 u108 108),(R Z7294 u80 80),(R Z1869 u108 108),(R Z1869 u108 108)⟩,(R (R Z2838 u103 103) u120 120),(R (R Z4667 u62 62) u126 126)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),(R Z4746 u72 72),(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z1032,Z6096,Z1032,Z1032⟩,⟨Z1966,(R (R (R Z7416 u44 44) u80 80) u108 108),Z1966,Z1966⟩,(R (R Z2969 u60 60) u62 62)⟩,⟨⟨(R u65 Z221 65),Z4954,(R u65 Z221 65),(R u65 Z221 65)⟩,⟨(R u93 Z1286 93),(R (R Z6544 u44 44) u108 108),(R u93 Z1286 93),(R u93 Z1286 93)⟩,⟨(R Z2188 u108 108),(R (R Z7546 u44 44) u108 108),(R Z2188 u108 108),(R Z2188 u108 108)⟩,Z3351⟩,⟨⟨Z503,Z5322,Z503,Z503⟩,⟨(R u124 (R u96 Z1446 96) 124),Z6807,(R u124 (R u96 Z1446 96) 124),(R u124 (R u96 Z1446 96) 124)⟩,⟨(R (R Z2458 u44 44) u64 64),(R (R Z7748 u44 44) u108 108),(R (R Z2458 u44 44) u64 64),(R (R Z2458 u44 44) u64 64)⟩,Z3738⟩,⟨⟨(R (R (R u79 (R Z773 u77 77) 79) u80 80) u95 95),(R (R Z5579 u62 62) u126 126),(R (R (R u79 (R Z773 u77 77) 79) u80 80) u95 95),(R (R (R u79 (R Z773 u77 77) 79) u80 80) u95 95)⟩,⟨Z1749,(R Z7015 u64 64),Z1749,Z1749⟩,(R u113 Z2614 113),Z4126⟩⟩,⟨⟨⟨(R u65 Z65 65),(R Z4798 u72 72),(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z1091,(R (R Z6268 u44 44) u108 108),Z1091,Z1091⟩,⟨(R u39 Z2001 39),(R (R (R Z7437 u44 44) u80 80) u108 108),(R u39 Z2001 39),(R u39 Z2001 39)⟩,(R u124 Z3030 124)⟩,⟨⟨Z292,(R (R Z5000 u62 62) u126 126),Z292,Z292⟩,⟨Z1344,Z6613,Z1344,Z1344⟩,⟨(R u45 Z2298 45),(R Z7587 u64 64),(R u45 Z2298 45),(R u45 Z2298 45)⟩,Z3493⟩,⟨⟨(R u79 Z550 79),Z5381,(R u79 Z550 79),(R u79 Z550 79)⟩,⟨(R u29 Z1474 29),Z6835,(R u29 Z1474 29),(R u29 Z1474 29)⟩,⟨(R u113 Z2506 113),(R (R Z7798 u44 44) u108 108),(R u113 Z2506 113),(R u113 Z2506 113)⟩,Z3799⟩,⟨⟨Z907,(R (R Z5641 u62 62) u126 126),Z907,Z907⟩,⟨(R Z1813 u103 103),Z7147,(R Z1813 u103 103),(R Z1813 u103 103)⟩,(R u113 Z2713 113),Z4280⟩⟩,⟨⟨⟨(R u65 Z116 65),(R (R (R Z4836 u62 62) u72 72) u126 126),(R u65 Z116 65),(R u65 Z116 65)⟩,⟨Z1145,Z6388,Z1145,Z1145⟩,⟨(R u56 Z2046 56),(R Z7464 u80 80),(R u56 Z2046 56),(R u56 Z2046 56)⟩,(R u124 (R Z3099 u108 108) 124)⟩,⟨⟨Z360,Z5088,Z360,Z360⟩,⟨Z1381,Z6720,Z1381,Z1381⟩,⟨(R u109 Z2323 109),(R Z7637 u24 24),(R u109 Z2323 109),(R u109 Z2323 109)⟩,Z3575⟩,⟨⟨(R Z587 u44 44),(R (R Z5441 u62 62) u126 126),(R Z587 u44 44),(R Z587 u44 44)⟩,⟨(R u29 Z1508 29),(R Z6873 u64 64),(R u29 Z1508 29),(R u29 Z1508 29)⟩,(R u49 Z2523 49),Z3875⟩,⟨⟨Z960,Z5801,Z960,Z960⟩,⟨Z1847,(R (R Z7237 u24 24) u64 64),Z1847,Z1847⟩,Z2787,(R (R Z4462 u62 62) u126 126)⟩⟩,⟨⟨⟨Z160,(R Z4897 u72 72),Z160,Z160⟩,⟨Z1186,(R Z6460 u24 24),Z1186,Z1186⟩,⟨(R u109 Z2121 109),Z7495,(R u109 Z2121 109),(R u109 Z2121 109)⟩,Z3245⟩,⟨⟨Z472,Z5131,Z472,Z472⟩,⟨(R Z1411 u95 95),(R (R Z6781 u24 24) u80 80),(R Z1411 u95 95),(R Z1411 u95 95)⟩,⟨Z2382,(R (R Z7698 u44 44) u108 108),Z2382,Z2382⟩,Z3675⟩,⟨⟨Z671,(R (R Z5501 u62 62) u126 126),Z671,Z671⟩,⟨(R u96 (R (R Z1655 u80 80) u95 95) 96),(R (R Z6945 u64 64) u80 80),(R u96 (R (R Z1655 u80 80) u95 95) 96),(R u96 (R (R Z1655 u80 80) u95 95) 96)⟩,(R u113 Z2557 113),(R (R (R Z4041 u62 62) u72 72) u126 126)⟩,⟨⟨Z1003,Z6000,Z1003,Z1003⟩,⟨(R u109 Z1905 109),(R (R (R Z7336 u24 24) u44 44) u108 108),(R u109 Z1905 109),(R u109 Z1905 109)⟩,(R u56 Z2846 56),(R (R Z4688 u62 62) u126 126)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p22645 ok22645)
