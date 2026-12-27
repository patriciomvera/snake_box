import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1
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
private def s19235 : Store4 := (node (node (node (node (node (node (lf 1106053) (lf 82472767504396) (lf 1106053) (lf 1106053)) (lf 16308953267) (lf 15906676901) (lf 15033983072)) (node (node (lf 112711552868493) (lf 134153572876356) (lf 112711552868493) (lf 112711552868493)) (lf 12953559213) (lf 7449960495) (lf 92369580261406)) (node (lf 7896026205551422750854) (lf 130305886871749) (lf 1117028513516142806) (lf 123158187999296)) (node (lf 7046766631) (lf 1108003719927611542) (lf 3424597) (lf 8264925065921484406828))) (node (node (node (lf 2483134469) (lf 134149948997646) (lf 2483134469) (lf 2483134469)) (lf 1098981675319459988) (lf 16577781959) (lf 918841537642201128)) (node (lf 11745239183) (lf 12819292319) (lf 132507192107241) (lf 11274879016)) (node (lf 1581201) (lf 130856783528134) (lf 210014640652382) (lf 123159530176596)) (node (lf 1400875) (lf 8389402717) (lf 3178861) (lf 1008901982364893230))) (node (node (node (lf 10134560903) (lf 107763145932836) (lf 10134560903) (lf 10134560903)) (lf 1107986125593821334) (lf 1117024664621465768) (lf 123154966773776)) (node (lf 79724123619464) (lf 117111747289221) (lf 68727597867061) (lf 131952938975276)) (node (lf 99517413531813) (lf 14430150867) (lf 3547567) (lf 756691607138664478)) (node (lf 130303739125901) (lf 1827031) (lf 3506557) (lf 9150503894947532996662))) (node (node (node (lf 11342585993) (lf 127556503011396) (lf 11342585993) (lf 11342585993)) (lf 417835) (lf 68726792233005) (lf 8855220860888101011472)) (node (lf 954862087049461892) (lf 57729259986953) (lf 2023543) (lf 131953475846196)) (node (lf 96218610196615) (lf 1098995421161226388) (lf 3506479) (lf 9150395800859894513704)) (node (lf 131403384971407) (lf 1892515) (lf 12215148598) (lf 1080976069077368908)))) (node (node (node (node (lf 1597573) (lf 107761535320076) (lf 1597573) (lf 1597573)) (lf 3557187621) (lf 9003074085041038983332) (lf 16644333688)) (node (node (lf 7527046280383705464964) (lf 129757942218856) (lf 7527046280383705464964) (lf 7527046280383705464964)) (lf 4362592303) (lf 132507192090799) (lf 100066161770526)) (node (lf 10067542152) (lf 130305886822541) (lf 8121147497) (lf 13690830920)) (node (lf 57727112224777) (lf 761939) (lf 3539291) (lf 8264961094718503436332))) (node (node (node (lf 13221568645) (lf 1228822) (lf 13221568645) (lf 13221568645)) (lf 7986405399) (lf 66527500509225) (lf 123158389555296)) (node (lf 11745222791) (lf 175926223028284) (lf 132507124990184) (lf 131952670539816)) (node (lf 303139) (lf 130856783495310) (lf 1720439936224313406) (lf 123159664394326)) (node (lf 15772000427) (lf 15101305037) (lf 3285391) (lf 8265006135112823734324))) (node (node (node (lf 11208351879) (lf 1359910) (lf 11208351879) (lf 11208351879)) (lf 3691421737) (lf 15906726091) (lf 6198817656675055681552)) (node (lf 14161191059) (lf 1026937276495052932) (lf 136905641320661) (lf 11677532206)) (node (lf 125906229469349) (lf 14430134419) (lf 3408159) (lf 8264961087021922041886)) (node (lf 846771849111306380) (lf 193520556818524) (lf 3408255) (lf 918839882200711232))) (node (node (node (lf 11476770955) (lf 1933420) (lf 11476770955) (lf 11476770955)) (lf 1548459) (lf 130307900154029) (lf 810727106085814288)) (node (lf 12282159251) (lf 7047028745) (lf 8121147447) (lf 12214403126)) (node (lf 100617059360903) (lf 65426780905495) (lf 3359035) (lf 9150404808059149271080)) (node (lf 1071961176664260774) (lf 1990819) (lf 589859) (lf 78074452492296)))) (node (node (node (node (lf 1597575) (lf 135249326424076) (lf 1597575) (lf 1597575)) (lf 99517816152213) (lf 6912794663) (lf 878294296917508126)) (node (node (lf 1171471) (lf 135256305746036) (lf 1171471) (lf 1171471)) (lf 4228309023) (lf 16040943791) (lf 116558836432926)) (node (lf 1288081174635470862) (lf 1062970472097464460) (lf 136905775554793) (lf 16107044936)) (node (lf 128104447402121) (lf 1810635) (lf 3490145) (lf 1008900882853265452))) (node (node (node (lf 11074183301) (lf 127553416003606) (lf 11074183301) (lf 11074183301)) (lf 100617327796375) (lf 136905372803301) (lf 95667175669776)) (node (lf 9346855575561) (lf 581699) (lf 16443662515) (lf 98967589650476)) (node (lf 1351843) (lf 5167980561) (lf 16175079617) (lf 136354475212896)) (node (lf 8633859947400709554314) (lf 6510338135) (lf 3449251) (lf 1080962874132201524))) (node (node (node (lf 13356032135) (lf 107763280150566) (lf 13356032135) (lf 13356032135)) (lf 8120623145) (lf 1071986469458493610) (lf 756683907067609104)) (node (lf 945853788350218387) (lf 14430036103) (lf 136905641205941) (lf 123156980039726)) (node (lf 8412526040113757855906) (lf 134704470319301) (lf 3195173) (lf 9150593953745941037086)) (node (lf 8707709974640019669132) (lf 1892581) (lf 3539327) (lf 954868682440998976))) (node (node (node (lf 909820592747806859) (lf 129757942218856) (lf 909820592747806859) (lf 909820592747806859)) (lf 104466222563498) (lf 130307497500845) (lf 7822284257551779889168)) (node (lf 12282159239) (lf 13758980235) (lf 7986667575) (lf 123157516910646)) (node (lf 8486285992611741450374) (lf 118211661586583) (lf 3408193) (lf 1080956277062434856)) (node (lf 8781505959233624260750) (lf 7315693605) (lf 13690830915) (lf 108860778528776)))) (node (node (node (node (lf 1335443) (lf 91268994875406) (lf 1335443) (lf 1335443)) (lf 846776247694688404) (lf 15638257831) (lf 774711505823563816)) (node (lf 9731956875) (lf 516127) (lf 62129856946281) (lf 136350046027806)) (node (lf 999903581552427150) (lf 16040681615) (lf 1711436585663037500) (lf 123158993305676)) (node (lf 1044928033423917192) (lf 122060556353738) (lf 3195235) (lf 918829986596061230))) (node (node (node (lf 2617319431) (lf 8707610890496253411364) (lf 2617319431) (lf 2617319431)) (lf 135801968320663) (lf 1117024664621465828) (lf 9664266256)) (node (lf 79724190736521) (lf 1630403) (lf 1108019665060905138) (lf 112161729380396)) (node (lf 1351717) (lf 6510157841) (lf 16107962560) (lf 16644014200)) (node (lf 11068532865973856059428) (lf 6376054815) (lf 3391869) (lf 8265006136212335362102))) (node (node (node (lf 9731907719) (lf 135251071254566) (lf 9731907719) (lf 9731907719)) (lf 8120705065) (lf 68727060930637) (lf 774698305577123856)) (node (lf 12147925125) (lf 57729259987013) (lf 1117027414004498612) (lf 12080185396)) (node (lf 1368103) (lf 134704470204565) (lf 3391789) (lf 8264925063722461151272)) (node (lf 11142112669538808283150) (lf 1876131) (lf 11275624488) (lf 1080976068271767624))) (node (node (node (lf 112709673787531) (lf 108864805060676) (lf 112709673787531) (lf 112709673787531)) (lf 4094074925) (lf 1067481769849749676) (lf 918813493921644560)) (node (lf 118209782145171) (lf 1679437) (lf 136905775440055) (lf 12885491776)) (node (lf 2751782949) (lf 135804116066455) (lf 3162439) (lf 8265105207707556298792)) (node (lf 12282405043) (lf 15638241477) (lf 14362632278) (lf 134149546344456))))) (node (node (node (node (node (lf 1138821) (lf 7231862344203410636812) (lf 1138821) (lf 1138821)) (lf 16308920467) (lf 16443547845) (lf 16107044899)) (node (node (lf 112711552835717) (lf 135253084520516) (lf 112711552835717) (lf 112711552835717)) (lf 12685058221) (lf 7449927727) (lf 94568603549726)) (node (lf 1237141) (lf 112713566560397) (lf 1117028513516142774) (lf 131954281152576)) (node (lf 57727112241161) (lf 1108007568553853078) (lf 3424599) (lf 7084360466799689891884))) (node (node (node (lf 9463472261) (lf 134150351650836) (lf 9463472261) (lf 9463472261)) (lf 1499191) (lf 16577781927) (lf 92369916493864)) (node (lf 10671480971) (lf 12819226783) (lf 16175194349) (lf 112161460944936)) (node (lf 1843345) (lf 122059348295822) (lf 210014640652350) (lf 131955623329876)) (node (lf 3154485291) (lf 8389369941) (lf 3244397) (lf 7527091336166825705524))) (node (node (node (lf 11208302727) (lf 127554355527716) (lf 11208302727) (lf 11208302727)) (lf 1107989974220062870) (lf 1117024664621449384) (lf 131951059927056)) (node (lf 3422740499) (lf 1026937276964839618) (lf 66528305913909) (lf 136350985551916)) (node (lf 95119098552453) (lf 16309199059) (lf 3178761) (lf 8264916051025648255006)) (node (lf 103915460010125) (lf 14967038111) (lf 3539325) (lf 8855446061760190873654))) (node (node (node (lf 756683911430455428) (lf 1622086) (lf 756683911430455428) (lf 756683911430455428)) (lf 1414164371881738282) (lf 110016382146554406048989228) (lf 6715425569931664982032)) (node (lf 1237015) (lf 7047028805) (lf 8121147507) (lf 136351522422836)) (node (lf 127005338443943) (lf 1098999269653250196) (lf 3277107) (lf 7084369471799921393704)) (node (lf 105015105872015) (lf 1990891) (lf 12885426211) (lf 1008923972597448790)))) (node (node (node (node (lf 1138823) (lf 108861046964236) (lf 1138823) (lf 1138823)) (lf 64324987412517) (lf 7986864231) (lf 16643981379)) (node (node (lf 918828891648401546) (lf 134155988795496) (lf 918828891648401546) (lf 918828891648401546)) (lf 4362592287) (lf 16175194343) (lf 105563719991326)) (node (lf 1302559) (lf 1062970472097464516) (lf 8121131113) (lf 14227767368)) (node (lf 7046766601) (lf 1558297154291384394) (lf 3318163) (lf 7896071249239915102252))) (node (node (node (lf 10000375941) (lf 135249997512726) (lf 10000375941) (lf 10000375941)) (lf 30239992635415) (lf 136905372803303) (lf 86871082516496)) (node (lf 11745353871) (lf 1581247) (lf 7986913395) (lf 136350717116456)) (node (lf 319523) (lf 1071978770662473870) (lf 16712081633) (lf 136353804124246)) (node (lf 11745452171) (lf 14832804045) (lf 3482023) (lf 9150449850652492824628))) (node (node (node (lf 13355835527) (lf 127554489745446) (lf 13355835527) (lf 13355835527)) (lf 8120623157) (lf 15906726059) (lf 6641584550441164013584)) (node (lf 12013723795) (lf 8412670172895966150788) (lf 136905641320629) (lf 112161863598126)) (node (lf 99517413499013) (lf 16309182611) (lf 3440927) (lf 918821190503039006)) (node (lf 1062952877763674276) (lf 1843423) (lf 3441023) (lf 8855355995265201438784))) (node (node (node (lf 13624254603) (lf 1949806) (lf 13624254603) (lf 13624254603)) (lf 1564851) (lf 132507057823949) (lf 7084369458605781860368)) (node (lf 14429642899) (lf 12175328511995280900106) (lf 66528440148023) (lf 112162400469046)) (node (lf 127005875364007) (lf 12618104422856248672326) (lf 3391803) (lf 7896071247040891846696)) (node (lf 1071952929991475342) (lf 8929278100447367282850) (lf 589891) (lf 90169080578056)))) (node (node (node (node (lf 1204363) (lf 82472901722126) (lf 1204363) (lf 1204363)) (lf 134702322573477) (lf 16040927463) (lf 878301993499017246)) (node (lf 17043571204107) (lf 516151) (lf 16040911023) (lf 117658348077086)) (node (lf 10551960982613777367054) (lf 1062970472097415308) (lf 16712130793) (lf 16643981384)) (node (lf 128104447385737) (lf 1827027) (lf 3514795) (lf 8264952088618760306734))) (node (node (node (lf 13221666949) (lf 134150485868566) (lf 13221666949) (lf 13221666949)) (lf 135801968418983) (lf 132506789388457) (lf 98965710602256)) (node (lf 1140973577) (lf 614467) (lf 16577880275) (lf 100067101294636)) (node (lf 1368227) (lf 7584096333) (lf 16644964576) (lf 15033401440)) (node (lf 1417261) (lf 794719) (lf 3187075) (lf 8855355988668131672116))) (node (node (node (lf 7305658333200028598407) (lf 108862791794726) (lf 7305658333200028598407) (lf 7305658333200028598407)) (lf 4362510377) (lf 1941613) (lf 7527028265980833103888)) (node (lf 12147925139) (lf 15503777927) (lf 136905641074869) (lf 131953073193006)) (node (lf 8412490009117514285188) (lf 117112149942421) (lf 3227941) (lf 1008893186271871006)) (node (lf 1062952877763625100) (lf 1925349) (lf 878294295977984016) (lf 8855401031261475225664))) (node (node (node (lf 1155085) (lf 130857453863016) (lf 1155085) (lf 1155085)) (lf 4362575925) (lf 1080994218402152652) (lf 8855301925681393827856)) (node (lf 14429642887) (lf 1925323) (lf 136905775538391) (lf 131953610063926)) (node (lf 8486322021408760414342) (lf 135804116164759) (lf 3473729) (lf 92367298822184)) (node (lf 1466419) (lf 7852564517) (lf 14228414548) (lf 1114120)))) (node (node (node (node (lf 7158066364012550996100) (lf 1163278) (lf 7158066364012550996100) (lf 7158066364012550996100)) (lf 1098981675319574692) (lf 16577847527) (lf 783718705078321192)) (node (lf 96216999387271) (lf 12953575607) (lf 7584211053) (lf 10604216350)) (node (lf 1302673) (lf 14966907023) (lf 1711436585662906428) (lf 131955086458956)) (node (lf 1044928033423917192) (lf 1810525) (lf 3228003) (lf 8855355985369596788782))) (node (node (node (lf 4764803079) (lf 1343524) (lf 4764803079) (lf 4764803079)) (lf 855784546461073558) (lf 9150666052579048063144) (lf 112159850332176)) (node (lf 9731956877) (lf 1663171) (lf 2007157) (lf 116559775957036)) (node (lf 29140078370853) (lf 7583899665) (lf 3187075) (lf 6420223629252828135454)) (node (lf 11068532865973856059404) (lf 778271) (lf 3416479) (lf 8855301946572114755638))) (node (node (node (lf 11342520455) (lf 8707908129171172032550) (lf 11342520455) (lf 11342520455)) (lf 1405189058061565992) (lf 68727060930605) (lf 7527046280379342618640)) (node (lf 14295408773) (lf 40136939708425) (lf 1117027414004367540) (lf 116560312827956)) (node (lf 30239724216359) (lf 1098999269653364932) (lf 3457325) (lf 6715425583125804515368)) (node (lf 11142328850567594852390) (lf 1925351) (lf 13087604776) (lf 1117004865827602504))) (node (node (node (lf 112711552835723) (lf 127556503011396) (lf 112711552835723) (lf 112711552835723)) (lf 8389107765) (lf 1080994217999302828) (lf 1080943082922901520)) (node (lf 100615985488007) (lf 7315497029) (lf 136905775308983) (lf 112163071557696)) (node (lf 22542605918217) (lf 1108007568553951430) (lf 3293511) (lf 8855446054063609479208)) (node (lf 12148170899) (lf 15638241445) (lf 14362001475) (lf 107761266884616))))) (node (node (node (node (node (lf 1204357) (lf 7231871351402665394188) (lf 1204357) (lf 1204357)) (lf 8929043885775664726162) (lf 16443547813) (lf 16107462768)) (node (node (lf 774698310208405636) (lf 127556637229126) (lf 774698310208405636) (lf 774698310208405636)) (lf 105565801316524) (lf 13503521126143666995246) (lf 95668115193886)) (node (lf 1237129) (lf 130306960629957) (lf 2039929) (lf 136352327729216)) (node (lf 2751766537) (lf 9076798001593970114710) (lf 3490135) (lf 810742499248603180))) (node (node (node (lf 10000343173) (lf 91269531746326) (lf 10000343173) (lf 10000343173)) (lf 3691307031) (lf 15503777959) (lf 95662343831587)) (node (lf 11745222795) (lf 864796144030826654) (lf 16175194345) (lf 116559507521576)) (node (lf 1843393) (lf 130855441318030) (lf 210014640521278) (lf 136353669906516)) (node (lf 11745468587) (lf 8389369933) (lf 3211631) (lf 8264961099116549947444))) (node (node (node (lf 13355786375) (lf 134151425392676) (lf 13355786375) (lf 13355786375)) (lf 9076653868811560468630) (lf 7449976939) (lf 136349106503696)) (node (lf 10134659219) (lf 954875284410613892) (lf 68727329300533) (lf 11543740460)) (node (lf 125905692598437) (lf 14295916691) (lf 3457297) (lf 8264925058224903012382)) (node (lf 130304812884133) (lf 1826975) (lf 3359103) (lf 1008906380411404342))) (node (node (node (lf 5033287691) (lf 127556637229126) (lf 5033287691) (lf 5033287691)) (lf 1564861) (lf 132507057873101) (lf 7084360451406527102992)) (node (lf 47832447049751) (lf 4899512329) (lf 8121147495) (lf 12080611380)) (node (lf 100616656707719) (lf 1761367) (lf 3178809) (lf 7527091329569755938856)) (node (lf 131403384938639) (lf 1925315) (lf 12886237248) (lf 1117015861212676192)))) (node (node (node (node (lf 1204359) (lf 127552744914956) (lf 1204359) (lf 1204359)) (lf 3557072917) (lf 7449927751) (lf 1335420)) (node (node (lf 918828891447050372) (lf 135255500439656) (lf 918828891447050372) (lf 918828891447050372)) (lf 532543) (lf 132507192058031) (lf 10603790366)) (node (lf 1288063580368977934) (lf 990904631520952460) (lf 1693419988264583272) (lf 14362001480)) (node (lf 92919941079177) (lf 1827037) (lf 3375457) (lf 9150449846254446313516))) (node (node (node (lf 11074117765) (lf 107762206408726) (lf 11074117765) (lf 11074117765)) (lf 65424633258023) (lf 132506789404841) (lf 92368640737296)) (node (lf 6420178585566483398790) (lf 1581245) (lf 16577896691) (lf 11275305000)) (node (lf 352291) (lf 6510190665) (lf 16712081601) (lf 14362312790)) (node (lf 15772016811) (lf 123160135106764) (lf 3252619) (lf 864790092823658548))) (node (node (node (lf 11208417415) (lf 134151559610406) (lf 11208417415) (lf 11208417415)) (lf 4362526761) (lf 16040943819) (lf 6715371526736136437776)) (node (lf 14161207443) (lf 12027736542807803314182) (lf 134706483601589) (lf 116559910174766)) (node (lf 125906229502117) (lf 8929188018558074372242) (lf 3473695) (lf 918821193724297246)) (node (lf 1062944631225090188) (lf 1843421) (lf 3473791) (lf 9150503900445091135552))) (node (node (node (lf 11476787339) (lf 1998964) (lf 11476787339) (lf 11476787339)) (lf 1564843) (lf 132507057823917) (lf 9150404794865009737744)) (node (lf 12282224791) (lf 1679563) (lf 7986896983) (lf 116560447045686)) (node (lf 6715398561535624495238) (lf 12618104422856248672278) (lf 3506491) (lf 8265006128515753967656)) (node (lf 1071961176664260750) (lf 7315726437) (lf 1597512) (lf 91268592222216)))) (node (node (node (node (lf 1335435) (lf 82472901722126) (lf 1335435) (lf 1335435)) (lf 134702859460773) (lf 16577798375) (lf 878307491057238046)) (node (lf 25840603766799) (lf 4228243487) (lf 1080995317913796782) (lf 123155906297886)) (node (lf 10671546511) (lf 16040681671) (lf 16712114409) (lf 1015880)) (node (lf 92919873962120) (lf 1827019) (lf 3539297) (lf 7084369475098456277038))) (node (node (node (lf 13221798021) (lf 135249997512726) (lf 13221798021) (lf 13221798021)) (lf 105015642742935) (lf 136904835899561) (lf 100065222246416)) (node (lf 1140957193) (lf 680003) (lf 16577880243) (lf 105564659515436)) (node (lf 1400995) (lf 6510190609) (lf 16644964544) (lf 136355548954736)) (node (lf 59926403915789) (lf 6510338079) (lf 3219847) (lf 1008905280899776564))) (node (node (node (lf 1122313) (lf 127554489745446) (lf 1122313) (lf 1122313)) (lf 8120705077) (lf 68726792478797) (lf 9150341744470226436112)) (node (lf 14295408787) (lf 1035945575395639430) (lf 134705544077493) (lf 11677958190)) (node (lf 8412526037914533249156) (lf 134705007206597) (lf 3162407) (lf 8264916056523206393896)) (node (lf 1433647) (lf 1990885) (lf 10940039198) (lf 963875881695756352))) (node (node (node (lf 42334217707533) (lf 134155988795496) (lf 42334217707533) (lf 42334217707533)) (lf 4362575917) (lf 1080994218402152620) (lf 9150449830861283524624)) (node (lf 14429905047) (lf 1663115) (lf 136905775538359) (lf 136351656640566)) (node (lf 8486322024707295297670) (lf 135804653068487) (lf 3506497) (lf 9150503887250951602216)) (node (lf 3691421747) (lf 15906709733) (lf 14227767363) (lf 127552476479496)))) (node (node (node (node (lf 1089541) (lf 127552879132686) (lf 1089541) (lf 1089541)) (lf 1098981675319574676) (lf 16040911047) (lf 864783498371137576)) (node (lf 9731956871) (lf 12953575599) (lf 7584211049) (lf 94569274638376)) (node (lf 1581215) (lf 16040648847) (lf 1711436585126035516) (lf 136353133035596)) (node (lf 127554691580040) (lf 6510321749) (lf 3260771) (lf 8265105211006091182126))) (node (node (node (lf 4765048839) (lf 127554355527716) (lf 4765048839) (lf 4765048839)) (lf 1107989974220161190) (lf 1080992019110461608) (lf 116557896908816)) (node (lf 9731956873) (lf 1728707) (lf 68727329415221) (lf 117659287601196)) (node (lf 88255274378863047984037892) (lf 7584096273) (lf 3416479) (lf 7084306415907579953182)) (node (lf 95119232770189) (lf 15101321431) (lf 3441021) (lf 864791192335286326))) (node (node (node (lf 9731907717) (lf 108864805060676) (lf 9731907717) (lf 9731907717)) (lf 516157) (lf 68726792429645) (lf 774698309066784784)) (node (lf 14295670933) (lf 7047028807) (lf 1103514964915290292) (lf 117659824472116)) (node (lf 88859811120682653817520134) (lf 990909030104334484) (lf 3359023) (lf 7084360464600666636328)) (node (lf 11142328850567594852366) (lf 1990887) (lf 11544059948) (lf 112158508154952))) (node (node (node (lf 95117487743109) (lf 129755526299716) (lf 95117487743109) (lf 95117487743109)) (lf 8389107757) (lf 1957999) (lf 8855355968876922372112)) (node (lf 118209782210711) (lf 5167947789) (lf 135805995245751) (lf 116561118134336)) (node (lf 57727112241189) (lf 999917328870719638) (lf 3244363) (lf 9150593959243499175976)) (node (lf 16308936883) (lf 16443613413) (lf 15033720928) (lf 127552476479496))))) (node (node (node (node (node (lf 1335429) (lf 1146892) (lf 1335429) (lf 1335429)) (lf 1482805) (lf 15369543845) (lf 16107044931)) (node (node (lf 918813498284261508) (lf 134153707094086) (lf 918813498284261508) (lf 918813498284261508)) (lf 4362592311) (lf 16175194347) (lf 98966650126366)) (node (lf 1220745) (lf 121509793800333) (lf 8121147509) (lf 12885917760)) (node (lf 7046766629) (lf 778333) (lf 3391835) (lf 7084369473998944649260))) (node (node (node (lf 11074084997) (lf 91269531746326) (lf 11074084997) (lf 11074084997)) (lf 7986405415) (lf 1908841) (lf 1080976068271767587)) (node (lf 10671480967) (lf 1581121) (lf 16175177961) (lf 123156577386536)) (node (lf 123158188507280) (lf 130856783528078) (lf 210014103650366) (lf 14228095060)) (node (lf 11611234443) (lf 15101305045) (lf 3244399) (lf 7822284277342989189172))) (node (node (node (lf 10134610055) (lf 8707908128071660404772) (lf 10134610055) (lf 10134610055)) (lf 4362526773) (lf 16040960235) (lf 9664692240)) (node (lf 12013707411) (lf 1026932878448541828) (lf 68727329169461) (lf 105564793733166)) (node (lf 99517145063557) (lf 16309215443) (lf 3359007) (lf 7527091324072197799966)) (node (lf 130303739076749) (lf 1843297) (lf 3383707) (lf 9150666024534118629430))) (node (node (node (lf 9597722763) (lf 1900648) (lf 9597722763) (lf 9597722763)) (lf 1548467) (lf 132507057873069) (lf 7822230214356251344912)) (node (lf 10671546515) (lf 57729259970569) (lf 8121147479) (lf 105565330604086)) (node (lf 127005875314855) (lf 65426781003799) (lf 3211577) (lf 8264961092519480180776)) (node (lf 855780147877691534) (lf 1925283) (lf 12885450816) (lf 76974940848136)))) (node (node (node (node (lf 1335431) (lf 129751768203276) (lf 1335431) (lf 1335431)) (lf 7852171301) (lf 7986798631) (lf 1015875)) (node (node (lf 918828891648401540) (lf 134156257230956) (lf 918828891648401540) (lf 918828891648401540)) (lf 4228309039) (lf 16175194287) (lf 112160789856286)) (node (lf 1288081174635470870) (lf 1062962225558880396) (lf 16712130805) (lf 15033172040)) (node (lf 128104447402149) (lf 1810643) (lf 3408225) (lf 9150593961442522431532))) (node (node (node (lf 13221601413) (lf 108861718052886) (lf 13221601413) (lf 13221601413)) (lf 65424633258007) (lf 136904835915945) (lf 94567664025616)) (node (lf 1187857) (lf 565315) (lf 16443662547) (lf 95669054717996)) (node (lf 417827) (lf 7583932489) (lf 16711950529) (lf 131956428636256)) (node (lf 15771984011) (lf 1826911) (lf 3424633) (lf 918833285130944564))) (node (node (node (lf 13355901063) (lf 135251071254566) (lf 13355901063) (lf 13355901063)) (lf 8120705079) (lf 16040943787) (lf 7084306408210998558736)) (node (lf 14161436819) (lf 15503909063) (lf 136905641205973) (lf 117659421818926)) (node (lf 6641602578041397330052) (lf 12544308438262509879364) (lf 3490079) (lf 954849990743326750)) (node (lf 1062952877763674252) (lf 106994141370981130044981282) (lf 3506559) (lf 9150539929242110165056))) (node (node (node (lf 13624270987) (lf 2015350) (lf 13624270987) (lf 13624270987)) (lf 1466539) (lf 132507057627309) (lf 7527136352371890192400)) (node (lf 14429708439) (lf 15772262603) (lf 7986798679) (lf 117659958689846)) (node (lf 8486322024707362447522) (lf 135804116164807) (lf 3375425) (lf 918826688061177896)) (node (lf 1071961176664227982) (lf 7852630117) (lf 13691543628) (lf 107761266884616)))) (node (node (node (node (lf 1597579) (lf 9076473702282449567758) (lf 1597579) (lf 1597579)) (lf 134702322458773) (lf 15638257863) (lf 1008913529518686238)) (node (lf 96216999387275) (lf 516143) (lf 1974385) (lf 131951999451166)) (node (lf 12819095695) (lf 13624729743) (lf 136905708437736) (lf 117661435084876)) (node (lf 127554691580068) (lf 1728715) (lf 3162467) (lf 8264961095818015064110))) (node (node (node (lf 7231862348606289805445) (lf 91270471270436) (lf 7231862348606289805445) (lf 7231862348606289805445)) (lf 135802505322663) (lf 136905372803241) (lf 105562780467216)) (node (lf 1224988445433233416) (lf 1614019) (lf 16309182643) (lf 11543314476)) (node (lf 1466531) (lf 7584096329) (lf 16644833472) (lf 16107143280)) (node (lf 11068316684945203691532) (lf 778327) (lf 3375485) (lf 7527136373262611120182))) (node (node (node (lf 9740205138888510980100) (lf 134151559610406) (lf 9740205138888510980100) (lf 9740205138888510980100)) (lf 8120606761) (lf 68726792478765) (lf 6715389541134645952528)) (node (lf 117110136283283) (lf 4899528773) (lf 1117027414004498644) (lf 105565196386356)) (node (lf 8412526040113556504708) (lf 121510330671253) (lf 3309863) (lf 783718698971414568)) (node (lf 61026049777679) (lf 1876163) (lf 10603749406) (lf 1116998269026631744))) (node (node (node (lf 95117487743115) (lf 130857722298476) (lf 95117487743115) (lf 95117487743115)) (lf 8389140541) (lf 1080994218401956012) (lf 864770301614358544)) (node (lf 100615985488019) (lf 15772246155) (lf 136905775440087) (lf 12214829110)) (node (lf 1384489) (lf 122609976533143) (lf 3522881) (lf 8265096200508301541416)) (node (lf 92487031301390908245950482) (lf 16443580645) (lf 14362001443) (lf 130851011411976)))) (node (node (node (node (lf 872488965) (lf 135249460641806) (lf 872488965) (lf 872488965)) (lf 1098977826827436180) (lf 16040911015) (lf 107213658587176)) (node (lf 10671497359) (lf 12819292335) (lf 7584194665) (lf 105564391079976)) (node (lf 1843359) (lf 16040845455) (lf 14020088509751603462204) (lf 13691224140)) (node (lf 127554691563656) (lf 6510321741) (lf 3309923) (lf 9150593962542034059310))) (node (node (node (lf 9597689991) (lf 134151425392676) (lf 9597689991) (lf 9597689991)) (lf 1107989974220161174) (lf 1117020816129425576) (lf 117657408552976)) (node (lf 9731940489) (lf 125908377247941) (lf 68727597867093) (lf 123156845821996)) (node (lf 88255274414891845003001860) (lf 5839167571) (lf 3449251) (lf 8264898036627138740254)) (node (lf 130303739125925) (lf 1843423) (lf 3473789) (lf 1080963973643829302))) (node (node (node (lf 11342520453) (lf 1605700) (lf 11342520453) (lf 11342520453)) (lf 516139) (lf 68726792429613) (lf 7527055287578597376016)) (node (lf 117110136283269) (lf 4899528713) (lf 1117027413064843444) (lf 123157382692916)) (node (lf 100617059377319) (lf 1098999269653364884) (lf 3457327) (lf 8264952085320225423400)) (node (lf 96218744414351) (lf 1892547) (lf 12080930868) (lf 1008918475039309900))) (node (node (node (lf 112709673787525) (lf 130855037943876) (lf 112709673787525) (lf 112709673787525)) (lf 12953559221) (lf 7584210991) (lf 954842294161932304)) (node (lf 118209782145159) (lf 7315496973) (lf 135805189939383) (lf 117660629778496)) (node (lf 2751782921) (lf 1108007568553951382) (lf 3293515) (lf 1008898683830009896)) (node (lf 12282388627) (lf 15906676933) (lf 15033172035) (lf 134149546344456))))))
set_option maxRecDepth 524288 in
private def p19235 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x5524b8c40702a525be013814e92db0f042074313808a018a187c30f07220c4a4b5c46f095125a646f82ed071a0c820f2c1e5083e23624b3c1e50b3525961a584b501a115ae1e4856b0b1d258e0fc821892c3108c0b8495f8b92149a4aec1ad07d5256e1c98397064d25661ed847292af0f1408c4955889e01a40d8495385da0c2a4a8c3a706b924d6256850f1269253e06b80d0929b0f141508118929700a44a4c3f9058d00f6112803c928f0c9c176894580d6021a4a1c4a5087125060c8804300c524c61ff893691af0d642bb48b9808a162a2dec2f100e107c614f81f08b770fd4250843c8b5b227c0874557883a0b5201ec5bd0aae00f22d5c3ff058d16a61c983970645167e17a801a8b3b20f40c088368b37107c0b8412b871a04aa2c9c3bf08f5164621282d48b17105c16a412b87220c8a01cc0390255156e13e855a8b13049446b413f875622e2094c129027d161e28789308aff164c2c845638b16158a2a2c5ab0a8915ae2dd856a87c716ec1f141f78b5207da175c5ad05d50f3e2cf83ce8afb16741e7456d8b360f3a1c5c589071515ae2c3838a85d715f417545638afe0baa131c56d04c50f8e2b5826283ef158c0fb415d87c611d201ec03d02b9090e15c8242923b04c448e402187e200822dec03d0b79240615b890091f30adc47c48f7883223da0efc04903bd06c609a81b082e304cc0b8416f826605ba0abc13102ad0556098815482a304c40a841538262054a0b6c13302d90b1615b82c485970adc16542d585720b52102c13704090d3615e834c829f04c40a742c7856e0b1a161c2b7058508e602682388b8f10842e348cd80a22332473c2b711cd24fe137826d047924f600d83df02e1074e1a0837a839b073413481d292770e441934939891e12a2492c3ff124922ae14f88aa926f0bb418849358836140246dc447112508e6099823911b524ce17683208217042c093491b80260382064c0c907310d5e1ab891a82eb0134099823902e924c61fe88ca925f029400d492d80d60e62491c44708e50dd61ba892286370c6c1cc45c78572013c1bc82d48aab0eac1af432985da0e62192c325072a0ca2095c17f044e155409545a78b5a169a2b4c5c70ad2098a3c1c1330f050d8e27d824086c30d841c7836285930adc164492b872e0e541bd4929883206443344927872e0dea492c2b71249103e1768326825704ac207457b888a118a2abc5570af524960178309058d0c1e18383030731248e1b783988b6b0f041cc42378056021a119c233046e09c22ccc5b50b320f3a0b9c13302e5248620b866987f210fa207c40f0cd110460d6827082bb04ac208815c8aaf162c2ab48bb883622ec1f184948acb0f8c26b4383857215921c0c38107260e0a464c34106fd15de15b85768f0b00ac48442438842011416a4241848209ac121422189ae07f423b40df828e037c10fc22104ce087a3c1c051119116fe07783c306fd137e26f87ad04fa1e0a26fc27704e609d43c244db85160ed42a5447b85da0c8a23bc4df07aa136a1e9c47b07a611da2adc3a500ea160c23081bb0b7e16ac2ad44c38982130c3e8491f86520c8403780ac923b101c0ab491b86a60e6248cc0670109245e25684d8922b12b420184d8827b0a7c11d4021825200840da813c922712b445d491180ce02b2044c0670111243e0998175884605d2486c29d119d242e0e581d3034e021a484c067010d241e1a184b891f723ec4334905826a069c00d4669844e0572333c00f07d516f620882cd85620b322dcc50b112116ce0fc82708b6304cc20f83ea8b5f0efc1914581807e240a2bcc5790cd212fc33345798982130c33f45438af216cc2a1434f869e16f42d885808acb00a416444b387d612cc1cc453d8b7214f42c783c88a7f14fc2d744af895e0e622aac25b0aaa16cc2b24903834a01b4056408f81de0f0c08c408b8116000c047454b8a960f222b3c2890acd160e13e84610a39152e15485910b2615d21b6c36d0b06152a480c033058923fe29388fd8b8a163247dc50910dd23e61fc82c291ef0fec0c7843c86ab0d441aa839891eb0f1c09341df80da077c05648f3840209c2478c3ab062123be269851691db07e411e456784ee0aa22a8c5510acd1c7638e80750d8523ae15b8131006a006a10ac213042a09c2474c3ab0731239e2038035058d15462da8550818f031c13848e5815e049a471c341020123861d488df85da0c32469c1430035151e469854691bb11f40f648db884605ca46cc13302e9235e08f868a91ab02ac0f648d38b8e1632468c0d501b6006a467c1a503d92336099842502e9168e2d685a2919712b426b48c9884a05ca2acc5bb0ab1231e451858e8b0b164c2c245838a7e160a462c2811165230e260827b0a3523062238474917f06940f448bd882a10e2221c3d10a05110622083d1088522ee20d85029173037c1608362916f17142db41f1848a09bc0f848b5826a04dc13848b3834a073a458c2f1073122be0a08283039122b615d82bd073122ae0fc88a6915309dc38a48a7834a0a0c1384597914615c22bbc403059115062a085768a7714ec2cb83ce8abf16ac2af455d8b8e1572452c34106bd228e2dd85b8914315bc44fc5c70a8d22762e7854f8b26153a2e2c5c70b89226e14181ca91330aa444bc5c50b8e15ba44ac3b50516043a449c2f30641) (ReplayFast.packedGroup 6 0xa0c13b80af15a614dc5558ac7043a09ac56e86f1132a1de256ec08f01de042456dc03f00c51de6126877895a70a0c0a08ad295b30a0c13882190296241256bc14d09a2087a56ac9fb0d7d039e07389b89567029c5594ad38432087c52784bb08a61462568c141032d2b3e36880950d292b3614a81109597228c28e492f815224ba564c1fb114d2b1e0a580d9043d156e04a82950ab52b160ad86a693f70a242b381a313f615ba561c4d704392b060938abf81da297255ec8a105512aee10f8ab992e20d8255bc0e302112ad6141826f04220722559c0a300352896137826912b90f5e1ec83d704de09a40d5821d043600c4069801a85770aec5124ab182060872557c1fd09712ab610d821d0062054a555c4bb09a6146c1d18720950f14742e1ca870b852aa61798450954f07ec00d422b8506229c45a81fd07d504360ec822b02192a961768a4695470e5c1904aa183d22a6c0f64a9f8e62292c390495d916a25741384a9d805a2462549c28915252a6e02481729533228c2c186be952f240c48888ae952b0e9438c4a93850e1e5a548c1fd04e12a3e04a81108f3f1e7c04a8750951b168c2a94a33857628ca165c02f05952a2e021816c837711840dd4a8983520b322adc3b90221097e13b85830ab6170c12f8a878a820aa2542c141149e0862541c0e50772043a4f1c45913c52a0606e836094ff05240cf4a7d83f203b411f4a7b88fa076a0e8c26f03a113d627a84f907d506ee03a81ba94f3121c24583ea94ef05040cf4a7587820c9a539c283029a29c60d281ca94df122424683ea939b0a5c4e6493185da24c2501c349140526b614189ac803f0b7c00f41f7825e07da175c2b305d5158e159856294cb0eec532499585262652536c3bf081d273e1d4893693070e8c4e74129882e04a22dcc3fb1305142628485b894bb0f1452e430588020c124b8c03512e1083e0c9820e8b2301442c8491d806a2472535c299113e17141dd8a65021e1384071837e94d3239c49281c894cf170c2a0856694cb0a642924a6381c616b2530c15f027926561db899494bf0eec44f85c5021e08a42924a5d854602ac08c4a5b87660f2252cc4d306bd24c6498830c929b25341f581fd114d295e0fd89a4929b058c24688be81fb03f44a6436d86da043a116c5c50a4608b42b448fd879223f42924989853e262252ac38d0726294e26989be94a303b4150823a949f09bc1338141039526960f481ed00ce26924cec283133a086a526c283028226744d64a4b84ee2662524c049121d291e193891100960c82522c4cb07d50c1601681c702ad0c06180830507311e1605d87849487108c0b9432991720f041fc838312960eac1a0832894830fe416380510592162c51fc3ab147b0bb44bc4a3b820a0dfa333c0110ccd11d6239808308e928e60168401038e054a51bc3bb022100ee028803a946b0fd421e4a3385720c82518c0f509f608fa517c0a1018126861dd89a0945b03d40844a138062284a515c4470b6128a61ed8478944f0ed45044a2585720caa511c165033928860af819c943f03740844a1d886e0424018819e9437119423583ea94330ffc1fe835a942f0f0c27d80fd06fd285609a813303cd284e10b81ee942306ac0f64a0f856e0aec1854a0d8766264447e83c893230a4c4c84a0b872e0e541bf4a098222151e2a383c8940f171444f829913d2044423e8091065528161e883db08f212a24edc06113b526d6134826502c226d20f7c40502ad07ae0f7826d03d5280e1e08a0181d60dfa4ffc0a1091e07b2286c93f03d1109e213850c93fb225c29249fb8aba07624fcc42302dd27de0d1855a93eb0d2406849f3809205b24f8c783064927be2e38591047927b623f89e893d703d411f49e985320eec29349e785ea01c24f2c27d0e29278e1d2851c91bb024446e45618a9e15824c8c3b31321160e1d2858293c3055c202851693bf058400d49dd891e028419349db886e067a4ecc2f5013201c24ebc15909c209024eac1690279274e236846707d526ce1db89b293a30a3429249cf84f6131c28d49cb80fa272a4e6c47f0a4d272e03b801a939305040ca49c783f208724e2c3ff0591270e27080e3048127061dd89928b2f165c28e49bf81ba0d7a4dec403058d26ee20f816e93730d1406849b782f6212a4dac09b03cd26ce2738524936307244d7c40102a926b60a0821a93570d041be49a991861b624d3c2cf07d52696024801a93470b44079838093430a64292899f913a04424cec26f0395266e1a0835a93330e8c25f851a932f0a740f6499589e214924c9c293132313a429245858b0a173a0a8c40502a1263e0d48472931b0d7c1ad80330b55053e018814e9317038c270823e9313057c0f3498787f60542107c3fb004e054a094c3f90879015e094820f00ad079602481e4842b000c036821502a9259e0248966930b00b40a944078ade0aa21f9c40707e5260e0c7815491af09c42a8c4b10409150e01782c4889f101c01a82ca8363113c0d843f3806a0b2218dc03311ad0c5e18b831a8253083c1f98128881b037410e42cd85de114212dc1f9047d015e2a8825a807710940b8401f881a00ec00f80b5059a150c02b498183f20a7c11f497f871a0dfa4bec283116525ee07580d092f30d042da4977875624da4a1c413128525d60b9817102aa22ac0a94973880e)) (q (ReplayFast.packedGroup 6 0x6260c4883d136e1fd20c4c8150306062441b4819807e010c0f3481781e2275240ac7eb02fa1fb2409c28302962c023fbc41908751d461dd829903f208f4147874989c2038c549473f8702010c521442f88fa27a2026c04d1605108e39786d10eb21a521efc34709e6132c557416f93a6046655483ea809b0aac08c870102de01341ef81330c0210bc29981a5050605044a681ca87bf0134455804d07be0474299848f121a024439f8299146e153c2e784228e7f1cfc3a482510ea1108e39889c10de10f7e02688ab009a05bc0d283df03da107c0b980af034a1fdc008849104550f7e0b7804d0a5a069454d842307bd185e08482170a2d0f7e54d83df02662b24497442387b60f441418af482df01340b788bf0846185a3fbc00100160a0c0a681cb039211c40434617891e14ca2c3c29914e5108e21181f9047a2ac414744238de21a541488a72851f07e411d416f809a069457f415b920609c2026cb0302b605bc0a0811d009a07e40b289ad050607e410c86010206036406e80d3047e24142c381ca809b0504466828f033e106446c8049009a050414180af159e1a543788423135a08643a2851501ba1cc426b84ad07021ca407284eb102d108e000800b04de07f452788af07ea021c2348666851f23340578af700862a5c56786950de204141c0872901ca20520b7c15b023a1fdc0b781f9051e08fc353842302e20124008803b0266185c40c874508761e7e25283248e8b0a0c584461783f20a0c52689fa851f07e4141804d020603a40b8821907be052c482827082df05bc4fc816d13e61064026828f15d61d12147c28f10261e7c30b48138ece2a644098229103d0a3e296828f10332b3c30b47f79516010c0fc8b048fd3135c10d46178fd2062c40e415b82b605040ca819715e20504141805b020e086410f813704de07ec527851507ee22bc253843907be0f6c57d415b8da2056c08e81f90476041411e828301e2040c07a80e90432087449a86a7029a02bc58887f710322b6404a86168fef05fc3f481d70fed2c4610a80ac956307e4141850f1561056e368815b0de12a3e4818911039d056e08e815b151e1a9a0adc52d051e056c4244b0f89d226823cfc0950f3e09443a44b0d87820c82585c26f03912bc60a08283004a008c5784aa387822a8a584c14d07ee086a4fdc1f913f52bce23e8324951f0944398479d807e018c00180ac8ef728fc080415b82b61dea3a2c7970f3a1d143e1c3b9053226540728a8e8ef71f0c3a48759852a2bca147c7590ef61d9c39f828f15e52c1e14b89b2960b05c42118105047d27ee4fd84f4960704643804b018046072257fc0ab03cd2b66141827115b203644824afd808e240a57ac14b039611d40e44a73834a079c45f809108fa29cc51b4a4583da079c20f804302e510be14e81a5115e05042178a4515e910be0a08283034a072c0cb88bf086a10bc223822a948b0694457802302820a0c0e58163020e0864522844713252bee00d807b08e502c640387f30162206a4a6c8d508ce253257ac19f0a2a26b410f81fd03f600ac57a89a495f3067c0cb8af78086243a57ac141086a10bc28a83eb088e267208cc2a702312bce23f875514e722744f442a3834a0a8a46ac46d14e50a8e15188d495e322bc577c26f043109160ac84e101c60912576c5a906f92bae4fc88cd02da01341c040c583f6031410c478184ee146a3a1c7430eaa1e0246ac48f11a92b1623e8ac495d30f042c84ae789a6037410f4a4595ae291410f41d18506074410c4ae588de0732571c1ad15512a8e551837c821b0254086411982321cca570c14704312b7e0a3821e95bb017c0cd4ad592420c3a569c0d904312b16048840e953f239c1b04a998eb2025439f4a7b8202042252bc3af024d1e260828a208ef31de43c4499384d609bc52b4119823209dc146899303f229ec1544a9394ca2a3e44e810e94f70a7c2b7889f0b8a2afc34a83bb131729944c5810e91bb0f1424788dc932704640578127051a09dc154856f0b8a1bc44ca83af0e51039e06e81fb01cd2376055840e8f1f04dc553452593d2237451b43af81de297208cc1190a7108b625d8aab0a361cc41c389930de10466116878f0da20a3413b82a90ade227c3aa869504ee0a34154856f0b8a07e41508a5101da056411f84e10a4a0ebc08c809115a91e3e368878f045929360d4827093f70a0c0a684d104351e3e1448277055215bc2b8889f0b8a228c3c78acf14991e3e0fc82a114a203b411f84e1084614941d783870232146c05384bb135a05c2086c89f0aba04342b4422d845a1b423bcc78f13821d0a116ca9304ee0aa42b7889f045a1a543aac3bb151d08b63bc8a9304ee0aa42b886f10ade2a643aa8091078a157435f87190346103c23e822d03b51d563aa8779152609dc15485710de215bc2e28995153214dc53d80d301b21afc30085fd0e321ca40d189fb078608b423e8ab3081d29ee21b8277055215c44518aab0ade156410f81390d7e068c4fd822d037211f422984a88eab1de45498277055215c43788a990ade15743aa8091078a1afc38c86a70346103c0ad8a7a8eab1bc43aa8ac513f51d56126875491cb09dc55e47798ef22392526ca370d291de636882770ace15c4451877901ba1c843788a9f07462aac28e8453149a093435347798ace15c4451856f0b8a) (q (ReplayFast.packedGroup 6 0xb2e1ff82ca806f036401b4b6784ea09dc3624b65808a009c0314547876a151c0874b63822a04225b0c0d916c1194e19c832d0ca52d860698ab296bf05341fb899c96bb129c2198b5b85920c3a425c1890bb105fe0bf884b03161fb20bfc17f03021fd25acc3eb07ae003a5aac1fb16a92d5e1b7831696ab034c068401f90c621ac403801f0fe52d4e0238049051d1d361d0839f0e992d461d087808fbb0ce43ee4b4f916a2a9e5538270969b2a5c545822107fa0fdc2544b4b87ba0f4426b47e9826204dc3f44b4987220c825a3c4bb0b8709dc2e18780968b011c01f810891e3289c478829505221e523f4c3e907b21fa259fc7f305ca217a561c8a30b051d2e43488070fe6217c17f82e50e9528264348807036a20ea4ebc8670fe60b844314799852a289a3b7c339066a1e623b5c3350edd1d8e3b1876b0e7a0ee41488a0891e30ed41458a089183087425689b71585197613a82770cb9133e006800101c1132626484ce8f4b0bb404088f08a530c9c1cc83430925076e1dd889f0b8a1574087852903b6038c4eb42618226038c130476d82be02840f340f181e205a4120476787ea2302007c00f167e0faa0abc40102ad1d7e3d287670ebe091c3b647c58f8a1ed25a1c02312112d06009800d01592cfe333801701592cf620184dc967708141384b39828e017c0ca44b5896a081259bc3fd09b9078607481e095b3134c206491b923608da3aac2970ea9154614f8ad88197032c2a847978ade27ea3c9c793048e1e5a029c2d100a52cd613982a8966709dc28e4a6189e62982598c4f3068e0dea530c4f7143512ce21084b28a3f09ec28f489d87a2100444e474989ee0b3c1c0423d853e057c14c83bb14c21d2411e4b2f914614642ac83e3041606e2596c4af09b92cae0a281cc965305140cb4b27886e06724fcc40309ad003e00a800f0159098613081f313f20762258c4b109b12c9625b834904092c8e0af829f0b0d24ee1c6893a9643057c14f88be963f0d2c25c4b1d840609c258dc013000a021a292c89f0b8a14923e2c2470f892c6613d89e2962f03b44ab4b158286017c0cf4b13826204cc0cb4b118286020c0e64b0f8046021a584c1ff047d2c1648c8115160700ac580c023021107be0cb81ef0339244e489835e95ff12b42814afb8b2204aa57bc29f02be2bdc2a785cf14ca27a4270847d0a192bde14c83bb13be043c04880e315eb26241378a608f131e2453041e183fe29820d8c1e1036107be01381ee95bf100456f42318462079a578c02d15db0fec0aa49078992241a570c10701a12b7e013815495b3227c2e2898b04de1492569c4fb01ea0d8c01d8380959f0fec0e64ab181ea2aae1e088c895370afc2044a83878a2322292c2990a4925ce1488a828f730f4426c47a9806a25ca3d2c7a90f4a094c3dc47a9849209343d444cf899e0faa54cc015000e021a54bc02d00560862549c2750371002600b8009010929ce0a38ad2949f0eec14c810e946f0a6452f49f1820e27524efc299146d275609e80270431267e247840e929b0fec1fb821e8efb0f04576477788fa02440f5460193e207aa217c1ab13cd0f5e09a813303d10b36497877c82a727a414c83bb133d04f610c89b702a504360b181ea809b2c0c08e8733021a04f4299848f027a10bc0fc894d021a0a7413f804d0eee05dc166821d155a040c4ea83d704e10b3613e81f9021a12ec39885fd0c021a543a8898b02d616dc2c189990a321c64390845309aa13341f581ad059904f621781f9129a043414e827f009a1a544ef821d02062754530813d047e2ab41eb823293bf09f40fc8aab131616da217c11d085d124e248849307d518a65458918885f18a44ef41a18b8a10bc148889f0b8a28dc1178091034215a24efc72f06761c3a0d0c1a103d918a6399810d129a277c247827f021a0a742968a73097605dc3148091149d29ce13e810d009a02bc52780910e621bc434a89c10b92228c24785830a3614640f687190736114c539893693bf14b4353873104a21bc207bc0fb01ee006a3bec1eb142205a400d4777821a0a7408e810d0d4e1a540af8750845f0a4c1dd8a65045e043a314c27f053a28540f681eb142209bc10e80d901a603743bb862913be1dfa3bbc77702c2180400d47778eee12fc3be4a4f949e268434a4a8b805600b410f4a7384de06ac042802b15c1293e39884e90de116160f681e7083e05ca0d8c06d03610dae2c2836a94870d241cc4897912e27ee13a82a893f3056411d49a7864e0c9417989a6930b26dc4c2821893170eec14c889f0b8a262a4dbc219080a08724d6c1f9054208f2131c2630ea9207e176881e84c7153c131489d832e067c02188d8821b043458141bb81b22b7a086c6d1052e09fc399804d0d7e09f40d1810d023a1a543aa85490ab20f8c0dd81f30e32086c10e813901ba06dc0dc807308a61f961f9830e8ef30a341544743834606da2b0c02f123104360868b0283bb0a5c23f81dc89970eac185442389a2132c53c422d878a103a086c11d08461b44567810d053625340d182970d2a1d443aa81590ac10436368804d052e1bc4567852d0e861de434a827d034604343aa85b70a9e173c11647798ea62c3c3f247438e8622743bc494d809a1afa41bc187109515862b081d8903f100c185481d871a0d721b6c3b906d9205648880011211) (ReplayFast.packedGroup 6 0x1d5a007c08909461294247800f026a29dc4b38283063a04745478047007904d65c38089094a003c53b896702fe128c141806d078e049c05180a7026a108c5b08ac7037504d62e983390c3d01b6098825a801f01b404484870916123c25183c7001e14b45c0400f83620c641e3853704fe0aac08e800f0822132c15f8134801f1354266800e83771e3c10e406d878e01b4296812701120c7c25284a303762a740cf8967160a2d8c0bf830f01b2034c2ec82b7156501b604481b1090e122c24784a501222e1c13f82ab17621c9c548800f00da29fc0f2817f0ea104d6548800e818b05fc329408983be031414183c70a6e08540d288d5053a07a4044846f0e8a25aa044c089026a0f1c0628537042a02a414e80dd034a07a446a82831096129c53b82130392086448481f903f600bc3c18b490212238c1ae421381ba052c16383610426229a10ac0c5078e022429b8789094e11b423781350556205406e8a770d460a0c0848b4515fa02b416381c9042a0d823c4c0c5011204d41418a8f01ba2d12235c52d024d104606e8a9f043d0af61328aac818b03140efc52d026a23d209ec19d00922d72036c1f916a602b40368270818b04d404483c7018a04f4093827f0556037405280a90952042415e82ed075611ac232841103be07ec0c741df843a0864266878907262dbc13881df03391e26519832116b21094167819d0ef7253c080441183f21e2410c898512e20c3215eca29057a07e40fd8aa10202067c1e0814717150af620889b708f104f61e38089018a04d4093827f055604f210bc3a10c8d04f606e8b4102122d14056806d027a09c40c7c1f90ef504f606e8b45015a01b408484a90d4628a42d58a9906c20b5413880f504262d744f981890ca5031604484a717060f1c0448537055609fc09a813d0152085c06e80a9143e0af40ef818f02be2a44062810116fa0f0451942bd83d2065413788e7043a13345be82bd05722d241ae421781ba25344a7843f082e106420a8b4903d223b41378219042e238c0844aa184de07e4550413d878e022429b82ab026a1a8c06e894d027a0b1c21680dd06c22d1454c84cd015a0ae40368b7a827b022409a83c701ba253425386a30a6e09fc09e826f03fa2aa40078417058e2a665a48b4506ba0e4c48f494f800a07ec06b813c826b2db40444117826204d40e44115810e052c57740ab868a253a044c0ab0a5a0f1c09380ab0112045c1e28a33022a25aa08bc117078a02ac0448283146604542548aa7172a04d454c81c8954f0f1451980a7014604c455341158a2a129c4ce8131172902ae0448b87175a11bc4b58283055602ac5af8115034a22fc3a2c1cb0832050421f411592d611bc17686a3151e2e6c0258b48815725ac1768283078a02ac05180a7022a28cc1908745028210cc0ca8ba511991d164b5841708de0a0c56a843f169a1e3c3a24bad974e02241418bb7014a2eb405a4bb7976220545d74bb1823a2e1a5d6cb4d010d2ea601782c890970a0c05281a512fa072c01680868c53140c1c2425b826a072a0ddc3c7075a2d8c0dd8b6b115a2d820ddc115022e029c055825b02fe17642ed8b60811306ec29680890c52129c42588f496b709dc3bc484b85da0f145198321078e2e540988b7f109518a62548a9d0862145410f862901b22d6a044c1bb01122ea429688f497530f645d48b62811306ec254851501122eba54ec3f3153a0c3a5d0c2b9084a16441ef83ea973b0fcc46f4089951602225aec19d095228a446c4221885610c428a84a7155a04dc137811883770f1c5d68b9d0a6e09fc08e82ab17422d740a38a73037600dc201822096bb2dac5ae84a9033a27140ef896915220ae45d8497b869225ea5dac28913f52ece13a8778975f2e9c05a475187661d441e44bad878e2e7429b827f17422eb4253811d05562eba5d8c42514352ebe5d78bb10c591d462c6889f0ea12ec619c86a0975f05fc0ef827103f21e0c00f4bad85da0c4456a8b4884b727cc4b0825a8ea3277c34046498ea219225d5c0f5051d2ea61e28a3316c12e761e38537174e09fc5ce80b48ed70ce419a87088ca7194c3b58650974f239c16189010806087a01ec82902fe21244eb803d10c52e960fc828f047e063c465821a97472da42544ba1969a24625cfc42d11b115961fe856508f12e765a68088967f0fdc1fd821a816b217c59f87f3100e0bf405a86789737129c1858b9987f20b223e8c3a1073a1f425cbc8a113f52e565b08b6297270a342e14b91918e146a377c4e90ddd2e3e34c8a0d0d112e360248a8e971728cc3c74aef839600ac5774b49871a2d225c4c655141a193247ec3b311f92e160028b8490970ae409380ab16c600ec4258b60970f0f1c29b4b85806a258c080417582ea0dea5c1c2ed0756132c18882c112312e065b6812696ff04c4099819896fb129c216843315c62d625b5c13116d52dee253843315522d625bcc2c7000e0faa5bbc07f0035253e0fd894e87cf0e8435643d987b20f9c23c497b83f625ea514c3d114512dd614582a8952f07340e5890b04de2a5a10bc8e7042d2dce26a821a96e30e841cf871e96df25c410bc35d042e0d6a351c003000202b203ac6a300ea1a723e4c3350f912db606e8b6295ab2b54254472787420e743934b6b82660652493c92706412a9e14181bf02962a9a5b4c3ff0585)))) (q (q (ReplayFast.packedGroup 6 0xf9c0238ad3003e0b5427c8038808f0024050845305da04d4296804707820f7c5198321059e286c30c86230c3a186c13e8a670a39011e00480a1013e0244229852d072500f601d801e80330024254801505da04d4192893b12b6030409e8a53047200f200ac135002a006421b8a76803304d4004801516e20a0c29683c7008e129c00c842b0a261454050809d02e2045c0fc893f043a1e140e74117958e026404e80a1013e0244141806d0176073c137821d01a6006c478861111e2184c1268614808f002409a852d002a12a4233846d008e026404e80a1013e2dc414180bb022e07040fc85d907b20e440bf83e500361884196861e87cb0a0c06c814b04310e462288b6907210f6606980e902110e460a58036838302444f9817f03820e44229839387660f2447887630b1e1d0413b8aca83832b1c0a5803709a62da2023c283064a030408d8a3900fa01dc0e0804700760e4c13582a503060864287810304810e4e15c8b4f15220b4c33340478822180200ac1350012005421b8b7f164e29fc4ed84a908f2051c1f282f3008e014409e8099003608542c8413d94ea1642023c4a914fe11e41f28b7f064a224c050809d01320e4c09e801b0f1e034c07480d0802b005409a83d91452129c00483c7008e027404c80bb0c920f0410a8a3300360364084873b075a2da401b840108f2224c1b883168e77134c235837911dd192609a8009002a28a41ec8047013a02ec16a801e8bb303742698a1f15ce0d8407488ea808f0c94060804705aa134600580010119011e19282b907820f7c10a89a7008e13445454015826a002425485150a2610c42158015014202740b885d9057b07e415e88ec8bb304d400484a908560054050809d017602445b8811b086214b42ec83c107be28cc110826915522de4478874a8bb3162c00f459f800a036453d446b81ba29540d88320802b12a428a8513086210ac192895b01820ae42ec8aaf151609a40468aa9002a0faa228c133127904d61e381350a6d10460fc829f114e28440464391878228cc00d821581a625ea0ddc5c5160d063e1fc8ba8826b04840044119812a1e6208ac73b0e82159c39e40c58b220c92044c0951599011e15c8a7505a2167a00cc283094e1e7c4ad806d0572105c29b84310a2614541c8400f87820df2004c1190012011c0078135055606ec251848f0916063c09580c505da11ec18583c10032037418d83f31339006617684a306160c440178a0f090e122c08480890032207c16440c5850629dc06281710016045420840c594ee03120c7c009091e29dc007818e83770464004813514ee003c192890d031f00ec0dd411980120a0c023800f078e1294253832512760ae420b81270a5a2d7c08c843f14e605044e482151482254a004c047078e11ac00483c7001e011c22884a3090e122c24784a501ba042429b827f055600641e0834112f603cc07a88d902fe06740c7812b12260dea0c7c3150ca60eac188818f1309006605a812b0b520d7c1ae84d5099a24d415b86670b620fac47680190201114606e8109064a24ec4ad82b9009e0d7c1ae84d309aa133429b827f0556114432483c114ea0b3c20782f316f119262e3804f0b220674476877a88a30c9415c858b12420f045b589a68013011c1e3846b001102d602782d480131d44245848f09461924023800f078e049c13f82ab0fd21c9c05a8009078211ec15c82d108a2255454887f088a30c3c1f9819f02e205fc22840098946122c2478047001e1e240048955152202143f8ca7914fe05c40dd4085801600040424789926e2bec3c440b5974e0f1c1d680b4882310443f7c0b10c591e260bf819d08a302c422847518c92011c00783c7064a1d44093827f0f12022c11c82ed14ea16440ce803c8f1324ec5d782ed11be29d44e2800100662e1408447518c9212a23a2c7870f861e2a328c28b13f51926023800f078e1294253893b024e09fc296864905da24dc5a68b9a8c9324ec5d380b5811602d208cc1370231176621b85130a2a2abc11045d3805e0b1a228c64917110b2e53a82d484730c2416540b5926e02d208cc26f03fa04620d7c23906f504d602388f481f706bc2284089850601b44ce821d029a04d2023c089094a003c247848b008e29dc07d42bb90c20b6c4324089808e003c1e28bb1057629dc044441190ce062c3f9425b89a2096a044c2a3078a103c192808901890aee15d8283085610c42898515094e0c9c036839707232abc0b7425b829a10220b7c3eb035205ba10ac283152d07a63fa87ef05b21fc2023c047001e2ec426981e9094a23bc10a812b0b5226fa0f4c0471762003c0f442158b8e287a109c3d105a907a61e284d3064e03740d8c39707220d7a023c00f008e128c1e2832705e6103c19284a7176211e426884010a2e060c2e38956808f2ec40d88437033e06741f983c5001e24e4044847b008d077e1d989d083af0a8458b41b19762003c0d884a91272122c07dc0fb037705fc0dd41b1878a144c25281b1064e0c94132839712ae013c2df858a8377219c3f9881b05d202cc32841b1886214542528aad057607f4110418384d6099410d40fb937605c415080fb12ad04d60fe8a788113233407e8590808f022c43387f310be02c4173863880731fcc42488fb007221ba01ec1eb10d61fcc42f88671036212417381d70306) (ReplayFast.packedGroup 6 0x10ea097c265047502ee02f81430329002614e81a504fe22d4453814b025e05340a5829d034a09fc54882111592071c10f83fd045602ec200812b1026002414e827f0422052c0e3821f034a2a441fe88a7029a0f1c1158401159204ac04188130a660ff414e852d0a2a11cc53b83db1541100603381c7043e0ff40d28447094611d45a2885c845707b440781e6829b052c14e88a704fe22d40d2822b025f226c0a6802d025d08ae0a5829d034a09fc54882111592071c10f83fd080201ec041830908d22174095822b10321e144078413083e16740f286a0880308440a581c7043e0ff4200829d08e6112c05d8585024a01322c2c1250c8110060a5829d034a09fc54888b50a6223543fe804d121a02ec320414b91560a7445381a504fe22bc0e4814b08021e3c0528584880309fc0d281c9053a25f42008a91116a124c4868049057108460d2827f053a084455a82708f0b012c02881e6842306943c2889b04fe0a7410882708f0b22ac14e81a511a60f44238878503ce1fac0b9812111a11fae46983f5020e29da33cc679030e062c3f548d3853a229c13f88b5005604ba468c00b0002021a30ec61d11ce2b9a044c28b157a0222465c4610e8122b61fb88ca909f0ec4450482b876a02223a0c277150d14f61d9839d0a7a260a0e2c1a5119e079c4598741039106fe0df81c504e108a61148225109d20964158227104916ee20985ba89bb12bc1aa84dc914b09dc5ba48a1873a0f22432c3bb05cf0a6444f85c513be149c048847d14d9074e1de81d2825f04bc173416f825e05ba3c7c12f0f1d21860978b6090bb04bc5a74529825e14a2264c12f099103de09780f6909704bc53042cd825e0b32249c12f092520f609789a6906f04bc53c4829825e24ba40fc12f156508ae097822a903b04bc4ae4811825e2892095c12f0255203e0978a2a900304bc4e947fd825e29ba3fdc12f11a11fd60978a1a8fe304bc4e547d9825e24122d8c12f0b610fae09783ea803704bc00d47a58052011416a8383147e0b1a0aac02702a91e661d083b311fa0f2412e8b908c930e841d986488f2b00a4162416d92c208fc0b6478989762e4a3c0c02312311d862878477122a0d723aec4150a011d6e3ad875d049e1d823bdc3d10a011d8e2b388a10ea91d4609781cf0396019c469474b84de09a410c4079825e01e45bb4741825e100451545ed8bda0bfc17d88088bdb203c17e887c825f04bc2f6473d84e6152a39dc28d076619f61d086208cf70ecc4e64679907a06143fa459d8b3a05e441b42638532098a333c0a103d5192629e851c8c470a24154462184ee152a206c3a104ee136a1ecc40d06660f6230fc2a114f918762698a808c3709fc4e3461986d220ca30ac2970131184e14688fc8c23163c451898282ab064c0aa45d98bb2218a2edc3bd06f90ae614e88be856f20441b48800825f0ae443182b705ae217a096c12d025e0f8a2ecc86f06d220a2225c447089607b20f4c341103a26aa0f2c1e503d1167e13e845b07421472285c35d137a0d7a02bc50b00ad165e27b837a8933126c2bd4463888a126423144f98a6613d6092853489670ae425944d18086009c0c680628923100c1c9441f8826107c0cc44878a22245a23cc49b088a06d4231423184de08c21c8c28d07420e42235c2ed11d11146019842f80520422215c4e108470a341db89fd16b510461de89aa881b103433d832d0cf9103619c83350fb10f961d5835a87b30cdc19e867887270e9c452439194b623f42c788a30a0e1e0218fc1f908190b9e0fe849313250b8613b845b0b2e27ea165c42d09510af614c89b285770ec41e4423985960c92110c29711f9079615d82e705c221720e0c3a1152905c6052842e827b080c58f413589222b8a095c3d71349045e02f8a1c822b013c4f7409f85261e5204cc3b311fe0f22036c3c1124d011e3fd82e30ff9007e10d831b0431005e50686f6802309f428d40078012001c2528011063e026404e84a3078e005c5bf819d033e07940a383d90242006c4758b870bb202ec18783ad1159005e0048007094a004418e831f0632027c2478967026a05fc29683e707660f242c68595140e150408a4011800e121c245848f094a128c00483c7018204840088b7f033a29dc53f819f028e14dc5d0812b0b52294c164895309a2023446c8017022d00460048007018212942518135002202045b883b307920a0c036848b091e11f42c685c5003e011a08bc42309ea145a008c007001204d408d8121091e129423e803d0e4e00440bf83b3079216342ca85c50a8227a408a4011826a001c01e8727091e122c252847d026605c400883b30846145c27083c90b1a171429040478846145c2708520807b03742698ab915cd00e6132823e803f00440b8817f0bb500562c186b4800f04d4004801505da0064003843716fe2c9c4ed8147003e027404c80bb007a0f6401c403d803623ac15c8968807302844668a49169223bc05d8b9c803f04f41924019810211bc18781cd0f4a0fca003c015026a002400c84a7085610c42898515003e027c050809d02e2001c15e8038800f10ac0048431094e0f041ef8a33044209a45548a3f07d6001c16480bb061d00e628a82ed0b16167c5a4846b1735007e49d895b0182254c529807f059100660048135002a12a400c809d0142081c05d803d02fe)) (q (ReplayFast.packedGroup 6 0x15e62bc86448f5b0ce43d647d7861e0fcc0e647cf810624da3d6c33d0e211eae2f2864c8cc70f1c29c464d903201ec00d464b8cc61934325466384a6093433147a78282226a261c4c30f561f5c26387ce8987130c3d684bf0f4d05ce10283dd02e5207e13984da903b0a3452f858c852723f430982930cd511c61c7897e88d311c423482ac9033206400d467f87420e7433f409f851a0a5c04f45f18bca0d2418b800e89930d1c1bf43e5868213242f882bf07c920663ec85bc8f930ce43e444b9868e12e2408c0f513011ff607987fc84b7165c0b7843104b5203e0d281c890030d041d58a528ffb03ac00d47fb839207341fa898e8c9b091c326472b8ac2254a006c00d05a905c60b8801a8bef18140f645a7886e2c52190c5910641075639685a7024a07520aec3d502b916e61cc84b70699101e160836083ab169c2dc86ff03aa09dc08f828d080e1a4a0eac1d5023e17dc34984550e2d18fe14582e68b731bfc2d3863f023e1fec3674563927216e415c43cf8ac60f3a377c6ef0e55169e394863f06721c3222ec27d0fbd11561dd828b05ce0e9413b87410b860aa422e84550ade17144e889e9081612ac24285a7055d15b62d182af855e15b21e7c2af079d166615785988afb0abc2be453b855e14ea3fdc7630d251fd64e789c511c1147e1d184c70a3d0d164ad83450c091fc621b88ee8f13165c3c447eb933222dc4c847e9851a22644e647df9332231c45043e18b1a0f82117c299113e171411785688c1f07e411e426d84da262a305c14113b517fe44f856f16e917ee20182c28beb134c30d45f189ee13cc15645e780e6114c49b45d7851a225c4e644eb868e2aba1c5ca0b14e90ad6168800e856712ec30d42af855e17fc1c582af0bfe0ecc15a82b30ad50ee62bf8a5a87170e84307438387420ee446142b188d60d142f24213808a084c1c142af8bce047c2eb838b0be20ea41588a3d0bea0abc27542b1851613ac15885fa8c0f0fac00d82c106b9101e432840689d713ac295860a89d7047c30384eb0fbe2d6c30747df8ade21942eb47dd858e17521c5c11f056a0acc30783a50bae0eec1c542af855e183a2f5c2c50586000410944eb8bd60cbc2f8436b85161d02158c2b505620edc273836b136510ee22c8740869f089442942af855e0ad425f83a3069e292a1c5c43b07150db6275829101ca0db22f3c1250bcd1ea613f85b28f4b10843d2478f828a10cc0cf4789834a099c0ff81cb116600b400d47858fba1f7a3bbc04b0b151dc60c1828e8edb11bc46242e788b20b9a3a8c3bf126504de09b875080f304dc03c416f826e05ba3b3c13710c114a609b8528899304dc26444b3826e12ca07bc13701ed183609b884a892704dc2494475826e11d2304c137106d181609b88288bcb04dc40f4597826e2002233c1370ff90fae09b87fa87af04dc3fa4363826e1fc2156c13707d5006e00d8137826e179415582ac83bb068c0ee42e7874a1d02099c5c5113e0eec099810e84630e843a041e3913e1714527813393862992098c14514e100c601883608197032c24781ef078204c40f1834103d604cc3c181af135504ce27d829f119207b4118813283df0d041e082cf0b2d04ce13481ad120e207426484310a2d04c61d7848f02660f5c0f5829d014204c457382e7024d032e21b8939086e032c24784f31626078c1a0893b143211d20f1c52b0a5a028452b40cb886e123c1e088c906c604d423382f3035a145c477852d03de0a14193815f03c6032c138436386c60d041e0837b059e10dc2648516835f1e0c0d745fd833a009c0cb45f98086009c2028974841f07fc4fa415582aa083c1fd81311172105c21e843f07be05ba2f9c3d1058d178651f859088f30d0c2354233838606f411943f185fe0fc40108a8d08f1053614589fb029a0b820e2c11b053e28540d281e702d20714138828113121a7c14f81a5119e11f44c485f30bc20a2c2fc81230efd17e61f380988bc30a7c50a81a503ce05a40e2898b0bc117ce0d289890d0117be0e687a9061d071614f826703fe08043f881c48bc315bc5ad446389f62ac2166c29f05990fb61f68462846309ac11845df853e1db22eec4a10ecd17561d3899a890f0fdc24345ad84da20420aac3fb02a916162348a8883b70a5c0ed42cd87ae0b3223ac3c1107905be41b816e88970fd444e442b86720cf43b843878782267a10dc58d0b8a0af210cc08115c90846003804c826f086410885e1026204dc573821a826f04dc30685f307461e2209bc2110bc204dc10dc2470bbd04de30685f30746086410885e1050e04dc098821b0506177421585fd0a560e1a215c73b0c190e1e170860484330e1c108c42b0c1208442fc80f5043209542ef4219826604dc098828f04ca0862108c133026e084452885d48773231c15d421187720d94306842b04ee112c108442b8c1a04cc11585f9026e29442ea83b904ee10ac225c0e305162af4087442b826610ac120443b8a822d6a200c9df0eee27a21f4c8650add0f861d083c887b70ecc29343878c12093c2f042298452209210cc21901ba1fa20bdc83f109a05ec3fc42ad855a22d2173c1250bbe17942958273051a0aa42b78571114618341c386050776278c17385ee870f047c2ea4363886e2c4a115c0f506c508461f0813307d21404120414d8ade0e1c2d6414b8a26) (q (ReplayFast.packedGroup 6 0x3443ec402b86720f1c0f7802b00d6012c3d6853304220f04140811d0d461a8409e867902fe26bc5c6413d894e129457681cd154a242a063c3d5088501ae015806b020a1eb43be803b008a2d940318023039a031c23784a70b3a194a063c4410b3a10aa035c3c700d6084401587ad01620cd419c80c7027a12943cf841715e225b401d843f0f0a1ebc3ed83f7098205ea09ec3c102fe19e401d8aeb0b5203d41198384818f194c1f387570ee625b414b813d076611f44af406b80561eb422083c107b210ac45a847a809704743ce402b83de1eb414083c7055600ac025803f023a04145a08581122222bc0e4818d00d6090427f820f0a6501ae430806a80df13fc120404b805607bc15587ad05020f1c0258341023a14cc3c7821100de03d4063406f96821a8c1a08a3f058e01ac0818afd11ae0d82025c02b03de1eb414083c700de04741e0853308de2a3c02588ab094a24ca07fc3470a0501be01581ef05561eb414083c7023a2054299878f00de03d40ad88ab033a240c5478167035101be0f783c705021eb4155802b023a14cc10883ad07821a8c07f87fd15fa01bc44c41a991e6165a0adc4a7085a06a40e740ff8f1e2d04108806b10ba218421688ab120501ae1e0837f056a12d40ad402b80d628fc015406b80d600ac0f780ff08ea0a0408283410556017c08381bf071a142a0dfc05f119213f427f8597041e063448540ff80d600ac3d680ff0682017c02d8105020e225c42682c706ba0d840f4847108422bfa07fc1ef0f5a00ac07f806a837b00a4012835c81ff0f0408288c9117603fc46a8a7481ff0aac140841b008a0b3c223823680d700ac0f782ab0f5a0a041e3806b037e14cc237878f162203fc0de84fd09fe06a415681cf0b0a01ec252810914460faa0dfc3c70f5a00ac0358533037e0d04058807b0ffa071e08482b507d501ae01587ad078e01ac299878f01ea0d04063c3c1001e0dfc16784fd02dd01ae23a81ef037e02c406388d1010e1294216806b047106fe0008143033e2e7c0ca41a984de06a411f84fd055906f6120823f03fe0594326413d9146238a063c8d1033a031c1ee88d8818f0aac1408b15033e29dc04381bd00262cea015c1ef05561eb41408475005611bc58887d700f61ff4063813d00b6125209ec3c708de2c443eb807b0ffa1eb43c781090422212c23b80e109fa04f2063c46f162201ec3fe80c700b6041c326889713ea2134101884a818f2c4403d87fd0212031c267814114ee27244ce88cd115a0e02015c1ef08ea0aac3d683c7037e229c0158023161e150c0d3806b0f5211dc53a88d3094612940a28408805700ac25381c7033d229e0df88d108ea0f1c4538023020a2c3c44b806b109a234e1e08a7511a60d1c30448a783de06fc23a82ab114e234444b81090176272448d48a783de0a041e380eb11a20f0410888a70fb2218446948a7962a02ec466879e837f07bc23a82ab050202c40828107037e1df4167820f031a0734251859709fa0e2a107c84d047608040b741bf8162017c02d8897109a1df416788a702de128c253838b15a2065c4b284b5037d031e041864d112e06540de80c681f303e410748a7839a073c0a0814504de1f6442e80d0892b041c107864c88370f04192832312560bcc20d44758f5a112e1e38532846f256c16882cf119a08dc1e0832705ea112c21c8475032e229c0df8203003508de16882cf078208dc0e681cf06f2050c1378ae10fb1111e15582811176111c11b8023020a021c485837f034e05044304447888e125211bc1cd039e05040a181450fb22174500402b850203d4084802b046e242c009814101c1238e4d48712883f066420f88d891ab0bd4587441b883612523b0c76106bd234e1d6892d010d16fe46285bf0395233e1c78936916b00ec0bf48b38a3a09ec37048ab809200fc0ce48a78286065a450c1a5050226c4462489d87a225623d6c1ef0a5a1eb244dc44914e922664308398912f2334487838088d323cc2344861964a09c242ec347164a2934156479b867a0cd43cd484d88662ca241bc27b0e0d0a4e25f870484b70cf438141ef83de0f1c52b41ef8cc60a4c1e3825b01ba14dc56b83df03dd096e1498663078e14dc003825b005220dc5d340ff81fe03e4326484b878205bc30482cf126520de237880104b60fcc2bb899c84b70f7c1e0825b0e92122c16780ef01e6247a414c2831509013e1a0837b009e23220f7c1ef02dd1f3e39c824f0ded19c619c87148ccb0d0450b464f87421c1a325c0830c990f9654184f707c917be1608083061d174621984a885270a4c5c345bf805a2422149c29311e90c2e31d832d0c710a4e1498a3f0cc60a4c1a08a1703de032c1e080ef106e16fc4d584e109e623340b78b290616192c332866b0492193a185c7c9076627442e8854110510a4e1e381270cc61c9c07786710bde0b443e784e109f60a4c185883f86721be23e7c46f01de280c23887cf0f550c2e331867107660ce4146846f05da20dc454830b09c219de44c89d0861703bc2df84710a2e0d1c59e830a8bdf11bc1e0847b001e029c05183490bde006a338c76b107e1994338853d0ced20fe1d98727079216542a0883d96b6191a41bc0ef0e92144c21885bf068e05ba414c3c7066a1e142b3876e8bdf020c58885ee904b227c2e289df158a27a240cc0290b55) (ReplayFast.packedGroup 6 0x7dc196870c83ef014c0fb871680a707dc331833f01ce2e1c108823b0722014c22bc39f07bf2d9c26d439180fa014e029802a80fb01f434d421184761a2c19a86370422014e3058607042a014a108c2111146005211dc6fb042a1a3c1c8860707be182c029c00700ba0164029823a87bf08cc117c6b90dd6068c1174391876a00ac24a80890c750a2634d83910d3101f603e868283ef0a241ef84568187068c14a83b50792151c50688fd013219242c684e509c6120422f85690afa030c0fb43df8512198c19f8625147e020414a83b507bd18961448a3f07820ed43e883c9104a1632144c0e7067e198c3498a3f0511187e1d0869a85130a24040c08106150a2634583b305120f7a215c42b0a95185e1d0872c8c2b0e841ce874e88af1bfc206872c867f115c19f451183f22b6222bc1210c62102619c86c8879f1024288433f8daa1b1c206861481270e841da833505320cfc32488fd144e15ac22f845709da13bc04983ce8c2b039c342460789f603d45698061086e185c4ed421b84360aea300c6d3067a18c227fc0f5084b13fc1208425070101e614c80788bfb09dc3ef45f984ea0e7426d45e7867a1b4a25bc3dd0f71081625b82048bbf0cf43704157832e17f40ab45d18e061c1c35a86fd0dfe167c463884e8b5305245b945a5867a1bca073c11b01ce047441f86368b33139c37a450387661f7a265c5e5045912ae23e85d0890b0b4c49944798c86191c31785030cf5086632186470b3e18ba073c11b01cd033612787a28103020423787e5043102ae05580d7019a1552169c48b05da11e430483d7057e132a118c3a10dc9088610b865d0a95056615d858d0b8a26ca073c0e702b2191c1c8864482b3039c338839106721c4a09fc9950d65039e0738497054e198a073c0e70c621b5414683b30742170c1188b5b07de15bc19c85c50a4e077c222840b095612142d286250b31039e0ac830b01ce0ec4144867d0dc9039e0ac830b07620a24073867d0e6d039e1d882890cfa039c30e813e81cf039c09fc72704421384278861f0ded039e1e280dd01ce134c1d5813f06be11e456b87ab056216a4169816e82b3056431981590c5e191c03e863b0c8e0a2410b85c309761974154856f0b8a0f141d9852703be11f4270822d1266145c3b38b6302aa087a0acc15906721b621efcb670e4e152a0acc2a7078e14e41ef81d502b22d9c311856f066a17144ca81df09c2187c375415987be0ecc1448b670c4615bc2ba85c50afe265429381df109e11f4270861f0d66188c0d1856f0aba0a241e28933081e024405381d90b16056447789ad0dd90f7e1d9828901de2d9c311856f0b8a149c0ef847d09c211c43b583df01de1d2411683d70ece17c458089368ba3024411645bf8756181a0aec15d069916f613d8b2e8b6703a4584431184a61a9a142c00500020402138c28504e1061e188818702f2216a188c847030220e211dc1a7003505b60b6823a859705bc30482ca80a70854029805906c5014e03b82150ffa2bac0298362828b018456f4079913e051409989df02ca024403c85bd003507fe2478666825f099c09740d583fe03544dc42c180f20b02117c22f176906de54985e7036d0b06187831105820bc400d459780c210dc510426d80c22c9a0c1c8f703050516137826c81b310d40a2819e813b016400d4053813a014a069c0d301b2006a0d3c1a713b10bce15682f307310c9e3bb83268b0b0e9c1af45818076158e0488af28a870e942a1422f845e15ba2a1c289119513de14184f68a231e6c32f4503916e167a23ac1ab08e909a61378269043913de0a0880e89bf06942ef44dd8b06191a25ac4e7044112c6143828b0e8d125613a86b8891b09f43f5410d891a043223fc135055911d614f85b2888f025c04d801a88871944358442b84ea1a0a20dc0a1091e1802204c333066a1982203c32d066a19621c2c30509510dee38d83370e110d7623685d08633036c203418d831a17e2185c02b03a90bde0d289888573144445641558326055211fc40309b9015e0c38056847302444ad8a6a80db122c27b82cf00d908de13a84da846709dc38f42118b92152453289e9149e07244ef407d85120842018c07d039a239c018421188c208c200ac0150e0d03ee17b80fa841f2d9c41b84de84072aa415640a5834a02920adc59702b6123c48641e9831a0422015c02b03d228fc1854175919a05d400741ef882e0dea0f4c1ef023a00ac33f862b0532151c04c88fd144e0726071847d09c202441c54025804e00920dfc50911150096012874b102506a623f861482eb23340ba417b886a14ca0b9c043020a225a0b3c81b01661fca09ec0f3056903fe07f8380815310cc1564049853623ca015c1ef050200ac0d28009009211d43b6846f0106072c2b18173005502960b4813d04e101260f7802b053a06943d68281078e012407a88f300de05ec0ad85970a6501260f7802b0f5a0f1c0bd815b08ea128c23682b90092056c004829d034a0a040528271096202a41d683eb14d20d82054c2810012069414e886107820c5c1cc8319057202a44848005096a0dea054c0a9014a0f04004829d034a0a040e481670c0a22843fe8b1d02c618a20bdc1ef005624340b9c48f08e901be0b5806e82cf00140a1817282b7069414085be827b08040b5878880d70fd4567404b84de))))) (q (q (q (ReplayFast.packedGroup 6 0x24e0308a1e80df005c0038121012605240fc881700de193c35a87070dfe09f415d858f1146160c28d851d0df612ec22983ab01560b020a4c09300e3001c20d80708127005c003812101ba018404b86e70522042432780e30a8d01c60498071029201c40498237021f1b0c12c869c80e301c400381210c9e043c15d86fe821f043c0fc829f02c7262c2c6410f80e2001c09087050dce0f5c37f40718126005c06e810f00e20a2c4fd85750afe07ac0a4c2af04b20f9a038c6c50d820d041998337114a15c44518b5109761554384406f842a03740fc829f102e03d4408806f1576042427e84d5017e017405e85ad055a006c0f6844d00e1043e00b80070242193c1a080dd0d6a1c1c08785c10afe04840a4410f8022160c2cf84bb0aaa1f2a049c017000e048406e80610126025c087828b02c604240718b971129058e14581fb156e225204bc1f902be078440b8b390036025c0d58988821f193c1da8163079216342c7810f113e228c0fe859f0f7625cc3e941fd8faa03943de41638f1a1e1c1eb878a8127001c030801701ba024c08480e302c60a2c44a889f0f2e07ee47286c482c7001c090810f02930ed432783c8821f0ed42c6889f112a043c14886e6800f0f1c1758017000e00f40938ae702920374269826901be09fc14e8ad903fa07ec11d410d90021872003c10d03aa001c0b183a10c1e09763e186f6821b0bac1e38127000e024c00b83410896037414e816307360e841578b7106be1bdc27484cd13420244086416382c607ae1da83c882c71634003801701ba0bac1e38127053a09fc2e2889f0a4a10040b181eb099a09a211dc4930bed024e14f838c802f0bac04986830126005c393862f02421ad452d858d103a15443594093802e0bac049869b0c56048412e421987660a342154093802e1c9c1da83c90b1e228c10c827d002214742c183ef0126048426d83b50792163444f86fb053202644ef806508fa02444b686fe81271c9c1da80170126086413e823b0a5a136c31b42198c8e048411b870681271c9c1da83c90b2a15042c788a3002e024c10c81210ca21c1a049c727076a0f242c788a3002e09f42cf82190242136c3814017802e0af41da87270792163444f80af053223f404c89df149e138423e809101c6260435980e50716075200bc2bd076a1c9c1e485950a82163c451858d113e02bc00b8651061a14b438380150dfa178c13e86fb13be024c24782ed012229d40ea430d857a0ed439383c90b2a1504328858d113e02bc18681d50ba225cc14e84750b490c3615e80af002e0a4c1da87270792163451b85a4857b02bc00b82eb057a14b419e8696857b02bc1ca429389f6204212ec73b0d15005e393800705260a741c483b50792163412e80170e72183c13e81a10de9005e003829307120ed439383c90b1a17142c7829d057a07541c68017061a2704195438d82be2eaa12ec72707120ed41e4858f1146001c36286bb0d8612fc4cc825d0a8e289c071809115ea0c321c4c2eb0d061a6c348869904fa140a149c72707120ed41e4858f0b2a228c2a0838d0ca20a4c383438d876a1ad45b386c50d761f7c361438985d60ecc34886990d3617f4345436d909e1aea0e4c3a10d89001e00382eb039218ac32380dd042e0ed41e4858f11461114317426f876a08ea003c1c901ba102c003883f04fe27540fc838d04de1ce437b801707122dc41b68479947e0752137c3b501ba0e841e4858f114609bc222c3db002109be1d080dd04fe27540fc826f053a1acc1488a27012229121c6c2eb0c3e001c0e480dd081620fc13f89d503f22e3a0e4c445076a102c39383c90b1a0e34383829d08ea1c9c0e4438d888a0ed439383c90b1e228c2c6840b05260a741c6847904fa068223cc38d0d861c9c1da83c90b1a17144e0438d853a09fc1da87270792163c451858d08f2004425d832b071a186a195c32b0dd911e6359847583f2262a149c6b500220a4c37e4445800e102c175868b04fe11e40fc89f088170a9c1ca43db89762aea1ebc29101ca0db41c48546800f0f1c0038532872b0f1c1758126871b07e440b847501a50d9e59f843e85d7047452e8105078e001c29c42af87421ce2032c3c90b1a227c2c78299013223f44ef8a4f025a111420584ed06ce0abc2b5806505d50cae25f86f4835b0bb430282cf0782124c19540818f061cfa03fc395071a01fc040410d84fe04340d683d703d6079c0f684890b6213540a48a9a83d709bc2d485ac835b09fc252899703d609bc0d68419167e0ab21c8c88306d220b2186c8a3039200443598a0d0d85072600b873881af035c00d40ff81fe0df2040c0c100520c32029c053010204840ea408180a6020409080e7067e0e4401583350c5e0cd414a83b5091a227c2e28111021e29940e483da891b16dc26e439182420e4223cc6830d361a64348848d0d110e46015862b0d0627dc34d408180a604841c8833f0102014c23c876b0c7511e651f852d0e4e00ac1da83d9823208ee323823b0c790e46029812107b20cfc0408a3f0e4e0e4408c8642872300ac19e8478847718bc22e86448423191c19e8736818709f4061408180a60cfc07382110101027602e809c84231a3c296880104210206347823b0d3628fc040869884771a3c51f82118c2a07de0d4869681030ecc040868304fa1f7c348405380a6) (ReplayFast.packedGroup 6 0x14f434d410d821a14b4009410d81aa043429e8210821b035400380e98bbe18ca06ac12100250316308884e8113131c5c9406585a60d145234013802600f447a401380260224062803d00261a2c00386d70d6a09e4032809113be15242a785591146173c4f4847d01421b1c06a869f0c9e1c1c461851d13061c1422986fd02c625da06ac1a304f204ec3a181b900e6114c4bb870713061bf2062c03d00261a2c35a80650e0602444ef854d0abe02840ee86c680fb03a406a4013807a0f1c09380c5007a004c3478065014201f2009c03d11ea031400940cb8dee260c37640c5876a0194048828b0222227c2b78007166a110a009c0650026028409c813e80270ecc01e80650d06004c050868480cb00f41e38127018a0194044c6fb0d6a001c36b82790e0e11843244065807a0224062868b0766001c36b86b504f228fc37f82f90e0e193c032407d80fa1a12062c0cb018a02240868457092a0a3435c86cb045e2ed42b785c503be27a4270847d15620c942c88132821b00f4062810d065a1a32086c03d0d1d032e0868089078e07fc24783250b22032c29b40c5811205240d58a3f051a0eac17c8007041e06c406280070e5a185c35e86dd14ce068c5da851b0ade15c42b48559041606da062c7c309b60e840e486f703462ed42b781db026611f406241b1876a1abc36786d5074201920d5c149021a022409cc3ab007a001c34386830d0a09cc0d18bb50ade15c42e28559147e077c0db869309ce04e409d869913b61a020a4c10d03fe123c1c380c4821b043438183370df104360868149073e0dea0a4c3df007a1d340a4410d8112001c1d581ab021a0a2c0d886d30d821b840d1827513f615bc2b885690ab208240db41b185160f7c1d081b104e60aa42b785c513da1b520d8c3b5000e1ac42eb833e835704341ef83a10e6e0f7c0e483df074206ac14589fb0ade227c44a80e3066e17140ef89e909c211f42078325048e2ba40f886e88357001c372410d807a187c0a440e182c60382044c10d000e022436b410d827e00f40868727103d022604486fc82c7276c21b8384829300f410c413f807a185410c410d800e1b6c35885f90d0d038603080c08193032407040f181e20a7c2d9801a81cb1c74322409b87560e6417885be807b0474072876b01ca00f404d811b03aa0f0c07788c916e21384309863681cb026c08d84790079037e1d583c301de0d041be88c907ca0bbc1ba409b8136037c07283350d71039608d84070cb5037e08e809b0ed6046c04d863b0c6e191c2c185b70b8a265431a8abf0a8618c204dc09b01ca0ce435b409b823a039404d80df06721be419c83b106ca0a3412389fb0ade17140ef852709c211f437480ed04820f14176832081cb026c06f811d0236085c01e8637048e18d432380ed01aa0f1416984cb172612ec18c40df91ba039a061c643066618ea055c63704aa191204dc3c7023a14e2049c2bf0a51023630886c4807b00f408d80718c7a0ce4385403d80e200f4073811d011314f43834071807a039c146839d07661cf201ec11b007a0ebc0ea403d823a213c2c685950b8a150455f813f1766005e4ca86e6802b091c12a86f4802313c42cc400780220054103800701ce187a009c68b0bae1a5a008c01100260054103800700a6039c19f83b100e100461038007002a0044073833f0a5a07da009c015040e004a00ac207000e0cfc14a801100a60ec400a83a10e4e072406e803d002e193c5b38bb5011208842b78a630125005e2fa825c802b005c1038007067e014c04683b10792163c2ca88a30a822ed4383801504fa0196324845f00c90236003808d053607e410380530762058c1e4408d840e001c19f829500a604642a380e5024218d200bc017011a081c003833f052a014c1d886b516ce152a046c1f9040e0044003805304fe2b641b6829b03f2058a00bc207000e014c1b2801707be1d1200bc207000e0cfc02981210f86046432b40118022081c00380e70d32081c0038053067e039c008861f0969004e00380e70d0500460098011040e001c19f80530c9e0abc00b81c88027081c003805307620f242ca8541067e00440098bb50e0e178c061870480271b142b386b48023081c0038053067e00441578121042e156c2a785cf160d00460908207000e014c1d883c90b1e228c19f811904fe0234009831f097618bc0088646811b081c00380e700a60ec404686910d321a0c22e869a811b1c9c0468207000e0cfc14a805302b21ce42068704811b04843938207000e0cfc02983b107b101c61e485950a822ed43454017976a06ec2b74013852a151c08c80e50c69001e175801701ba001c00984d314aa00f40d880710242025c34586830c3e1a6c344828705c2277434b407185d6005c009810d000e0754038803d0a5a1fc4270868b08461a6a038c2eb000e01ba009c00705d60a2400382eb002604843454013800e0bac00981d50d16001c00b80dd05d6187c34d869909ce2e3c159879880df1a5c19e862a8027005c51f82eb000e18ac19a868e800f005c175800700de134c01e80df0126041404b8071021a040400980ab011a28ba038c0dd09a609a404d8161136a079c1358ad880df005c00380dd00de0a2c038809702920e841ed85c28293025c39c82590d5901c60388017000e01bc1da809301c6225444f83e10f9d)) (q (ReplayFast.packedGroup 6 0x11dc25c40a188da2caa016c2f7005a070c0af8195010f019c05c8b0e807b123c590402d85ee019c59081a5053e028401e81cb026200b42338087163a111a01ec46d0079028659082f702be0694050806711a22c6c4848b0f026e050c49183f5033103a617a835681cf240401987f481ab0fd449140cf808a0b52065c0070da1030e47385e107e5002600380090246030c3da87e304e60a341db811b0ea61fa401587a10aa2094c2b7877f13f6137c3c840c3800e048c36f81230012046c0558007051a09dc3948695076e1fa436880a10aa2094c2b781c513f61afa055c007048e1bc2004c00702461ccc00381230dbe001c091811b00121ca434a8721076e091c4c186f1022216da04cc0070e1d002600381230e5e002409180990186048c0558076818b001c38c40c3800e276c38c83ab0032058a055c007062100c60a4856e8013001c17c812301321b7c399872f04e60e9412386f101561b442a18a670d7e146c59984bb08a6001c03882470de201f4018801b04a6002435340ab800e165c1884099800e048c03b82550e6101de00386de809b06fc25d85070a122232023c04705d20b9443d402b800e1f1200bc3bf0731004e003804c8013016c0b28b26800f00ac0098007002e0a8c1e38013000e00ac0048538802f004c09c80070056002447a40138272005c055801300ee0474118852d0d0e086c371407780261b5c39d86e4802f03a4009c13900ee02ac1d8802b0026069400b829d01860e841e4858d0b8a14944ca811d0d11005e05583b101320e8400b83c881331c1c12386f680ef01dc04c802b0026047405583b10502069403e829f01860e8413d864907060f24229858d118a072c2e28551005a1a64095852d08fa1a5c290833309c21a3c03d80f0818719c432340178b1a16542e285410186005a04cc72707660f242c788a30b1a171404c80cb132a02aa04cc7270056004c05580cf051a0264129847d16420312067c72707660f242c6802b019e1bf42a8811d0d21033e015853d0e0e154408e8132818b1a9406286ac818709cc3bc407780560f1c560405385da16d201ec1a5053e23cc233829f014a22fa015c0cf0186014c1e28077007a0354015876e819f02ac015812c818701dc01585e6815704e40d54077805604e4318402b80ee02ac05782970766014c07380cf00260c2c01583a1067a04640618b930e82108c2b78339066a12f426284ef0b8a149c240857b0b4217a429d41198156004c02983c50f92046406a825a823302ac015805301ce02bc009830b018a1bf2015c0af002600ac02983c5052e0ecc07381190e0e09cc3f480c30ade1714293847d0e6e08b449980a70b1625aa0acc0ed0481046619a871e8157014c1e28013015606a40ac81b90232035623782d30bde035411641198272014c07383b304f60462055c1390026014c07381a9036e06e40ac8247015618d412981d700fa18b42d385e4815704e405541b98272004c185805301ce031431e41b780a6039c13d8139076604640dc41a98272191a0acc1390c6d04663f4864280ef0474029c13900a601dc342405380ee014c08c82970742004c18581590d3214b414b83b10742188434541198d3601de03b840900ee0ce438a83a1023101de009830b0f86085c01583b50c6a0f24088858c80a701dc029869680ef0cf403b40c384e6188a03bc62b00a7030c003828300ee014c14a81a9037620ac2a785cf06721f0c4d981b70e6a2b640fc87be836f20ac44f858d036d06ee32181a9818601dc3ac8077052a014c003828303521f0c10b81590c6a144432241a980a601dc1da89cd0b9e15fc427863c8187030c300412d867e1b5406286cc818706a43ac80c307421cda061c1a91056153c2e789e9012a26843ac854901860ce42408483019e004c18584ed0f62228c14a82f9042209ec28d88b3025a07220dbc84f0e4506a631886470c860e840d440c381860f3c0db882b066a02542a4854f1146173c0dd83a1067a07543d98627134227a413d80cf09da13bc240851b0a3a0726262856d093106ee19a87590fc106e633983330cdd06de0158012836306941408469118906ae1858012834f1064120401180221bba0b1c91d12a60c1446f403984ce00e20a4c89f0b8a078c4ef858113d1044614c889f0b8a078c08889e90b22158a070c0a1034a27fc24780e0827f091c3b44139824204fc00981390df200640a4413f802604e400c8b7102c6004c09c8019023604fc26d832d1151058e00981390032058a070c29f0836276c0a080e082c7046c346832d0d1d052619686fa827f2dc411984db0d1d04e60908662821b0a7c28640d5878a0ac2067c1b30025014e1038052811b033c1024077840e0cfa038c077034d01be014857706a2100c23582c6802703540388007011a01bc31c86d9066a1c240098713070611e2037c08d0742035403783b5000e004c1e4858f11460ce431988c30c89023638a80d50672191a009c0130a5a03540468711067a18e2046c0d5066e0ce4321406f800e00f4343806f0c3e1a6c461808d0b8101be01e8699002614b4037408d807a187c1dc407180e2043409c813f076a0e7404683c8827f001c3584139807a1a0c086c10d00e30354038406f81aa00f4037410d821a00f409c871313ca1a341da87df0e2904e619c810d01aa00f4137862a8267) (q (ReplayFast.packedGroup 6 0x26cc2e485cb114614fc0f8418b9076261c4b781510ff2062c43a41f18a32114c213893882eb1fcc0ba885e82df219c42f816f10c507b609d883a83d70d544fc41e9877a227c11c89de83cf00fc04e40ef8c0a005c077875083cb0c240efc4a7008d07760118ada817f02fc09641db82322bdc0a141cf877e072c2ab894683970efc23d89450b5d071e0e38886806300c45da41c984fa03820e3c6191121071601480a4838718dc31f86468383221c0b58880837f0e9c28541bb872221e204cc331013106de19d809883630b9404c41ad85c602620d5c2df013105f616e809882eb0b6c04c416f85b202620b5c2d7013105a6174809882bf10a404c40fd81fa22120a6c3d1029902e605c878081ab128406a415b87f206da019c033058e0b241a9846a829b0f740d6414b93c2067a075c3a30265026e071814c809f0d0402788c901d6026a09ac3c111260b4409a80fb0159052627984c881fb20c41b4888c81ef10540a540a38952028c32140ef8696124a051c0ef014503c61b88377060103be24e849f10ed011e023809881bf0cbc04c40bb85262b4a04ec9d70131017603b805d026d025e04e8937012e29b2054c76308a90236046827081331c5405486f9024a026200fc3f3003d02a604c80a9017618e43b185e901322d6c22a856f10ca1c2205dc123013102a608f868c814b0b1c24882c4804305f401081b50aa6168c1f640498092037c0548165049201da024c0bb034a0474090829b0502050c2c3816b01de0294024815a814b05ac14d8281036201ec05240ef823a02ec0d2829b01be050c29285b70b0e05a40b5811100ee06a44c1827b13c604cc062807d0362020c302864c817704740a180bb0a5a02a406f807704ae04b205dc121025604443ac80ca8153046405d80cb01de048409582ab023a050c3ac8095022226840a9852d08de1384054847d025a0d7416584e7040227ac0ea40ef81760484095811d01be050c06587590eaa04442a4852d114601dc09680ef035102ee0d280f1131207840af80bb0c0903c608e812101be0aac05f80f10286069403b81a902ca1f0c29281d50b6e28fc0dd40f1834a04b42968111028601dc0d480c50a4a16dc58c40ef8382230a06fc12100950346090812a817f04ac0098165049601da05bc6e30e4a131c39c40ab81ea13f410088c901e102a60b284e90259029e1ea877a814721c424d8872802f0ea41768016813f105c502407391f22e8a036c7dd0baa00cc1c94059874e25e202ac42d0151001e08f8006805704dc0558076800f0474003811b00d9001e08e811f0a72047c07783af000e0a8407e84fb15a6028c053843701ee0264228805f008d001e08f8099075e03bc00383c31192144c2878341027a037c08d802b11ce114402a8af900c5015605f80e9021100ae1b08107008d001e08f8149075e03bc08e8099013e0164003813701a201cc0238055005501ce28984a708e2254a015c0130a2e138430681ab00560c3c2b380730ade15cc2e285450a4612ac05b40d1823e0524009800705da01641d7811b01de0f0c1f98451059210c428b80d115f2018c56d82d10645034608484cf112e066c0e2400781de001c047c901085e0b12003c11f075a0524009809901de04740b7839705ea282c09e800f0a262d5c047804704d6041c00380d100be006a0b7c11f075a016408e814900260f0c1cc834702de18240ba8517086e001a0bac0ef06ea2a8a0b7c11f075a01640a48013013203bc08e83c30862145c1ba81e5064617c402f800680b3047c0a4801301de04741e184bb0a1e11c4505823f165a0ff44a9813700b206a20a4c11f023604aa0a2c85310b20da4413413985fe0bec4028179100503de07b8b090035043e017894881c30384341811f027103860708139024a1ad40a2810e81c305143618139024a1ad412786b301c21abc30782550d61038609c81250d6a038431787630d89051609c852f0d6a0a2c29586c116ce1b1417382a907d21ae2070c123027102761d4872b139d025e04285570b2501c61d4895280db04dc025807700bb0954096405983822e4a025c01302550066090813700b2012c00c828d035204b40e0805d012e032a02ec24f02ca09dc53381c3133204ca02cc04b023600640df828d035203140a181c108760444070860b019604642b3856f02920722025c121026e048429b812100120f0402e80e100da012c1a0846302ea0514003404b80ba04840048019075a071c038816f00b213ec003804b01b101662188a030a2e02742018058838f0f0403884f3068e2cc4501813d013a0d8c18b80c0828b01c403080bb0ffa02fa02ec11100320174062845903510176090801900b902fe1a081c680bb04dc14681a903821d0202cc0470131012e038809d00ba1ff41a4805d00b2041c05f89f50096072c1338145039d072e1338b0a8033048400c8538839309340b241c5831204620e1c283168e0c7a04bc24f04b2059404b8118837f048409b41bb930604ca0dcc0f504560a4c0f48ad2836f00a41644007800e1d7a0d5c0070f2506a6003873282cb001c3784163800e1ca20a1c0070d2904e600386be826f001c3804133800e1c82096c0070e6104ae00386408233001c3534111800e1cba01ec5170a6900b601682f703c21812016cb21005a00f40af8143039a248c1fa8adc81e3) (ReplayFast.packedGroup 6 0x18ac1b586368097129c025413b8682049a025c04b011104de44581ad110104d65b2859d0d55012e025810500520ffc4e280f1825a1e94555404b817e03b40ef8007124a129c04e80f101d60d0409a83010096239c0c483170fdd03c65b489c501e2114209ac19d0186067a099c4211696013200cc86302d6217a004c019001101c603880088097012c0044131838a0022096c411001104ae0df8008824f25440044125839e0022091c1cb001104860f4800881df03bc0044097812e002208fc58500110296052800880db01b40044017802e002208ec7510011046e2c980088233074c004411790ca0022089c5d5001104461c98008821729b400440fb939e002207cc589001103b61de800881d70e9c00440e78a560022069c5310011032e09280088193047c00440c5879a002205cc3cb001102ce1d480088127002417683bf0752024a057c13108fd018603c80610c75016647080088073110403b8438804f20ec0bc81850fd9007e2c580011291007641d8179109100661a485da800f03d400f8b03003200241e080f5000e13ec01c801f08a214ac0a4822b084a0164470801d004e23dc3fd40278a2e011c0c68026803303d400384fb0072002400f80010006034c00c40278a2e2cdc0e6401d81ea007c228802b01ea0024003852b003e114447083d3004e0072030c0df00f2190a00eca090bda1ae2003c01f000203d40048059024a001c02f81070052009c01188e1015e14d400e81f9043e0064132828302da159449c4057901a0184444401d800e007c0578027003a016423b822310da20ec02b8866815f007c0038023004e03d405780a3894e01f60e680b8800f007c07a800700f9025605880a280e71ffc0598820800f002407a8007079a016401880af00a601cc0154007817e001c07a8397068e025401880af094e2a8c53a8135059e0ab405dc3f90055025600f80f500fb1144023401f81ea007c4d182d109f62a8c3be803103cd007e004805901ea03140fc807d09f208ac27d8a310072006400f8107008e14540c1407d818a03d405d800900fa0d2400d834700b214ac02a80c9020e025400c857700720dbc0b740c983f2016407a809d008e0dbc01c801e8177002406284ff03f201f41a4801b00b2049405f83c101ea018c05d81090a6a0324023803106ce2a8c1b780388193039c18d83f3011e019c3b88a6d133e166a062c07d071e01641cb83c1019202fc07a80c5045613ec08489410a2e01bc04440c580fa0d2400d8347072e016405f800701ea031401880af173229d416680550f3a00aa062c05908ee01f41a4801b001203143fa80670b260dbc06580d1809a02da065c47710d9031602c82c5011101f600483c101ea0dfc2ed82b500b20f340298375058a0bd400d80f9020e00aa02cc00901ea01f41a082b5018a006c17a8058818b00241d380f50682036c0de8108817f048c00440b9907621a40308806815f110403b809b034e10e202ac031094e03ec02a409b888201dc45e40958246041c4e3821f04ca13445d5401983f2006407a8a2d12c6048c0dc84d11182090200cc019077a03741a0835f145a01bc4a8408990be06b4433407f876e0a3433b4031806201dc4a14079836e026438d4077886a10cc27a843302f501860da80e080bb05d4431404b877a1e0c0d785da809309944b14031894a1102015c85f03621fca00cc3cd009603d400c84fb08e100660908536802702e40f240098026002400c80e0802700240708049026e04ac0098077035214e401580310286001c150816300ba108c27082530232169c0eb85b30bc900ae024812b002600aa018c049021500260048077009601240d4813716b600c403085708063002403b809502ca046c0a18049035207e409b8b5b0ade227c2e285511316078c4ef89e9019608d4048847d104a00c44ad807f16aa01e2030cac301890026044809b0222081c04a81650366012409b800901ea0954129812d023213ec21b8061022e052a044c049024e02bc0d48049026e02540b2808902c6108c27080ed02b216442ec4089809204dc332813301d60222057c12d0092095409b409b8092125c29c40958352012409b8095049e04b204ac049026e026c09580950222093408c843700c209b44ed809d0186011a04dc049026e004c1238076812b012409b824700ee012c0248137048e01dc1268119050e046c0a1809501d60b8204ac0610136287a024c0d1009202bc04a80bf01c214b4009807704f204740a18113053a02540b281110352116c0d087c30b6e058c2c1851f018a28fc0994113822604740a14113812a0594065801300ee07d40d4827b009203840d18262812b04840898177023a06a404a81db0195025608e804b00ee0254088804901c2116c0a18295034616f42e489ec822706a402480e1023204840258077027607b40c5891d029e054426383610265025609080490256050c0ec80cb012a044a0ecc52d025a012c03b84c102862bdc070804b00ee046409d818a8227038406581a303e2058c0a18299077614b4096829b039207dc0628a3f026626642db889f0b8a15742b4811314ca07640f9824483ef032c4fb80d083e3050c14c83bb01c214b4096829b03e2032c0d181a9039226cc2e485cd0b9e0f8c2af854f04c107c6296812d09ce050c14c8121009601dc0d4827b0982)))) (q (q (ReplayFast.packedGroup 6 0x4c073800700b6041c00d405b8026041400680bf000e17640ea402b8172121200dc0690eb9004e003800d00260274073803100cd004e02e810f01390036003800d003602cc05f80850aae025c009810a801b001c006801b817e234416a858b07a2174c023808700460492006c0c9017e001c237808300e20bb405c800d00ca11aa003c0ed01ce00ac02d80b301a6002400a800700e600bc181807b1732290c04e82d1003501ce02d80f901f5001e015805b01ce034c00a8009016603e4003893707e603b405f8561005e0c1c0428b99013a0dc44cf840f112e107c0c481670c59016e0158079058617ec47c805b01ce001c063804c80b7039c05f8645005601e4047802b00f21e5447c809d01ce17ec1b8805b00e62e9c05b405b80b60272015c009005501e607380cb002901d603a8259049a19b203ac67504a219aa036c0750c590186030807901ce01b203cc0450012162c10982430a2e02e4176835480db0184064806d02360474048847d02a61a5a036c0c9017e06dc08d811d012211f40a9862a80d30d0c256811e80c302fc073806080cf0bb405c83270239017e0fc8591022a0a3a006c0fb002e00bc16483d507a200341a64033817200ca02dc0c5062d0096404816b1015007601288428007000c02d83f5094e02e446d8472800703e400e80f90b22000c02f80c5008e239c5b4892506a20c5c06080b1033206243164025835a210200ec5910006017c05c80c5008a206416a8557113a28a40738b4b096e00744ad8025017a2b4456d401d873206f409382f501ad000e02f800307a20ffc0238045003a0b52010c809035a2032001c0bf00ce128c073805f018a000c0228819026e00840348b65003a041c16a8361013e04cc0a080b68043000c010859080d3031402f80670946000c40c8009008a039c06282d5013e01a44ad835b0266065c09a406980da2d0c034406d8192065c3ce4003808e239c5b485ab124a263403680030002256c2c882d5013e01a406480ac80d3203c13288be80cf017c033804716d216ac0368001113a0b52033c061008a02f444e82d508e6248c44d405f81720fd4253847301aa112407c832680b705bc40c809c80af202c0be880c807f017406480230166046c4a9803f12220fd40774055894e0c3a029c4130239013e1a7882e8013007405f8009006e00a40838131007b2b6c08d403780520c4a01ac225044e20d200ec1050012008407c803500e202fc5518b6500162c3c4358807107621a400e83f0806b00d407c80bf00e2018201ac0e701f2002408280bf01da00d4038848b000e2c3c07f8b6500f900d605f8009001500860048105000e0202007c5ed0c75002e001800b00c5002601a805b0042017c08280f9006e003c00488cf0036019c08d4037804202cc0768329006e032c029806f06de00f201bc021000e016c02f81070192032c07680e7006e03e401a82c907e615dc063821f14760d24467801b00d201ec046815b12720a9201ac0f900e2008602a8079020e017c052813b0132013c07c800700b6041406580bf01da026c10a80351052006c0b7808b015624e417a817301761d2c4f3831d00ae06b44048851108221f4010887e80af015c42140bb880a135c06284ae815709a4254831d13cd026e23b809b016e130c12a80cc813704dc4118833032606444228857041a08943d14055809e03e4083805f014a04ec05f863b0bda022c41484770af2220417d888e809f02fc027805501ce190a02ac04f0132039c38d404f81be001c06480cb0df612c411982a90ade0484347403781da03ac1a080cb020e28ec00a8a590ec100d600a80f9006a23e45cc80c5005e24da01ac09b006a105c027843f000e03e401b87a713920694466403781f200d420b804f087e0854003809b017e00dc0a3803905a2006c17a80ab0212284c02a80c506e901562758054815703b41b880c5073100de0ca88cd02c201c4045803702e1026e01a8417009e10fc10a801501da055402f805b00360bd40838105043e0ae426b8471095d013e05d8107129900d629a8035000e085400a80ed0136105407f810501e6013c02e409b92561294586404f81da0dcc15c821f089e053c4754035800e03b40818381082a03fa00ac0350136036c0888015099a04b41fc834101d603b420b82f2802b036c088803501360fe4075834101da02fc3b084d9023228ec02780ab12920c5c01780b10c66005431b40db806a026c06d8a3f1291026e076813b0226040c06e8487119100d601a813b012b041c02340358136100c01a810501e100d604d83590682050c076810906f2025401a804f025502561a0814301360d64201809501f203a4266874b059e182410140e98682026c1ac810901da03d40cf81af03121d6c34f8255027d026e0888113068203b40744095868203b404a81070136011c074c13d01d20faa096c119025a105407a8afe812b0d040938111147e03b405f80eb01f2026c098812b028600bc1aa8317062a02520a7c0b31161012e025814b817e01820a1c00f020a027204dc0ed0072026c0f740f981f2050c02581b70e6d03e60a180f90296012c06581b70e05052e5ad856f024317144f4847d024103e607c80c908a60a343a083a507461a4451f868e8287032406580bf08a6050c31d86470c5618dc13b8b75022e15ba0a1c647074a) (ReplayFast.packedGroup 5 0x7600d80c30031006e08d8967023900560b487f2802300540448061000202fc004886702fa218c1218591020a23ec1148241002100660388a3900b1005600c80bf019600040ad83f900c2005445e800703aa04142ec40198032004e00488b8802319b40db87c6801f032c00087030e6e1a5c30180a8801b070c315400b80021aa2003c4170071001606586368003039c0658007000200140058591001a239c00f819b005217cc067400d8002001400580b9000e164400680b3126e24c4176846508de129c0ce81570966084c037800f002221ba005c00d001602cc49b84a30239003e0fc80dd043a0414097400b800a003c04e80290016000400380bf001a0b1c20180a100920392007c00d000a003c47384a701f5003e00680a280170014000800d001e015c0c989290015003e40581ab0fcd002e0028001000e02fc0ea800d032a065c0ad8105020e006c15b880a800b0004003800d000a05bc02e8193001a028c0b7400580b2001402380cf07ba0f4420e809f00060b2a002c05911721ddc05f80030162003a000c00d000e0004002800b002602fc02c859103aa011c5b282430006061c09c801d0f9a08cc03f84f1020a09043e0401d82be00740bc8854801702fc000800d000e001402c80530026011c010800b16ca090c067804500da000c026813307d6074425b401380b2105c21f800307f601f2002c001000e02fc0ea800d02de017402a8105002600940368023000a09040dd814505fa00d43b24023883201ac21f401380020174083816f0046106421f83f7129a0d8400981c08047000402e8105001a05bc02a8007017e07540028241037601d40b58099009e1edc12c87c0800b00040b780070045000600380bf03aa00cc01e8001000a027401482c700c6010402180a7007d0016473894b0cd210640134001817e001c02d89490cd200140008451082a106420980c902020434351879e80b702fc029809d00520b1c2018049814e013201ec033017e00ac01e403f81fa05f40c08852807b00cc01e809c806702fc0038591124200dc01f817f017e00dc01989210d56013418d80b9021202d41ee82ed03d500fe05f80371242001c2c888e70bd60624064803f00a6013418d8351021204ac05a8285096e012402f40538caa02643ba403f8b8e029c22882c68067171c0538033021100f60298668805700a401e4023882a029c21f4013816e0964261400d8026008c05f800d007e048c0158086807f02fc003800d007e05bc0ea80130046039c2bb82c907e60f541e88501020a041c0e3821f01a100fe0098023001a02fc02d8b99007e004c01180bf000e2344043812480b7)) (q (ReplayFast.packedGroup 4 0x3600080190e36006c00e8001017e02e413b802d0de600343e180e303aa1d240a480090096036423f401d80021cda00dc0050002038412f87368033000434b401780021cd2001c0cb00021c0c065868b0e0e000c37d8005017e02e405987590d8e045c00982ed0b6e1a7c00c81d50f861b9c0f0823d1646005c07081c908b6146425d83190c0a024c294836100ee025200cc0050172004c34f81170b6e0bb43ac86c7016628fc07c86fd01f601c44348983148600bc164845b0dae05341ea80e1050602ba001c70705f211640018868802b1d8c369400d8bfe293a002c0cb017e18dc0648001017e190c002863b054e0032008c011002900160648005017e18aa002c005022e15bc00c4005817e001200cc0bf1079005e05c85b8802b00544334013803205dc00b80010252007c009817e8033004c0bb80190b3a05dc0388017082e129c51a4017823a02cc0bb8017126e006c2dd809c803702fc0bb80170056016200bc0bf0236005c0ee805c802f02fc08d802f002e2b6c04e4017800204741fc84130879004e0bb801b003a004c09480e71241004e0bb801d0026006c3c1803b053e0144059807111be0fd400b81e501ee1fdc07c85b30a2a0084166831901060572010c5dd063a192a009c013003500760bb801d002219e200fc0bf006d) (q (ReplayFast.packedGroup 2 0xa000c00100620472001c0c9000a000a000c001000d0026000814a800b06dc00240038006005c000800d0012003c38d80130015003e0078004801b006400e800500020052004c019001a002414581170ade27ec0704009817e0004006801916461bcc3e1824703aa1b840048a3f01f213dc53b818f00e1) (ReplayFast.packedGroup 0 0x4400480010a0a))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok19235 : (runProg 6 (evenMask 217) (s19235,get4 s19235 0) p19235).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1.H1 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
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
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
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
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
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
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z283 := (m.upC 5 1 [4, 21, 37] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z299 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z302 := (m.upC 6 0 [7, 4, 14] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z330 := (m.upC 6 1 [7, 4, 38] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z342 := (m.upC 6 1 [4, 22, 38] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z345 := (m.upC 6 1 [2, 22, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z360 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z381 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z384 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z390 := (m.upC 7 1 [5, 3, 15] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z500 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z505 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z539 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z546 := (m.upC 10 1 [11, 2, 26] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z592 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z596 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z602 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z745 := (m.lowC 14 0 [15, 12, 10, 6, 30] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z755 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z758 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z808 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z809 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z810 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z820 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z821 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z822 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z827 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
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
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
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
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z968 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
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
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1025 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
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
  have Z1088 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1116 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1117 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1119 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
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
  have Z1146 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1169 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1170 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1172 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1186 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1190 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1191 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1197 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1200 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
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
  have Z1316 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1321 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1322 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1341 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1342 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1351 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1353 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1354 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1356 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1357 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1359 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1368 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1369 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1370 := (m.upC 26 0 [27, 10, 58] (by decide))
  have Z1374 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1375 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1376 := (m.upC 26 0 [24, 10, 58] (by decide))
  have Z1400 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1401 := (m.upC 26 1 [24, 18, 58] (by decide))
  have Z1403 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1404 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1406 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1407 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1408 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1409 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1410 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1411 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1412 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1414 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1415 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1417 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1418 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1420 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1422 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1424 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1426 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1428 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1431 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1437 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1466 := (m.pinC 28 0 (by decide))
  have Z1467 := (m.pinC 28 1 (by decide))
  have Z1468 := (m.upC 28 0 [29, 30] (by decide))
  have Z1474 := (m.upC 28 0 [30, 20] (by decide))
  have Z1477 := (m.upC 28 0 [24, 20] (by decide))
  have Z1483 := (m.lowC 28 0 [29, 30, 24, 20, 12, 60] (by decide))
  have Z1484 := (m.upC 28 1 [29, 30] (by decide))
  have Z1485 := (m.upC 28 1 [29, 24] (by decide))
  have Z1486 := (m.upC 28 1 [29, 20] (by decide))
  have Z1489 := (m.upC 28 1 [30, 24] (by decide))
  have Z1490 := (m.upC 28 1 [30, 20] (by decide))
  have Z1493 := (m.upC 28 1 [24, 20] (by decide))
  have Z1499 := (m.lowC 28 1 [29, 30, 24, 20, 12, 60] (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1502 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1505 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1531 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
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
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1593 := (m.upC 30 1 [28, 22, 14] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1648 := (m.upC 31 1 [29, 15, 63] (by decide))
  have Z1669 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1675 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1679 := (m.upC 32 0 [40, 48, 0] (by decide))
  have Z1695 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1701 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1705 := (m.upC 32 1 [40, 48, 0] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1810 := (m.upC 34 1 [38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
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
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1912 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1917 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1936 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1940 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1967 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z2015 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2021 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2023 := (m.upC 38 1 [46, 54, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2026 := (m.lowC 38 1 [39, 36, 34, 54, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2043 := (m.upC 39 0 [37, 35, 7] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2045 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2048 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2049 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2170 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2179 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2182 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2184 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2205 := (m.upC 42 0 [40, 58, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2231 := (m.upC 42 1 [40, 58, 10] (by decide))
  have Z2232 := (m.upC 42 1 [46, 34, 58] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2297 := (m.upC 44 0 [45, 46] (by decide))
  have Z2298 := (m.upC 44 0 [45, 40] (by decide))
  have Z2312 := (m.lowC 44 0 [45, 46, 40, 36, 60, 12] (by decide))
  have Z2313 := (m.upC 44 1 [45, 46] (by decide))
  have Z2314 := (m.upC 44 1 [45, 40] (by decide))
  have Z2315 := (m.upC 44 1 [45, 36] (by decide))
  have Z2318 := (m.upC 44 1 [46, 40] (by decide))
  have Z2319 := (m.upC 44 1 [46, 36] (by decide))
  have Z2322 := (m.upC 44 1 [40, 36] (by decide))
  have Z2328 := (m.lowC 44 1 [45, 46, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2331 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2337 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2357 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2360 := (m.upC 45 1 [44, 41, 37] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2386 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2410 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2419 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2423 := (m.upC 46 1 [44, 38, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2471 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2477 := (m.upC 47 1 [45, 63, 15] (by decide))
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
  have Z2519 := (m.upC 48 1 [56, 16] (by decide))
  have Z2521 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2523 := (m.upC 49 0 [48, 51, 53] (by decide))
  have Z2527 := (m.upC 49 0 [48, 53, 57] (by decide))
  have Z2529 := (m.upC 49 0 [48, 53, 17] (by decide))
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
  have Z2628 := (m.sepC 51 (by decide))
  have Z2648 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2659 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2661 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2663 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2665 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2667 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2669 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2672 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2675 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2676 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2677 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2678 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2679 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2680 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2713 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2714 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2719 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2720 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2742 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2743 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2751 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2752 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2763 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2764 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2770 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2772 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2773 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2776 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2779 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2781 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2782 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2784 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2785 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2786 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2796 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2802 := (m.upC 54 0 [52, 62, 22] (by decide))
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
  have Z2843 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2846 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2852 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2867 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2868 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2871 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2877 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2889 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2895 := (m.upC 56 0 [57, 58, 48] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2927 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2933 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2939 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2958 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2959 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2962 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2964 := (m.upC 57 0 [61, 49, 25] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2975 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2982 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z2986 := (m.upC 57 1 [59, 49, 41] (by decide))
  have Z2987 := (m.upC 57 1 [59, 49, 25] (by decide))
  have Z2988 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [49, 41, 25] (by decide))
  have Z2993 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z2994 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z2995 := (m.lowC 57 1 [56, 59, 61, 41, 25] (by decide))
  have Z2997 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3000 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3004 := (m.upC 58 0 [59, 62, 50] (by decide))
  have Z3005 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3006 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3009 := (m.upC 58 0 [59, 42, 26] (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3016 := (m.upC 58 0 [62, 50, 42] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3028 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3029 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3033 := (m.upC 58 1 [59, 50, 42] (by decide))
  have Z3034 := (m.upC 58 1 [59, 50, 26] (by decide))
  have Z3035 := (m.upC 58 1 [59, 42, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3045 := (m.upC 58 1 [50, 42, 26] (by decide))
  have Z3046 := (m.lowC 58 1 [59, 56, 62, 50, 42] (by decide))
  have Z3047 := (m.lowC 58 1 [59, 56, 62, 50, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3056 := (m.upC 59 0 [58, 57, 27] (by decide))
  have Z3061 := (m.upC 59 0 [58, 51, 27] (by decide))
  have Z3067 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3079 := (m.upC 59 1 [58, 57, 63] (by decide))
  have Z3080 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3083 := (m.upC 59 1 [58, 63, 51] (by decide))
  have Z3089 := (m.upC 59 1 [57, 63, 51] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3307 := (m.upC 63 1 [59, 55, 47] (by decide))
  have Z3308 := (m.upC 63 1 [59, 55, 31] (by decide))
  have Z3309 := (m.upC 63 1 [59, 47, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3464 := (m.bitC 14 3 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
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
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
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
  have Z3988 := (m.poolC true [7, 19] [32] 0 1 (by decide))
  have Z4122 := (m.poolC true [13, 14] [16] 1 0 (by decide))
  have Z4123 := (m.poolC true [13, 14] [32] 0 0 (by decide))
  have Z4126 := (m.poolC true [13, 19] [16] 1 0 (by decide))
  have Z4128 := (m.poolC true [13, 19] [32] 0 1 (by decide))
  have Z4130 := (m.poolC true [13, 21] [16] 1 0 (by decide))
  have Z4138 := (m.poolC true [13, 25] [16] 1 0 (by decide))
  have Z4142 := (m.poolC true [13, 26] [16] 1 0 (by decide))
  have Z4145 := (m.poolC true [13, 31] [16] 0 0 (by decide))
  have Z4146 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4147 := (m.poolC true [13, 31] [32] 0 0 (by decide))
  have Z4149 := (m.poolC true [13, 35] [16] 0 0 (by decide))
  have Z4151 := (m.poolC true [13, 35] [32] 0 0 (by decide))
  have Z4152 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4154 := (m.poolC true [13, 37] [16] 1 0 (by decide))
  have Z4155 := (m.poolC true [13, 37] [32] 0 0 (by decide))
  have Z4162 := (m.poolC true [13, 41] [16] 1 0 (by decide))
  have Z4163 := (m.poolC true [13, 41] [32] 0 0 (by decide))
  have Z4165 := (m.poolC true [13, 42] [16] 0 0 (by decide))
  have Z4166 := (m.poolC true [13, 42] [16] 1 0 (by decide))
  have Z4167 := (m.poolC true [13, 42] [32] 0 0 (by decide))
  have Z4170 := (m.poolC true [13, 47] [16] 1 0 (by decide))
  have Z4171 := (m.poolC true [13, 47] [32] 0 0 (by decide))
  have Z4172 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4173 := (m.poolC true [13, 55] [16] 0 0 (by decide))
  have Z4174 := (m.poolC true [13, 55] [16] 1 0 (by decide))
  have Z4175 := (m.poolC true [13, 55] [32] 0 0 (by decide))
  have Z4178 := (m.poolC true [13, 59] [16] 1 0 (by decide))
  have Z4179 := (m.poolC true [13, 59] [32] 0 0 (by decide))
  have Z4182 := (m.poolC true [13, 61] [16] 1 0 (by decide))
  have Z4183 := (m.poolC true [13, 61] [32] 0 0 (by decide))
  have Z4192 := (m.poolC true [14, 19] [32] 0 1 (by decide))
  have Z4208 := (m.poolC true [14, 26] [32] 0 1 (by decide))
  have Z4212 := (m.poolC true [14, 31] [32] 0 1 (by decide))
  have Z4236 := (m.poolC true [14, 47] [32] 0 1 (by decide))
  have Z4254 := (m.poolC true [19, 21] [16] 1 0 (by decide))
  have Z4258 := (m.poolC true [19, 22] [16] 1 0 (by decide))
  have Z4270 := (m.poolC true [19, 31] [16] 1 0 (by decide))
  have Z4276 := (m.poolC true [19, 35] [32] 0 1 (by decide))
  have Z4280 := (m.poolC true [19, 37] [32] 0 1 (by decide))
  have Z4306 := (m.poolC true [19, 61] [16] 1 0 (by decide))
  have Z4381 := (m.poolC true [22, 35] [16] 0 0 (by decide))
  have Z4605 := (m.poolC true [37, 55] [16] 0 0 (by decide))
  have Z4704 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [7, 13, 26] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [7, 13, 37] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [7, 13, 42] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 55] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [7, 13, 59] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 14, 19] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [7, 19, 25] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [7, 19, 26] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [7, 19, 37] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [7, 19, 59] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [7, 21, 26] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 21, 37] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [7, 22, 37] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [7, 25, 26] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 25, 41] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [7, 26, 59] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [7, 31, 37] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [7, 37, 55] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [13, 14, 19] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [13, 14, 22] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 14, 25] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 14, 26] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 14, 31] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [13, 14, 35] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 14, 37] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 14, 41] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 14, 42] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 14, 55] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 14, 59] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 14, 61] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [13, 22, 35] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [13, 22, 37] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [13, 22, 41] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [13, 22, 42] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z5124 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 26, 61] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [13, 42, 61] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [14, 19, 22] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [14, 19, 31] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 47] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [14, 19, 61] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 47] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [14, 26, 37] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 47] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [14, 35, 37] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [14, 37, 61] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [14, 41, 61] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [14, 47, 59] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [14, 47, 61] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [19, 26, 37] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [19, 31, 42] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [22, 35, 37] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [22, 37, 55] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [22, 42, 47] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [31, 42, 61] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [35, 37, 61] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [37, 55, 61] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z6465 := (m.poolC false [23, 43] [12] 0 0 (by decide))
  have Z6466 := (m.poolC false [23, 43] [12] 1 0 (by decide))
  have Z6468 := (m.poolC false [23, 43] [60] 0 1 (by decide))
  have Z6724 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 6, 23] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 23, 54] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 23, 57] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 43, 57] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 10, 43] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 33] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 43, 53] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 43, 58] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [6, 10, 23] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [6, 10, 43] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [6, 10, 58] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [6, 18, 23] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [6, 23, 43] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [6, 23, 51] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [6, 23, 58] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [6, 43, 57] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [9, 43, 57] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [10, 18, 23] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [10, 18, 43] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [10, 23, 58] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [10, 33, 43] [] 0 0 (by decide))
  have Z7363 := (m.poolC false [10, 34, 43] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [10, 43, 51] [] 0 0 (by decide))
  have Z7380 := (m.poolC false [10, 43, 57] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [10, 43, 58] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [17, 23, 57] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7549 := (m.poolC false [17, 43, 57] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [18, 23, 57] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 23, 58] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 43, 57] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [18, 43, 58] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [18, 51, 53] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [23, 43, 53] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [23, 43, 54] [] 0 0 (by decide))
  have Z7670 := (m.poolC false [23, 43, 57] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [23, 43, 58] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [23, 43, 63] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [23, 51, 53] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [23, 51, 54] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [23, 51, 57] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [23, 53, 54] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [33, 43, 53] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [33, 43, 54] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [33, 43, 57] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [33, 43, 58] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [34, 43, 57] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [43, 51, 53] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [43, 51, 57] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [43, 51, 58] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [43, 53, 57] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [43, 57, 58] [] 0 0 (by decide))
  intro h14 h24 h44 h63 h64 h76 h78 h80 h88 h92 h100 h103 h104 h108 h126 h127
  have u14 := negOk (f:=f) (i:=14) (fun eq => h14 ((cell (p:=z) (x:=13) (s:=0) (by decide) (by decide)).mp eq))
  have u24 := negOk (f:=f) (i:=24) (fun eq => h24 ((cell (p:=z) (x:=23) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u63 := posOk (f:=f) (i:=63) ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mpr h63)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u80 := posOk (f:=f) (i:=80) ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mpr h80)
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u92 := negOk (f:=f) (i:=92) (fun eq => h92 ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := posOk (f:=f) (i:=103) ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mpr h103)
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u126 := negOk (f:=f) (i:=126) (fun eq => h126 ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u12 := (R u76 Z565 76)
  have u16 := (R u80 Z777 80)
  have u29 := Z1466
  have u93 := Z1467
  have u39 := (R u103 Z1977 103)
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have u61 := (R u63 (R u45 (R u29 Z3121 29) 45) 63)
  have u13 := (R (R (R (R Z6465 u24 24) u44 44) u88 88) u108 108)
  have u77 := (R (R (R (R Z6466 u24 24) u44 44) u88 88) u108 108)
  have u125 := (R (R (R (R Z6468 u24 24) u44 44) u88 88) u108 108)
  have u28 := (R (R (R (R (R Z7636 u24 24) u44 44) u88 88) u92 92) u108 108)
  have u40 := (R (R (R (R (R Z7660 u24 24) u44 44) u88 88) u104 104) u108 108)
  have u128 := (R (R (R (R (R Z7672 u24 24) u44 44) u64 64) u88 88) u108 108)
  have good : Claims4 f s19235 := ⟨⟨⟨⟨⟨⟨(R u65 Z19 65),(R (R Z6925 u44 44) u108 108),(R u65 Z19 65),(R u65 Z19 65)⟩,(R u93 Z1293 93),(R u113 Z2555 113),(R (R Z4172 u14 14) u78 78)⟩,⟨⟨Z289,(R (R Z7751 u44 44) u108 108),Z289,Z289⟩,(R u93 Z1528 93),(R u63 Z2802 63),(R (R Z5057 u14 14) u78 78)⟩,⟨Z564,Z1956,(R Z3046 u127 127),(R (R Z5143 u14 14) u78 78)⟩,⟨(R u28 Z998 28),(R Z2239 u108 108),Z3710,Z5426⟩⟩,⟨⟨⟨(R u1 Z41 1),(R (R Z7155 u44 44) u108 108),(R u1 Z41 1),(R u1 Z41 1)⟩,(R Z1359 u92 92),(R u113 Z2615 113),Z4280⟩,⟨(R u103 Z336 103),(R u93 Z1591 93),Z2867,(R (R (R Z5078 u14 14) u78 78) u100 100)⟩,⟨(R u80 (R u76 Z820 76) 80),(R (R u103 Z2024 103) u104 104),(R (R u63 (R Z3232 u61 61) 63) u64 64),(R (R Z5173 u14 14) u78 78)⟩,⟨Z1042,(R u45 Z2332 45),Z3810,(R Z5579 u126 126)⟩⟩,⟨⟨⟨(R u65 Z116 65),(R (R Z7524 u44 44) u108 108),(R u65 Z116 65),(R u65 Z116 65)⟩,(R Z1410 u92 92),(R Z2679 u100 100),(R (R Z4763 u14 14) u78 78)⟩,⟨(R (R Z402 u88 88) u104 104),Z1756,Z2959,(R (R Z5098 u14 14) u78 78)⟩,⟨Z920,(R u109 Z2110 109),Z3339,(R Z5206 u126 126)⟩,⟨Z1131,(R u109 (R u103 Z2419 103) 109),Z3878,Z5677⟩⟩,⟨⟨⟨(R u76 Z184 76),(R (R Z7646 u24 24) u88 88),(R u76 Z184 76),(R u76 Z184 76)⟩,(R u29 Z1477 29),Z2754,Z4822⟩,⟨(R Z510 u78 78),Z1828,Z2999,(R (R Z5123 u14 14) u78 78)⟩,⟨Z968,(R Z2186 u108 108),Z3542,Z5349⟩,⟨Z1190,(R u113 Z2514 113),(R (R Z4142 u14 14) u78 78),(R Z5812 u126 126)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R (R Z6994 u44 44) u108 108),(R u65 Z23 65),(R u65 Z23 65)⟩,(R u28 Z1309 28),Z2574,(R (R Z4178 u14 14) u78 78)⟩,⟨⟨Z296,(R (R Z7818 u44 44) u108 108),Z296,Z296⟩,(R u29 Z1555 29),Z2817,(R (R Z5061 u14 14) u78 78)⟩,⟨(R (R (R u76 Z615 76) u92 92) u108 108),Z1969,(R u28 Z3061 28),(R (R (R Z5148 u14 14) u78 78) u100 100)⟩,⟨Z1005,(R u45 Z2298 45),Z3741,Z5449⟩⟩,⟨⟨⟨(R u65 Z65 65),(R (R (R (R Z7336 u24 24) u44 44) u88 88) u108 108),(R u65 Z65 65),(R u65 Z65 65)⟩,(R u28 Z1370 28),Z2648,(R Z4704 u126 126)⟩,⟨(R u103 Z345 103),(R (R (R Z1630 u16 16) u24 24) u64 64),(R (R Z2889 u88 88) u104 104),(R (R Z5084 u14 14) u78 78)⟩,⟨(R u49 (R u1 Z840 1) 49),(R (R u103 Z2028 103) u104 104),(R u63 (R Z3237 u61 61) 63),(R (R Z5178 u14 14) u78 78)⟩,⟨(R u93 Z1077 93),(R u109 Z2357 109),Z3823,Z5603⟩⟩,⟨⟨⟨(R u65 Z126 65),(R (R (R (R Z7571 u24 24) u44 44) u88 88) u108 108),(R u65 Z126 65),(R u65 Z126 65)⟩,(R u28 Z1415 28),(R u113 Z2713 113),Z4768⟩,⟨(R u65 Z441 65),(R Z1762 u100 100),Z2975,(R (R (R Z5105 u14 14) u78 78) u100 100)⟩,⟨Z924,(R u109 Z2122 109),Z3462,Z5253⟩,⟨(R Z1142 u88 88),(R (R (R Z2458 u16 16) u44 44) u64 64),Z3882,(R Z5708 u100 100)⟩⟩,⟨⟨⟨(R u65 Z226 65),(R (R (R (R Z7668 u24 24) u44 44) u88 88) u108 108),(R u65 Z226 65),(R u65 Z226 65)⟩,(R u93 Z1486 93),Z2770,(R Z4836 u126 126)⟩,⟨(R u76 Z541 76),(R u40 Z1837 40),(R u63 Z3006 63),(R (R (R Z5128 u14 14) u78 78) u100 100)⟩,⟨Z979,Z2209,Z3589,Z5360⟩,⟨(R Z1196 u88 88),(R u113 Z2519 113),(R (R (R Z4149 u14 14) u78 78) u100 100),(R (R Z6736 u24 24) u88 88)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),(R (R Z7020 u44 44) u108 108),(R u65 Z27 65),(R u65 Z27 65)⟩,Z1341,(R u49 Z2591 49),Z4192⟩,⟨⟨Z300,(R (R Z7830 u44 44) u108 108),Z300,Z300⟩,(R u29 Z1565 29),(R u103 Z2829 103),(R (R Z5066 u14 14) u78 78)⟩,⟨(R (R Z748 u13 13) u16 16),(R Z1974 u104 104),Z3080,(R (R (R Z5153 u14 14) u78 78) u100 100)⟩,⟨Z1025,(R u109 Z2315 109),Z3762,(R Z5501 u126 126)⟩⟩,⟨⟨⟨(R u65 Z69 65),(R (R Z7377 u44 44) u108 108),(R u65 Z69 65),(R u65 Z69 65)⟩,Z1400,Z2665,(R (R Z4754 u14 14) u78 78)⟩,⟨Z354,(R u49 (R u1 Z1675 1) 49),(R u113 Z2928 113),(R (R Z5089 u14 14) u78 78)⟩,⟨(R u113 (R u65 Z866 65) 113),(R u40 Z2043 40),(R u128 Z3310 128),(R (R Z5184 u14 14) u78 78)⟩,⟨Z1091,(R u45 Z2383 45),Z3861,(R Z5613 u100 100)⟩⟩,⟨⟨⟨(R u65 Z130 65),(R (R Z7590 u44 44) u108 108),(R u65 Z130 65),(R u65 Z130 65)⟩,(R u28 Z1422 28),(R Z2731 u125 125),(R Z4789 u100 100)⟩,⟨(R Z455 u77 77),(R u103 Z1809 103),Z2987,(R (R Z5110 u14 14) u78 78)⟩,⟨Z931,Z2170,Z3489,Z5304⟩,⟨Z1146,(R u113 Z2506 113),Z3886,(R Z5736 u126 126)⟩⟩,⟨⟨⟨(R Z244 u77 77),(R (R Z7673 u24 24) u88 88),(R Z244 u77 77),(R Z244 u77 77)⟩,(R (R u93 (R Z1499 u77 77) 93) u125 125),Z2779,Z4852⟩,⟨(R u76 Z546 76),(R u109 Z1906 109),(R u63 Z3018 63),(R (R Z5133 u14 14) u78 78)⟩,⟨Z985,Z2230,Z3615,(R Z5378 u100 100)⟩,⟨Z1200,(R u49 Z2529 49),(R (R Z4155 u14 14) u78 78),(R (R Z6820 u24 24) u88 88)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),(R (R Z7095 u24 24) u88 88),(R u65 Z31 65),(R u65 Z31 65)⟩,(R Z1354 u92 92),(R u113 Z2605 113),Z4254⟩,⟨(R u103 Z330 103),(R u63 (R u29 Z1569 29) 63),Z2841,(R (R Z5070 u14 14) u78 78)⟩,⟨(R Z776 u77 77),(R u103 Z2019 103),(R (R Z3180 u61 61) u64 64),(R (R Z5160 u14 14) u78 78)⟩,⟨(R Z1038 u88 88),(R (R u109 (R Z2328 u77 77) 109) u125 125),Z3767,(R Z5542 u100 100)⟩⟩,⟨⟨⟨(R u1 Z91 1),Z7496,(R u1 Z91 1),(R u1 Z91 1)⟩,Z1406,(R Z2675 u100 100),(R (R (R Z4758 u14 14) u78 78) u100 100)⟩,⟨Z380,(R u113 (R u65 Z1701 65) 113),(R Z2942 u125 125),(R (R Z5093 u14 14) u78 78)⟩,⟨Z883,(R u40 Z2048 40),(R u128 (R (R Z3314 u126 126) u127 127) 128),(R (R (R Z5190 u14 14) u78 78) u126 126)⟩,⟨(R Z1117 u24 24),(R u45 Z2395 45),Z3874,Z5658⟩⟩,⟨⟨⟨(R u76 Z172 76),(R (R Z7616 u44 44) u108 108),(R u76 Z172 76),(R u76 Z172 76)⟩,(R u28 Z1431 28),Z2748,(R Z4803 u100 100)⟩,⟨(R u76 Z499 76),Z1821,(R Z2994 u126 126),(R (R (R Z5117 u14 14) u78 78) u100 100)⟩,⟨Z936,Z2182,Z3528,Z5335⟩,⟨(R Z1169 u24 24),(R u113 Z2510 113),(R (R Z4126 u14 14) u78 78),(R Z5757 u100 100)⟩⟩,⟨⟨⟨Z277,(R (R Z7734 u44 44) u108 108),Z277,Z277⟩,(R u29 Z1505 29),(R Z2785 u126 126),(R Z4859 u100 100)⟩,⟨Z554,Z1924,Z3034,(R (R (R Z5138 u14 14) u78 78) u100 100)⟩,⟨(R u28 Z991 28),Z2235,Z3642,Z5403⟩,⟨(R u93 Z1281 93),(R u113 Z2551 113),(R (R Z4166 u14 14) u78 78),(R (R Z6826 u24 24) u88 88)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z20 65),Z6949,(R u65 Z20 65),(R u65 Z20 65)⟩,(R u93 Z1299 93),(R u113 Z2556 113),(R (R Z4173 u14 14) u78 78)⟩,⟨⟨Z292,(R (R Z7752 u44 44) u108 108),Z292,Z292⟩,(R u93 Z1531 93),(R u63 Z2805 63),(R (R Z5058 u14 14) u78 78)⟩,⟨(R u80 (R u76 Z592 76) 80),Z1957,(R Z3047 u127 127),(R (R Z5144 u14 14) u78 78)⟩,⟨Z999,(R Z2240 u108 108),Z3719,Z5432⟩⟩,⟨⟨⟨(R u65 Z62 65),(R (R Z7275 u44 44) u108 108),(R u65 Z62 65),(R u65 Z62 65)⟩,Z1360,(R u113 Z2616 113),(R Z4306 u126 126)⟩,⟨(R u103 Z341 103),(R u93 Z1593 93),(R u128 Z2868 128),(R (R Z5079 u14 14) u78 78)⟩,⟨(R u80 (R u76 Z821 76) 80),(R (R u103 Z2025 103) u104 104),(R (R u63 (R Z3233 u61 61) 63) u64 64),(R (R Z5174 u14 14) u78 78)⟩,⟨(R u29 Z1044 29),(R u45 Z2335 45),Z3813,Z5589⟩⟩,⟨⟨⟨(R u65 Z117 65),(R (R Z7546 u44 44) u108 108),(R u65 Z117 65),(R u65 Z117 65)⟩,(R Z1411 u92 92),(R Z2680 u100 100),(R (R Z4764 u14 14) u78 78)⟩,⟨(R u1 Z420 1),(R Z1759 u100 100),Z2962,(R (R Z5099 u14 14) u78 78)⟩,⟨Z921,(R u109 Z2115 109),Z3351,Z5217⟩,⟨Z1138,(R u109 Z2421 109),Z3879,Z5698⟩⟩,⟨⟨⟨(R Z190 u100 100),(R (R (R (R Z7653 u24 24) u44 44) u88 88) u108 108),(R Z190 u100 100),(R Z190 u100 100)⟩,(R (R u29 (R Z1483 u13 13) 29) u61 61),Z2757,Z4826⟩,⟨Z512,(R u40 Z1830 40),(R u63 Z3000 63),(R (R Z5124 u14 14) u78 78)⟩,⟨Z969,(R Z2188 u108 108),Z3559,Z5352⟩,⟨Z1191,(R u113 Z2515 113),(R (R Z4145 u14 14) u78 78),(R Z5855 u126 126)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R (R Z7002 u44 44) u108 108),(R u65 Z24 65),(R u65 Z24 65)⟩,Z1316,(R u49 Z2586 49),(R (R Z4179 u14 14) u78 78)⟩,⟨⟨(R Z297 u78 78),(R (R Z7820 u44 44) u108 108),(R Z297 u78 78),(R Z297 u78 78)⟩,(R u29 Z1556 29),(R u103 Z2819 103),(R (R Z5062 u14 14) u78 78)⟩,⟨Z724,(R Z1971 u104 104),(R u28 Z3067 28),(R (R (R Z5150 u14 14) u78 78) u100 100)⟩,⟨(R u28 Z1009 28),(R (R u45 (R Z2312 u13 13) 45) u61 61),Z3756,Z5458⟩⟩,⟨⟨⟨(R u65 Z66 65),(R (R Z7341 u24 24) u88 88),(R u65 Z66 65),(R u65 Z66 65)⟩,Z1374,Z2659,(R (R Z4751 u14 14) u78 78)⟩,⟨(R u103 Z346 103),(R u128 (R u80 Z1642 80) 128),(R u49 Z2895 49),(R (R Z5085 u14 14) u78 78)⟩,⟨(R u49 (R u1 Z846 1) 49),(R u103 Z2029 103),(R u128 Z3307 128),(R (R Z5180 u14 14) u78 78)⟩,⟨(R u93 Z1082 93),(R u109 Z2360 109),Z3830,Z5605⟩⟩,⟨⟨⟨(R u65 Z127 65),(R (R Z7572 u24 24) u88 88),(R u65 Z127 65),(R u65 Z127 65)⟩,(R u28 Z1417 28),(R u113 Z2714 113),Z4786⟩,⟨(R u65 Z446 65),Z1763,Z2976,(R (R Z5106 u14 14) u78 78)⟩,⟨Z926,(R u109 Z2128 109),Z3463,(R Z5268 u100 100)⟩,⟨(R Z1143 u88 88),(R u128 (R u80 Z2471 80) 128),Z3883,Z5721⟩⟩,⟨⟨⟨(R u65 Z227 65),(R (R (R (R Z7669 u24 24) u44 44) u88 88) u108 108),(R u65 Z227 65),(R u65 Z227 65)⟩,(R u93 Z1489 93),Z2772,Z4838⟩,⟨(R u76 Z542 76),(R Z1894 u39 39),Z3009,(R (R Z5129 u14 14) u78 78)⟩,⟨Z980,(R Z2210 u44 44),Z3591,Z5367⟩,⟨(R Z1197 u88 88),(R u113 Z2521 113),(R (R (R Z4151 u14 14) u78 78) u100 100),(R (R Z6794 u24 24) u88 88)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),(R (R Z7056 u24 24) u88 88),(R u65 Z28 65),(R u65 Z28 65)⟩,Z1342,(R u113 Z2602 113),Z4208⟩,⟨Z302,(R u63 (R u29 Z1566 29) 63),(R u103 Z2832 103),(R (R Z5067 u14 14) u78 78)⟩,⟨(R Z750 u13 13),(R Z1976 u104 104),(R u128 Z3083 128),(R (R (R Z5154 u14 14) u78 78) u100 100)⟩,⟨Z1031,(R u109 Z2318 109),Z3763,Z5516⟩⟩,⟨⟨⟨(R u65 Z70 65),(R (R Z7380 u44 44) u108 108),(R u65 Z70 65),(R u65 Z70 65)⟩,Z1401,Z2667,(R (R Z4755 u14 14) u78 78)⟩,⟨(R u40 Z360 40),(R u49 (R u1 Z1678 1) 49),(R u113 Z2933 113),(R (R Z5090 u14 14) u78 78)⟩,⟨(R u113 (R u65 Z872 65) 113),(R u40 Z2044 40),(R u128 (R (R Z3311 u126 126) u127 127) 128),(R (R (R Z5185 u14 14) u78 78) u126 126)⟩,⟨Z1095,(R u63 (R u45 Z2385 45) 63),Z3866,Z5621⟩⟩,⟨⟨⟨Z139,(R (R Z7598 u44 44) u108 108),Z139,Z139⟩,(R u28 Z1424 28),Z2734,Z4790⟩,⟨(R u76 Z488 76),(R u103 Z1810 103),Z2988,(R (R Z5111 u14 14) u78 78)⟩,⟨Z932,Z2171,Z3491,(R Z5305 u126 126)⟩,⟨(R Z1147 u88 88),(R u113 Z2507 113),Z3988,Z5739⟩⟩,⟨⟨⟨Z247,(R (R Z7674 u24 24) u88 88),Z247,Z247⟩,(R u29 Z1501 29),(R Z2781 u126 126),Z4855⟩,⟨(R u76 Z547 76),(R u109 (R u103 Z1911 103) 109),Z3028,(R (R Z5134 u14 14) u78 78)⟩,⟨Z986,Z2231,Z3617,(R (R Z5380 u100 100) u126 126)⟩,⟨Z1254,(R u49 Z2531 49),(R (R Z4162 u14 14) u78 78),(R (R (R (R Z6822 u24 24) u44 44) u88 88) u108 108)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z34 65),(R (R (R (R Z7111 u24 24) u44 44) u88 88) u108 108),(R u65 Z34 65),(R u65 Z34 65)⟩,(R Z1355 u92 92),(R u113 Z2612 113),Z4258⟩,⟨Z332,(R u93 Z1580 93),(R u40 Z2843 40),(R (R (R Z5071 u14 14) u78 78) u126 126)⟩,⟨(R u80 (R u76 Z808 76) 80),(R u103 Z2021 103),(R (R Z3181 u61 61) u64 64),(R (R Z5161 u14 14) u78 78)⟩,⟨(R Z1039 u92 92),Z2329,Z3769,Z5555⟩⟩,⟨⟨⟨(R u1 Z92 1),(R (R (R (R Z7505 u24 24) u44 44) u88 88) u108 108),(R u1 Z92 1),(R u1 Z92 1)⟩,(R Z1407 u92 92),Z2676,(R (R Z4759 u14 14) u78 78)⟩,⟨(R u80 Z381 80),(R u113 (R u65 Z1704 65) 113),Z2946,(R (R Z5095 u14 14) u78 78)⟩,⟨Z894,(R u40 Z2049 40),Z3318,Z5194⟩,⟨(R Z1119 u24 24),(R u63 (R u45 Z2398 45) 63),Z3875,Z5659⟩⟩,⟨⟨⟨(R u76 Z175 76),Z7618,(R u76 Z175 76),(R u76 Z175 76)⟩,(R u28 (R Z1437 u12 12) 28),Z2749,Z4804⟩,⟨(R u76 Z500 76),Z1822,(R Z2995 u126 126),(R (R Z5120 u14 14) u78 78)⟩,⟨Z941,(R Z2183 u108 108),Z3531,Z5340⟩,⟨(R Z1170 u24 24),(R u113 Z2511 113),(R (R Z4128 u14 14) u78 78),(R Z5758 u100 100)⟩⟩,⟨⟨⟨Z283,(R (R Z7748 u44 44) u108 108),Z283,Z283⟩,(R u29 Z1507 29),(R Z2786 u126 126),(R Z4864 u100 100)⟩,⟨Z555,(R u40 Z1936 40),Z3035,(R (R Z5139 u14 14) u78 78)⟩,⟨Z992,(R Z2236 u108 108),Z3649,Z5408⟩,⟨(R u93 Z1286 93),(R u113 Z2552 113),(R (R Z4167 u14 14) u78 78),(R (R Z6841 u44 44) u108 108)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z21 65),Z6961,(R u65 Z21 65),(R u65 Z21 65)⟩,Z1304,(R u113 Z2557 113),(R (R Z4174 u14 14) u78 78)⟩,⟨⟨(R Z294 u78 78),(R (R Z7776 u44 44) u108 108),(R Z294 u78 78),(R Z294 u78 78)⟩,(R (R Z1552 u78 78) u126 126),(R Z2810 u39 39),(R (R Z5059 u14 14) u78 78)⟩,⟨(R u80 (R u76 Z596 76) 80),Z1967,Z3052,(R (R Z5145 u14 14) u78 78)⟩,⟨(R u28 Z1003 28),Z2241,Z3722,(R Z5441 u126 126)⟩⟩,⟨⟨⟨(R u65 Z63 65),(R (R Z7320 u24 24) u88 88),(R u65 Z63 65),(R u65 Z63 65)⟩,(R u28 Z1368 28),(R u113 Z2617 113),(R Z4381 u100 100)⟩,⟨(R u103 Z342 103),(R Z1604 u127 127),(R u128 Z2871 128),(R (R Z5081 u14 14) u78 78)⟩,⟨(R u80 (R u76 Z822 76) 80),(R (R u103 Z2026 103) u104 104),(R (R u63 (R Z3234 u61 61) 63) u64 64),(R (R Z5175 u14 14) u78 78)⟩,⟨(R u93 Z1070 93),(R u45 Z2337 45),Z3820,Z5593⟩⟩,⟨⟨⟨(R u65 Z118 65),(R (R Z7549 u44 44) u108 108),(R u65 Z118 65),(R u65 Z118 65)⟩,Z1412,(R u49 Z2682 49),(R (R Z4765 u14 14) u78 78)⟩,⟨(R u65 Z434 65),(R Z1760 u100 100),Z2964,(R (R (R Z5100 u14 14) u78 78) u126 126)⟩,⟨Z922,(R u109 Z2116 109),Z3395,Z5230⟩,⟨Z1139,(R u109 (R u103 Z2423 103) 109),Z3880,(R Z5700 u126 126)⟩⟩,⟨⟨⟨(R u1 Z207 1),(R (R Z7654 u24 24) u88 88),(R u1 Z207 1),(R u1 Z207 1)⟩,(R u93 Z1484 93),Z2763,Z4827⟩,⟨Z531,(R u40 Z1831 40),(R u63 Z3004 63),(R (R (R Z5125 u14 14) u78 78) u126 126)⟩,⟨Z970,Z2189,Z3581,Z5354⟩,⟨Z1193,(R u113 Z2516 113),(R (R Z4146 u14 14) u78 78),(R Z5866 u126 126)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R (R Z7016 u44 44) u108 108),(R u65 Z25 65),(R u65 Z25 65)⟩,(R u28 Z1321 28),(R u49 Z2587 49),(R (R (R Z4182 u14 14) u78 78) u126 126)⟩,⟨⟨(R Z298 u78 78),(R (R Z7821 u44 44) u108 108),(R Z298 u78 78),(R Z298 u78 78)⟩,(R u63 (R u29 Z1557 29) 63),Z2820,(R (R (R Z5063 u14 14) u78 78) u100 100)⟩,⟨(R (R Z745 u13 13) u16 16),(R Z1972 u104 104),(R (R Z3073 u44 44) u64 64),(R (R (R Z5151 u14 14) u78 78) u100 100)⟩,⟨Z1018,(R u109 Z2313 109),Z3758,Z5461⟩⟩,⟨⟨⟨(R u65 Z67 65),(R (R Z7355 u44 44) u108 108),(R u65 Z67 65),(R u65 Z67 65)⟩,Z1375,Z2661,(R (R Z4752 u14 14) u78 78)⟩,⟨Z347,(R u128 (R u80 Z1648 80) 128),(R u113 Z2921 113),(R (R (R Z5086 u14 14) u78 78) u126 126)⟩,⟨(R u49 (R u1 Z849 1) 49),(R u40 Z2041 40),(R u128 Z3308 128),(R (R (R Z5181 u14 14) u78 78) u126 126)⟩,⟨(R u93 Z1083 93),(R (R Z2381 u78 78) u126 126),Z3854,(R Z5606 u126 126)⟩⟩,⟨⟨⟨(R u65 Z128 65),(R (R Z7575 u24 24) u88 88),(R u65 Z128 65),(R u65 Z128 65)⟩,(R u28 Z1418 28),(R u113 Z2719 113),Z4787⟩,⟨(R u65 Z447 65),(R Z1788 u39 39),Z2982,(R (R Z5108 u14 14) u78 78)⟩,⟨Z927,Z2133,Z3464,(R Z5283 u126 126)⟩,⟨(R Z1144 u88 88),(R u128 (R u80 Z2477 80) 128),Z3884,Z5722⟩⟩,⟨⟨⟨(R u65 Z232 65),(R (R (R (R Z7670 u24 24) u44 44) u88 88) u108 108),(R u65 Z232 65),(R u65 Z232 65)⟩,(R u93 Z1490 93),Z2773,Z4846⟩,⟨(R u76 Z544 76),(R u109 (R u103 Z1899 103) 109),(R u63 Z3011 63),(R (R Z5131 u14 14) u78 78)⟩,⟨Z983,(R Z2212 u44 44),Z3595,Z5368⟩,⟨(R Z1198 u88 88),(R u49 Z2523 49),(R (R (R Z4152 u14 14) u78 78) u100 100),(R (R Z6806 u24 24) u88 88)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),(R (R Z7061 u44 44) u108 108),(R u65 Z29 65),(R u65 Z29 65)⟩,Z1351,(R u113 Z2603 113),Z4212⟩,⟨Z308,(R u29 Z1567 29),(R Z2835 u127 127),(R (R Z5068 u14 14) u78 78)⟩,⟨(R u80 Z755 80),(R u103 Z2015 103),(R u128 Z3089 128),(R (R (R (R Z5155 u14 14) u78 78) u100 100) u126 126)⟩,⟨(R (R Z1036 u88 88) u92 92),(R u109 Z2319 109),Z3764,Z5521⟩⟩,⟨⟨⟨(R u65 Z71 65),(R (R Z7381 u44 44) u108 108),(R u65 Z71 65),(R u65 Z71 65)⟩,Z1403,Z2669,(R (R Z4756 u14 14) u78 78)⟩,⟨(R u40 Z366 40),(R u49 (R u1 Z1679 1) 49),(R u113 Z2934 113),(R (R Z5091 u14 14) u78 78)⟩,⟨(R u113 (R u65 Z875 65) 113),(R u40 Z2045 40),(R u128 (R (R Z3312 u126 126) u127 127) 128),(R (R Z5187 u14 14) u78 78)⟩,⟨Z1114,(R u45 Z2386 45),Z3868,(R Z5645 u126 126)⟩⟩,⟨⟨⟨Z141,(R (R Z7612 u44 44) u108 108),Z141,Z141⟩,(R u28 Z1426 28),Z2742,Z4796⟩,⟨(R u76 Z489 76),(R Z1815 u100 100),Z2992,(R (R (R Z5113 u14 14) u78 78) u126 126)⟩,⟨Z933,Z2179,Z3498,Z5322⟩,⟨Z1148,(R u113 Z2508 113),(R (R Z4122 u14 14) u78 78),(R Z5741 u126 126)⟩⟩,⟨⟨⟨Z263,(R (R Z7675 u24 24) u88 88),Z263,Z263⟩,(R u29 Z1502 29),(R Z2782 u126 126),Z4856⟩,⟨(R u76 Z548 76),(R u109 (R u103 Z1912 103) 109),Z3029,(R (R Z5135 u14 14) u78 78)⟩,⟨Z988,Z2232,Z3618,Z5387⟩,⟨(R u29 Z1255 29),(R u113 Z2549 113),(R (R Z4163 u14 14) u78 78),(R (R Z6823 u24 24) u88 88)⟩⟩⟩,⟨⟨⟨⟨Z35,(R (R Z7112 u24 24) u88 88),Z35,Z35⟩,(R Z1356 u92 92),(R u113 Z2613 113),Z4270⟩,⟨(R u103 Z333 103),(R u93 Z1581 93),(R u40 Z2846 40),(R (R Z5073 u14 14) u78 78)⟩,⟨(R u80 (R u76 Z809 76) 80),(R u103 Z2022 103),(R (R Z3182 u61 61) u64 64),(R (R Z5162 u14 14) u78 78)⟩,⟨(R (R Z1040 u88 88) u92 92),(R u45 Z2330 45),Z3771,Z5572⟩⟩,⟨⟨⟨(R u1 Z104 1),(R (R Z7506 u24 24) u88 88),(R u1 Z104 1),(R u1 Z104 1)⟩,(R Z1408 u92 92),(R Z2677 u100 100),(R (R Z4761 u14 14) u78 78)⟩,⟨(R u80 Z384 80),(R u113 (R u65 Z1705 65) 113),Z2953,(R (R Z5096 u14 14) u78 78)⟩,⟨Z906,(R u40 Z2050 40),Z3331,Z5197⟩,⟨Z1127,(R u109 Z2409 109),Z3876,(R Z5661 u126 126)⟩⟩,⟨⟨⟨(R u76 Z178 76),(R (R Z7643 u24 24) u88 88),(R u76 Z178 76),(R u76 Z178 76)⟩,(R u29 Z1468 29),Z2751,(R Z4811 u126 126)⟩,⟨(R u76 Z501 76),(R u40 Z1824 40),(R Z2997 u126 126),(R (R Z5121 u14 14) u78 78)⟩,⟨Z960,(R Z2184 u108 108),Z3536,Z5341⟩,⟨(R Z1172 u24 24),(R u113 Z2512 113),(R (R Z4130 u14 14) u78 78),(R (R Z5759 u100 100) u126 126)⟩⟩,⟨⟨⟨Z285,(R (R Z7749 u44 44) u108 108),Z285,Z285⟩,(R u29 Z1509 29),Z2787,Z4872⟩,⟨Z557,(R u40 Z1937 40),Z3041,(R (R Z5141 u14 14) u78 78)⟩,⟨Z993,(R Z2237 u108 108),Z3665,Z5409⟩,⟨(R u93 Z1287 93),(R u113 Z2553 113),(R (R Z4170 u14 14) u78 78),(R (R Z6863 u44 44) u108 108)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z22 65),(R (R (R (R Z6975 u24 24) u44 44) u88 88) u108 108),(R u65 Z22 65),(R u65 Z22 65)⟩,Z1307,(R u113 Z2558 113),(R (R Z4175 u14 14) u78 78)⟩,⟨⟨(R Z295 u78 78),(R (R Z7779 u44 44) u108 108),(R Z295 u78 78),(R Z295 u78 78)⟩,(R u29 Z1554 29),(R u103 Z2816 103),(R (R Z5060 u14 14) u78 78)⟩,⟨(R u80 (R u76 Z602 76) 80),Z1968,(R u28 Z3056 28),(R (R (R Z5146 u14 14) u78 78) u126 126)⟩,⟨(R u28 Z1004 28),(R u45 Z2297 45),Z3735,Z5443⟩⟩,⟨⟨⟨(R u65 Z64 65),(R (R Z7325 u44 44) u108 108),(R u65 Z64 65),(R u65 Z64 65)⟩,(R u28 Z1369 28),Z2628,Z4605⟩,⟨(R u103 Z344 103),Z1606,(R u128 Z2877 128),(R (R Z5083 u14 14) u78 78)⟩,⟨(R u80 (R Z827 u78 78) 80),(R (R u103 Z2027 103) u104 104),(R (R u63 (R Z3235 u61 61) 63) u64 64),(R (R (R Z5176 u14 14) u78 78) u126 126)⟩,⟨(R u93 Z1076 93),(R u109 Z2356 109),Z3821,Z5601⟩⟩,⟨⟨⟨(R u65 Z125 65),Z7552,(R u65 Z125 65),(R u65 Z125 65)⟩,(R u28 Z1414 28),(R u113 Z2708 113),(R (R (R Z4766 u14 14) u78 78) u126 126)⟩,⟨(R u65 Z440 65),(R Z1761 u100 100),Z2965,(R (R Z5104 u14 14) u78 78)⟩,⟨Z923,(R u109 Z2121 109),Z3460,Z5249⟩,⟨Z1140,Z2435,Z3881,Z5702⟩⟩,⟨⟨⟨(R u65 Z221 65),(R (R (R (R Z7667 u24 24) u44 44) u88 88) u108 108),(R u65 Z221 65),(R u65 Z221 65)⟩,(R u93 Z1485 93),Z2764,Z4831⟩,⟨(R u76 Z539 76),Z1834,(R u63 Z3005 63),(R (R Z5127 u14 14) u78 78)⟩,⟨Z971,Z2205,Z3582,Z5358⟩,⟨(R Z1195 u88 88),(R u113 Z2517 113),(R (R Z4147 u14 14) u78 78),(R (R Z6724 u44 44) u108 108)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R (R Z7017 u44 44) u108 108),(R u65 Z26 65),(R u65 Z26 65)⟩,(R u28 Z1322 28),(R u49 Z2590 49),(R (R (R Z4183 u14 14) u78 78) u126 126)⟩,⟨⟨(R Z299 u78 78),(R (R Z7824 u44 44) u108 108),(R Z299 u78 78),(R Z299 u78 78)⟩,(R u29 Z1564 29),(R u103 Z2823 103),(R (R Z5064 u14 14) u78 78)⟩,⟨(R (R Z747 u13 13) u16 16),(R Z1973 u104 104),(R u128 Z3079 128),(R (R (R Z5152 u14 14) u78 78) u100 100)⟩,⟨Z1019,(R u109 Z2314 109),Z3759,Z5500⟩⟩,⟨⟨⟨(R u65 Z68 65),(R (R Z7363 u44 44) u108 108),(R u65 Z68 65),(R u65 Z68 65)⟩,Z1376,Z2663,(R (R Z4753 u14 14) u78 78)⟩,⟨Z353,(R u49 (R u1 Z1669 1) 49),(R u113 Z2927 113),(R (R Z5088 u14 14) u78 78)⟩,⟨(R u49 (R u1 Z850 1) 49),(R u40 Z2042 40),(R u128 Z3309 128),(R (R Z5183 u14 14) u78 78)⟩,⟨(R u93 Z1088 93),Z2382,Z3860,(R Z5608 u100 100)⟩⟩,⟨⟨⟨(R u65 Z129 65),(R (R Z7576 u24 24) u88 88),(R u65 Z129 65),(R u65 Z129 65)⟩,(R u28 Z1420 28),(R u113 Z2720 113),Z4788⟩,⟨(R u65 Z452 65),(R u103 Z1808 103),Z2986,(R (R Z5109 u14 14) u78 78)⟩,⟨Z930,(R Z2157 u44 44),Z3465,(R Z5296 u126 126)⟩,⟨(R Z1145 u88 88),(R u49 Z2505 49),Z3885,Z5735⟩⟩,⟨⟨⟨(R u65 Z233 65),(R (R (R (R Z7671 u24 24) u44 44) u88 88) u108 108),(R u65 Z233 65),(R u65 Z233 65)⟩,(R u93 Z1493 93),Z2776,Z4850⟩,⟨(R u76 Z545 76),(R u109 Z1905 109),(R u63 Z3016 63),(R (R Z5132 u14 14) u78 78)⟩,⟨Z984,Z2229,Z3614,(R Z5373 u100 100)⟩,⟨(R Z1199 u88 88),(R u49 Z2527 49),(R (R Z4154 u14 14) u78 78),(R (R Z6819 u24 24) u88 88)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),Z7066,(R u65 Z30 65),(R u65 Z30 65)⟩,Z1353,(R u113 Z2604 113),Z4236⟩,⟨Z329,(R u63 (R u29 Z1568 29) 63),Z2840,(R (R Z5069 u14 14) u78 78)⟩,⟨(R u80 Z758 80),(R u103 Z2016 103),(R (R Z3102 u92 92) u108 108),(R (R Z5159 u14 14) u78 78)⟩,⟨(R (R Z1037 u88 88) u92 92),(R u109 Z2322 109),Z3765,Z5527⟩⟩,⟨⟨⟨Z87,(R (R Z7489 u24 24) u88 88),Z87,Z87⟩,Z1404,Z2672,(R (R Z4757 u14 14) u78 78)⟩,⟨(R (R Z374 u16 16) u24 24),(R u113 (R u65 Z1695 65) 113),(R u113 Z2939 113),(R (R (R Z5092 u14 14) u78 78) u100 100)⟩,⟨(R u113 (R u65 Z876 65) 113),(R u40 Z2047 40),(R u128 (R (R Z3313 u126 126) u127 127) 128),(R (R (R Z5188 u14 14) u78 78) u126 126)⟩,⟨(R Z1116 u24 24),(R u63 (R u45 Z2394 45) 63),Z3873,Z5654⟩⟩,⟨⟨⟨(R Z163 u12 12),(R (R Z7615 u44 44) u108 108),(R Z163 u12 12),(R Z163 u12 12)⟩,(R u28 Z1428 28),Z2743,Z4801⟩,⟨Z495,(R u40 Z1819 40),(R Z2993 u126 126),(R (R Z5116 u14 14) u78 78)⟩,⟨Z934,Z2180,Z3505,(R Z5330 u100 100)⟩,⟨Z1167,(R u113 Z2509 113),(R (R Z4123 u14 14) u78 78),(R Z5750 u126 126)⟩⟩,⟨⟨⟨Z276,(R (R Z7678 u24 24) u88 88),Z276,Z276⟩,(R u29 Z1504 29),(R Z2784 u126 126),(R Z4857 u126 126)⟩,⟨Z550,(R u109 Z1917 109),Z3033,(R (R (R Z5136 u14 14) u78 78) u126 126)⟩,⟨Z989,Z2233,Z3619,Z5398⟩,⟨Z1278,(R u113 Z2550 113),(R (R Z4165 u14 14) u78 78),(R (R Z6825 u24 24) u88 88)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z36 1),(R (R Z7116 u24 24) u88 88),(R u1 Z36 1),(R u1 Z36 1)⟩,(R Z1357 u92 92),(R u113 Z2614 113),(R Z4276 u100 100)⟩,⟨(R u103 Z335 103),(R u93 Z1590 93),(R u40 Z2852 40),(R (R Z5077 u14 14) u78 78)⟩,⟨(R u80 (R u76 Z810 76) 80),(R u103 Z2023 103),(R Z3183 u61 61),(R (R (R Z5163 u14 14) u78 78) u126 126)⟩,⟨(R (R Z1041 u88 88) u92 92),(R u45 Z2331 45),Z3773,Z5578⟩⟩,⟨⟨⟨(R u65 Z115 65),(R (R Z7509 u24 24) u88 88),(R u65 Z115 65),(R u65 Z115 65)⟩,(R Z1409 u92 92),(R Z2678 u100 100),(R (R Z4762 u14 14) u78 78)⟩,⟨(R u80 Z390 80),Z1755,Z2958,(R (R Z5097 u14 14) u78 78)⟩,⟨Z907,(R u45 Z2084 45),Z3333,Z5203⟩,⟨Z1128,(R u109 (R u103 Z2410 103) 109),Z3877,(R Z5668 u100 100)⟩⟩,⟨⟨⟨(R u76 Z181 76),(R (R (R (R Z7645 u24 24) u44 44) u88 88) u108 108),(R u76 Z181 76),(R u76 Z181 76)⟩,(R u29 Z1474 29),Z2752,Z4817⟩,⟨Z505,(R u40 Z1825 40),(R Z2998 u126 126),(R (R Z5122 u14 14) u78 78)⟩,⟨Z967,(R Z2185 u108 108),Z3540,Z5347⟩,⟨Z1186,(R u113 Z2513 113),(R (R Z4138 u14 14) u78 78),(R Z5809 u126 126)⟩⟩,⟨⟨⟨Z286,(R (R Z7750 u44 44) u108 108),Z286,Z286⟩,(R u93 Z1527 93),(R u63 Z2796 63),(R Z4887 u126 126)⟩,⟨Z558,(R u40 Z1940 40),Z3045,(R (R Z5142 u14 14) u78 78)⟩,⟨(R u28 Z997 28),(R Z2238 u108 108),Z3668,(R Z5410 u126 126)⟩,⟨(R u93 Z1292 93),(R u113 Z2554 113),(R (R Z4171 u14 14) u78 78),(R (R Z6866 u44 44) u108 108)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p19235 ok19235)
