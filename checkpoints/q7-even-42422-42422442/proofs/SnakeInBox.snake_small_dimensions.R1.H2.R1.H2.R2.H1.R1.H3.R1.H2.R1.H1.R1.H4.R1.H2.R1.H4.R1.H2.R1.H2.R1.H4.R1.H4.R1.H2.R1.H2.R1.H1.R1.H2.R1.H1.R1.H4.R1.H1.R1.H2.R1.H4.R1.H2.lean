import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H4_R1_H1_R1_H2_R1_H4_R1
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
private def s24517 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 13087473688) (lf 57349) (lf 57349)) (node (lf 85837127663780156267462668) (lf 7527091322972686172188) (lf 85837127663780156267462668) (lf 85837127663780156267462668)) (node (lf 963880284776317062) (lf 8560036922513145774088) (lf 963880284776317062) (lf 963880284776317062)) (lf 860233)) (node (node (lf 40134926082057) (lf 900827139937992756) (lf 40134926082057) (lf 40134926082057)) (node (lf 10920940896786378424328) (lf 8265105202209998159902) (lf 10920940896786378424328) (lf 10920940896786378424328)) (node (lf 8707854109071898132620) (lf 1153052356557783062) (lf 8707854109071898132620) (lf 8707854109071898132620)) (lf 7986667575)) (node (node (lf 87420906365063) (lf 6641602564839673528336) (lf 87420906365063) (lf 87420906365063)) (node (lf 64325255864341) (lf 7822239238048180518958) (lf 64325255864341) (lf 64325255864341)) (node (lf 15101255881) (lf 8707908129171172032550) (lf 15101255881) (lf 15101255881)) (lf 3408159)) (node (node (lf 7822230220957683957892) (lf 7895981166252251250712) (lf 7822230220957683957892) (lf 7822230220957683957892)) (node (lf 101717040857240) (lf 1071941932593037320) (lf 101717040857240) (lf 101717040857240)) (lf 193520556802128) (lf 3408225))) (node (node (node (lf 7158066364012550996100) (lf 918820090991370268) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 352291) (lf 8265105201110486532124) (lf 352291) (lf 352291)) (node (lf 12101424440460528091144) (lf 8781695088973470040072) (lf 12101424440460528091144) (lf 12101424440460528091144)) (lf 1941613)) (node (node (lf 900803498022609030) (lf 13690830883) (lf 900803498022609030) (lf 900803498022609030)) (node (lf 11068532857727317475340) (lf 1008905279020367912) (lf 11068532857727317475340) (lf 11068532857727317475340)) (node (lf 123709085524113) (lf 127555697705016) (lf 123709085524113) (lf 123709085524113)) (lf 206715971502136)) (node (node (lf 1225023080250851336) (lf 7527082309176361648144) (lf 1225023080250851336) (lf 1225023080250851336)) (node (lf 828761849185206420) (lf 8265105211006091182126) (lf 828761849185206420) (lf 828761849185206420)) (node (lf 761883) (lf 8781587035567761784900) (lf 761883) (lf 761883)) (lf 3391789)) (node (node (lf 100615985504407) (lf 7822320290746845429784) (lf 100615985504407) (lf 100615985504407)) (node (lf 4094074909) (lf 11141341222) (lf 4094074909) (lf 4094074909)) (lf 1892515) (lf 3391859))) (node (node (node (lf 10000375941) (lf 954849988058832926) (lf 10000375941) (lf 10000375941)) (node (lf 810742502000967812) (lf 7895981169550786134046) (lf 810742502000967812) (lf 810742502000967812)) (node (lf 14027399305) (lf 9002947933666353479692) (lf 14027399305) (lf 14027399305)) (lf 131407344877742)) (node (node (lf 42334217707533) (lf 6641512492847125954576) (lf 42334217707533) (lf 42334217707533)) (node (lf 11142112669538808283150) (lf 963886874261880872) (lf 11142112669538808283150) (lf 11142112669538808283150)) (node (lf 12544308438262509879364) (lf 129756331606096) (lf 12544308438262509879364) (lf 12544308438262509879364)) (lf 3219847)) (node (node (lf 7748434236364146507923) (lf 123154966773776) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 101717107957911) (lf 109963377180726) (lf 101717107957911) (lf 101717107957911)) (node (lf 6510321749) (lf 1153055660864077932) (lf 6510321749) (lf 6510321749)) (lf 3350935)) (node (node (lf 7896026205551489900678) (lf 7822131141761518780444) (lf 7896026205551489900678) (lf 7896026205551489900678)) (node (lf 2105535) (lf 828753601303609382) (lf 2105535) (lf 2105535)) (lf 15906709733) (lf 3506559))) (node (node (node (lf 4765048839) (lf 900827139401121836) (lf 4765048839) (lf 4765048839)) (node (lf 1035927981531652258) (lf 7527091324072197799966) (lf 1035927981531652258) (lf 1035927981531652258)) (node (lf 100344827939109294114947084) (lf 135249863294996) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (lf 16443662515)) (node (node (lf 112710479093893) (lf 6346391609265000529936) (lf 112710479093893) (lf 112710479093893)) (node (lf 1417361) (lf 109962706092076) (lf 1417361) (lf 1417361)) (node (lf 65426780905495) (lf 8560036937906308562980) (lf 65426780905495) (lf 65426780905495)) (lf 3244303)) (node (node (lf 117108525670547) (lf 7526983234382605828120) (lf 117108525670547) (lf 117108525670547)) (node (lf 1515577) (lf 117661435084876) (lf 1515577) (lf 1515577)) (lf 6510338135) (lf 3457357)) (node (node (lf 101715094446217) (lf 7527046286976412385308) (lf 101715094446217) (lf 101715094446217)) (node (lf 97926090784102505085681668) (lf 91268592222216) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (lf 7986798663) (lf 10939924496)))) (node (node (node (node (lf 1204357) (lf 1008913529116033048) (lf 1204357) (lf 1204357)) (node (lf 990878240020267148) (lf 8264961085922410414108) (lf 990878240020267148) (lf 990878240020267148)) (node (lf 1646665) (lf 8560117987306438590472) (lf 1646665) (lf 1646665)) (lf 128108541542600)) (node (node (lf 79791760605869319544422404) (lf 12214362166) (lf 79791760605869319544422404) (lf 79791760605869319544422404)) (node (lf 7181017131) (lf 11543085096) (lf 7181017131) (lf 7181017131)) (node (lf 53331750395977) (lf 114360215797796) (lf 53331750395977) (lf 53331750395977)) (lf 135805928259766)) (node (node (lf 6420178585566483398790) (lf 94567664025616) (lf 6420178585566483398790) (lf 6420178585566483398790)) (node (lf 93091568025198314593337364) (lf 109962840309806) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 15101239449) (lf 8560226100085774745656) (lf 15101239449) (lf 15101239449)) (lf 3522847)) (node (node (lf 30238247673875) (lf 7822203197156533583896) (lf 30238247673875) (lf 30238247673875)) (node (lf 516147) (lf 828747552983023628) (lf 516147) (lf 516147)) (lf 17248821457) (lf 3514795))) (node (node (node (lf 2483101701) (lf 954870333855924252) (lf 2483101701) (lf 2483101701)) (node (lf 1400995) (lf 819741997224230942) (lf 1400995) (lf 1400995)) (node (lf 14027399367) (lf 7674512144379207122956) (lf 14027399367) (lf 14027399367)) (lf 15906726093)) (node (node (lf 9597722763) (lf 1008918473160097859) (lf 9597722763) (lf 9597722763)) (node (lf 11611234445) (lf 963870381587218472) (lf 11611234445) (lf 11611234445)) (node (lf 123159329702032) (lf 17181376568) (lf 123159329702032) (lf 123159329702032)) (lf 17181868268)) (node (node (lf 14026940559) (lf 7527091316375616405520) (lf 14026940559) (lf 14026940559)) (node (lf 1098979476296204436) (lf 7527172400960118521908) (lf 1098979476296204436) (lf 1098979476296204436)) (node (lf 12765570287955020955674) (lf 8781587036667273412678) (lf 12765570287955020955674) (lf 12765570287955020955674)) (lf 3408175)) (node (node (lf 118209782161559) (lf 8265060162915189489688) (lf 118209782161559) (lf 118209782161559)) (node (lf 4228309023) (lf 13288128539) (lf 4228309023) (lf 4228309023)) (lf 1990851) (lf 3408249))) (node (node (node (lf 13221666949) (lf 94568939094056) (lf 13221666949) (lf 13221666949)) (node (lf 8412526040113556504708) (lf 7379481342685233922078) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 1663051) (lf 8559964868217642598414) (lf 1663051) (lf 1663051)) (lf 7449976937)) (node (node (lf 81000833945388945089052676) (lf 7822104113566684741648) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 11745452199) (lf 7527055302971760164908) (lf 11745452199) (lf 11745452199)) (node (lf 12544308438262509764628) (lf 17181573200) (lf 12544308438262509764628) (lf 12544308438262509764628)) (lf 3326211)) (node (node (lf 46731190509587) (lf 6346382606463792283672) (lf 46731190509587) (lf 46731190509587)) (node (lf 100617327796375) (lf 8265060179407863906358) (lf 100617327796375) (lf 100617327796375)) (lf 6241820701) (lf 3227973)) (node (node (lf 31337759301653) (lf 783712100156768284) (lf 31337759301653) (lf 31337759301653)) (node (lf 581699) (lf 1044936279022436408) (lf 581699) (lf 581699)) (lf 16443613413) (lf 734173610343907344))) (node (node (node (lf 13355786375) (lf 13087637548) (lf 13355786375) (lf 13355786375)) (node (lf 31338833174565) (lf 7527172388865490616350) (lf 31338833174565) (lf 31338833174565)) (node (lf 114912724082829) (lf 1153051256911921172) (lf 114912724082829) (lf 114912724082829)) (lf 7852433461)) (node (node (lf 7526974222789667537028) (lf 7379409277394614468624) (lf 7526974222789667537028) (lf 7526974222789667537028)) (node (lf 12282405043) (lf 7896125292435443646508) (lf 12282405043) (lf 12282405043)) (node (lf 14430134471) (lf 9002839860469435924516) (lf 14430134471) (lf 14430134471)) (lf 3522833)) (node (node (lf 117108525703317) (lf 774702701744554008) (lf 117108525703317) (lf 117108525703317)) (node (lf 31339772715033) (lf 8265105227498765598796) (lf 31339772715033) (lf 31339772715033)) (lf 6376054815) (lf 3424597)) (node (node (lf 828746454143238280) (lf 6715398554930970476572) (lf 828746454143238280) (lf 828746454143238280)) (node (lf 112713432342661) (lf 114358336749576) (lf 112713432342661) (lf 112713432342661)) (lf 16577798375) (lf 954870333050617872)))) (node (node (node (node (lf 1204359) (lf 89620666974236) (lf 1204359) (lf 1204359)) (node (lf 105014031999119) (lf 112160655638556) (lf 105014031999119) (lf 105014031999119)) (node (lf 57729796874311) (lf 7305793433487435923464) (lf 57729796874311) (lf 57729796874311)) (lf 15638249672)) (node (node (lf 110511187370119) (lf 1008906378532118582) (lf 110511187370119) (lf 110511187370119)) (node (lf 11745452171) (lf 900815587817930792) (lf 11745452171) (lf 11745452171)) (node (lf 5436448785) (lf 101166210285606) (lf 5436448785) (lf 5436448785)) (lf 7986913385)) (node (node (lf 783713206245908614) (lf 6715398548333900709904) (lf 783713206245908614) (lf 783713206245908614)) (node (lf 134702591025331) (lf 7822338317239982850094) (lf 134702591025331) (lf 134702591025331)) (node (lf 1008923978503880856) (lf 9003056044246666379320) (lf 1008923978503880856) (lf 1008923978503880856)) (lf 3326245)) (node (node (lf 47832447000599) (lf 7527082313574408159256) (lf 47832447000599) (lf 47832447000599)) (node (lf 11584834534455200006170) (lf 828747553117241358) (lf 11584834534455200006170) (lf 11584834534455200006170)) (lf 1892581) (lf 3309923))) (node (node (node (lf 4630618117) (lf 107212987236382) (lf 4630618117) (lf 4630618117)) (node (lf 55528357437477) (lf 954849988058611742) (lf 55528357437477) (lf 55528357437477)) (node (lf 13490512009) (lf 130851279847436) (lf 13490512009) (lf 13490512009)) (lf 15906480301)) (node (node (lf 13624270987) (lf 15033172035) (lf 13624270987) (lf 13624270987)) (node (lf 11611185293) (lf 1008916274136809512) (lf 11611185293) (lf 11611185293)) (node (lf 5704933395) (lf 130855037943876) (lf 5704933395) (lf 5704933395)) (lf 210014640652382)) (node (node (lf 14026940553) (lf 109960827043856) (lf 14026940553) (lf 14026940553)) (node (lf 65424767508519) (lf 112162266251316) (lf 65424767508519) (lf 65424767508519)) (node (lf 1810587) (lf 8707908152260916215888) (lf 1810587) (lf 1810587)) (lf 3391797)) (node (node (lf 100615985488007) (lf 711654505716105244) (lf 100615985488007) (lf 100615985488007)) (node (lf 516127) (lf 15973179502) (lf 516127) (lf 516127)) (lf 7852597349) (lf 3187075))) (node (node (node (lf 1006706695) (lf 100066497314856) (lf 1006706695) (lf 1006706695)) (node (lf 88859811084653856798556166) (lf 7895990176750040891422) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 1679437) (lf 135249460641806) (lf 1679437) (lf 1679437)) (lf 202317522370664)) (node (node (lf 95118293049483) (lf 6420169578360718196752) (lf 95118293049483) (lf 95118293049483)) (node (lf 11745419407) (lf 8264925065921484406828) (lf 11745419407) (lf 11745419407)) (node (lf 16443482325) (lf 17181769832) (lf 16443482325) (lf 16443482325)) (lf 3514795)) (node (node (lf 46731190542357) (lf 7526974227183351070744) (lf 46731190542357) (lf 46731190542357)) (node (lf 135802505322663) (lf 8265096208204882935862) (lf 135802505322663) (lf 135802505322663)) (lf 15101304989) (lf 3211591)) (node (node (lf 1261038683667218440) (lf 918820090991149084) (lf 1261038683667218440) (lf 1261038683667218440)) (node (lf 1630403) (lf 76974940848136) (lf 1630403) (lf 1630403)) (lf 16443547813) (lf 878296495001272336))) (node (node (node (lf 11208417415) (lf 819750800632234030) (lf 11208417415) (lf 11208417415)) (node (lf 57728185999399) (lf 112160789856286) (lf 57728185999399) (lf 57728185999399)) (node (lf 130306155323589) (lf 114359276273686) (lf 130306155323589) (lf 130306155323589)) (lf 16443547829)) (node (node (lf 7527046286980976582788) (lf 783705503087001616) (lf 7527046286980976582788) (lf 7527046286980976582788)) (node (lf 16308953267) (lf 123156845821996) (lf 16308953267) (lf 16308953267)) (node (lf 14967038103) (lf 1153052357497307172) (lf 14967038103) (lf 14967038103)) (lf 3424537)) (node (node (lf 99516339626117) (lf 10200875032) (lf 99516339626117) (lf 99516339626117)) (node (lf 3825639465) (lf 698134917183275016) (lf 3825639465) (lf 3825639465)) (lf 14967038111) (lf 3408215)) (node (node (lf 1302683) (lf 7822203199355556839452) (lf 1302683) (lf 1302683)) (node (lf 8412634141899923931268) (lf 135249057988616) (lf 8412634141899923931268) (lf 8412634141899923931268)) (lf 16040911047) (lf 878296495538143256)))) (node (node (node (node (lf 1335435) (lf 878300893853155356) (lf 1335435) (lf 1335435)) (node (lf 999903581552459918) (lf 116558702215196) (lf 999903581552459918) (lf 999903581552459918)) (node (lf 44535120437257) (lf 1153030365385375752) (lf 44535120437257) (lf 44535120437257)) (lf 15906726091)) (node (node (lf 684626317392527492) (lf 13423370312) (lf 684626317392527492) (lf 684626317392527492)) (node (lf 59926403964965) (lf 1008901980485435432) (lf 59926403964965) (lf 59926403964965)) (node (lf 6510223377) (lf 135251071254566) (lf 6510223377) (lf 6510223377)) (lf 206716105818216)) (node (node (lf 44531361898509) (lf 7822203192758487072784) (lf 44531361898509) (lf 44531361898509)) (node (lf 101716973625493) (lf 117659421818926) (lf 101716973625493) (lf 101716973625493)) (node (lf 123159531028632) (lf 1153056756886061112) (lf 123159531028632) (lf 123159531028632)) (lf 3326247)) (node (node (lf 87421443301523) (lf 100065759117336) (lf 87421443301523) (lf 87421443301523)) (node (lf 1466539) (lf 1044920335634071572) (lf 1466539) (lf 1466539)) (lf 1876131) (lf 3408241))) (node (node (node (lf 9463472261) (lf 900827138461597726) (lf 9463472261) (lf 9463472261)) (node (lf 88255274414891845003001860) (lf 6715389548831227346974) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 15638012101) (lf 9076689873965052117004) (lf 15638012101) (lf 15638012101)) (lf 909415)) (node (node (lf 24740957888523) (lf 5829855753602429288464) (lf 24740957888523) (lf 24740957888523)) (node (lf 1062944631225090188) (lf 1008918473160097832) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 16309182611) (lf 127556637229126) (lf 16309182611) (lf 16309182611)) (lf 1720439936224313406)) (node (node (lf 12013707411) (lf 7822338300747308433424) (lf 12013707411) (lf 12013707411)) (node (lf 65424633159703) (lf 116560312827956) (lf 65424633159703) (lf 65424633159703)) (node (lf 1728715) (lf 1153051260938453072) (lf 1728715) (lf 1728715)) (lf 3178809)) (node (node (lf 6715326495144419672198) (lf 6715326497336932417564) (lf 6715326495144419672198) (lf 6715326495144419672198)) (node (lf 12819292335) (lf 747687708499165220) (lf 12819292335) (lf 12819292335)) (lf 7315693605) (lf 3383707))) (node (node (node (lf 1543626759) (lf 123158389325864) (lf 1543626759) (lf 1543626759)) (node (lf 127005875364007) (lf 7527082316872943042590) (lf 127005875364007) (lf 127005875364007)) (node (lf 59928551661581) (lf 101165002326036) (lf 59928551661581) (lf 59928551661581)) (lf 7986913395)) (node (node (lf 112709673787525) (lf 7526974222785304559632) (lf 112709673787525) (lf 112709673787525)) (node (lf 8781505959233624260750) (lf 100067101294636) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 16443416725) (lf 17181818990) (lf 16443416725) (lf 16443416725)) (lf 3293449)) (node (node (lf 86321931657363) (lf 711652306692849688) (lf 86321931657363) (lf 86321931657363)) (node (lf 9076653869361651925142) (lf 117661166649416) (lf 9076653869361651925142) (lf 9076653869361651925142)) (lf 1810637) (lf 3408201)) (node (node (lf 10268893333) (lf 1008892084880736284) (lf 10268893333) (lf 10268893333)) (node (lf 46734412161093) (lf 8559955857719852957704) (lf 46734412161093) (lf 46734412161093)) (lf 7047274535) (lf 900799095143686160))) (node (node (node (lf 1122313) (lf 13087653934) (lf 1122313) (lf 1122313)) (node (lf 57727112224777) (lf 116558836432926) (lf 57727112224777) (lf 57727112224777)) (node (lf 130305886822541) (lf 8781587010278994346006) (lf 130305886822541) (lf 130305886822541)) (lf 974963)) (node (node (lf 25840603766799) (lf 9664004112) (lf 25840603766799) (lf 25840603766799)) (node (lf 31339638579237) (lf 98967723868206) (lf 31339638579237) (lf 31339638579237)) (node (lf 9076798001593970114710) (lf 8707691956389057855526) (lf 9076798001593970114710) (lf 9076798001593970114710)) (lf 3473693)) (node (node (lf 6641530511650192507012) (lf 6641602569237720039448) (lf 6641530511650192507012) (lf 6641530511650192507012)) (node (lf 12416639157) (lf 747682759421771784) (lf 12416639157) (lf 12416639157)) (lf 1585320401457348688) (lf 3391835)) (node (node (lf 10478020865789331144716) (lf 98966515908636) (lf 10478020865789331144716) (lf 10478020865789331144716)) (node (lf 12027736542807803314182) (lf 8560027915313891016712) (lf 12027736542807803314182) (lf 12027736542807803314182)) (lf 15503777959) (lf 918817891968114712))))) (node (node (node (node (node (lf 77978150488493595035746308) (lf 954846689523949592) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 86321998758028) (lf 100066027552796) (lf 86321998758028) (lf 86321998758028)) (node (lf 1035937878814244998) (lf 8707610875103090622472) (lf 1035937878814244998) (lf 1035937878814244998)) (lf 860201)) (node (node (lf 79790579942186610048679940) (lf 918841538447507508) (lf 79790579942186610048679940) (lf 79790579942186610048679940)) (node (lf 1400875) (lf 810742494416699432) (lf 1400875) (lf 1400875)) (node (lf 8707854107422429315212) (lf 1153056754604359702) (lf 8707854107422429315212) (lf 8707854107422429315212)) (lf 7986667575)) (node (node (lf 96217938927759) (lf 6715389541134645952528) (lf 96217938927759) (lf 96217938927759)) (node (lf 64324987297813) (lf 7896026214343152943150) (lf 64324987297813) (lf 64324987297813)) (node (lf 15101255833) (lf 1153049059096592422) (lf 15101255833) (lf 15101255833)) (lf 3440927)) (node (node (lf 7822230220957885309060) (lf 8264916047727113371672) (lf 7822230220957885309060) (lf 7822230220957885309060)) (node (lf 516157) (lf 140747891343368) (lf 516157) (lf 516157)) (lf 15101321425) (lf 3440993))) (node (node (node (lf 1089541) (lf 10469531676) (lf 1089541) (lf 1089541)) (node (lf 417827) (lf 774706000279437342) (lf 417827) (lf 417827)) (node (lf 12101532530700077006856) (lf 1153049057083326472) (lf 12101532530700077006856) (lf 12101532530700077006856)) (lf 59930564993069)) (node (node (lf 900803498022609028) (lf 13690830915) (lf 900803498022609028) (lf 900803498022609028)) (node (lf 11068532865973856059404) (lf 900819985864507432) (lf 11068532865973856059404) (lf 11068532865973856059404)) (node (lf 123159329734856) (lf 129754720993336) (lf 123159329734856) (lf 123159329734856)) (lf 17248985325)) (node (node (lf 1225023080250834952) (lf 98965710602256) (lf 1225023080250834952) (lf 1225023080250834952)) (node (lf 1098979476296319140) (lf 100067638165556) (lf 1098979476296319140) (lf 1098979476296319140)) (node (lf 778323) (lf 1153035866970128452) (lf 778323) (lf 778323)) (lf 3457325)) (node (node (lf 118208171548823) (lf 7896107267041817853976) (lf 118208171548823) (lf 118208171548823)) (node (lf 4094009373) (lf 12349300792) (lf 4094009373) (lf 4094009373)) (lf 1990891) (lf 3539315))) (node (node (node (lf 11074117765) (lf 1008895937332641822) (lf 11074117765) (lf 11074117765)) (node (lf 1026919682631049378) (lf 8264916051025648255006) (lf 1026919682631049378) (lf 1026919682631049378)) (node (lf 128107132035209) (lf 1153035863212032012) (lf 128107132035209) (lf 128107132035209)) (lf 16040935598)) (node (node (lf 24740957888517) (lf 7379382255796850196496) (lf 24740957888517) (lf 24740957888517)) (node (lf 11142328850567594852390) (lf 1008922871206674472) (lf 11142328850567594852390) (lf 11142328850567594852390)) (node (lf 12544200348022960848916) (lf 130855843250256) (lf 12544200348022960848916) (lf 12544200348022960848916)) (lf 3227907)) (node (node (lf 1220629) (lf 8265096187314162008080) (lf 1220629) (lf 1220629)) (node (lf 105015777091751) (lf 7896107283534492270646) (lf 105015777091751) (lf 105015777091751)) (node (lf 6510321741) (lf 1153056760509939822) (lf 6510321741) (lf 6510321741)) (lf 3547567)) (node (node (lf 7896026205551422750854) (lf 7895918118056491204636) (lf 7896026205551422750854) (lf 7896026205551422750854)) (node (lf 2105529) (lf 1044926383417786406) (lf 2105529) (lf 2105529)) (lf 16443580645) (lf 3539327))) (node (node (node (lf 9597689991) (lf 918841537910636588) (lf 9597689991) (lf 9597689991)) (node (lf 1035923583015338118) (lf 100066161770526) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 100344827939109294114897932) (lf 17181081620) (lf 100344827939109294114897932) (lf 100344827939109294114897932)) (lf 16577880243)) (node (node (lf 112711552835717) (lf 6420178585559972954128) (lf 112711552835717) (lf 112711552835717)) (node (lf 11678351504) (lf 7822320301741961707564) (lf 11678351504) (lf 11678351504)) (node (lf 12618104422856248672326) (lf 1153012775078117412) (lf 12618104422856248672326) (lf 12618104422856248672326)) (lf 3375377)) (node (node (lf 117110136283283) (lf 86871619387416) (lf 117110136283283) (lf 117110136283283)) (node (lf 31339772813353) (lf 123158993305676) (lf 31339772813353) (lf 31339772813353)) (lf 794719) (lf 3490125)) (node (node (lf 10268876937) (lf 94568469331996) (lf 10268876937) (lf 10268876937)) (node (lf 97926681079912863791333380) (lf 101164197019656) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (lf 7986798631) (lf 9664225296)))) (node (node (node (node (lf 1335429) (lf 734173611149213724) (lf 1335429) (lf 1335429)) (node (lf 1302559) (lf 7527172387765978988572) (lf 1302559) (lf 1302559)) (node (lf 44535120453701) (lf 8707691939896383438856) (lf 44535120453701) (lf 44535120453701)) (lf 15638249700)) (node (node (lf 79791760605869320014209030) (lf 13087719478) (lf 79791760605869320014209030) (lf 79791760605869320014209030)) (node (lf 11745468587) (lf 954857684640038952) (lf 11745468587) (lf 11745468587)) (node (lf 44535388905489) (lf 127554355527716) (lf 44535388905489) (lf 44535388905489)) (lf 135805928128694)) (node (node (lf 711647915559436422) (lf 7822194185559232315408) (lf 711647915559436422) (lf 711647915559436422)) (node (lf 93091568025198314593222676) (lf 7822320302841473335342) (lf 93091568025198314593222676) (lf 93091568025198314593222676)) (node (lf 14295834777) (lf 8707800052675719594040) (lf 14295834777) (lf 14295834777)) (lf 3178789)) (node (node (lf 17044108140551) (lf 7895990173451506008088) (lf 17044108140551) (lf 17044108140551)) (node (lf 516139) (lf 936833944040112140) (lf 516139) (lf 516139)) (lf 1153045214564942032) (lf 3539297))) (node (node (node (lf 4630585349) (lf 963856087936163868) (lf 4630585349) (lf 4630585349)) (node (lf 1466531) (lf 900806791724859422) (lf 1466531) (lf 1466531)) (node (lf 128107132035271) (lf 91268860657676) (lf 128107132035271) (lf 128107132035271)) (lf 15906726061)) (node (node (lf 11476770955) (lf 14227767363) (lf 11476770955) (lf 11476770955)) (node (lf 15906218155) (lf 1008906378532012072) (lf 15906218155) (lf 15906218155)) (node (lf 1008921229187940496) (lf 108864805060676) (lf 1008921229187940496) (lf 1008921229187940496)) (lf 17181868252)) (node (node (lf 9731940489) (lf 100065222246416) (lf 9731940489) (lf 9731940489)) (node (lf 1499191) (lf 109963242962996) (lf 1499191) (lf 1499191)) (node (lf 1827037) (lf 1153035867104346182) (lf 1827037) (lf 1827037)) (lf 3457327)) (node (node (lf 100615985488019) (lf 117657945423896) (lf 100615985488019) (lf 100615985488019)) (node (lf 516151) (lf 13288824902) (lf 516151) (lf 516151)) (lf 1990819) (lf 3424633))) (node (node (node (lf 13221798021) (lf 107213926793256) (lf 13221798021) (lf 13221798021)) (node (lf 1368103) (lf 7527055295275178770462) (lf 1368103) (lf 1368103)) (node (lf 15772262603) (lf 101164599672846) (lf 15772262603) (lf 15772262603)) (lf 7449976913)) (node (node (lf 81000834017446539126980612) (lf 8264825971336519286800) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 11745452175) (lf 95669054717996) (lf 11745452175) (lf 11745452175)) (node (lf 14295916741) (lf 129757942218856) (lf 14295916741) (lf 14295916741)) (lf 3350935)) (node (node (lf 46732801122323) (lf 6420169582758764707864) (lf 46732801122323) (lf 46732801122323)) (node (lf 135801968418983) (lf 116560447045686) (lf 135801968418983) (lf 135801968418983)) (lf 6241755165) (lf 3293509)) (node (node (lf 31337759301641) (lf 810733698323644444) (lf 31337759301641) (lf 31337759301641)) (node (lf 614467) (lf 1044942876092203076) (lf 614467) (lf 614467)) (lf 15906676933) (lf 711647910458277904))) (node (node (node (lf 10134610055) (lf 954857684640227372) (lf 10134610055) (lf 10134610055)) (node (lf 22542605918217) (lf 7822320294045380313118) (lf 22542605918217) (lf 22542605918217)) (node (lf 130305886871749) (lf 91269531746326) (lf 130305886871749) (lf 130305886871749)) (lf 16443662549)) (node (node (lf 7527046280383705464964) (lf 7526983229984559317008) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 12148170899) (lf 8265060173910305767468) (lf 12148170899) (lf 12148170899)) (node (lf 14430134423) (lf 1153022670682914852) (lf 14430134423) (lf 14430134423)) (lf 3162391)) (node (node (lf 99516071190661) (lf 783709901133512728) (lf 99516071190661) (lf 99516071190661)) (node (lf 3825655849) (lf 117661971955796) (lf 3825655849) (lf 3825655849)) (lf 778271) (lf 3473749)) (node (node (lf 237595) (lf 7379481341585722294300) (lf 237595) (lf 237595)) (node (lf 117111747289221) (lf 127552476479496) (lf 117111747289221) (lf 117111747289221)) (lf 15638257863) (lf 1008895936393117712)))) (node (node (node (node (lf 1335431) (lf 107212853018652) (lf 1335431) (lf 1335431)) (node (lf 855771350710796430) (lf 7822338307344378200092) (lf 855771350710796430) (lf 855771350710796430)) (node (lf 44535120453641) (lf 8560172030501967134728) (lf 44535120453641) (lf 44535120453641)) (lf 15638233288)) (node (node (lf 84122371432581) (lf 918844280247222339) (lf 84122371432581) (lf 84122371432581)) (node (lf 15772016811) (lf 918829986595848232) (lf 15772016811) (lf 15772016811)) (node (lf 6510223433) (lf 114360350015526) (lf 6510223433) (lf 6510223433)) (lf 7986913337)) (node (node (lf 783713206178758790) (lf 7379481334988652527632) (lf 783713206178758790) (lf 783713206178758790)) (node (lf 99517816152213) (lf 7896125293534955274286) (lf 99517816152213) (lf 99517816152213)) (node (lf 123159665344664) (lf 1153049060304551992) (lf 123159665344664) (lf 123159665344664)) (lf 3162407)) (node (node (lf 47830836371475) (lf 98966247473176) (lf 47830836371475) (lf 47830836371475)) (node (lf 1564851) (lf 936833944174329870) (lf 1564851) (lf 1564851)) (lf 1925349) (lf 3342691))) (node (node (node (lf 2483200005) (lf 783715955963707422) (lf 2483200005) (lf 2483200005)) (node (lf 29140078338053) (lf 963857187447570462) (lf 29140078338053) (lf 29140078338053)) (node (lf 128106595147913) (lf 135249326424076) (lf 128106595147913) (lf 128106595147913)) (lf 1067481769849749676)) (node (node (lf 7453250302387237781643) (lf 15033983072) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 15906218149) (lf 13690830888) (lf 15906218149) (lf 15906218149)) (node (lf 14430150867) (lf 135253084520516) (lf 14430150867) (lf 14430150867)) (lf 210014640652350)) (node (node (lf 936828446616682632) (lf 7822320286348798918672) (lf 936828446616682632) (lf 936828446616682632)) (node (lf 65424767508503) (lf 7822338320538517733428) (lf 65424767508503) (lf 65424767508503)) (node (lf 1827027) (lf 8781695128555888640080) (lf 1827027) (lf 1827027)) (lf 3424565)) (node (node (lf 118208171532423) (lf 6346391615862070296604) (lf 118208171532423) (lf 118208171532423)) (node (lf 1564855) (lf 16509747227) (lf 1564855) (lf 1564855)) (lf 7047258181) (lf 3219847))) (node (node (node (lf 1543577607) (lf 107214597963816) (lf 1543577607) (lf 1543577607)) (node (lf 88859811120682653817520134) (lf 8264925058224903012382) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 42336231399437) (lf 17181032462) (lf 42336231399437) (lf 42336231399437)) (lf 202317522370640)) (node (node (lf 112710479093899) (lf 6641530507245635469328) (lf 112710479093899) (lf 112710479093899)) (node (lf 16040452263) (lf 7379508371979579588652) (lf 16040452263) (lf 16040452263)) (node (lf 14832803989) (lf 130857722298476) (lf 14832803989) (lf 14832803989)) (lf 3547567)) (node (node (lf 46732801155093) (lf 85772107743256) (lf 46732801155093) (lf 46732801155093)) (node (lf 135801968320663) (lf 8265105215404137693238) (lf 135801968320663) (lf 135801968320663)) (lf 14832804045) (lf 3227975)) (node (node (lf 1261038683667202056) (lf 10469310492) (lf 1261038683667202056) (lf 1261038683667202056)) (node (lf 1663171) (lf 5534662808028219293704) (lf 1663171) (lf 1663171)) (lf 15369543845) (lf 878300893047848976))) (node (node (node (lf 13355901063) (lf 878301994572759086) (lf 13355901063) (lf 13355901063)) (node (lf 57727112241161) (lf 7822338308443889827870) (lf 57727112241161) (lf 57727112241161)) (node (lf 114912724033677) (lf 127553416003606) (lf 114912724033677) (lf 114912724033677)) (lf 16443416757)) (node (node (lf 1171471) (lf 819734300642836496) (lf 1171471) (lf 1171471)) (node (lf 16308920467) (lf 8265096202707324796972) (lf 16308920467) (lf 16308920467)) (node (lf 16577650887) (lf 1153056755543883812) (lf 16577650887) (lf 16577650887)) (lf 3375389)) (node (node (lf 117108525670533) (lf 963853888912687128) (lf 117108525670533) (lf 117108525670533)) (node (lf 3825639449) (lf 698136016694919176) (lf 3825639449) (lf 3825639449)) (lf 123160269340830) (lf 3424599)) (node (node (lf 1269907) (lf 7895990175650529263644) (lf 1269907) (lf 1269907)) (node (lf 8412670170696942895236) (lf 17180983304) (lf 8412670170696942895236) (lf 8412670170696942895236)) (lf 16040911015) (lf 878301993096364056)))) (node (node (node (node (lf 1597579) (lf 900805692213190684) (lf 1597579) (lf 1597579)) (node (lf 8191210140077751713934) (lf 117658213859356) (lf 8191210140077751713934) (lf 8191210140077751713934)) (node (lf 57729259970569) (lf 8781587002582412951560) (lf 57729259970569) (lf 57729259970569)) (lf 15906726059)) (node (node (lf 7379382255801213173892) (lf 954873077803057219) (lf 7379382255801213173892) (lf 7379382255801213173892)) (node (lf 59926403915789) (lf 900818886352863272) (lf 59926403915789) (lf 59926403915789)) (node (lf 123709085556937) (lf 17181229094) (lf 123709085556937) (lf 123709085556937)) (lf 1693418338862825528)) (node (node (lf 44531361898505) (lf 8264925050528321617936) (lf 44531361898505) (lf 44531361898505)) (node (lf 134702591025317) (lf 123156980039726) (lf 134702591025317) (lf 134702591025317)) (node (lf 778333) (lf 8560181070686570725444) (lf 778333) (lf 778333)) (lf 3375401)) (node (node (lf 100615582834835) (lf 7896026202248525037592) (lf 100615582834835) (lf 100615582834835)) (node (lf 1466523) (lf 1071941933398343700) (lf 1466523) (lf 1466523)) (lf 1925351) (lf 3457393))) (node (node (node (lf 10000343173) (lf 918821190502998046) (lf 10000343173) (lf 10000343173)) (node (lf 88255274414894044026257412) (lf 7379472335485979164702) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (node (lf 13490495625) (lf 8560226075896518934540) (lf 13490495625) (lf 13490495625)) (lf 909359)) (node (node (lf 24740152582149) (lf 684626310882066448) (lf 24740152582149) (lf 24740152582149)) (node (lf 1433647) (lf 14227767336) (lf 1433647) (lf 1433647)) (node (lf 8929188018558074372242) (lf 135253218738246) (lf 8929188018558074372242) (lf 8929188018558074372242)) (lf 2105569)) (node (node (lf 14161191059) (lf 8265060158517142978576) (lf 14161191059) (lf 14161191059)) (node (lf 93696104730989123407855654) (lf 123157382692916) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 1663131) (lf 9076870068527682142312) (lf 1663131) (lf 1663131)) (lf 3359035)) (node (node (lf 7895918115861830975622) (lf 7379409283991684235292) (lf 7895918115861830975622) (lf 7895918115861830975622)) (node (lf 12819292319) (lf 828752501791981604) (lf 12819292319) (lf 12819292319)) (lf 7852564549) (lf 3408255))) (node (node (node (lf 2617368583) (lf 878300894926897196) (lf 2617368583) (lf 2617368583)) (node (lf 127005338427527) (lf 98966650126366) (lf 127005338427527) (lf 127005338427527)) (node (lf 100344827939109294114947140) (lf 114359142055956) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (lf 13651122103080490516530)) (node (node (lf 95118293082253) (lf 85771570872336) (lf 95118293082253) (lf 95118293082253)) (node (lf 1433773) (lf 7896026213243641315372) (lf 1433773) (lf 1433773)) (node (lf 134704470204565) (lf 135256305746036) (lf 134704470204565) (lf 134704470204565)) (lf 3326217)) (node (node (lf 99516071190675) (lf 6346391613663047041048) (lf 99516071190675) (lf 99516071190675)) (node (lf 9076626847213796245654) (lf 123158724870216) (lf 9076626847213796245654) (lf 9076626847213796245654)) (lf 14832738461) (lf 3457353)) (node (node (lf 101715094462601) (lf 6420241642551826022428) (lf 101715094462601) (lf 101715094462601)) (node (lf 46734143692805) (lf 9002677715489687502856) (lf 46734143692805) (lf 46734143692805)) (lf 7986864231) (lf 900827137522073616))) (node (node (node (lf 22541666230281) (lf 954858784151855150) (lf 22541666230281) (lf 22541666230281)) (node (lf 57728185999369) (lf 117658348077086) (lf 57728185999369) (lf 57728185999369)) (node (lf 8707854109071898132676) (lf 1153035863883120662) (lf 8707854109071898132676) (lf 8707854109071898132676)) (lf 974951)) (node (node (lf 9961448974183116652550) (lf 954842291477217296) (lf 9961448974183116652550) (lf 9961448974183116652550)) (node (lf 33538930286629) (lf 7896017207143898185774) (lf 33538930286629) (lf 33538930286629)) (node (lf 15101255893) (lf 1153022670817132582) (lf 15101255893) (lf 15101255893)) (lf 3490077)) (node (node (lf 7822122132367603810436) (lf 7379472332187444281368) (lf 7822122132367603810436) (lf 7822122132367603810436)) (node (lf 101717107974297) (lf 828747552714588168) (lf 101717107974297) (lf 101717107974297)) (lf 193520556818524) (lf 3440987)) (node (node (lf 10478164980977407000588) (lf 7896017197248293535772) (lf 10478164980977407000588) (lf 10478164980977407000588)) (node (lf 98531217821732469624815622) (lf 1153011673687425032) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (lf 860263) (lf 918841536568459288))))) (node (node (node (node (node (lf 1106053) (lf 963853888912908312) (lf 1106053) (lf 1106053)) (node (lf 120956816408724) (lf 7822239228152575868956) (lf 120956816408724) (lf 120956816408724)) (node (lf 8486466154191170060422) (lf 1153012773199069192) (lf 8486466154191170060422) (lf 8486466154191170060422)) (lf 7047028777)) (node (node (lf 79791760533807327459983364) (lf 13087703092) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (node (lf 3154485291) (lf 819749693805658152) (lf 3154485291) (lf 3154485291)) (node (lf 8707854109071898083468) (lf 91270471270436) (lf 8707854109071898083468) (lf 8707854109071898083468)) (lf 135805189939383)) (node (node (lf 96217938911371) (lf 7379472327789397770256) (lf 96217938911371) (lf 96217938911371)) (node (lf 93089501971846011145191444) (lf 8264961095818015064110) (lf 93089501971846011145191444) (lf 93089501971846011145191444)) (node (lf 14430052505) (lf 9076870032243798425638) (lf 14430052505) (lf 14430052505)) (lf 3473695)) (node (node (lf 1237015) (lf 6715398552731947221016) (lf 1237015) (lf 1237015)) (node (lf 499763) (lf 698136016963354636) (lf 499763) (lf 499763)) (lf 17248821471) (lf 3473761))) (node (node (node (lf 872488965) (lf 13087506460) (lf 872488965) (lf 872488965)) (node (lf 1351843) (lf 783713199668396062) (lf 1351843) (lf 1351843)) (node (lf 114912455614661) (lf 9076870015751124008968) (lf 114912455614661) (lf 114912455614661)) (lf 7315693613)) (node (node (lf 1138699) (lf 13691805772) (lf 1138699) (lf 1138699)) (node (lf 11068532865973856010252) (lf 12214255656) (lf 11068532865973856010252) (lf 11068532865973856010252)) (node (lf 114912656949392) (lf 130854232637496) (lf 114912656949392) (lf 114912656949392)) (lf 17248985309)) (node (node (lf 9731956877) (lf 7822230214356251344912) (lf 9731956877) (lf 9731956877)) (node (lf 1098979476296319124) (lf 7896026217641687826484) (lf 1098979476296319124) (lf 1098979476296319124)) (node (lf 778315) (lf 8781695121958818873412) (lf 778315) (lf 778315)) (lf 3506477)) (node (node (lf 100615582834823) (lf 112160387203096) (lf 100615582834823) (lf 100615582834823)) (node (lf 1564735) (lf 13153894427) (lf 1564735) (lf 1564735)) (lf 1925315) (lf 3252619))) (node (node (node (lf 13221601413) (lf 1008893184392585246) (lf 13221601413) (lf 13221601413)) (node (lf 1026915284114751620) (lf 6641611579735509680158) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 15638012041) (lf 1153049057351761932) (lf 15638012041) (lf 15638012041)) (lf 16040902830)) (node (node (lf 42333143932933) (lf 7526956208386795044880) (lf 42333143932933) (lf 42333143932933)) (node (lf 11142328850567594852366) (lf 1008923970718318632) (lf 11142328850567594852366) (lf 11142328850567594852366)) (node (lf 12544308438262509879316) (lf 134154378182736) (lf 12544308438262509879316) (lf 12544308438262509879316)) (lf 3260675)) (node (node (lf 15944596496403) (lf 5829873772398985314328) (lf 15944596496403) (lf 15944596496403)) (node (lf 101717107859607) (lf 112162400469046) (lf 101717107859607) (lf 101717107859607)) (lf 6510321693) (lf 3178821)) (node (node (lf 1253401) (lf 8264852999531353325596) (lf 1253401) (lf 1253401)) (node (lf 17181425848) (lf 140748629696550) (lf 17181425848) (lf 17181425848)) (lf 15638241477) (lf 684626312694005776))) (node (node (node (lf 10134560903) (lf 11543085091) (lf 10134560903) (lf 10134560903)) (node (lf 1035927981061849222) (lf 7896026205547059920926) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 114912724082885) (lf 9076689878363098628116) (lf 114912724082885) (lf 114912724082885)) (lf 1108019665060905138)) (node (node (lf 112711552966797) (lf 6641539514444890226704) (lf 112711552966797) (lf 112711552966797)) (node (lf 1466419) (lf 7896107278036934131756) (lf 1466419) (lf 1466419)) (node (lf 12617996332616565440534) (lf 8560118002699601379364) (lf 12617996332616565440534) (lf 12617996332616565440534)) (lf 3408145)) (node (node (lf 86321931657349) (lf 7895918115857467949080) (lf 86321931657349) (lf 86321931657349)) (node (lf 31339772813337) (lf 7896161338824648720460) (lf 31339772813337) (lf 31339772813337)) (lf 6510338079) (lf 3375445)) (node (node (lf 12416393365) (lf 7895981168451274506268) (lf 12416393365) (lf 12416393365)) (node (lf 97926681115941660810297348) (lf 107761266884616) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (lf 6912794663) (lf 13087408144)))) (node (node (node (node (lf 1597573) (lf 711654507528044572) (lf 1597573) (lf 1597573)) (node (lf 10551960982613777399830) (lf 109961632350236) (lf 10551960982613777399830) (lf 10551960982613777399830)) (node (lf 57729259987013) (lf 9076626821371245559816) (lf 57729259987013) (lf 57729259987013)) (lf 128108541542600)) (node (node (lf 79791760605869320014209028) (lf 954863182198366262) (lf 79791760605869320014209028) (lf 79791760605869320014209028)) (node (lf 11611234443) (lf 963864884028997672) (lf 11611234443) (lf 11611234443)) (node (lf 6510223437) (lf 135250937036836) (lf 6510223437) (lf 6510223437)) (lf 135805122822326)) (node (node (lf 783705509597364358) (lf 8264916043329066860560) (lf 783705509597364358) (lf 783705509597364358)) (node (lf 101716973740197) (lf 7896107279136445759534) (lf 101716973740197) (lf 101716973740197)) (node (lf 15101141145) (lf 8781587028970692018232) (lf 15101141145) (lf 15101141145)) (lf 3195173)) (node (node (lf 30238650343447) (lf 8264925054926368129048) (lf 30238650343447) (lf 30238650343447)) (node (lf 516123) (lf 1044920335097200652) (lf 516123) (lf 516123)) (lf 827427) (lf 3162467))) (node (node (node (lf 1409392645) (lf 89620801191966) (lf 1409392645) (lf 1409392645)) (node (lf 1351717) (lf 918821190502776862) (lf 1351717) (lf 1351717)) (node (lf 114912455614601) (lf 101164465455116) (lf 114912455614601) (lf 114912455614601)) (lf 15906676941)) (node (node (lf 13624254603) (lf 14228676692) (lf 13624254603) (lf 13624254603)) (node (lf 130303739125925) (lf 13422362664) (lf 130303739125925) (lf 130303739125925)) (node (lf 1728595) (lf 114362363281476) (lf 1728595) (lf 1728595)) (lf 17181802716)) (node (node (lf 114908697043081) (lf 7822239221555506102288) (lf 114908697043081) (lf 114908697043081)) (node (lf 31339772796967) (lf 7822320306140008218676) (lf 31339772796967) (lf 31339772796967)) (node (lf 1810643) (lf 8781695123058330501190) (lf 1810643) (lf 1810643)) (lf 3506479)) (node (node (lf 118208171532435) (lf 123155503644696) (lf 118208171532435) (lf 118208171532435)) (node (lf 4228243487) (lf 15570526312) (lf 4228243487) (lf 4228243487)) (lf 8929278100447367282850) (lf 3449251))) (node (node (node (lf 7231862348606289805445) (lf 95668450738216) (lf 7231862348606289805445) (lf 7231862348606289805445)) (node (lf 30239724216359) (lf 95668115193886) (lf 30239724216359) (lf 30239724216359)) (node (lf 13758980235) (lf 114358739402766) (lf 13758980235) (lf 13758980235)) (lf 7449944145)) (node (node (lf 86321394720907) (lf 5829873768000938803216) (lf 86321394720907) (lf 86321394720907)) (node (lf 16040452267) (lf 7822203208151649861676) (lf 16040452267) (lf 16040452267)) (node (lf 16443416787) (lf 130857453863016) (lf 16443416787) (lf 16443416787)) (lf 3449251)) (node (node (lf 15944596496389) (lf 6715317487938654404632) (lf 15944596496389) (lf 15944596496389)) (node (lf 135801968418967) (lf 117659958689846) (lf 135801968418967) (lf 135801968418967)) (lf 15101305037) (lf 3342661)) (node (node (lf 31337759285257) (lf 819740897712603164) (lf 31337759285257) (lf 31337759285257)) (node (lf 680003) (lf 1044949473161969744) (lf 680003) (lf 680003)) (lf 15906676901) (lf 107212047712272))) (node (node (node (lf 11208351879) (lf 878300895061114926) (lf 11208351879) (lf 11208351879)) (node (lf 57727112241189) (lf 7896107270340352737310) (lf 57727112241189) (lf 57727112241189)) (node (lf 130305886871693) (lf 101165136543766) (lf 130305886871693) (lf 130305886871693)) (lf 16443662517)) (node (node (lf 7527046286980976582794) (lf 86871082516496) (lf 7527046286980976582794) (lf 7527046286980976582794)) (node (lf 16308936883) (lf 116559775957036) (lf 16308936883) (lf 16308936883)) (node (lf 14967038151) (lf 1153049058962374692) (lf 14967038151) (lf 14967038151)) (lf 3211543)) (node (node (lf 117108257235077) (lf 900803493189976088) (lf 117108257235077) (lf 117108257235077)) (node (lf 3825655833) (lf 123159530176596) (lf 3825655833) (lf 3825655833)) (lf 15101321431) (lf 3539285)) (node (node (lf 253979) (lf 7527055294175667142684) (lf 253979) (lf 253979)) (node (lf 8412670172896167502018) (lf 129751499767816) (lf 8412670172896167502018) (lf 8412670172896167502018)) (lf 15638257831) (lf 1008885487811190800)))) (node (node (node (node (lf 1597575) (lf 783715955829489692) (lf 1597575) (lf 1597575)) (node (lf 999886538786652302) (lf 7896125283639350624284) (lf 999886538786652302) (lf 999886538786652302)) (node (lf 57729259986953) (lf 7674737322161552801800) (lf 57729259986953) (lf 57729259986953)) (lf 7449976939)) (node (node (lf 110510650499205) (lf 918844288233209928) (lf 110510650499205) (lf 110510650499205)) (node (lf 8633859947400709554314) (lf 11677319208) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 53331750363153) (lf 127554489745446) (lf 53331750363153) (lf 53331750363153)) (lf 7986815033)) (node (node (lf 1187857) (lf 7527055287578597376016) (lf 1187857) (lf 1187857)) (node (lf 134702322573477) (lf 8265060175009817395246) (lf 134702322573477) (lf 134702322573477)) (node (lf 117661972889752) (lf 1153051259327840312) (lf 117661972889752) (lf 117661972889752)) (lf 3211559)) (node (node (lf 47832447049751) (lf 7896017195049270280216) (lf 47832447049751) (lf 47832447049751)) (node (lf 1564843) (lf 1044920335231418382) (lf 1564843) (lf 1564843)) (lf 1990885) (lf 3285391))) (node (node (node (lf 4630683653) (lf 878297595452440606) (lf 4630683653) (lf 4630683653)) (node (lf 55528894341157) (lf 1008893184392364062) (lf 55528894341157) (lf 55528894341157)) (node (lf 14027399365) (lf 17181016076) (lf 14027399365) (lf 14027399365)) (lf 1957999)) (node (node (lf 1155085) (lf 1008922871206674499) (lf 1155085) (lf 1155085)) (node (lf 15906218125) (lf 954875276826345512) (lf 15906218125) (lf 15906218125)) (node (lf 14295916691) (lf 17181474884) (lf 14295916691) (lf 14295916691)) (lf 210014640521278)) (node (node (lf 1543675923) (lf 8265042144118633463824) (lf 1543675923) (lf 1543675923)) (node (lf 30239992635415) (lf 7896125296833490157620) (lf 30239992635415) (lf 30239992635415)) (node (lf 1827019) (lf 1153049061915164752) (lf 1827019) (lf 1827019)) (lf 3522869)) (node (node (lf 118209782210711) (lf 6420178592157042720796) (lf 118209782210711) (lf 118209782210711)) (node (lf 1564847) (lf 16510050422) (lf 1564847) (lf 1564847)) (lf 7047258149) (lf 3416479))) (node (node (node (lf 2617319431) (lf 109964249595944) (lf 2617319431) (lf 2617319431)) (node (lf 88859811120685952352403462) (lf 6715425577628246376478) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 59928820162629) (lf 1153035863346249742) (lf 59928820162629) (lf 59928820162629)) (lf 202317522337872)) (node (node (lf 112711552835723) (lf 6715317483540607893520) (lf 112711552835723) (lf 112711552835723)) (node (lf 16040452239) (lf 98967589650476) (lf 16040452239) (lf 16040452239)) (node (lf 16443416773) (lf 135255768875116) (lf 16443416773) (lf 16443416773)) (lf 3178761)) (node (node (lf 29139004465157) (lf 7822122132363240767512) (lf 29139004465157) (lf 29139004465157)) (node (lf 7010591510958326464662) (lf 112163608428616) (lf 7010591510958326464662) (lf 7010591510958326464662)) (lf 1810645) (lf 3293511)) (node (node (lf 84122774184073) (lf 954848888546983964) (lf 84122774184073) (lf 84122774184073)) (node (lf 1728707) (lf 78074452492296) (lf 1728707) (lf 1728707)) (lf 7449944167) (lf 819734300642795536))) (node (node (node (lf 13356032135) (lf 11677319203) (lf 13356032135) (lf 13356032135)) (node (lf 31338833158153) (lf 7896125284738862252062) (lf 31338833158153) (lf 31338833158153)) (node (lf 130306155323533) (lf 130851950936086) (lf 130306155323533) (lf 130306155323533)) (lf 1103514964915290292)) (node (node (lf 17043571204107) (lf 900799095143464976) (lf 17043571204107) (lf 17043571204107)) (node (lf 8929043885775664726162) (lf 8265105209906579554348) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 14430036119) (lf 7674674288259443916838) (lf 14430036119) (lf 14430036119)) (lf 3391773)) (node (node (lf 117110136348821) (lf 1008889885857480728) (lf 117110136348821) (lf 117110136348821)) (node (lf 3825541145) (lf 10402988040) (lf 3825541145) (lf 3825541145)) (lf 1843297) (lf 3490135)) (node (node (lf 1269899) (lf 8264925057125391384604) (lf 1269899) (lf 1269899)) (node (lf 8412670172895966150788) (lf 6125057697579801018376) (lf 8412670172895966150788) (lf 8412670172895966150788)) (lf 16577781959) (lf 900803493190197272)))) (node (node (node (node (lf 1335443) (lf 900805692213452828) (lf 1335443) (lf 1335443)) (node (lf 303139) (lf 123155772080156) (lf 303139) (lf 303139)) (node (lf 57729796874249) (lf 1153035862943596552) (lf 57729796874249) (lf 57729796874249)) (lf 16040943787)) (node (node (lf 900799099506311300) (lf 954873085252239432) (lf 900799099506311300) (lf 900799099506311300)) (node (lf 11068316684945203691532) (lf 12080021544) (lf 11068316684945203691532) (lf 11068316684945203691532)) (node (lf 114912724066449) (lf 107764488110136) (lf 114912724066449) (lf 114912724066449)) (lf 206716105818168)) (node (node (lf 44531361882121) (lf 6715425569931664982032) (lf 44531361882121) (lf 44531361882121)) (node (lf 134702591025301) (lf 7896161322331974303790) (lf 134702591025301) (lf 134702591025301)) (node (lf 761939) (lf 9076689904751377694788) (lf 761939) (lf 761939)) (lf 3457321)) (node (node (lf 118207768879251) (lf 8264961083723387158552) (lf 118207768879251) (lf 118207768879251)) (node (lf 104465551409306) (lf 10403102742) (lf 104465551409306) (lf 104465551409306)) (lf 1990887) (lf 3482023))) (node (node (node (lf 11074084997) (lf 10603749406) (lf 11074084997) (lf 11074084997)) (node (lf 99517413499013) (lf 7527046288075924013086) (lf 99517413499013) (lf 99517413499013)) (node (lf 128106595131529) (lf 8707800028486463782924) (lf 128106595131529) (lf 128106595131529)) (lf 16040935654)) (node (node (lf 24740957921293) (lf 6346364587667236257808) (lf 24740957921293) (lf 24740957921293)) (node (lf 34637770711055) (lf 14362001448) (lf 34637770711055) (lf 34637770711055)) (node (lf 1744981) (lf 17181491270) (lf 1744981) (lf 1744981)) (lf 3187075)) (node (node (lf 12013723795) (lf 116557896908816) (lf 12013723795) (lf 12013723795)) (node (lf 93696104730989123407855638) (lf 7896161325630509187124) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 999920077649821850) (lf 1153052362060709992) (lf 999920077649821850) (lf 999920077649821850)) (lf 3391803)) (node (node (lf 7896026205551489900690) (lf 7526983236581629083676) (lf 7896026205551489900690) (lf 7896026205551489900690)) (node (lf 12819226783) (lf 1044925283906158628) (lf 12819226783) (lf 12819226783)) (lf 7852564517) (lf 3441023))) (node (node (node (lf 4764852231) (lf 878301994438541356) (lf 4764852231) (lf 4764852231)) (node (lf 127005875298439) (lf 7896017198347805163550) (lf 127005875298439) (lf 127005875298439)) (node (lf 100344237589254090412032012) (lf 129752305074196) (lf 100344237589254090412032012) (lf 100344237589254090412032012)) (lf 16577896691)) (node (node (lf 112710479126669) (lf 7822122127965194256400) (lf 112710479126669) (lf 112710479126669)) (node (lf 11745468561) (lf 8264961094718503436332) (lf 11745468561) (lf 11745468561)) (node (lf 9003002017000365523092) (lf 17181884534) (lf 9003002017000365523092) (lf 9003002017000365523092)) (lf 3195149)) (node (node (lf 117108257235091) (lf 6420178589958019465240) (lf 117108257235091) (lf 117108257235091)) (node (lf 9076653869361651826838) (lf 7896161336625625464904) (lf 9076653869361651826838) (lf 9076653869361651826838)) (lf 1810589) (lf 3391821)) (node (node (lf 10268893321) (lf 6715389547731715719196) (lf 10268893321) (lf 10268893321)) (node (lf 55531042086981) (lf 82472499068936) (lf 55531042086981) (lf 55531042086981)) (lf 7449927751) (lf 918813493921603600))) (node (node (node (lf 40133852274697) (lf 1008901984982138926) (lf 40133852274697) (lf 40133852274697)) (node (lf 10920940896786378440740) (lf 123155906297886) (lf 10920940896786378440740) (lf 10920940896786378440740)) (node (lf 8117504253868195217548) (lf 1153049058022850582) (lf 8117504253868195217548) (lf 8117504253868195217548)) (lf 974935)) (node (node (lf 87420906365067) (lf 1008885487810969616) (lf 87420906365067) (lf 87420906365067)) (node (lf 31339638464533) (lf 8264952088618760306734) (lf 31339638464533) (lf 31339638464533)) (node (lf 14430150857) (lf 8707800042780114944038) (lf 14430150857) (lf 14430150857)) (lf 3522845)) (node (node (lf 7822230220957885309074) (lf 7527046284777389129752) (lf 7822230220957885309074) (lf 7822230220957885309074)) (node (lf 12416639129) (lf 936833943771676680) (lf 12416639129) (lf 12416639129)) (lf 1585320401457348688) (lf 3318163)) (node (node (lf 10478164998020038606868) (lf 8264952078723155656732) (lf 10478164998020038606868) (lf 10478164998020038606868)) (node (lf 118210990497927) (lf 6789149491433807593480) (lf 118210990497927) (lf 118210990497927)) (lf 7047274537) (lf 10200834072))))) (node (node (node (node (node (lf 1138821) (lf 963877532842246168) (lf 1138821) (lf 1138821)) (node (lf 120956816408716) (lf 7896026204447548293148) (lf 120956816408716) (lf 120956816408716)) (node (lf 1035945575395639430) (lf 7674674271766769500168) (lf 1035945575395639430) (lf 1035945575395639430)) (lf 7047028777)) (node (node (lf 79791760605864921497911300) (lf 1008905279020490804) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (node (lf 3020251147) (lf 900814488306286632) (lf 3020251147) (lf 3020251147)) (node (lf 1712209) (lf 101166076067876) (lf 1712209) (lf 1712209)) (lf 135805928259798)) (node (node (lf 96217938911367) (lf 7527046280379342618640) (lf 96217938911367) (lf 96217938911367)) (node (lf 93091568025198314593337380) (lf 7527172397661583638574) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 15101239497) (lf 1153056755678101542) (lf 15101239497) (lf 15101239497)) (lf 3490079)) (node (node (lf 17044108140563) (lf 95667712540696) (lf 17044108140563) (lf 17044108140563)) (node (lf 499755) (lf 10403020812) (lf 499755) (lf 499755)) (lf 15101305041) (lf 3490145))) (node (node (node (lf 1409359877) (lf 954848888547205148) (lf 1409359877) (lf 1409359877)) (node (lf 1368227) (lf 810734797835272222) (lf 1368227) (lf 1368227)) (node (lf 13490512069) (lf 78074720927756) (lf 13490512069) (lf 13490512069)) (lf 7315497005)) (node (node (lf 1006739467) (lf 954875276826345539) (lf 1006739467) (lf 1006739467)) (node (lf 11611234469) (lf 954863182198259752) (lf 11611234469) (lf 11611234469)) (node (lf 123159329734800) (lf 135252279214136) (lf 123159329734800) (lf 123159329734800)) (lf 140753864851676)) (node (node (lf 9731956873) (lf 8264952072126085890064) (lf 9731956873) (lf 9731956873)) (node (lf 1098977826827436180) (lf 8264961099116549947444) (lf 1098977826827436180) (lf 1098977826827436180)) (node (lf 680011) (lf 8707800060372300988486) (lf 680011) (lf 680011)) (lf 3359023)) (node (node (lf 118207768879239) (lf 7896125281440327368728) (lf 118207768879239) (lf 118207768879239)) (node (lf 4228309039) (lf 13154607172) (lf 4228309039) (lf 4228309039)) (lf 1925283) (lf 3375481))) (node (node (node (lf 11074183301) (lf 1008913529518686238) (lf 11074183301) (lf 11074183301)) (node (lf 1026919682161262724) (lf 6715398556030482104350) (lf 1026919682161262724) (lf 1026919682161262724)) (node (lf 8560226109437932765320) (lf 6789077437138304417806) (lf 8560226109437932765320) (lf 8560226109437932765320)) (lf 131407344877742)) (node (node (lf 42334217805837) (lf 83572547584016) (lf 42334217805837) (lf 42334217805837)) (node (lf 11142328850567594819598) (lf 6715398563727063498796) (lf 11142328850567594819598) (lf 11142328850567594819598)) (node (lf 12544308434414017740820) (lf 135253889826896) (lf 12544308434414017740820) (lf 12544308434414017740820)) (lf 3293443)) (node (node (lf 29139004465171) (lf 702645107438092312) (lf 29139004465171) (lf 29139004465171)) (node (lf 135802102669463) (lf 7896125297933001785398) (lf 135802102669463) (lf 135802102669463)) (lf 6241820749) (lf 3195205)) (node (node (lf 13745439023113) (lf 774704900767809564) (lf 13745439023113) (lf 13745439023113)) (node (lf 565315) (lf 936849887965347896) (lf 565315) (lf 565315)) (lf 15638241445) (lf 702640711203520528))) (node (node (node (lf 11208302727) (lf 11543273516) (lf 11208302727) (lf 11208302727)) (node (lf 8486322024707295297670) (lf 8264961087021922041886) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 130306155323595) (lf 1153049057888632852) (lf 130306155323595) (lf 130306155323595)) (lf 2007157)) (node (node (lf 6346382602072256233604) (lf 6715326490739862650896) (lf 6346382602072256233604) (lf 6346382602072256233604)) (node (lf 3691421747) (lf 112161729380396) (lf 3691421747) (lf 3691421747)) (node (lf 12618104422856248672278) (lf 8781478931584518651940) (lf 12618104422856248672278) (lf 12618104422856248672278)) (lf 3457297)) (node (node (lf 99516339658901) (lf 8264852997332330070040) (lf 99516339658901) (lf 99516339658901)) (node (lf 3825655861) (lf 8265096220299510841420) (lf 3825655861) (lf 3825655861)) (lf 778327) (lf 3391829)) (node (node (lf 12416393353) (lf 8264916049926136627228) (lf 12416393353) (lf 12416393353)) (node (lf 117111747322053) (lf 108860778528776) (lf 117111747322053) (lf 117111747322053)) (lf 16040927463) (lf 954842291477438480)))) (node (node (node (node (lf 1138823) (lf 878288799225069596) (lf 1138823) (lf 1138823)) (node (lf 10551960982613777399822) (lf 7822320292945868685340) (lf 10551960982613777399822) (lf 10551960982613777399822)) (node (lf 40136939708425) (lf 1153022668803866632) (lf 40136939708425) (lf 40136939708425)) (lf 128108541542600)) (node (node (lf 84122371432583) (lf 963877534855512118) (lf 84122371432583) (lf 84122371432583)) (node (lf 15772000427) (lf 1008900880973791272) (lf 15772000427) (lf 15772000427)) (node (lf 53331750395921) (lf 17181212708) (lf 53331750395921) (lf 53331750395921)) (lf 1112522164304265398)) (node (node (lf 783713206245908618) (lf 6641611572038928285712) (lf 783713206245908618) (lf 783713206245908618)) (node (lf 101716973740181) (lf 112161863598126) (lf 101716973740181) (lf 101716973740181)) (node (lf 123159665344712) (lf 8707908139066776682552) (lf 123159665344712) (lf 123159665344712)) (lf 3309861)) (node (node (lf 47830836387863) (lf 7379508360984463310872) (lf 47830836387863) (lf 47830836387863)) (node (lf 417835) (lf 10403037198) (lf 417835) (lf 417835)) (lf 106994141370981130044981282) (lf 3195235))) (node (node (node (lf 2483134469) (lf 86865915215902) (lf 2483134469) (lf 2483134469)) (node (lf 29140078370853) (lf 10603528222) (lf 29140078370853) (lf 29140078370853)) (node (lf 15638012103) (lf 114358605185036) (lf 15638012103) (lf 15638012103)) (lf 15906676909)) (node (node (lf 11476787339) (lf 14362001475) (lf 11476787339) (lf 11476787339)) (node (lf 130303739125901) (lf 954873077803057192) (lf 130303739125901) (lf 130303739125901)) (node (lf 5839167571) (lf 127556503011396) (lf 5839167571) (lf 5839167571)) (lf 16376496348)) (node (node (lf 14026940557) (lf 7527172381168909221904) (lf 14026940557) (lf 14026940557)) (node (lf 31339772698647) (lf 7896107282434980642868) (lf 31339772698647) (lf 31339772698647)) (node (lf 1810635) (lf 1153049061244076102) (lf 1810635) (lf 1810635)) (lf 3375413)) (node (node (lf 118209782145171) (lf 8265105198911463276568) (lf 118209782145171) (lf 118209782145171)) (node (lf 516143) (lf 15838961772) (lf 516143) (lf 516143)) (lf 1876069) (lf 3539321))) (node (node (node (lf 1105927) (lf 107214061027368) (lf 1105927) (lf 1105927)) (node (lf 88858040197222780681601030) (lf 7822203200455068467230) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 1053954476615417994) (lf 130851414065166) (lf 1053954476615417994) (lf 1053954476615417994)) (lf 7315726417)) (node (node (lf 112709673787531) (lf 702640709391581200) (lf 112709673787531) (lf 112709673787531)) (node (lf 12819226791) (lf 7895990184446622285868) (lf 12819226791) (lf 12819226791)) (node (lf 14832804037) (lf 135255500439656) (lf 14832804037) (lf 14832804037)) (lf 3482023)) (node (node (lf 29139004497941) (lf 7379400274593406222360) (lf 29139004497941) (lf 29139004497941)) (node (lf 105015642742935) (lf 123157516910646) (lf 105015642742935) (lf 105015642742935)) (lf 1843421) (lf 3162439)) (node (node (lf 1261038683667218452) (lf 900805692213231644) (lf 1261038683667218452) (lf 1261038683667218452)) (node (lf 1614019) (lf 1108016358136594459) (lf 1614019) (lf 1614019)) (lf 16443547845) (lf 774698305241579536))) (node (node (node (lf 13355835527) (lf 819750793317302307) (lf 13355835527) (lf 13355835527)) (node (lf 31338833174537) (lf 8265042151815214858270) (lf 31338833174537) (lf 31338833174537)) (node (lf 121510062301381) (lf 108861718052886) (lf 121510062301381) (lf 121510062301381)) (lf 16443547861)) (node (node (lf 7527046286980775231620) (lf 7822131135164449013776) (lf 7527046286980775231620) (lf 7527046286980775231620)) (node (lf 12282388627) (lf 117659287601196) (lf 12282388627) (lf 12282388627)) (node (lf 16577716439) (lf 9076870031144286797860) (lf 16577716439) (lf 16577716439)) (lf 3277079)) (node (node (lf 117110136316053) (lf 918817891967893528) (lf 117110136316053) (lf 117110136316053)) (node (lf 31339638497305) (lf 123159664394326) (lf 31339638497305) (lf 31339638497305)) (lf 15101321375) (lf 3359063)) (node (node (lf 1286299) (lf 95667980976156) (lf 1286299) (lf 1286299)) (node (lf 7822338331541218279556) (lf 130851011411976) (lf 7822338331541218279556) (lf 7822338331541218279556)) (lf 16577847527) (lf 878287699444989976)))) (node (node (node (node (lf 1204363) (lf 878297595318222876) (lf 1204363) (lf 1204363)) (node (lf 999903581552459926) (lf 8265060165114212745244) (lf 999903581552459926) (lf 999903581552459926)) (node (lf 57729796874309) (lf 8560181037701221892104) (lf 57729796874309) (lf 57729796874309)) (lf 16040960235)) (node (node (lf 110511187370117) (lf 13422362691) (lf 110511187370117) (lf 110511187370117)) (node (lf 1417261) (lf 963865983540641832) (lf 1417261) (lf 1417261)) (node (lf 5436416017) (lf 130853024677926) (lf 5436416017) (lf 5436416017)) (lf 7852597305)) (node (node (lf 9346855575561) (lf 95667175669776) (lf 9346855575561) (lf 9346855575561)) (node (lf 134702322573461) (lf 116559910174766) (lf 134702322573461) (lf 134702322573461)) (node (lf 123159665246360) (lf 9076870042139403075640) (lf 123159665246360) (lf 123159665246360)) (lf 3309863)) (node (node (lf 84023517546404981246148614) (lf 8264952076524132401176) (lf 84023517546404981246148614) (lf 84023517546404981246148614)) (node (lf 1564827) (lf 10403086356) (lf 1564827) (lf 1564827)) (lf 1876163) (lf 3375473))) (node (node (node (lf 4630814725) (lf 810734798842003486) (lf 4630814725) (lf 4630814725)) (node (lf 88255274378863047984037892) (lf 6420241643651337650206) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 128107132035269) (lf 7674674273965792755724) (lf 128107132035269) (lf 128107132035269)) (lf 909419)) (node (node (lf 24740152582155) (lf 5756068777307456864272) (lf 24740152582155) (lf 24740152582155)) (node (lf 130303739076749) (lf 963882476215304232) (lf 130303739076749) (lf 130303739076749)) (node (lf 14430134419) (lf 114362497499206) (lf 14430134419) (lf 14430134419)) (lf 210014103650366)) (node (node (lf 10134659219) (lf 112159850332176) (lf 10134659219) (lf 10134659219)) (node (lf 65424633258023) (lf 8265060178308352278580) (lf 65424633258023) (lf 65424633258023)) (node (lf 1826971) (lf 9003074071839315427408) (lf 1826971) (lf 1826971)) (lf 3424567)) (node (node (lf 118209782145159) (lf 6641539521041959993372) (lf 118209782145159) (lf 118209782145159)) (node (lf 1564831) (lf 2097307) (lf 1564831) (lf 1564831)) (lf 7315693637) (lf 3359103))) (node (node (node (lf 4764803079) (lf 112163272884264) (lf 4764803079) (lf 4764803079)) (node (lf 100617059360903) (lf 7379508364282998194206) (lf 100617059360903) (lf 100617059360903)) (node (lf 44535388872717) (lf 82473304375316) (lf 44535388872717) (lf 44535388872717)) (lf 202317388120144)) (node (node (lf 86321394720901) (lf 7379400270195359711248) (lf 86321394720901) (lf 86321394720901)) (node (lf 96218744414351) (lf 8264952087519248678956) (lf 96218744414351) (lf 96218744414351)) (node (lf 14295802005) (lf 135255903092846) (lf 14295802005) (lf 14295802005)) (lf 3211529)) (node (node (lf 46732801187861) (lf 8264843990133075312664) (lf 46732801187861) (lf 46732801187861)) (node (lf 9076653869361651925158) (lf 7822338331533634011208) (lf 9076653869361651925158) (lf 9076653869361651925158)) (lf 14832803997) (lf 3342663)) (node (node (lf 101715094462613) (lf 963856087935942684) (lf 101715094462613) (lf 101715094462613)) (node (lf 1613893) (lf 81372987424776) (lf 1613893) (lf 1613893)) (lf 7047274567) (lf 819734301515366416))) (node (node (node (lf 7305658333200028598407) (lf 11677491246) (lf 7305658333200028598407) (lf 7305658333200028598407)) (node (lf 57728185999397) (lf 8265060166213724373022) (lf 57728185999397) (lf 57728185999397)) (node (lf 130306960629957) (lf 135249997512726) (lf 130306960629957) (lf 130306960629957)) (lf 2023543)) (node (node (lf 17043571204103) (lf 918813493921382416) (lf 17043571204103) (lf 17043571204103)) (node (lf 1482805) (lf 7527082325669036064814) (lf 1482805) (lf 1482805)) (node (lf 16577650839) (lf 8560118003799113007142) (lf 16577650839) (lf 16577650839)) (lf 3440925)) (node (node (lf 117110136283269) (lf 6420241640352802766872) (lf 117110136283269) (lf 117110136283269)) (node (lf 11511025036863824265240) (lf 738675560167014408) (lf 11511025036863824265240) (lf 11511025036863824265240)) (lf 1585320401457348688) (lf 3359067)) (node (node (lf 1286173) (lf 7379508363183486566428) (lf 1286173) (lf 1286173)) (node (lf 12027664485213765386246) (lf 6789140484234552836104) (lf 12027664485213765386246) (lf 12027664485213765386246)) (lf 16577781927) (lf 900827138058944536)))) (node (node (node (node (lf 1597587) (lf 900827138327379996) (lf 1597587) (lf 1597587)) (node (lf 319523) (lf 7896161312436369653788) (lf 319523) (lf 319523)) (node (lf 12101532530700077023300) (lf 8707908112678497615880) (lf 12101532530700077023300) (lf 12101532530700077023300)) (lf 1071986469458493610)) (node (node (lf 900803497552822404) (lf 963880284506996808) (lf 900803497552822404) (lf 900803497552822404)) (node (lf 11068532865973856059428) (lf 963869282075574312) (lf 11068532865973856059428) (lf 11068532865973856059428)) (node (lf 123709085556881) (lf 114361557975096) (lf 123709085556881) (lf 123709085556881)) (lf 206716105719864)) (node (node (lf 1225023080250851340) (lf 7379508356586416799760) (lf 1225023080250851340) (lf 1225023080250851340)) (node (lf 134702322458773) (lf 8265096203806836424750) (lf 134702322458773) (lf 134702322458773)) (node (lf 761931) (lf 8707800059272789360708) (lf 761931) (lf 761931)) (lf 3375405)) (node (node (lf 87421443301511) (lf 109961363914776) (lf 87421443301511) (lf 87421443301511)) (node (lf 4094074925) (lf 11007123492) (lf 4094074925) (lf 4094074925)) (lf 1892547) (lf 3506545))) (node (node (node (lf 13221568645) (lf 13087522846) (lf 13221568645) (lf 13221568645)) (node (lf 125906229502117) (lf 94568603549726) (lf 125906229502117) (lf 125906229502117)) (node (lf 15638077641) (lf 8781587004781436207116) (lf 15638077641) (lf 15638077641)) (lf 131407344877742)) (node (node (lf 42333143965709) (lf 6420151563962208682000) (lf 42333143965709) (lf 42333143965709)) (node (lf 61026049777679) (lf 15033172008) (lf 61026049777679) (lf 61026049777679)) (node (lf 64327135043605) (lf 127557308317776) (lf 64327135043605) (lf 64327135043605)) (lf 3195139)) (node (node (lf 14161207443) (lf 117657408552976) (lf 14161207443) (lf 14161207443)) (node (lf 101717107957927) (lf 8265105214304626065460) (lf 101717107957927) (lf 101717107957927)) (node (lf 1810525) (lf 1153056760107286632) (lf 1810525) (lf 1810525)) (lf 3522875)) (node (node (lf 7896026202252887867526) (lf 86871887822876) (lf 7896026202252887867526) (lf 7896026202252887867526)) (node (lf 1564857) (lf 140748495478820) (lf 1564857) (lf 1564857)) (lf 6778560549) (lf 3473791))) (node (node (node (lf 2617434119) (lf 900814488306475052) (lf 2617434119) (lf 2617434119)) (node (lf 819750800901554310) (lf 8264952079822667284510) (lf 819750800901554310) (lf 819750800901554310)) (node (lf 100344827885064449117683724) (lf 130851816718356) (lf 100344827885064449117683724) (lf 100344827885064449117683724)) (lf 16443662547)) (node (node (lf 95118293049477) (lf 711647908646338576) (lf 95118293049477) (lf 95118293049477)) (node (lf 1433745) (lf 7527172396562072010796) (lf 1433745) (lf 1433745)) (node (lf 1761367) (lf 6789149506826970382372) (lf 1761367) (lf 1761367)) (lf 3244301)) (node (node (lf 99516339626131) (lf 7379409281792660979736) (lf 99516339626131) (lf 99516339626131)) (node (lf 9076653868811560468630) (lf 116561923440716) (lf 9076653868811560468630) (lf 9076653868811560468630)) (lf 1826911) (lf 3440973)) (node (node (lf 12416393367) (lf 7379472334386467536924) (lf 12416393367) (lf 12416393367)) (node (lf 46734412128261) (lf 90169080578056) (lf 46734412128261) (lf 46734412128261)) (lf 7449927719) (lf 918841536031588368))) (node (node (node (lf 40134926016521) (lf 878301994975412276) (lf 40134926016521) (lf 40134926016521)) (node (lf 10920940896786378440712) (lf 8265096195010743402526) (lf 10920940896786378440712) (lf 10920940896786378440712)) (node (lf 8707800064226900869260) (lf 9076870023447705403414) (lf 8707800064226900869260) (lf 8707800064226900869260)) (lf 974903)) (node (node (lf 96216999387275) (lf 6420241635954756255760) (lf 96216999387275) (lf 96216999387275)) (node (lf 64325255864357) (lf 100067235512366) (lf 64325255864357) (lf 64325255864357)) (node (lf 14430150809) (lf 8781587019075087368230) (lf 14430150809) (lf 14430150809)) (lf 3359007)) (node (node (lf 7822230218758660702340) (lf 94568200896536) (lf 7822230218758660702340) (lf 7822230218758660702340)) (node (lf 12416622745) (lf 1044920334828765192) (lf 12416622745) (lf 12416622745)) (lf 193520556818512) (lf 3375457)) (node (node (lf 10478164998020038606860) (lf 7379517370382741323804) (lf 10478164998020038606860) (lf 10478164998020038606860)) (node (lf 1035945575462789314) (lf 7674593206973476683784) (lf 1035945575462789314) (lf 1035945575462789314)) (lf 860261) (lf 10201096216))))))
set_option maxRecDepth 524288 in
private def p24517 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x156c1034e278bea389a3b3c7810cbf1ed43b3413f8cbe14f409f84ba89e313c434343e5878e0f92129c21f04a5395610f85d91cc9391630d8e548c8f087c72b82bf1c890d4e2eb864684cf01c4113835304cd39de2fb86869ce707847394e2f80e638ba73ac1e31ce700ec04f4e478b8a135c723473b8f721cec1c84e718b36182a737c5a30d0d1d4e3a98e569cdb0fdc0424e6b8b82022a1fbc6db0e821d5c1e483f69cd30cbc724409b83c600ec04d440387a217ac21984029ccf136428c43f3879e0fca3a9c0fb0dc21d4a3d8c60f0b2a1a1a375c7b10dd5399619782529cb30f3c0228e589cc70c7426c86749cc30c44165839c861f0c3c1ce4e2f8bd60f442178e2e9cbf0b446e14e5d8576043271cce390ea9396e00b800901cd396623c83f09caf17741fc4e5585960aac05782949ca719841ce435186960d441ce478f8f661e3c2c74e519bba18ca701c5e90c15178e1138264811b087c02a85e31c05022e30b86328003022c000808c9b730f1c01583e483af075c6dc4e4f8bce1902723c3cf1c8d37be149839c8e8f37bc3a34e4d8cba1a1a723c0491c8d392e2f6860a9c93087c2f28252868b17b41a24e4788720fca722c7551c720942721c1e70141390600280150b9e13541f942a985520e7271fcd930ea138f600280111c77136418e817e9c731df438b4e378a6a11ea71ac5ef09e21e6a719c2b508f203aa323c6db0e821d5c1fc44f18b46191a275c4f109d614f2384c0750e1138c62e784d51bcd35661e78d588f4b022436cc77d0db10d762fa806908090d6e1ad839306b91ce610e87388dc31e943704e2f89ea1012716c009000a06e23cac00503750ffe1e883fe8ddf1e543774e2b80de100a714c1ed0ac60ec435a8d4b0419389e27983fe838300e404c800f01d506f60e08011037938967128e27191609d46504e2784f209ec6434e2597d62f8c13b8bde9c4708940218240840f034c1034e218882162a391c79d0e45387e14282c49c3b174c1244e1b8c2e18fa70cc0c11879385e1dc83549c2b04dc0dd4e138b2618fa684cd091a1a19246854e11893212445b14e0f8182285a11bc21d005e0a6c11b4e0d826e05fa704c0a902191a3605480ea8d171a2c2ce868c82c3058470442678bee099a3e1c7c30e7f0e443a1873e9c170cf43de87378f5a1cda704c5570b01381e05480e89c0b08a414680209bdb015c6f64e038662094a700c0130b5937fe2f283f987920fe26fec3c900c20fea6fdc2d5022137e6174839c9bef01240bd4df59aae1b526f9c13f09d612ea6f8c0870e1b1c346f7c7b30dad37b61e483f90e9f021c3a787b10da91ede3db87b90ec937ae0088017021537a624c88f88ed31eb43b44de7879e10ec01f83f28f57179c30546cd8d9a1eaa1f1c3c707c537963d8874e9bc7087411b4de186220e726efc3c70b66105c1f14ddd85560e7232fc65f0a791ce617e85b5006608e2389c7130f621ce2145c28b015e04226edc6730d5503c609b817a81db03b400380f09abb0eec6ae4dd98aa60f9c23e466b83da0ea40c6820c8a3f19bc33585ac88c719f4358421783e2085a22fc45f0a3e118a6ebc4e70ee61c0a0c1c5590d5905f635586ad0cba17242d640a382fa00240c140a1814600140504dd580920fba6e9c0f512c51b0636b86bf80061b0435f4dd1815a11a40754dcf8afa373635b8dcb9a921dfa6e4c7830de31eb43784345844e0d141324dc78b6a08da6e2c4d90a25370e11385ed04c537062e1860a9b7f0bc41ce4dbd85d20d5a6ddc04902fd36e609b81be9b6f11c42534db5896614f23a5c77d0e9536ce3d9870c9b6310ac2f58da29b5f04e41ce4711808e0c7c0bf46cb8d961c42059c1f5016536a616782c9073910061e884009b470f44201470987a236a2369c7090afa1b4c3c546ff9b461bfa6d6c5cd0c6536ae30b863c9b5317e42014da7844e099a6d2c13d0371368e3dc877e9b4305cc0b080209b3f05740b68020840b155c102440787a2101a6c7c1ef1b1d367611385f904cd366e25984dc8dbf1e9436f4d998b6616dc32b4d9783de081a6cac54d08f91cd636987349b271ecc3a3476f8f721dba6c8c6f50f011c863da87208eeb1e243ba47738d9a1dca6c3c1ef1b0d363e2ad82069b1b1d2c3be870e9b17156424146fb8ab61bea6c4c7330f5a1bda6c3c55d040d36160f881f502151e5e3018aac8c271e5c32946118c2216443094d8386e208bc6434d818b3a35fe2d1863c9afb16442c9863c8f3717bc34447978f6e1ee43cb46cf8d9e1e6a6bdc35f1af30e6416c4d7781c2081a6bac22904560e726b9c6310d5d35c630186549adf09b46464d6d8d9e1b9c08f46f58f6a1bd2398c7b50e6135ae1e983d50a7935a617383089acf12bc2624d65895e139a6b1c2e91ac30a2c1ce4d5f82ce16026aec1f10342085a6adc5c30c1135662e783f29aaf1ec43894645816a047a321c63b189d0446321859b0c89043e087800f02211e3631d867f0d651af635e878d0b1d355635b82c50f7e1cae3ce872a9aa718ec6a8c56b0d6d1c9e3dc87269a9f04dc010421983e208626a6c7b90dfd352e3e087078f121c1a6a4c7b90f6d1bee0f780e5040d1b4636886fa9a8f07ac05e81ff023e1b9637a87b50dc935162d185930aba160410286af02ce19d2102c1ef02d208122c0c1ef040915fe2c0851b0afd) (q (ReplayFast.packedGroup 6 0x17343574f7b81ba363a7bcc28505453dde1c483089eeb14547b9c56d0b153dc629184c48f5f1cd43d74f6f84ae385a7b6c6c70eed3d562b38f5489e30d541ab81a909e13dae3ba84e69ed31dfc6a48f298ac63ca23dbc4af0cfa13143db86b49ecf15a46a48f6587623d527b1c63b0d6d3d862e583f29ebf1cd43b64f5d8ad63ca27adc7370e053d662f982608d3719fc35a8f310d3512d625a81409eaf1bf43b64f558cfa1ad27a9c6030cad3d466c3855d056a1ab27a7c6cf0ca9036e06d8d868677093419d4f4d85ce19fc126833b0e6e1ef47944b438cfa19fc5a14f4b82de0c927a4c6030d353d1e31d86129e8b0dc433486031a21184e30986b69e8715bc6ae4f418e560b0a797c68305ce3cba79fc3b10d6a3cf66a5820e9e77053c0fe4f398b36182279bc1750b013cd633f8d429e671a74798c6cd0f793cbe3e186b8899b133429e4f2d8aa21602795c6830d693ca61d5867f0d693c9e1cf8547018e08060ab82009e4b17b413047758eea1f02791c5d104853c8606d8d969e3f011c1204f1d830a19dc1ac4f1b8b8e090a78cc5511b2d3c5e03984009e2b0ecc1be83c49e27171c788c03d048900060e682fd0e1a000275ac13703b2010475a4d4f80d6353a787c5e504a13c366fc86749e1704e417a4f0989b21c42783c4d9030112162da80290dae1b546d98d570ef608e4242839f050a176402a848504a60b9c1d383910e520b12751c4911d453a5e03784f2897f12fc74b4f058b8e1eaa781c2f704713c062d186749dff010c1224efd87820e72751cea307c53ba62e98ee89dcb011c7724e7d8b7e39f277dc57104313be633082f49d87174c0258ec29def011c2e8831f048d3bd63b884e29de701141f74ef18ba6012c1fa4eef80560222776c5a30b2619d2775c4f5084e1e82774c04b07e53b9e232846f09d313b4274853c9d1301247444791808a1e42772c5c71dc70c641234edf85fe3b7a770c5bf07c510ae2f5842a9dbf16f411c4e518b7e394276ec44b0c3d3b6e17483589db3177c1284ed78bbe015408d82bf010e37d41284e2b887e1842215c42b1c553b56094810c9da717e41314ed1854e0e72389c067013d0dde389837685fb00d417e823880bf017c19782528a531da42944ecf8ba2091a766c19d0281076e03281db013d3b2e01e80671d893b262e382449d8f1d3436582389d8b17b42e38ec38bc6098c1238d6304893b062e982469d7f174c1224ebd807a090275dcdb306ce08e275cc06701313ade22884a49d6b13640bf4e9982ce156c2c04e7d806e0f9411c84bd1cf912162ec827304a111fe23f852f090939766ab8e5d1c92005c74c4e5d8bca01846ab8e5d04a10abe157861b1d4d3ace2bd86c50f013ac617483209d5f17dc1314ead8cfa26aa755ce3f1cad3aa626d83f48c3b1874753c0ab052935f66be87aa9d4b179c3c34ea38e8a37946ff4ea1990e0f0c6474ddf88aa377a74fc2bb05c53a761a081be9cab017c72a4e9b8a9a11ea74cc32b037d35de0188d769d2f16ec1f246c383220fea07dc6c301f53a5629a858a9d270edc1094e91865e38e23d8c5e90f613a3e58c819515fd1b862f48e4c8d871b843614e8d8a7211f2745c0670f453a2626d8d589d0f01a42004e69889a02ca6bdc3b91af5394622b83e29c77175c1fc4e399bfe371e71c8e489b0317043044d7788ae377a3d6c7ad1bfd351e2e583f08f73033401047b59b0239e23d9c56f04311eb63ab871904a11e8e16985f304c51e862fc84048f3b172472847938a8a15ea09fcd6b027d191e1d18d4689e317bc27845dd8bba191a3c8c3cf1d0d1e260f28e3a8f0f1704305477d80c239a23bdc21d1b8d118e2b3846283fb07ac0fe420f83da083a3a1c55b1aed08ee10e823a8473087411c41ff83d607fa100c1eb040107e60f581f883f707ac0fd43e1878e0f82106c1ed0419095610f8254849f087c12743fb87920fea128c21f04a11bf63a186fc8dd31d0c37447638f121e1a3a0c7890ec51b263a086c88db71d0436d46c78efa1b1a3aac77d0ea91d863ce87608eb71e743ad471d8f3a1c72373c79d0dcd1cce3d687328ef31ed43bc46c58f6a1b121c8c7b507211d763da875c8e7b1ee439e46dd8f661b7232dc7a30cb51de63d0865a8b1f1e4c2c747778f22163a294c77b0a511cf63bb85288d8b1de429443918e7a0e42001c6c500051b0e36180028d8f1b1c00146c98d92000a72bc05d1cad38f60f28e3c9c9301847244e2b87a238aa70ec2251c3908de2dc82369be70f546f94dff80c237fa39cc2770e7137561e78dd4828307cc0a0429584520a52131c22704c509861138260889f0f4c227420383de080a104c1ef041109261128248848f08941234243844a090a122c2250489097e113825e87df0f3c1f743f5879e0fd2202c3d108090bd611582f489770f5425d4241844a090210ac1f10429086e0f8821a842707c410943f1879e0fc21f6c3cf07d90d1603883449c8b08a47224e5f80da397a6cec0751b3935ce2ac8d729d0f11cc1f84e8587320e541ab4e838042167c1314e818332008273fc01701cd368e03484f38be2368a1aec43107a213cc1ae4e598b9639626b1c3b91ac539f617b817e8e331d0438c4e5584e2395273dc44d09010cfe19f839c9cf317bc3434dcf8ac6373a732c099000e0432132c22704ca098c19f8da8840f) (ReplayFast.packedGroup 6 0x2e2e5c58cfca05b0c34768502b808a0fd2814c017037d409e2ad8cc908ea365a812c06704bd408e1c782c2a04332d43d28c8ea03f0c341ce501d82ea082280cc30d057138062ab8e00a02f15a4107501581e60862808c3bb0739402e0ca8569041940263018cd0a00703047e64f47875e3d1a751c4971d451a6e1d5869a9fdb1504262475380ba1d4a7b1c3af1ec53f8e2b08d64860716f418143f980ae0fe279fc56b1e7d3cee1d08f3a9ca300bc7284e9d827a3a72719c0451c653f7e1d18ea89bc715ac6f14dd78756375a770c0371dc13c3e0308f0e9fbb17447ef44bf806a12fa79bc5571e6d3bae0398eea9c4f0f4471347b3876e1eca3a1c1ef0e850ade2e682b697770c5c5dd4b998b9e2e6275fc04b1d7d3cae2ae86aa8f4301d43d04e1d8096387277cc3b71f853b1e2a1848d0af93aa62a58fdc9cfb15141d0857b1b223f6a738cd971fb203aa700c5811b2e02a46d04de387621ad26ebc5671e5536362a48fb288ef152c23b4bcd8ac615ea3c9c5610f252f2e6eb820c979315a40c7820c978f15ec5e2cdcb0d692f0e0d083bb06a92efe318818288ef02fc0ff42b780860adc124446b88d611dc29e4bbb82723be25dccd931b6639f25ccc0491d510f9601b85bf07c92e56032813703aa06fa5c8cb87022e2e3a181c30304712e362e58fec87372ebc15985cd07362de419282428f4b16fc3d24b898b7e00dc5c447ad80c21eb23d2c0370f49177603085dc971312fc1818ec6970700dc2df8de2970307cc0fa884d109e00825bfc0151c011e961f18d8d1bc50bf617e81cd0f4a1c3a3d6c5e50f5900062df800085fb16fc17e48c196fe23040a888d296ff055c0a988b68dd71c2c375819696fb16cc1f14425884a3f8a5bdc04320152de602384da96ef012c26d4b7391422eba5b8c06d20212286804853b0a62400c5c18b770b9a136c1598043009611f47388b71172622825b8cbbb16fe2de41388b7a9143400c5bb84db0096010c0118005008e0acc5c190090f462ee45be88a1178e09ec5e648a191422e5413d8b9091432dc429d853108fa07bc0288b7317922e345e58b99014e115c1e38419039a2284508808507c21b5a5b9cb710a7614c423e81ef04f62e240998b7296fb2df45c0864d16fd2ee62e68e4a96ef2e0c8048b7717722dec80b878716fd2ee68048b8316ee2ee43c39014977340245c18b770f0e2f0a5bbcbb916ee2de41348b7a970740245df8b8320392efe29885cd05663f7c80c4b838b82182c2f683c317062efc1358bc4a00b1704738ce712009406e0898132977b2ef480d8b7ea03b407c5ba501987861aaa70dc5f305a6386a801d00916ea400c7158bc1974609ec5d64bbba03240725dccbbb04ea09bc5dc4bbb978209ac5dd501f973e09e45d65015979209e45dd4bc384f640525ded01f178609ac5de501f84e609e45dc501d979209cc5e0501b96f209b45bb501984f609bc5e1501784ee09ec5bb501596fe09d45de50138bda3602808c1f503e20b44084500f83aa0262752cea505b1402e2e682b70489402680590090f0e2e82804d003174609a4804500da01a09dc1388bb8a01b2eec1368bc0a017400c5d18bad04ee40223c3c5ed0f0d40268038b9e9d1f0afc7478a4ca00f00f426d50058b8218ca801c3c3176d40065d0826d1759136e1598f8a863f136c18f460d8b8e18327ffc70d0e713fae2e78fea87f3103c1fc4ffd8082039a7fdc4d50ce904b60968039013937c66f88de29ff314ec0f7853103ea03b4073804508f52e4e1688b929fef09ac0434ff58a1a140c1ff4ff38ad6083a769c00502252e4e0fa81f100da044a5c5c26d19112e1603a8ed296e7236c48480c7126d2dc65b98b71022e04645be4b7196e2046c5c54b7396e62e1408e8b929fe315ac7ae8d4b0cd5393e30b8e4e9fdf24bc46b80c712090f866c986bf02920f827f5c4351fd53f4e0238fd28e9f015c3a78fe49fcf172c7f34fed886a11c47f5c4d507d93fa627f84049fcf11c40454fe580ae0fea18fc31f03013f8e2e5847107e1277e48289df017e2b7a279c42909e53f862c484a2870f15941c34ddb8aaa376a761c5f900ea3b0a7efc31b04853f7606381fe9fb7151479d4fd99b0e01047d741b3835a06cc0104fd78ac607ac2a286c49fab13e425985189fa70c7c7d64fd18cda19c42d64fcf8ac63ca46e5857a9f9b01ec0914fcb877615c40da82169f9316742c886749f8f15147d94fc58776068410941a38ae2068c10a4fc38ae2068c10b4fc1877606c41094fbf8a8a3ecc6c8857a9f7b15147d98fbb9b2215f27dcc6ff0afd1e2e2bf811f0dd31ba43c54fb780fe048a7dac0e104110e1e10782a58dfe15ea150c2a5070e0a827d9c3a3017a07fa7d8c55d0d593ebe2ae85809f5b17441244fab8aba357a7b2c5691ec93ea63de86b49f4f361c23a81829f0f153c7c34fa58bee09827d1c4b702813e861da82e29f3f08bc1b88603078633927cec6bb1e293e6e1bf83c49f3301b412f4f978c0634f27cac285049a0b0a6a8c3b11aa13e4e0b580209f231ebc3504d53875a354a7c7c39f045e0dc41854f8d82ce080a309c48d0c253e2e2e682449f131aec35586ad1e03172478086329f0f1aec356472d8cfe0b9c3e186b4858b1cb41624f858b9a090a396c7070e593e0e23085250aed3e062a085769eff33947bec2430ba2))) (q (ReplayFast.packedGroup 6 0xd5a808c2e920210b1607c83af050a0b14818504186461734820506b816a363a225c44b0739418e3e08707179106e603581b8a0ab0dd403d81d2a0a7018c04c4fa58c7635561d78d549ee311547704f598de61bdc6a487691ee21ada768c07b153138d61db8218980315c40da821a97fb08f408a82e28da31b443e046c18d8202222fbc5f706b12fd65fe8bf504ee30026d2ca43017a27125e9d0b71d5e0d625e5d09117c632441398ca0972706140e7431d863a3eba5c8c4610a4e13125b8c4af158715a45e546e58dca048a3c6c5490f19211e855803920f51e762ae8d87056a1aba3c6c15103f91c161368c9084bb3f44010825d036242da278c0b30a5e1aba11fc1a51edd08f616d823d078608fc54c823d06f22aac1bf89751bb62efc5618ab90a8e3d444ec8151017e07ec37982c79a920b061d3878c847f08f41bc837f077e0f0c11f8ddb177e0b042788f591c960b1c301863b199913c611e83bf20a508f616d823c851f167c2d2863c847f2efc278423d851e08f454c8975075e41e451a81f1076e08fc1748fcb05520e743828ac51b0e0a9c0a18f5513b20c8c3dd86670ce6197c56185491acd08fe54c863b155619fc1b68ca71c6a329211ec28f022a08fc0f883b70f3a08f442382e917a60e7484a8c91054e42745f148478666211c5f1807b133a093431d90c3192108f6624906b00ca0e648558099047a00ec8314847a1822c123ced07d047d1c161ce82a706410cce1b5837513390b1e582898d163e2c544fa867f06d6180c0a88549217a1a7c36686f6847f0a3c08a82c707820ccc174823f21123b4471282a705620e745c9828b97222dd211fc2e9022a0d5c85b906b047e2e8c1458be30552045c616423fa12608fc8484333a136092c1308f591f4a3e6412f90250bda01c419942c7858e0f12278c1ef0aba3cac7d8862b056a1e7418b8208858f0a3c6ed8393076636946ce8fa504be409476880711c4a0acc356852d0a5613e4289428f822a0a3c1db8fc309e22a645629075075e18ec33e87bf0e56044466b868b05d23f145e180f304960b1a278cfc309e21c145828b530d1618ec33e811119ad1c161748bd3178513c67e1832b0d1619fc1b58ca6858319c431786a8851f423c86283c12142429417481150582211c52984f10c76180c7688ccd175a17cc147863e89e30ba485b84f1034a066c854905485830ba408a83b120ba092c58d80f920622dc4382839d0e560b02862d08f1e2a4282768c5ed1da1430e7ac8ca4a11f0cac84790c186560dac83fc67f0c06329c83f8ca0a17f003c12f505d8ad60ec41748357216e19dc0c2905ca0ff17a483f8688a17b02fc0fd50b3a1661c0a85dc67d1e7d416e1d8856b20b63542654cc9b066232a285cc67d16a530562068c14a16f0ba41aa50b5946a25d47f88aaaa1671bc40e850b1842e01ac10c50af813242ac856c03b040542ae01c80989da33b4430550978cfe3cfa11fc23f1c0541b68368c04a0a70f0c5db83c3193640b4647826d04d633445f98611088610f42198cc9196a32f42df80371d453b4611f85c306452f065e08b7497a70ba45e98359042617de2fb806d04c52f4e0f882e9034206c48358dc31da23892199c333131a2c1403d836917c50cce84b833301f2259c31d836919490cce5e9905306663142854c1f517422ec408482bf171d429654c90851469369608a8da5160a299c4ce80f900f60dd46258be31ccb018c85280989b4b04541b58e65192209344c6807b031a2f8c63680651b4a41aa853c5e90d11429600381089ccb39945294e0980c63822851c6010ca9426e84d90a1a12e2c1284dc11521362634529807b06d206346368be3213f38b40328098a137426c1d38c9106d241e44b3509d84d6321a84dc24d212d42662b483b11bae065482d5097a10a299a84aced12127424c13a826f1909424e5f0826917bd4246848827104de2faa848cc9504f62f82847ca99155628d41d39078a0ff16543054e65849a41fa624c213188f018c7324bd397a6311c13d8c48a0d701948358098a11b33ec602827519c5422e13b8c84a1133ae4835c23d20d52dc65b88b8ea10f19fc66e5085875a41e2841c065037d41561ce905502d63812145cba318960e74035828aa10300240df507f86d6324283ec3b7078941ee00780e8a0f318ec8188d4b1aa141de03d8abea0eb159c7b1507380fa074a80ec557203941c62b5866aa0df001412f506d97f609b4611506b80760c82162c63b058941a629d861ea0cf05bc194506589222da2116c6210d460a7c1168322a02b129c64f411fa02a047a160c2830581418e15c86a3065141860ef8216a0bf0a441ce505d9bc6416e6a5820c9e3b378c78e820ca0b314b429c8482a0af08ac81e428f851e0e72818c56b20613a060cf8e80a077039481d5055873a0c8411e8e049adb35b43825045820e41120b8c1711f69405e07c83ad202d414e6258f9919211c8e39186f8a0a33e34827c219015240ba826c07104c5412e0af8171004141260d98216a08f11348175045820a0082821c15b004141061918325008e091281fc483086a120281ec2eb004140ee2ad8208864f2dec193503982be0082225c44b089a0a527fcc5310a763fe4240503780863b2281acd970b020104346503385da0e72818c0f9041d40be10b821900d6043267ec099088d) (q (ReplayFast.packedGroup 6 0x3f2c1a38bf32192383c03d83a1075e26a436890a4868f3f2c08a90c1189230d41a38f5b16d13ff61be83b71df23ff45a9868b1eb542d653b908516293d761d58f5ca0630ebc81850b39e463e147118e1d1e3e43aa143c04316760a1c57850ab9f420f12143cabf008608bc6478f231f0a1aa205bc287016e0a8a854cfd92089411e29a9046a123054c6b35087850a0e7c1c850638762418c7aa50778ae614f2838cfaf1fb205fa240c50b09510f9e2a9848307ce12020eac3a103aa16e282fc0f9171d417600c80130211402e00b8011021919961f5804c87cf0f9c254433d86ca0cf2182c143060912e625c866496d32da405f8a209ffb421c7c9cfc30d1518f62d085a70c793d762b390d498570e3c1728c2a9eb719f466e41d582ae0752368c6d108ed3cfe31d8b1a95d706445754f2f85de0d62768cd491ea93aa66a68d491fe635440798ea89d83129c6174ea98c6a0b626f7c0f31e7d369631086ac8ef319e43bc87bb1bc536260ab8669061130061dd8c008e473de43918ea8839f073c37b4c9d874e18ec2b38f2e98570d5c5fec24b05852f0e1c782f905392bae1d586831c16375a2fbcfc5034217dc5e148098b8e091a382c2c91d091b862548c888b730e842a4815703f90dde01d8178862f0ea480543118dea07f212ec04b1d8108f60ca8569067a3d6c10641d59b120c22074c0090022026202dc019001603a2021c31106f2045411e804317fa016c18840f18e0a328202dcfaf05d2157442c8fd3077207bc1ce82911ce2057c6f78d751fb2361c7d58ba31b5242dc02d8317190e324413590a917c5016e85b82e906ae20247e8802104ba17a4032909120ba28d2021c31106f2016c08a823d17fa0c4417483b900860f140ea855910b219cc35180f103e614ec2418ebf1bee0c82078c2e90ab2216433983b9008635d46f7839d1b520b2c1ab90b701e2002400290fb0d0a06ec10c85350902120c1f484a883ab2ff418883b9022a08f417480430b71016e08a823d17fa0c4417483b900863c54871805b0ab2216435181d503ea07cc29d8b87090636941e78ebf20ba0c8411382571f25075611e831105d2156442c8bfd077236a41ab90b7035207543708bcb157d016e1888115047a2ff417483b90086071419582bb05ee2bac8728b87073a36a416682cb216e30ac6188c2703aa016c2ef8bd104aa09bc1bb40438086039c0fa8ffc8087010c02083208d3703b461a43118d362ff418883bd17460f0c5fe83110d363eac86c811521d242ca5d1c31d078916e611e811515d616e234dc23d0d362e8c76890c68d371a6c86c8ba3047a3b44616469b97fa0c441de8ba3047a3f0c1bf8af10d161a6c6168ca7017a43325d1cc9d0786045411e8ba3218a41da64ecba321b2440a5d1cbfd06220ef47e1837f0d161a6c653879b8cfe42e234dd05f169d16e62538e11185d0c5e15d82f7062e3f4c3518da9073a321c6518c9105960b342dc8c4b194a016c2ef82510e2a36cc11c864b006e327c2398c9c86231e6c5d18311078608f46c386ab0ab243b2188c79b17460c4411e8bfd1eba361c1e1831b0cce0d848388bb7218e323c6d48da5017a326c85a856b141209b434d4ba38f36361c7ae823d21b2435c6168da5017a0ec42b58a0912ae433486e479b8f362e8c1e1831c974708f47ae879b022a431487083c317e51e6e5fe83b51eba08f408a90d91746433c882855d10b20e641768b4f21c22f8c33f90ab00c63ae4653879b05b144167ae9103847a440a5d1cbfd076a3d7486c8ba3078a1a8c65191051f5e0c5c1ce82cd194a192c3248c9f1942184422190b2a20b08f47ae90d92207045486290b3a1c22f8a7aec23d06fe3d747d58b4f1da230b482fc36b157d3d7608a823d1f560dfc076855920be1abc5bd8f5ca0bf08f482f4f5d865205bc7ae505f8ce63d765788b4f21661bcc6a48f5d14f93ff682f8ffca10343e484080eaa203259c03d8a34a1ff00140bd50fd87061ad242cd0410d5d2026404837510b103c60789088a1f700347e88325008e0c8a7fecffd1dfd43e6007800501d542ce8598a1d21ef15245b64ed19da22bc287ac01b001a039a879c56b07620832878c6730aaa1aba877c6030d353fce1d88ff2a187180c1b5869aa1673ecc50e507194862b744c190c320e2063485950ed822a03b457590c6a0ef26b483b8bf2a1d30ef487450eb8aa6120c29c84dca1d342bc0838065042507560ea90e7a11200f419050e5822a03b45758c2ca1c707c46d48bc2980b09c460250e1a0ee26b286fc29101a639a286ed0711a961ad286dc6cf0ca143661998aab06da25d279ecd51076215ac79e50898642422412250d79306290c7f88adca1ab1a0c35c50d3836206ac01050d1887e12a2867c04100860ca2866c67f141136d62a98db497c32fac5f0826d17bd432e002810c9da302f450e4e0f9da22632575ce0f13ce02fc575431d863a3caa864c95700f62762863c3c3186943168558039001e039a861c98300f62a3a860cc492153019485550a59eaa26ba707c0bd1c1d05c62ad8170a1431bd47d947758eea138a84ec4b70a7940e612583548e071c0c0e7c6f1039d081e0f7855b0e86081c81c8580a137159c3418dd7095e06447b5509586ea074a77fd0891dfe0c82847cff1169d3c762b583b11a9a352478e508986421744192507b8776) (ReplayFast.packedGroup 6 0x1f92613c3cf22a632d2414c5450a8220a2497c48d125d1d863b087849107102428c4881984e1e0242dc7f7103e45ec44048199106216c7ef881890db205c25c886ca2fb159441f517b8af2364425c517986f20f12418c84f106242143e651778a9245d63348d66a2e7006c7384f578b723d5c26240dd81ba11f27adc22f1eb545c62cf8597002a003416f826305c2182c1228bf4a2df050c2c0516d879e0f54339855509b945ae2078beaa2d307bc2ae8d6a9a47348c22c8c42a2cf0ba41bc8324a2cb0ba41bc83b306a9454e1e88cbd22a6103466851639b2215fa3efc4990fbd45861d78dcca1272fcc1358c9a9923424c648515f891e15f2892c1512249372e6e585769b0b153c1e983d522bd0a2e6c2828aa2bf07c48af4efb876e3bea8afc56f0a793f0e1de8fc2a2bb14ac2c0515b8ece130a8acc4751b0d455e1de8218a29f13bc8a7515587a20f3c8aa8cab082232ba8aac40b082e32e28a9c40922a3167c2cb8608982b106c60a50e186f643821c8c22104460e428a7c59f0b521a1a8a6c67d0d31452e24688a4a29316245db85830b0e35aa1a1c4430c210cfe1a1833ea27316442cd86329f27019c7394df580a2046c20e8086811b014c04646c39aae379436182529be3015c0148df0811b00a40e582750111009e013826f011a37d489c4f438ce63d2a2dbcf431f2500c62db8030a28712345aa4ab18c06180455851218a9e4482807c065201d2fe6216813117f1017602e8e3aa273015c8a14031806244e28a3cde50bae0fe28a2c057004e450e0e68088a28303a40bf4ee3808e3b8a046c26f011944fe31d8a908cb304c40504339843e196419c858f04ab1c6412a4eef80a6072c777513d8056377a6e3c5b3083636e20c4c1890d7d1a366e38dfc863f0494346404b80960c7a89dc64919a90096012811d010d44e622c83e29ddf106c777513789ae3ba289ac67d1605223e33e888ea26713d478b51318b221a1a5fbc06717ed3a3674684dc990b2f8413c82731909073e0a881cf0f1944be2a08bcca25b18ec6e7508d8ade0edc10b470d8e1a3b7a5fdd08d04de09a45fd4ff780523fda81bc2b1206d37f62f28dfc9923321c648826b17c508ee01b823aa257154c2414bff84d22ffa894c5650afa372c6f14bc58ac62f12497c493093224ba893c06704c543fe00890fea24b3eec0fd4347876e0d1a891c18d07520a92890c6bb0d55447e2a88208a0330e6480c4aeb85ce2baa7a5c2e906f63d2a329c653223b1b3c3c2511b9b9615fa88cc54511b53b763148edc8cdf18b433786ae8f870a143e18f62a22f15842bd5115874207f2889c06d1b8544461d78bc68bc7090412180050b22178a85ec54b21790c0e01983029fb7170c72544b987423f6a179c2f30971443e0148c88890b09cc24243e1878e0f827c4c54f1f1139760358e5c8f6f159c3db472d87561cb26e6c5631b9a15ea883c4f5220d44361918e890641442e1d181fe9d07089c74144b782b612da866c0f9219944260388e14a20f01cc2025105801e00140734bd5883a23d223cc47917a9440e2a1854115692f165e2857ca203005c00480eaa1df15743574ef19de2111a876c0af07390bae00482eb02c64222473cfcf11cd40460f89010a1d7412c2c04ce18a86150458844b7896e3382872c5430a8224e2870c1a9216d437664f8cbf04f62fa286dc55d206943667e789288b8f170c2e38322a1af19fc50350d58d9a1a7a821c5450a82275246acfcf11a940ae7e886ae978f158c5e34f319e621a82766c8e1119a3f7c4754cf781b20082670c2eb1d99134665f8cc50d2e327a078c0f1190d133626884cc99bf01048214c278dea3f7a604c5cb07d92f562e5902a97a32f545e88c2f022e2fa25e8c11902362f425fcc06917ef00f404e4bd5989a309c08e8bd4854b1594152820c97eb2fe46048bf704da09e45fa4c0997f209ec1388bf497ef2fdc1398cde97f32fe4604826904ea2fd2604ccf704d630225fccce519c209bc5fc459d8b3a12ea867c06b00da42da81ec1ef0dff35d481e839c841f15f437f820ea19b0eb41c350cb8ac2138a814c00f205143262d485970ce91c8e06386270e45431e6438f1b1941421e6a886271f2b436c3df4e138c763e526d2c28505851ae654c86b9155514c62988da516e51eae3d585e71c25075633481d48e53063c3818bc88d7318ec2b581ed05ce0eac84382850f761c0439486b9041a0ce416150c185ce421a85cc1a504ae0d6a85ace231e3e080a1a5c34b1b510bf601582fca153155c6cb4ffda0ba3ff42d6504980d606ea7a7cf4f073906e682481b89e9f0d347a750a5800e432a83cc007000a042a824c01700220422811c26919113ff65bf801b02113d6e301837119c93d3e09e866305e93d362538c3c847b0b9c1d4823c84030e841004e659f5e05648548fc484031524100433b849a0dac811833a9c1f18ec54c4c9d83d607b44e24c498cce2afc8778b4e9353156c0b28fb4908f180c37ccf310d3d1b461428c9c86c70d8c1d78f4c868f15c4824428780862cec1438f51050e0b6c14383470da22efc85a8b1b09222afc31d83af20f227141d084770c063d3c37c46d1876e3ff41e24347850e3d445df82db068e1b445f99101210a383a368cabf022a0284732884718a630d408c86031992110c6684347957e010c1db907d0702)))) (q (q (ReplayFast.packedGroup 6 0x5400d801f0216003416d918d171d007e0f8800d8d1e22cc00f800d22a61a3c459856301ba2004412854522f644447e7888510f2358c445401f84c6007c34788b322fa0bd4277857a851f0ecc382401f801a007c33f828e803f1a3c4598263003e19dc1db81f10b3e1fa444785711ad614fc2ac87d10fbe1fce2bf87ef8efe35242cb47e986f236f22cfc68f116612642bf877f0f02352437a886d0b2f158c7b1428f8cee19f43f9426385b60372006c0dd05b60a3c2cf801504c6183c2cb860b0cee20c43f4888f001a0f0c804400d9062167c2cb801504c6182c0068bcb0a0a02723f4c37d06b607745e5460f8cee3be4307888e8d4b1264321c3af22590a3e14785a981ba0b6c00fc01f002a003400d8e82851f1a942d280dd05b60a3c3f445a58b3e16a477c8686851f037416d85a50b3e165c2d48ffd0fde0a3c32147ef81f220fa3f4c68f1166205c41a84990a8a44a2352c0dd0b3e165c16d860b0d4a213c3018cce8d4b167c2cb80dd05b60a3c2d285a90d4a3ff43e9cc9919ae0afc62846a58d1e22cc2cf85970c16126430787d30c061a923e9c28f0c7634ea3e8cfcf10e513be3bf8d4d01ba0b6c3f2883f206221e21eac56322bd060e6e58f2881bb13bc412868f1166060c06e88010a8a201c3c086f509720f543e987d1074607f43c6814322da1fa21eac68f1166151440387810dea3ecc43443cf828607f206ec8690d1e22cc3fb85450fde0374243818309de201c3c086f50aaa0f3c1ea83a3221607f405a814309ba45b42b187fb093a44ac42d86a3184d1fee7ef881922c61fea403c0dd090e1a3c2bf88b28fef13bc41247ef8d1e060c06e87ef093a1fdc403888311391fde347818311061fda403c68f116613bc41480dd090e1fbc2b18183093a15e43c086f51106207c43087f187461e323f7c68f1166158c27788290306037424385790f021bd440387f10fde3f7c3fd48079052209445288ad10d2031c892470586f23b6a277c0dd09de04bc6c344ef8aba45cc2ae88570d5e203c86491690d1e07bc0c185a50036201c1bc885d052a144c2778704900f0374347880690bb165c2d483b31e19215e8ac80dc90ab0ec45e4480f901e155c00d8e7101ba155c0978d9690a741b413582791a05212e8498c8e90273a741ce480f8aae03746cb84750b02136435748079166121c2bf877f1a923ca444547db8ae237142c047cda1421e02352c8531ed215fa307c37d03420d6a0c1c18301ba1a3c459860f0d4a1f6c42587cd1b4e204a3edc59f0b2e182c0068245002a389404e84411c491f0e33f91288d4b0df41bf83c30b3e16a4344800d0b2e09146478cdd0cfe2172307c20503060374006801b1b0e15747d580eb08ea432435743d387460f461d787c285eb151488c8817210a203a0c1c0dd090e1a3c45983d3079e04c416f812f03060f0c8b8884b109e158c7a386210c4e362c42b4183802a007c006801b05be3a0c06e81310b2e0914243868f1166167c30582f51096213c2b18f470c42189c0c1885685eb007c2d48bf5177a0df41bf82f510fd03be2b18f4681bb183c06e87db01de167c2cb83d1079e43d42ad858103c61a9206ec0dd10d1183e07787db0c1e167c2cb83d1079e04ac352c60b088d0376077868f11661a9440380dd22a5201e077860f016a1a3c45988250a8a0e8c0ff86f50f022f32352c7db19fa03bc30787db08121144147859707a200341e78cad196e330c3528ee10e8a379472b812518991f6e44c915122a9183e1e983cf08fa462c23f40ef8d1e22cc077880701de167c2cb860f0b4a165c319886301de0f441e78d271a3e34c420687db07a2349c1e78d1f081a165c00f8015001a006c16f8e83048a2e2c42a47db912a2184006801b01d638643ed4863982203bc8aa88610c4e2252077c597001a227c07786a5848a3222077c5a50b2e18cc44f80ef07a20f3c6088447113e1a9461f8869001a006c14d8863187530fe35283d1079e304422385a50b2e18cc44f828f001a006c68583c31a1209dc425829b10c630fa685c6490d49218e09580ea8d4b16942cb8633113e30446988baf10c634dc3528d6b0786342c34a914f19a9218e34b83c31a1503be00683cf00363ec469c80ef1a46218c6214da78ac63efa6c2c6271e8d30462cf85970c15227e347914b1165218e14d88628d1f1aec2a7868e90ff0efc16f887e9073104420e8c108d1f463c2b68537229244846c2859f0b2e007c00a800d0d1e369c7ce83790376091c86482650a0e356c04f915510aa1fdc41c889f190a063c6394da78b3e16a4343888f19b91a3e8c7856d1b0a167c2d483c5076a0ecc347888f003e00540e1859f1b4e006c089828f18ee335c6288e8f1931463e8a4858aa31b20fc43c80f90fc9201e452848911311fce1e883d50fe6201c2b881b509f1458e8b184b8a2af040c8ab40dd87a60f3c06e518b8b4a165c8c4c5590c6544ae1e983cf2255461e79584d91f5d33f62cf859707a2005400683cf19f9194e329857ea30b0e2c1c182a2911f19fc44751838762373212ac2550ead20662d285970c6643c440c4cfd8c1633f2391c3a30e4531163018c44a1eb0f4c1e790f50ab211f206ec55b01b91f7e24687dea30315148bd5155a2aa0f441e78cad22ff32dc2068cbe90ff169400d839d05c20a5242ec87f10a608bc42e51538932) (q (ReplayFast.packedGroup 6 0xffc2c984ed07e12bae3848c988423043410890ec90fb1a8c66e48718e1232ea400c4131001217621c8610909b13d463b44859bfe32ea08ec11d186602a40928e330c9e335208ec0f3176621345f8841d023a1934242484d80c6049c21d884c90a30f0c66e484d807e0272424ce3110871a5c66d4833998e0e9c66b481584f62fc2408ce8b19ae329c13b8c8d200e44ea405ccdd0fd70f0c65347e98e8e007c61987e1801a31821f8c3f107e6132e2378465099614f23efc53d09d2160c28847c9801200140df4713807a1c4a2f3c5e70c191f0e25c8d910f2507ee2a481fa8da3055c8bb468984f63bba331c41718290d961b28aea845708ac331466f8076403a31fc3b30fd116ae22287de80bb104402e446d8ab219ba11dc5bf047510b6236885c874f10b46d1433b874e0cea1c4c38918550f8601a83e08b4f0e7c36845a1a05242022ccc3a71c250e1600590fa85e70e145e1400184ea0002009c541157615144e985990b4214fc337888b0026146c24c857f0efe35346a4866b20622a9454a8ff321e635446f180f3030a18d433b90df115a35ec12b82590042147c17985ac8b43150c55945998a8a274c2cc820512e116662a08aba874b409c7d842bf89320a2e2bf8f670efd05a60b4903a84533f041c0422585de066c70b410b99b20afc629410982160f042d0810b0b3204243058227045208ac112839d078640345d641098212169c2d0822904560a2c1ce82df0c7e213431d8bb085170f04085c2290456042c5db839c8217042c08482df0766169c2d0863f0b32089c2d582250d12182c145867f19e6341c1368d3e851721c431d8f968217042416f85a70b4218fc1d985ab109a214431d86891e69042600987e080b735bc64c40198ac63eea009c10b00262f3400c84990782361c08a85a70b32016c7a890270c65006608a83c10fd5004e00982db022a002c00c80e7076a35d42d08599044e08945cf8b871022182c80040139822042c009887d210a210a009cc11021604542d385a100260e941d9863f05161f0c084880b090e1f223e1cc1100260ecc145811520ba03e41e08c52851720cc40a88710a8a12643e140139822045482e85a70b42089c1158d75002618fc24c8bb1105a33f44198545225219dc14583c306ad20b65d08b8f057e2ec2009cd75022a304482e800b002614c45c0905f1059016e7d8805a8c7b0e8423b428b8cfe18ec438410b8d76042c5e685a70b4216ac4248c11076a1a2431f811520ba32a2085cd1f022a002c11480130456042c1d98f9d073a0264145410b8b561684344863d0026006408a8c110216089c1148d23076a0b62691c63d0026006408a8c1102161aec654c227176e314c66e8cd9193635d415f83bf195221c2608c1f11821347e08a86bb00b5342e6568c15197d1f262a2912c8213004c00c8109044e20cc3e488430932313464982bf1985342681880f91ad9334e6698cc30c9e333267ec63b102933de257888299bf352c8794c858dea12e261fc5650cd530ee2b186b6984f02f40fc4c11876e35d200ec2270026007411581bb20f606fa5f0cc8517c232541358c8a80b7002c00c80e7177e016a5e6c1ef1ae921260f78848977b045c5f94849876635d2408c849017a204219ec2e706792e2e2498930886f129c254843709052dc624c88c6961312344d24813876e15bc858908d0f6607c47c386bb078a391440948b388ba149c26148ad85263b72452c18f0549227e1de81030425227633487b691331ba4090488f8aa23c644478580912b158443644c58cd21312447d08d001a1eca445c55d02e63ed2442c4af0af21d9c26247038e060832441c54902ae3d5a43fc18f16e121e620c8746855b0ab41ce46638bd2198c2d647eb850e1faa2f7c09701220082006c0a9008200320bec5ef0d5a185c0be487380de100208dccc718a2046c5f8486d8a8215ea434c54d093e162a431c19b034a1d7a2f9c5f305a60cfc1304861808a11e41fa85cf0d5d217630c80ad089d00360068d4e868f00341a3485b801a43aa42bc00d2055213e00690568dff003437f483f801a40f241ac00d19bd20c6006904a905300348694825801a3a0240fc00d1cc9081e0068206903300348224817801a38020d9c00d0365203e0068d9e900f00347e847db801a368238ac00d1c09147e006851e82fb00340be45ad801a16b2010c00d004116d620c8f708107014c0e5808284a7176402a827500521c5412985b506da02222dac5b51d761b5a38ac0550b6a09d401487150e2e36cc36c823906e6022218fc2b5063d121602a84850fb5200608d8dec8ff7011c76247f789ae36ea1acceaf06b2097a3f2c2dd01391f7e0338e748e8f39443a380248fb701547fb47d18c762c623dcc63b16111e562fc910683f705440fd4753814e1d4a3b4c22f05411d7e00680cf19ed1c1600680d70f711a3e6368be3038e3162307c0090f2916a624991428b4b114424491428b3f08742df80371ed913be0818fc485fb0ba478e42f58ed21d7a131c4931b963d8a06ec57122ad007e13a82fc801b003417080dc8037418483e400d801a1f9200ac3b11f722f22006c0dd0d1e22cc006801b0b521bec3ef80150c1e16942538cc68037003406e868f002a15748b487db0f39005600680dd0036005408582db0d1e22cc8a986fb094e4634626400d81ba) (ReplayFast.packedGroup 6 0x7140e58115010631dc7178cbb1bfa137c72e401f803e32ec01a8e2f18ed00d60058c8d000232641378055005232cc197805f049e177c15d8cd71c9e335401890371865007e0058c8d000232641378055005232cc0158bb50efa3c3c7248c7705760cac00f87570db600d4044808718c2071408a8047026e3c2466d85bb1b7212f40bf831300d6020e0058c8d00023264137805500f2046c046843f0bcd01ae03582110371007e0008dff1931002e0008c9904de01540148cb3005616fc041801f18c2002c36b86d51b2636cc6f28b8304723b7c14b82f905f60214663808b08561212045ccdb0b860a5c0148cb31dc211441f28de51aae000464c85bf043e0f1c5d98c51011a022c66a80310532188c619812f21f236c465d85e51e1e37f435e82bd095e1cfc32d408d9932335c3e98ed8810b00a46598ee108a2000464c805500561d1c2da8c3319aa0104735831f19ae3b5c628400b8002326402a80291966020c00f8c6104de0d840158079011a02240438c77038a045409b8e2f19760214663811b0fd2002c00e8bb909be1d446fe4085805232cc2df843f010a08e476f82f719b6356c26c8fc8810b1c3c3a58eb71dc1020e0008c9904de00a4659802b0812103c20c8cbb198e17ac7178c771ab6336c76f870f0db23374041804b8b12011608a84a8806b103c8a240019c56011463080291966012c5f88cc70832047408c8ca70002323406580351cbe40dc6288c3300a2029c22b80850dae364c36e83e3019216341f0411d9cbe046a08cc04b17e20d1463b8053005232cc20c80cb008a318401a80850dae364c25f811c8197012c5f8804518c207340e38ca7068a31da025c029196601146308035176a3b2c0338c8d1b860aec0258c331cbe31440538343198e115c08c8e8b19ae04b4065829b19aa404c20484330ea632ea096c6df0e92192c7288cd50812404a025c067025a397c025412d888604b2025cc5100ce331c02584031975012e0228c610bda012c2228d5b19b5012e0148cb3081612fc3a28de51cae3a2c66b4045808a16ac5f840459c56331c0148cb3176a01e40158419008a31dc029804b191a3b943fd8ef7194e01b466d81cb023616ec04286d71b260f8c22a845719aa2dec619404b808a31dc7158cc7101600a46598419005604ec0468cdb0dae364c2da824a808b011426f85ed00e2012c2038cba80972ed403887fb191a0d1465385ed209a012c09b8029196638ac6638419005601e4113805710f21fa4619811b0082021c36b81d9177104ee04682750e1901164288044823b3f6c66d40458c2201142178cba808b10240148cb30b562fc40158ca70bda015c0229113209a31dc0e5843f023639b2022ce5f194e16ac5f8804b081210fc022404b976a09d464680471d92202416783131ac101165f88057005232cc015811b07ee021a014c045023a00a4025843b17e1012e022804b023b391c667404b8096047464c404b90a209cc0148409008a329c1298c8d009604ec61982b11fa6210a025c0450daa355c72a869718ee336c09b8b991fa61bec025413b80aa10240128435198d0476014811d19ae10d4663864f1c36335208ec029086a00be3268cc6805301147448cdb0d2e01140149137191900a6653802f17e200a464c811d082a21c208ec0291932089c18180451d12336c02481e509ae37541f98f61155e16442c985190a9a19a442b8a9a805301140f28029005e2fc40228049176a135c6ea83f30b22047420a841d1976331c7738404823b011402484d71ec233546ea802f17e201542ec8303176a25b40c4811d08e61194237813b18661f7c11b8cbb0e161b0c09b8c768313193c6634029805e2fc41818045009200440148cbb00de135c08e8dd502f6331c08d8f7b17a9047602484d71baa05ec239846f1b2d00a600880550bb200a418180451d12336c2d8841512da0474663818918a201ac63b86c30e163c0c3fb41898bba335c0c488f5022e30cc23984a4831304540978df118660a5c14d8fe719a904762ec8029023900be10e8303008a01247c981db1ce6078464c8c77009e018c03480a118a232ec1e486590256331c619841100ba029c017896d0ea2062471c4303808a0d4c6538303191a09e41368bf11f263262181c5d31dc5011642e8ccf10a2329c181804506a709ec13b827117e2323464c803f1c621c4c2e98ee9048a091c03387e51e964092022c851194e217466788430606011465d8851194e21746678c611c6213545f88ee9082a45147ff8c8c8607011465d8851194e21746678c61081210ec5f8827b00ae0d4c8a2404590a2329c42e8ccf084e01146468ee909aa210a128d13318ed01164288ca710ba333c022884917e101161288851194e21746678303193201141294303884e1c22128c851194e21746678c61176a175c2ec85d51976326466b84271d863bac3d08e8b05a6323463b84df17e2367439c8053038e04d419586ea849721f466a411d823a2004628404588122174667826d0496015420a841d1976331c1f88007000a01142798c3306061c2c6ab825105763b543e9430398c20c0c11b8cdb171a33521f8cbb5084a33541f88297053630cc3c88473025e164477990f91ba2133c274840487e3109466a885d199e09b46308033176a1dec3858d5704a20aec1f884ed8c92335a1f8c5f10c82))) (q (ReplayFast.packedGroup 6 0xedc84683c503be1404409433986720a6214ac6c505290cbe280850d065e201419fc569079a0f2433e833909c50cbe28088af0ad20cbc19cc7730f7a3d92197c3cd0792063c27242958ee20a52193c07b06de074a192c4c70a3a132218fc6670d410c4e2bf86e91f990c368788673064d0c0e6898c2304de340a17dc2e906490be655b862715190b3e1258d910c790af61e583cd0d890a6628e851b052b19f4271427f8c52020a136c1b91b2d09562388c088243180c03d83751ea619540e88121050209fc350869f0c2a18e402c85bd0671094e367871d0dce180c03d8fcd06ea3d4c14d828084a3158c2be424f83423f140f480fd0202022a125c54307a908e66128d1704de341211bc12b052202ca0bcc02102f205fc06890a8844f0e4c6bc421f8f723362108c0db1ef644e47d8406180c209546ff4109821208444a78157134108460a78153141d04264fb898f02a22cb2006c1090019081e08485ee83c30424431417d821205f20edc109111d06e60848704836704243af418982120d1a09dc10910b504de0848856825b042441a411d821220c208cc109105103ee08488248197042440f40c98212081a053c1091031026e0848816811b04240d9408b8212203a044c109100d021e08487da810b042428f4083821216b2010c109004101d672986aa80bf14ac10b405d8d02000202dd1890d5501565fd8cfb19d609ac607405399a209b464d404b84d2340a022cd1319f609b4675403190a641b4671827319d900be33f8000805319f4000402598a62ef461a401f8ab21aba00ec67d0df23d52007c34f06920e72005c059014e03ea000c02919660004667800b0812103420b841b1976331c5f8800f0e122fe402d400f8002333c0148cb30016106c5f88417198e103465d800f17f23232007c851194e002c2048029196600046678417198e103465d804508362fc403487090262326404d8c610e721c2c6ab805f04a1002e0148cb30002333c0078bf1005e331c4288ca700161b5c6c9913d19aa3374351884280170004014800f003e00bc2238cc719662fc4015800b199e37d4628806f003a015464c85f900610076000801f0052003c017844717e221446538cb3199e1a2463b84f50056002c6638df518a2022401281c5039a30cc00e87e0805f33743f5800f17e2012c65d8057001600a4659802b00a602240e28001199e175c02e87451bca3f9426f801f005e126c28991450d2e318426c8cda80bb0004667800f17e200a4659802b16fa1144017c00f17e2012c65d8057001600a4659802b00a6021c08a802f094d014e0008ccf009632ec014800f19662fc48a386d4809710a400f4047a2ba085a018c053109a101a007c001199e003c66a80310311003e00f804b200e32340078cd71d1632640238001199e007c2188cbb00ba37ec62840318882007a007c001199e01d400f400b803e0004667800b19aa003c66b803117e201d6326804b8882331a018c031193200046678bb504f609e4653804b191900c60008031199d003e0008ccf001e3264018c27304da2fc48038c8c801f00046678bb5001e012c7458c8d04f22fc2005c01f0002333c0058c9904e62fc422081888017007c0008ccf0016323413c8bf11d161104041400b8002333c00587a309d9003e0008ccf194e204440a400b8002333c0148cb3176a003c002806d00ce01d46288bf1197609ec653808505620a9c61985f3001600c2042c241048a0c342c885931b52098414a833e8097173415984db0486001c002830d04ca36a42cd8295067e097a022c001199e1764575401f8002333c0148cb3003e2fc401580451b262df42288dc71b6616cc301804b198e115c3268ddf1866335c66a8cdd056a185c351863319b6173433482391919012e00f8bf1008a00046678029196600ac6c98b7d08a23f8466e4045803e2fc40008ccf005232cc3a8804504e617f464c870907f232ea022c6d7005232cc00f8bf10056337402281c5011201540298057193231dc3ca8cba808b1b5c0148cb3003e2fc40158001199e17ec0428cbb0096335c3268cc70b12145c27a8c7700a60114043404b805232cc00f8bf1005600046678e9718a201446fa80870096331a042c751005232cc00f83f917e100be2c48cdc803f2ab400f8c990002333c0428c8d04ee329c7458cd703ce19640174085803e32645fb8001199e3a2c0988083805e335a01ec2ef1f45007e00f8c8d007a401c66a403d803e323401e8001199e00a4659864f198e2fe40988659197602740418d93006230cc15890f9220a3a64120408380c21d4471d401f8002333c00f8cbb0106335432786491065020e0008ccf04da007c65d8069010621f466d4083805232cc5c48e7518c1011e0148cb3006e0004667826d0b661d446c98db316fa0f943bd823908a212f414b862705ee19a466a8f0119b500d62d18632803f01840148cb30002333c00f8cc7026238ec01b826d0ea21d5c6d987190ef63c3c14b8e9e803f00a465980370002333c13685b31d4623d40958127186631446bb8e3f00b9002e7558cd6800300045f884450c2100064058001193201540148cb3005609bc005801f0e2e1b643aa8089039631dc71784848017002c6468029196610242078cbb0bd6183200fc001193209bc02a8029196600ac00f87450e9a379436d8089010e) (q (ReplayFast.packedGroup 6 0x6141ad82571e3a0bbc07044f38d4a2942276c67f14c91396168835a89c70ba487144c785d217da260cf9904be01c474944bf8c063e3c1b88f908917437c0104485851e442431f400d9f5e00346c344718926428a00dc56f076e1aec00d881288df04f403881be88cb1a2c017445d8d762e8a22dc8811d8d0e561ca8f1c883f1c043dd8de321e60f3633b8185051d0f2e1d9837905f9017e02f841f0a8a07ac1e683cb0ac63aca22ac14f06e635a2221c0b50286080a136c3b70ae209b477d421b8ae2023410d44338bd20fe61a9860a87e3069c1c643c981220e366c380e181a6038401043538b8617048774173850a355202fc05f115e0d4c20f882302e60cbc41e4173871a3dec0b987e3093215fc842878510ee0b6c43387ff078f094c009438d9146150c0b943539046107c2b1838d06a6050c7d7438d904608144554353878e0f342a0915b10d90d26259855709fa19cc8788175203a396426e432f8ae23bec1db8d871f5e09b6006821682e70f341e581ed0aca3aca02fc82300be0cbc136817306921fb419788a90aba0cbc10285811b2e22d40a180b509220fe21a4c26d114605cc3f18561078e0f2c24785431b0e02d422e417380be081402f826d06923ebc7ec815906a60e340b98faf02860f1c1e683c909861d943b790cb107a3ebc0ac8fd9068e1a0c444438d9f5e05640a18fd9065e0f1c1e683c9116a211426183470eca22443b785670d06138a1a9c32f071a22d42a388a882e721041a3888d0d0605ca1a4c26d06920d4c1c6c5410a86229a1a9c26d069215a41a9877f0af50d4e2b481ed079a0f2c39e43498ad207b419783c7079a0f2c45a88a91f5e151c0a183f0867f040419f43479f8a0a5419fc0fd00410a661de80a7042509b602f82050ab6357c7d7814305320d4c1a3833f0a820eac1d7826c85330cbc1e383c9116a221c334835305320d2419242bd8d22195a136c88d1082032c43d405f80be1ffa0d5c2950776155c10981ab04d90a560808fc080bf017c41141738ac20f341e490cb057a1dcc1c68fa880bf110c20f8295031e061402f85810aae1094420405f831e20f40c2818f00be10cc7bd81911d26116c04d8455114d017e0b980411082365c1db805e8867050c0c2818f032215842328e9310821f2c2ab8f371b2e20dc05a846f08e210cc2bf44718f061bc4193882e88df0f1c1e58543091e11762bd876108b9119622d809b1155116e0c2801100de01b422d817f22ca223222dc3c70792135c6554457876e07bc7d88f511c8a0b8c1ce8139014d11562a183528887107c411856107920f3427287730f0615ec2a184430afd0f8633e83e0888712644518f7b0fc510ce41d8f7b09321f2a1fac55d10c2080c0248b9907ea172c877442782322e5214ac295083f0cbc4584295852a12f426f841e852b150414a441f865e0f1c1e48ba9083e2e92212c3b7008d107e213851087f30f1c1e683cb083d0d4e14a838d068d0af61e683c905790ce635d9186865f0ce478c832f078e1aec7c38e5919690ce61fc833906a620ac19f880c87c30dcc34e433987f20f840f5833905291016300869886730f2419c883c87f30f8433e835310260edc2db8000852b0f341e483cb0ace0a521f0c8af06a70cbc1e383c909f60d4c202845107f210948468fcb09ea13dc17083e1111a21ac33f80c71a3a3bcc61c442587c20fe41a984050a9607ac27d83cd079621042b5873d0de63f7c170886a88070ecc1bc86bb07890f8635d84050ada153c1f084870b150fe61a984050a9607ac201850309f60f1c1e683cb0fce1f1421281510f960fe4261440586a6100c28184fb078e0f3420287dd0fce1f142a4815109861db437e87f10f9e10ae35d8bbe884b13ec20187e706a6140c3e2815103ee0f1c1e4908d1f9613d427b81ad0fae19fc68e8df718c910162b686bb10d2228a1a9c353090e15b44118551085d0d4e27d8353080a0f844134405880613ec1e383cd0796154478c8581016a050c20287e7083f151c17ac45d05ea130a202c32f08a213ec20283c7083e1624656441f9e3215442b6812f0b150d4e19783c70792107c3b5875b084a10ac1a988928857100c19783c707923dec1a987d8884b107c3b5875b065e0f1c1e483531039107e201856d083e20843e386bb10d1107e20184fb083e229c7bd87e6883f15442c08143078e10aa201c50309f60f1c20f84330886115445387f908061d6432f84250a9e448441085810cce050c1924455888610cc28184fb078e115440184030eb21d7422b88271e3202d422f86211f0d115e1e383cb017e152c22e445588660f82221c433083e13ec197889311360f862a383c7079a0f2c7c391210c42199c1f04433865e225c20f848b1145107e27d88ab086610943b686fd0ed61d6c2198503065e1aec5df84430fe2217c20f840288870f1c1e487f5092e0d4a212c549078e0f3421284c088671084411442f8d76162a215c325084b199c89044218d7615342b68fa70b15107e24b885e880f19cc6b944059baa3bcc88f43f987f21d9215ec2bd1de9100e1e383c900fa10821fcc56b0e790176195805c87ef1a2c00043ed87da30242e786a687e314a426143e188b60bd426043538c02107a1a7c66911050176345805c868f0f341e4867d1eaa159c3ba432f865e0d1a1a4c76f0ec90d1e41e83458d76) (ReplayFast.packedGroup 6 0x15ec247856514e1115e27c8fd50a7240fa162c2c500410f562f5830286bf22642bf41238afe1ba409142c58e2a39a20d3c1a70589037e06880de8433123c4d241ad8ae20ef410c8217035a029a19dc5410a8629ca184c67f06750b160ce802085533ca433f83671e65092606880b30a5e365a09cc67f1c163ca208dc2db023615d4090893f177e175425385ac82370b6c1db893f0aea04845df85d500ce18ac2e9811b02723e6c78a824904a104e649f80670aea04845df862b0ba60aa46ed85750baa18ac09c811b07aa190c3c0898b163a1bd40fd41218d762dbc0908067127e286c24c85630b190af61b88ca482430b6c35d8067127e2dbc35d82bd058a0c2409085630a8a0df42be877f0f0a352436787d102221ac465286950ca90af635d82c507660aa41bc82bc85530c2424c82a8857b0c242a282e906be158c279812105790d7e80882ab063b43c4289430993e60be62cb849922350b1634582c50a8a000435285de858b1a2c86b8000857b08a42be42a98a8a155c321898a84931dfc3c08d490dea18f4327413996d2175431585d3017e046e3218b1280cf019c09c8f151f5e046c49f824903ca0f141da82c48493019c7a841c1834a3dbc85c82f10d0e12ec7e486a721dd019e49f811b027208142ae8d5f1b2e1aec033824907660df43608fd903823ebc0ac80b50aba07bc15482f901c2008405580ad1b7e12ec29e855f057a2cfc5628d8315e90be60d28f6f2172095c1cc82f10cee39e46f782d8857b3ebc0a185d50c9615f43c087850eba197c373812300f20af46488e2504b20fe215ec64b153e2b0417c86690d2d0aa65198a411b062972124c0670d76157409c8d97016a357c08d893f057a0ed4124855d1abe365c05a86bb057a3f640e0846509320f0c34580011f5e15746cb81ef05522eec6d4862303c63242154d0ef08ea327c3498cc484933ebc2ae81ef1ce202ac01ac39d17763c2c87785950069019e09c8faf02b23f642ae8d971abe081408d81ef127e0344010830907660df416d81a50f3a0ad415482b11f9235143308b7f0d0e0d4c1ad80671c4a0922184c55d1b2e1aec05a811b127e0b6c15ec6bf08ad04e67ec8faf0aba365c0f786bd057a1ab479585c921560c741c083b3230e3ad43c48e631c7a3f2409c865d04ca0d7a162c68b000217c4345800109da0b142ef42bd8d7a3ebc49f86bb057a26bc5628af506ea010c78f851b167d0af649f84990236158c49f8faf0aba365c05a86bb0d7a1a842d08689057a034c1848f1f0d3a26544b989810d870dc428dc22f0a351a761da80b50d3a0f0c288469d8dc61dfc091857d00f6004a184c3b50aba07bc09d82e906f237e412b8f6f1d0a061433b8e28857b24fc08d86bd0d123ebc2ae8d97016a1aec35085a1076a050c0f78e710afe02ac3bf87810f0a0e746fc8d490e421cc437386cf05ca048c34e82bd132a25cc4d386270ed10af67e68a9f05f2378c1b9839f057a0c22350c68b08ca158c00084ed09321a842bf45a18b42126422b46c18d7615746cb80b5023624fc22b849908ae1b046848b188d831fcc52846bf8d16000427685df0932342235ecf510df615746cb811b127e1aec2ea82db0b43168422b46a7885a41da350c77f0f0a35346a486e702461a84794899a8d4319ac03d8aa88b4302d412485a101ca1a246848313131516862bf85a10f0a34243738fcd131516b649f85ad021e315234ec98100f62a3201dc03b22811a5e55b8a8d158203045c8468992ca2904519857f04a61e122e7cdc9064d168653a854309e5115e5909085150109265199085152d08a678e877e83833eb415b90ee82371a2408d81c10be60b8a0e0c11b0aba160434490db03b23a4a08dc55d076e16047ec8d970382034c1a08f37010e046c1e284570451046e1a08f371fb21a240e0846d049215746cb80d30b02021c0b0893f03b604842d0811a824312645b7411b8786327c09080a705323f0403280710d16046c6488c9306622aa22d0c1c10aba365c2c081db08ea3714877434183b6144a0e0c6890aba0edc6cb81db03de24fc86d8e71094e3a4c05585a1001e0e746fc83410b9e0b640e090b50c6a324456282f90932194a344c1db127e1bec25382db0b9d196e33486a08cb3095c6bd42f38e420bca327cf291649192e2a0854316c9037e06f8020846b189411a82a0846708cc11a85f88007065c37780028c83030431382a28c5715142a18a148c5318bc315808283ab0b9c1b381d48c4719fc55441838ac6060a023c19902b2011a30ac3a103fd183607685dd8bba30d22fec0f7026a17e62da85bc8be7156c6c789a90b02034c0ac80fb053117c633f8ada8bdf180c1b886a08b5b16b453d45eb84f630122f3c9f3140e09344eb45df8cfe44d22eec5dd018202fc4f245dd95d202f450a45d98aca1b4c81845d5893241922e9ca210d4a27ca2e7ce110243044409045cb82ca037c10141218fa2330a02fc05f0241002e02f800a8b3f017c2cf45c180be1b02001c05f000516fe02f86c88b7b017c3bb45b780be1e3a2c7c05f0b1d16d602f86c68b67017c35f41bb9cfe06ea2d8c14f02a22cf22d6c0f9163111962328b528b57363c3a1816101a6046414c458d9f7a2bba2abc5630afa1e0437a864313e612e457d4529a16a147e1178ea08a370f0c64345119a92378c33b8d4d21e6))))) (q (q (q (ReplayFast.packedGroup 6 0xba4191862107360ab2062c16302ee0082024c0950a8615d42d284a3022209742aa84b30b2603142d681ef1e4216040248d87198632b473387b921de44e4216806b09d245fa2d6c64313de458c2d685b506f22be22d6c5ad076616d22d6c57f0efe16d452682fd15f1164e08881f1076e15c429e8efb042e1a8466180b109ea1ee422785ad0b263ce2232c6270182461222fc5430ac6190c51b845b13690256246809488b3254c7ef897e812b0254078427591b63f7c48441af817e03044f140f1804e150c2ba8111094e06bc06280f108ca1dfc3c08d4d1a921c843ae86431986293431b863921e63fcc6f180f5159601640c381b78cf2030431382a10b3e117a0d7c32f004e15fc3c086f5036e150c3214095812a06bc6644095812a06be088857f0f021bd4170812f1b0e06bc31d81b793de3f7c56541af8ca630c421a8459196103162a18274812b13f42a1809504ea173c1e18c9f018a361c0958be9039631c40db81af0371031608a85430c862c5c52689ef10ea03122e7c5430b6b190c26742758c86261a04ac111022a10241db857119863bec10b8fcb01fa0234011809517d209d426f84f709ea000465b85db0e9d09d67cc83c30d2d0126024827482730eac09c453b8ac214ea22ac49917150fc61d08454843b126410e419d833a0fc2030c5e500c1155e1d98df880bb137c02e411b804e046a29dc54111090f7e0798d5487bb009c483420d87be0f742fc40c58aca150c2be87810dea1dfc6a681fb0f1a03141c1820f041a061c00544f984be2fd2239c63b122d115e01c90ac843719cc26e402785b6009a085cf99043503560858c9a804f009c06a88f90a0a15d43088b8b095232fc303893088730f0c34e4353876645e206ac0d5004e2efc32740539096111402942798146318a12ec5750a31035601380d508ae0d4c12e84fd014109761e18b85004e09e471282b3056243c46c3825d223214e427e8b8b0aad0d4e01380d508ae15d45c2827906a63ae47ec8563223215ec3f7891686a710e428c4279804e392c2e183531ae6446413c4439878638945e085cf087235cc2e886610c5110e62538ef081ab009c22b8575078611cc06a8bcb19220acc158861f087213e434b40d5988e035421d844500961a7415982b109f311fc10e44738c2202845e5445791e2115c1d7863b0df644646e6445791e223dc1eac5430ca9086e60090bf04350f0631d916086a3124c3214279843a03c6321891680d70d4c304402785b601ac1a88027088203c2035c3510a0a0d4401383c100d6043c078840908a20a5c5f98025056211cc6478cb50f4a09e47158cd080d70d442048027078211442ba83b71df6126466483c5076e15c40f88297209e085c7e58f9900d60e0480c902d1b6e212c8104351893215d42548350878312642ba84a706a3009c66442a79e52266213bc3b31b7d099e07b80f50b69009e16d802681c70df41ad409184b20f52013c0910a0a009a048c091004e15d41e183c104ee0354087857121623f2c12f861e81ab129c1e186490c3e2e1406a84410ab218c421f84351c4a0a9c1588d8b0a6a14ec1a8845681ab18c403880d504ce370c07183e920b2362c29a84f88c93129c1e186311ae6156430f8261204a13f421f8fc91c4a0c5415885cf0a7640fa13bc0910aea129c13b810f214a15643504629862a19d227cc53b088213e230fc441087e2f2a198cfcf154d024601384090122043c2b883b71df2311c10b8fcb1f320f0c19884990d2d0cc626f8499193e324c27a84f7196e0004198868c8123009c13b8499012117662958e3681230f0c1e08c9f0bb2187c661863b06ea0dac1b8898715fe2be404881a91db63abc85b461f9d16187a2eccbd117d20ac434a42779df6176413b86fb0c51176624c85d88c53150c0098a2c8c3f1a7478284d39926408c64f44cf9f9e2bfa10dcc0120de086a13bc545002626c204ccf291545009e2ba83c3078218442548499193e09dc08790a50ae23be485882171f9602647cc8be919261a8428c84f509ee133c2698cb70002342c0138c5a84ef15d42548611093232fc1e1861f04ee04446618601227d09de65f8c9f0d3a09dc5fb8c888c3f2f4415a8cc10c92044466143d58d0a0d6a13acd471d121aba042c5550c521abc30f808484d7378c4ae403d835e00f2134cc8904d2301c1358cf484d309d45ff40f189323322025c0f1009609c4845404b991609a464a4045808a012c138827719c50c0e18183d5181e09cc67d404b809633b2353c1cb17ad1a861db857103e2085c0c480b109d51a7665f8c9f04e2324a34bcc9f17d209bc649469584ea32222ecc28d0bb22a52349c1f31b5d1a2607c8962851b190c5124249851a092227ccbcb1c4a2e14153800f09f1173e1538efc8af3054c2e785788d0f15147dd878c8b8317046684655891a190a06ac1b7035e0352327c575094e0874664463d9e522d2a077c49901dd17ae2a08a188bab156409b45d38b721bd43c0886c8b83103465e45ad996e32fc2068415195a00fc5f445a191ae24cc2dc891e8b1b190c48c45578c86244a29cc5390aae10348b545579972106c5f34539995632bc20a8be48a3707cc84e42c58092060206ac2c501aa0082279c8c111ba23240a78924843b123449b420f8aca083a028cc89043a014488785c088eb3bb487744658afe) (q (ReplayFast.packedGroup 6 0x445c3bf87811a921bd42cb809514960b6c16b43cd806e158c00c862b079917e616f8a4a83a32bdc48a8a9300f60dbc0e845b185be18ec58943cd942a0f3453a43a987521a04561458d83de361c86d8e710002084c0558f4e83a7375c0c881d2897b00645b044778a8a418c4de411f878e047a232c3c713790f361d88fcf1cfa2f1c1528b47079a2cd20d5c295013606aa229c7070f823d721f2c1251b0d0c3600c80670c1905d61748175061a407218fc5750a250ade2d889fb02a6287a156c2910ca908ee1c58640806f17e400c8575055a1574229848f04961e143c186e70de20c7c2c08d870286129c28b85131b8a135c20484bd1e6e43bc6628cad056e32241f280370e9a1b2c11d82972006436c76f8b931d2508ee5c1832704750c7e22984650032019c2a183c704961dfc6a490751eaa0e0c1c5824b0f061b3437887850d9e1c7437387810e42123c320831e88cb114c125877f1a921e0c36686f10f0a1b3c38e86e7091e150c00c806720ea006403383c705b6017c146445fa0ea2892229c01900ce117c2ae81ef0aea11941db85811b0e436c738821d21f2440474980ab08a637140df800f21de0b6489c8daa88cb00642a18067078e23b222fc01900ce087416d84538ac6150c2bb877f1a9241d448b41d38d063daa0e8c1d303a2050c0c28424855b17e42c685630a8615ec3c086f50c9e117c2c682ad08a611dc22985430ac615ec4f187810e421dfc6a484651ea9114e2a185630af61dfc6a48dd70f02114c46d46298efe352483a44538dea158c8c08fdf1202240c1bc82e92022114c485867321e20c8c30d8dac88a7197c37a8543095e05440fd8fd708a6130a23bc5430ac611dc2bd458d891a0b6c22f858d0a8618a4346c64313dd18a62b1854308ee15da2c6c54305b6158c2bb877f1a92375c3c086f50d1a18a48c08643121e0de430f878d03fa163434ac1430ce60bea346c6431221198602f89c88c53190c46844778efe35243c086f508ed117e00c860c855b158c2a180190c1a0f1c2bd87810f0a1e0c37a86e70e3a1b3c37886cd055a3b34247866108bd0ab600c860d0a860f1c246864305b6150c2b1857b0f021bd44da88e3055a02fc0fd8a4e88ef11dc30fc3831ea9183649f812102361832182c61f0f090a7e1cf836f045e1da414f80b5071e0c122fcc6290ac6150c00c85f90d2a123476386430efe35243468dd705be2bfa346c48d0a86190c3464695852a15d42f2c5e50a2517e600c82df0ac63b1c3c286cf091a150c32182e10d2a0f1c51b85f905191a5624685430c862c62314c6290d2a0b7c2a185610af61dfc6a4859713dd1a5616f85430ac215ec22d877f1a92165c1708aca8c530064314468d85be2c62314c5630a86123476386430f0a1b3c31489f305b6275c2fc89e48c53116c16f82e1159d062e6eb818a88b31a2c01443c7876222920c5d075148d012633e91108033012400c89a4809301240c58019078e0cbc06e8499004e11642a289e10afe1e1412989d088b3037401384a2878f062c19780190092062c06e856311b2446473e90d9036a24820c5c6290032062c1e388eb093215fc0db8a2c878f18a400c821d08b21a342bf8785078e24da346c02715cd116600c821d0ac6009c2be893715ce1e141298ab28317158c31480270032062c4de8a3d1f7e23aa0c5c629003208740c542d7947a1fc41d181fd14e6050c3399166831715fc3bf8d4d1a9243cc6f1818503163fc433b828f1689062e50891631661047e7e78a60812b26f479d8a588033123434680950316009c19785430032116204ac68d043a0254197818a812b1a34013857501da025408f80c11d81047e04a868d004e01240c583bd04961e143c186e70e3a1b3c37886cd023e0aec02f89c6823f092c3c286e70ae202fc08f40958d1a025434685430ac615f43c087850dea1b3c7ef86271ea6233a0dac1f1180206d42ab82d722c91a460c189cc8d1b062c2b891570091062e346818b12c51a36246818b0c52009c2a185650afa1e14367897f0c4e3d4c4b846498d2209d63518cc48317192413a848f03161e14373868d200628ba346c0490c52009c3c286e70e3a1b3c3c186f10d9a062c13a848f05760c7a330c2bb091e0c7c7ef900313610c7e02f8a2284eb062c31488ec831709d4314818b0d1906de3c186cd0f0a1b3c7a9860306ea188418f418b891e1dfc6a48027009215d46a88de30cc2176c3bf8d4d1fe603d487981870316159433587810c6e123c3ae8721036e2b62346c275091e18a4013857501da129c0d78c2e84eb18a410e82750efe35342b2866b009215d449586619a92378c33b8d510c6a35347f980f321e606146bd825904ae07bc8578265094e327c0e58be884eb1e0437a8629004e09d232ac3b91bf1193e2478274860b0c14101431f863e43ba324c5631d8d18a616f80488c3f1b3c7a94609891a17e63138f528bcb42a40b081b88ba30e8c0638627091a173c3928f788b9f150c3b187411f0516d67d781ef0766155c34990708b5b06341b687028b530ebc86045a59b221fc22c9c1b5051d128e10e893715ce2844216c7cd0afd01260248b0f078215045af85970f821d8c27e85a90afd0e6e31d8dcc81e32bdc79d89ec812b009c4844049812a012449780f0855b150c22f89b512ba060c8b18a47148a0ecc878867306f2) (ReplayFast.packedGroup 6 0x131c14f40d984fa057c1db81f1069e0cd414f8efb0ae2037408580fd042e04440c4818502ea03644d682c51e7e325c0e78b1b049a2afa0e7ca0915562d441d18375039d05d608882ed1e7e05d21a7c15f04fa3f2c19ec2e906f2119428942ed822226b43448f3f06ea3292162d0f11b6a119c340427d82be09f477c83b7053e3f140d08d5d06fa0f940948127024a07a42958535049e13bc1b785f708fa0bbc162427d85be0bb42ac815f022209f414f8efb0202049c1c08f7d04be324455f427d9f9609f44cb8afd167e2a841d783750c06007213ec27d13590bb616f89ad02be0edc1768335069e0a7c79f867f075615c435982170f7a061439b833d0a3d0cd6197829e85db26b40af80db0a3e044413ec3731e7e32940bac3c319b1057e578817504fa057c16f8a530c763eac4e2872314ee28d4306837f05be294c1d782851f5627141d18c9d07663d0c1748f1501e229fc2fc86f30a9207f424e814303520b1a0bac2df04fa057c1bf81750ad63eac2c685590762327450e83a305da21643338b4f0ad6430c54c833515550bb617282ed07a22c1454c860306d619fc65090a7000105d61bf8fab07663d0c1748f150bf205d400f86670ce2107c78e86f50f4e18740d490e1143a392c1ac83a3000a023c25182451c49187630e90f7093b0e8c0fe910b028602d47588ebf0a1e127423f461d93b22884301914c82eb0ba41bf8175083e0e8c37a8fdf162a2d9c31d854920b607f40c28143058f439c0f4429f8d161e6c000427d82be187413e82df14a509f652f8a350c0608bc1b8829f06fa299c126827d058e1c6a30ec2df0caa18742ac8f7b0c9e0d841e186ab0ad63122327c3b10c9e0e8c34d8b27066a2bf234dc29f0d7118760af861d078616c42c6465582be0df430e44a383da2a641d8856b050a18ec6a983d120b61efc17281850e56128a327c9fd053e276230ecb3b053e2afa1b7c51f0d120a7e11783710c06431a0bac1750d11057e57882df0c3a0a7c52983af12ce057c1b789c481e33524393873b01e21aca1b7c72314ee156431d8a3506de18363068a6686df0ba41bc885908ca199c53f815106dd057e14f861d14a618ec0af8a6705820c2451a461d853e259c529863b14be0dcc30e8a770ab23dec4e28a5f146a3df4117864f022233c2327c3c30c9d18761cf863b050a189c39189c51b0e02d415187210f321954328429f85be0a7c84783b103a226744c68f7b12ae0e8c19ac63b050a15ac0f682c120b60f443df83351e810dbe3f885491eb10d3e1a78b48853f0b7c14f815f06de0ba41bc841f0dea28743f8846516d90dbe2b583b1131a0a1431d905b0d6e06143df91650e562ff20bac9f5142e18ec301908682bf0de417481ef0aba05d42ab8faf1b0e216430e815f0e220abc097812b1d4e19c42cd860b1c4a383c669429f85be1a6c2ac829f0d563c8c59d81111e7e2afc1178cf0853f0a7c4d68b3b07862afc50e836f0c9d1a6e14f858c8a3f2cdc57e872313f90a7e16f8f7b135a42d414f8afd15320dcc28f429f83ee354c3dd87210e622cec5b1829f157d16362c68b628d132a644ec872315711a062ac867302ee0fac746464f829e08bc3278c58890738747c284828bcb1b447af85e48cab180c51a458f8292000a118c2310b1d022645682590111193e78f8c868b1b163450e434f869e282214fc627053e2872325c67d1e6641d2320cfc91c9918ae0b581e88c2f0eec2fb43df9aba3f142af83de8c1b0c2416045f98d4641021cac399072917961d08d8889cf3f246e044ad895a139a0b5c15b02d600822d8c55d1abe08147d88f011e551636578872316350d3e56e87231609088e257834e84430884111873a8a531a244c3442f8a9e10ba251d039058511de2a3889c86131efc39587bd0e6e0c2223ac9990d0626aa229cfcb00350e261488e70862f0c5c31d845285af0e8439641d183a226b2132c111189d074e1df8de1070107460e882db03a507460e881d38d76074a0e8c54f0d763e1c89c91210b9218cc30b861b04ca0b7c07681d1118a25f44a880bd0c1631144b741d18a9e1aec7c391392242172431986170c36099416f81d084cb3c640e981ef076a0b7c1e290f9206a099416c41d183a21a6a0e9c11102f233620e8c1d1018202fc4a441d1916e031c45e41798c76261a08fc499122903c633b8388812b158c1d5868303a614745e34037803200dc04a845916c1025608f8095076e00dc00c857501e215747d78fd905ae08742bf877f0f06352437885130b2e3cdc0b081790cfa16320bcc17903a2041c7e040f1806e11d401b80f1222e1dfc3c287831a921b9c38e86cf0de21b342cb84a3006e0b6c48a849900be2a4a078c0f108eb151450840f1a22e1dfc3c08d490dea165c078837905d20b7c170846513da2b243f88b1088cb15540d5c67310b103c616f80f081b715746c380db03560a5416f80cd0b6a0abc753813b08e9047e00c8037012a15d408f806705af0a542f2411f942a18ac2b1857b0efe35242cb8b1305be0b6c49f8fbf15d1025601b8019012a0b5c01b8563023e147483181d314c10b5e53a8ff1168d025616b8094879b0ebc2fc43c7893223aa16bd063006e29c204ac095006e006453a806701b62ba455b837505ae192c79b852916690b5e00c8067006e16c48c14095806e0f3423b8465078e))) (q (ReplayFast.packedGroup 6 0x3a6427f822d07810a9605c800d054a00647bd84a3137d0a961528027056226cc47082fd8a8a1a92158c2b122320f02158c56309323ef44df42a5869209b42a083c084db0be4477426b806e269a116c5450a8227020ffc093004106562be8ec7078d047e24c88ec817300b457c406f891a047a016c06f001a29340168fab0aca0dfc1b783b305d23d0c136402d9f5613fc05c81c5032a27bc17085650af61e0437a877f1a9a137c0e283b11f9e2f1c7f990f30cee01640c2828f0059065605c85650af61e0437a877f1a9a137c01383b11f9e2f1c7f990f30cee01640c2828f13d200b6580886f005a2b1a05cc5450a8227c2016c3a3221602e40fe802d0b1d05360ca83a880df01bc57c4145891a372c7b2406f801a261c0378a4d006e0b847bd811504d60514174837908c905162b2822d0a8a448c2bd82b110de1e041d183b10dea07f40ff82a5070e05140a6800a84d7159413583b305d20de4136c26d0a8a08a6114857a84db15944f8822910d909ae2b2822d0a8a448c2bd82b10b4a2c02116cff113d101be0378037061a257445f8219051501be5268575045a01bc01384070a2501be2b2806f04d615fc2bd8499223109ae1d885650efe1e046a68d490dea30fc35a90f30cee061414789e9158e3f1c488422d9e6e07bc5268565045a2624436877f1a9209ac33f826d130908b65268565045a21b42bf8499123108b652681ef0efe353461f822d0a822c04136c379072a155a116c77f149a08b41bc84ce845b133c1d982fc82c7150c139410d8a822c5a064caff152a3ca41b58846815f04443458a970fa22c0c2ef836b1a2d003600680af15f20edc77c837f098e0dba057c00d015e2be41dd89871ef60b844f7810d01922b2a086d0f11bb604341b782e906f217e2086c1f102c503262ba85130a8a3f2c2b1857b0f021bd43f88fcf160102be0068af9001a0eec4c380af0df6046c06488d122321e4c139878107061bd43c6840712310326134811b080e1e0c36686f10f0a1b3c38e86e70f021bd43bf8d4901923d541c1878d162d032624c8660815f245c05780c904d21dfc3c08d490dea1c84086822d0a8a3f1c1588acf06f23d541c1869503f908b64ed89f31e523d544f48ddb21e20e2c1c182e906f208b2134c4990afd04363bf87811a921bd44f78fc7159a2b3c30f878c815f09b40138571076e07c405788ff11a244642b183a304d215ec174878108961bd46da878d123102be0f88571076e02bc8238db4815f009c05785630a8a3efc2bd82b1159a1dfc24c85930d0e352433b90fc815f07c413683b713e215047e789e906f2155c60080af219e0432064c0c9096a0dba158cfcf158d09a67e7891080df22fc4a5801d9f7e25da006c00d05c200740378ad50c76165c14287bf07be1cac5918599153901be00e800d05c201bc7bd84ef006e264458482c51b0a25e2037c3af13f218ec2a28dcc801b0074491801d05c6003408d834f004e0edc2b1845906fa35740d08fc50bee14ac24c90a520160e647a386210d5e3b3c15c82c31e0e07a2006c34f05c6009c12483b7008e1bec10285cb022215d42538d8701be01bc0368faf01a20cb400683f51ea2126431d8d2118f2306c67f8d2907860ac42078d0d04d23a42124c5cb04920e6e07d8e92825b1514096434f869e0ebc17c911907350d3e00e892309de019c19bc499223641d2196c42705873824749412d8932191a080ca191f7e2bb2077cec91921007600e80ef020206141a784c105c20dfc77c812d0ac60ebc161867d0d6a1ef43b98fe3065a2d2c1d786b50f7e1cac28f432d82de19cc2aa90f106522ddc25684dc85871a2c1d7856302221f4435b87bf0e5612cc1618d171a0a2d340f5832d049a0f4c54642c383d60ebc2b186b70f7e1cac2f883a3050a0f441618337169904061bf8e9301fa0404093862a8a3f2aec2cc8aec896712cc4f240ef803a03bc1db8f9b1df2048418ec54500910c262a2827281df03bc1db8f9b1df204841bf82e3061219cc87882b320cd0c2683a87c10ec6236c2b084990bd615da077c3b71abe14ac828401d894603bc18e8953063a0ebc4e983750c76165c3018309003a280c7e58a1a8967179c6d2431d9ef600dc18e40ef894612cc28f88b70ac603bc2cb84990c421f0487887631f02255228fc5751e6e0cbc28944b389660be446d44b3896600da277c26d003112d61db8379219e3f02136c55b0b0209b46cb44b38df60b8a18ec5750c76165c4b887bf0c061b3c1848651133218847e5831c894715141e041638ae20bb477d817702c60cfa24ecfcf15b111ae24a8fbc87cb158c31d86270c250eee01b898686df1a2c2ef800086b3123450842ed8ab20bb21a7c3bb05d20dec2fb43358cfe19f45a642ed8ce643c4259846b1b350b162b089aa825b357c7c680d7019a04b213ec5450bd509ce88b8ed10efd09c60a1903a83c307840ae81b28387388c241419b83363cba004c009000a070a137c27304de09c413d8c0284df34041378c1e84e7343c605827319f1001e0038005203508560038ed281b30b8406c41cf9f32409409941418f5e196a096c0fb0a5a14ac10b82150726040419f812d028106261d8867d10fd0576177815d096905d61bc82e90b8e182c72585e90c7d057e67287ab19cd042e1d8847681b32bc40af827d076e036477c837f05be) (q (ReplayFast.packedGroup 6 0x3ef409d416f89fe05bc878867303d20ca40048f8a82773ca44e641379e522a12083c93f151a3efc4eb4103804615d41dc82e9047e3d0c07f816b05f63ac48448eff1d7e080c0f481850352143c0ba83c50bf204842b181030c7e19dc72685f5088e121c2bf877f0ede3f8c5e5810591f627547df8a8a82070ba412c82d31b520b24834838481ff07d415640ef913e455c29a8103012608dc07d40cf9e5223ca044c02306fe138c01182df1df20ef40298f9a8107000463884e1196d008e01182f705b60252011c023003215d419e82f7012a0b7c02b830c80d3015c345802f1335015614880ff089a033c059402380460bdc16f80948047008c02a8dda80c337ac824405580460f0c23282e900a615d433984fd0952115430884d08047008c18f405380ae0482011c2f7012a0ed40309179004500ae16882570915008e011845109be0184015817103de0bdc04a83b500a60b44165905300d2041c02a40699bd215fc3bf8ea9145d014e030825d0812114426f802b0ab607bc17b8095076a0aec86f83c50b0204ec187831907fa0b246478cbd1936014c3d6402b8aea0a940828cc9085210fc21a8441197a334465a8bf30bae00ac0d5406185ee025401183c30ab2018407982d105aa41e44569053026e32442b18de9011215fc3bf87811a9a1bd40da826d20d61e2a030c55907860bdc04a8023057606fc0f7817121be363c7d7813b016a050c034808900c101a61da82d30592096c041406181de01e484f80a100d210240e48b711bd205dc6368c6b18de0da403041c98afe048c3bf87830ac635346a486f1036a425415341b5917623cc33588de81df06d46f480ef179506d62ba857f036a1dfc6a68a2f154a30fc4b841bf87860bdc04a8089037d04de26d82450b2204da044c55905d221640e482d30111072617483b506aa13dc31f41bf854a0c5a0dac69721a22f2a041d033115a020a0bbc11f031a1264495412d8a8a150c4a8411d86221e02083d01f109504162ba84a908aa3322062c1c90d4d015e26f84588047008c6ed805680ab0c0c7648054811b0e8c2a281fc80e3123410c88c48047008c26f82f7012a0ef40468105020e0b2c038811d107e40443e4842480e3023417b809505a201c40818575094e00dc58480f307860b6c062843909a63c4c34b408d80e200dc01184df05ee02542ba83c305be0b6c749821d094e0c7c79b90f108ca0bac076900505d211bc8418bd1087222ea038c02309be0bdc04a83bd03e201c40468105020e0b2c37f82170a6614ac18f817707d6086a062c12d128d023674980718046137c17b8095077a07c416f8071020a041c16586ff0aae1f22038c3c31d260bdc04a82db00ae01c4174846480e30bdc04a82db00ae0bac79b802309be15d40df910500e238d429a8dd90a2d01c601184df05ee025416d805705d606fc0388f37220a0ef42ba84871c6a14d41f384650c420e6416c86350ca5015e01184df063d008e17b809505be15d401180190242376c2894023865a0bdc04a85591df6008c35583bd03e239841e2402383e215c417b80951df6041408380570aea008c28c4057818a0bb2011c2f7012a15c41de8217023613bc17b8095036a0c8c77d84fd054a102408280f308a2023427a84f700460fa40008331088a046c2bf8cad17d232dc3c080570bc21bd41fd826d0ea2364c1f18ee10b5e16ec6448e4b198a0c6c34b4331888e4314152847f0c9232fa152c56309324464152857a8107175431680828647046c2ba82f7012a12a427e8487036a13bc18bc57f054b1e0437a877f1a920a9c31e8541054a1fc424e426da0861a44136812d917604b44b4426d84da0544198426d8d2207f41d18fcf150906ae254843f086a10242208cd1196a2fcc5be8e3f1fc9025604a826b0172003418b83b306f209b417484df066e19cc87891670646173424282e1035618cc89c8e6e866f137c1d9837904da0e5419b83cb0efe22543c98954872b0de417481ef05c215742ab8d871f5e2164753839509090cde1d483d51ef62582136c2e9066e3c74136431d8a52231a18bc09504d602e400684df0aea0c5c79b8512862f0ea418e83168753128c4a24337866e22e2136c77f16e215fa04ac26b01720034831826d006e101c04a826d035600da1cac59b1c9906ae1bc82e90aa606aa04ac26d1e6e02541e08545137109b6136822d009109b601b8f7b069e09b21c5c54104e50e0e1d68bc90e0e1f0483a434f8a82012218bc317129909ae13582e1023509ae05c83d5001a02e406b8a7b04d60d3c574837f1f560e0c50a434f95de0dfc1a78383874615142b281ed0c76165c1e8905b0f760b940c286f5079e0b1a1a7c349143509ae05c80d704d50d267bd806684d709ac251832d1ef6286a196c1211bb60c7a158cf811ae228c2152cfcf1405035e06b83d5017109f63c0912e83730ebc1f241a7849a271a06bc32d01720a9427f837f01ae059e13e83c081af12dc0b38f8d019a035c0dc81a7011e07a2152c2a5065a02e47d584ff04fa0ac2196c2a5069202e400c8f7b0aca0cb427e90f10c420f042a28a0d09263d1a196c56504fa0cb21a4c0b9001a15d40878111069213f422a84a91986313407c847286930ac42a0908512790ac6866847323050a9605c800d054a0ac42b185970f821d8c43684ff14e50cb63f7857a8563) (ReplayFast.packedGroup 6 0x3442061c11501e20234078814905be052c50f89d506e2180c0618f64829719a40a589d713e60dc43018f310b2d052e1d8838a81e3052401a8053045a052c0ae837d07660b7c0788a731462293c2ac8371045e180c31d8f7d02bd03c60f5839f02ae19a40b68a3314a23e3c14283af0c7603c4397416d8cd2055c36887650eda352439a8f8f08bd057601a8a79006a19a42b1815d055229920aec16f095e29842ac817505be062a0a5c9c3138219a416f89b1136a0dc43254149806a014c52d814193f204e608a808c800703d407b8002826b19a4258814b1fd9049633483710c0e05047c741078a8612241ec81070f0215dc292852305e9041e3ae865f116503f644a8b5e81df12ec83b40eb86e20c1a06ec03511d903360f4850b030103262cb80b8818719f437c408d8aca15142bd83c1011902be30183710d3d02363bf8d4d21e61e0437a85450746023488580c3026a002e6a681ed07620884005408b8a8a150c4de4055806a28fa026c05315a901260268f1b0a7100d6024803500aa022c1028ef901da24fc09085dc8117014c02480551df2048417180350aa61ab47c2907d040a158c28581df1c86041c3088e9305a200c202ac035040a015402480ed0ac215d4253821d011602bc7de8c2f017e2b9a057c08b00aa012410e8575094e03b44f180531422189c0608c3d18861a8c1e18c41186e27e418082ff035630a2045c04922320124484804900aa24dc2b0813b11f1015602480350aea015c171837d2156357429981a102ba154c14c816d07d6015435184dc80ab0fac24085d8809301540248035015e0b7c0458b4515fe174456c40af80aa012401a820505be022c4f489dd03722802045cfc5052a06841be80fd02ba07fc1274055809200d427f820500ba158c02a81eb05be003416b8aef050a2c6202ac3ab00a601544f28a1507ca27ca02ac0dd113e27ec0c2836705ce04e2024c03500a601242a98d5d1f8a0a540d0853501fa07840ae81c30042022c0498664809301540298035009200347bd80af075e3be43e88c3b0f761efc39584b303d605da057c053006a0124088800d1ef6137c345846d0982090c05780c90a8a1584131850b1681032633e89dd139a18ec1178cee815f02bc0f58dd70f7616a4341863b1a0a093454440af8d0618ec5e78d050b4e069a02ac053006a012408880551df21f4434585df1a860f0c0574055806a014c0248aff00a600d406480498aa6455c44f80ef00aa14d40cf819901f607640d983eb0906013201ac125019a01240f880531f5e3f646c390db01d63f1405583b70069049602489a9029204946c380d301f6158c5768b17050a3a4c0798fa48293033402480530be60722092c1250092033410090db0346019c7e28faf0286080c00681fd091e2c3c0b88b44824b0124066820121b6068c0338fc51f5e050c101800d0a8204940a442038092033410080530391080602480cd04023be403342019f5e050c2f9800d040212640fe42019f5e050c2f9800d0a8206fc48b4125824a1eea0fec5630a8204042bb41c9877a07c47d7855d019639c41488034824b197c8ba40cd80923ebc7ec8d8702b2033419f839a82031d9c8ba4049824a01242b1810080930494024893c82d7116449f4125809204942b185d300a6248c2b180531f7e2b52092c12500920b8a092cfc314363f0c029845913f215042b1857b03423f143c186cd024a19dc4e9866906e23d22092c37d09c901260b58ef916d605ac0fe804903922d7a024c1fd0a8a012409241fd943205ae16f800d02d606d62dc86f504f905ae16f8541036a0b7c0b589ee83930b7c57685d1162d06fe1d7889c836b0d6434641ab9e3e32220bbcaef0b522d320bac1570f761f0437a865f1fae1d8c10084c3089215dc05a83d7090e11f2092c2df1df215d4092817481931a0c06441758bbe03220b8c66906ce192a0b5cef905be15d40b581258ab20b7c77c83b71aba3f141be8535025204942fb847d05de143c1f4834682d705ac0068a0306c6274a0b7c2e706ce17920b5c561143505364ed822f139105266eb892a826f04dc7c0413b8c4e12341828576826f447432b405385ee008c09b8f4321e219cc029800d06fe419c803816e826f0bdc029826b001a04ec09b802d00463eac1a789c082770bdc029802d075a04dc13580231f560dfc09d82e90766052429f854110b22754333867d1e3a180c3d3869882930bdc135802d075a04ec1d982e900460dfc2b08228827709cc28e8541029a281209bc54505ee014c1358049005904161d682728207124c506408f811e213c873408981c20822029c2df0046040c082808909fe014c6ed408980463eac09b802302060414044911911ce008c88c810511aa008c08285650af604ec3c086f50efe3534046910b01863f3c15d892d0faa0524005d0f300163fca09dcfcf120504de0118fab026e04ec01182690efe352408181051e5215947df8a028277278c0118103020a151424e41378046040c0828079011208b409b85630af63efc3c289b113721c74367836b0932180c7a982810536048a09bc089026d0416174837b020904de7e78a38820b03fc873410380460dfc08140ff85d208fc07f816a8207022401181031f5605bc0828575076a0f1402985050c2212a422a90dc820b158c082886d0efe352406781370932)))) (q (q (ReplayFast.packedGroup 6 0x3ebc0a1855d017601642b28541000619a41d887b700ce013c73880a5018621b48c18387178e1e0431c863701ee19e432f813509922b9c432820c81870f7408385051209013e2a0866907623ebc0a187b700ce05646c38053216a15942ba80e1009e242424c886d23060e1c5e387810c7218dc07a86790cbe141409a84c90b3e1b8205dc0030a820f0416f8aca813301642b28541000601342bd87810f061bd436685b90cd217bc4e3404d8006013202cc0550007016424c80990006014c85a80bb018e030c2d840c7874a030e3618aba8177000c0298b38815f12642b18f630c761efc3e086cf0ec60ac204cc035000629e402c85651f7e286202cc0af000624f2028c63b1499000e028849900a600d4057800300b242d404c8faf028607f405d40998a82126404c82510efe35247b280bb8a0a019a04ccfaf02b2361c7ec85410ac6060c7c08a550efe1e141be8d490d9e03245138099018d0166029803500a2030c2a081c50932033c2b2857d0efe1e04390865f026a35246a681ed09320e7c1d891292306060c8798ff31eca088433c867b0c6e016407a81970dda16cc2db80bb0469033e02880350a82126421689be8187126406185651f7e27e2061c541085a26da028c053015e000c02880351f5e050c47689230a8219a41d887b70a0a24fa04cc0e1079200ac85c843317e90146057809901861594028886c8187014c0ae4099815e0372028c7810dea16e446d4003806a000c06780c3015e014c85a8d87016a3ebc0a1854101c61594436877f0f021cc432f80eb0cd204d47c78499219a35246a680b5038a15d45488099076a3fcc1be8511024603d4255805081d712640918611153601e40f28e2481c73ebc0a18a570cd212642bf87810e623e3c5154003819e030c02980e3092a15042b285770f0a1b9c3c0865f0efe35340f68faf0286361c05a81c501d60e7c3348d67026a0c941ed83b103063fcc8798221000503ae24a8fb71539038e0618053019e12542a0803501c6158c2bb85411f5e050c6c380b5020e049451686690f061b347d781591b0e125407081830c0228a434c83c106fa19dc85c8a2481c73ebc0a18d87016a041c0ac84950a82296430085630782060c07081370aee02e452a86210f06095c1be81a521de1b341ad86670cee1012067c0c30a8202bc01a8053019e23a448f85650cd215ec3c087311f5e050c7c788f4819f030c057803500a63ebc0a18d87016a041c2a080eb01c611542b28faf028615042bb877f0f06352436681250cd23ebc0a18d87016a041c2a086010cb61a641b0867711ee3ebc0ac8d8701c2033c1e088f0819f42e406740e39242124c2b285770efe35247d781591b0e03847b283c11bc6060c49f80b90cee24740ce825701c503ae472812511bd030e057813b00a600d40a481b500a600d40a480c30a8226ec3348565093215dc3c0865f026a12642b285770f021cc43bf8d491a9a052c1da881b073e3fcc6f18d51030603d407b85db0cf218dc4ff823306fa3c7417280eb139d030e2a088d711d2247c1d18157018504ee0a68541015e00d4029813b02be05b424a85410aca15dc3bf8d491aa2378c2ed8d4d1fe603dc1cf878103da0ec41c890f309be071431b85410aee1e0432f8135030619e43008197026e1bb431285b682db15d4287415f892a10b44fc413b8a821254216813b092a15042b186010aee1e0c366865b06e226c209dc13b136d0536057803500a615042b1814d0af61e043c186f50d9a05742dc86010cb60dc4467415d811a234a0a6c8e5036a23320a5c565219a3efc4f5414993ee247c52b85651f7d04ee6d388e4823b17b41fc40c7944e182452c40c38aca04742bd40af818602bc02980c71ef642d47d78d87028602d428285b1029218440a585430aca189c246813b0aee1e043ae865f08c2149c2628aba82973dec7cf910307823dec16f8a92829315941d8814907ca05020a4cf7b16662ca42a0826302830b7c05c40c78186159406385430292189c246813b1e8e0b7c4e440c7815e030c063811500a602340a08a130ab2052c502837d0a0a27547be86111eb5052e08a808d06ce3ca433f87bd0d9a1a7c30189d48283045404680530a8205041be82df0a0a0f0430889ed029a27ac4e485590c020dc47bf41418cd20aa408a808d1405031e06180530281030e057803500a6030c7bd8faf1b0e296c0a180b50a0a031c2b1814a818f29cc53481251459030e01a80af00a6296c11682df0a0a030c1e08a4e81870f044da8a251492055c09240af815e00d402980c71f5e361c2b18143016a030c0ae85430c4e123409d85770b9e1e043e0875d0cbe11842938f65098a2b020aec5430c4e123409d85cf0f823d9454f40c39b0e02d47d781430ac6030c0a5c5430c4e123409d85770f021d7432f84610a4e131451840c38a86030a063c0af0a86031c2b28149028a04ec4eb41498aca116a0a2c5650a860512063c0af006a014c0a4814b1386031c313848d0b9e1e7c3048a328297150c01a8561029604ec518414b806a15842a1848d027615dc3c086f51e4e26c20a4c54314ba1584061c13b144d02be0618faf02863dec01a814902962d847bd815d1eca19f43de86cd015e2ad20aec54122ea3d9c3b2414b9ef60cec5398a750cd20f343db414980a63dec59840f186e208bc3018ce91e36) (q (ReplayFast.packedGroup 6 0x12600e81150032019c001807100260a2c2bf8961004e1e042a18273073e1c8411d401d811a231c001c00d05b6000a009c2db001b013c2b18049003a004c075800c80930124027406f86e641ca027c01d009e261c00180c30235013e00e898700f2004c06d804f0026000c08884df003a003417b857506de357478a837d1f8a185c29a80f3214a0e6417880850b22091c48b849900de18c41f380b50f1501be2538e07193e322415c82ff04e9013e03c804f00dd01e600980db0ac200744c38013003a000c10281230492087467080f30afa1e1437389170c8a361a037c01d0026003406d88d10446246200ec2f900390176436893c803b00742b18013001a017403c8167011639f4037408b803a00dc00981670aa6044400682f70f8618ec66c82e113c63df436189d280f301741d7911908e6373202ec01d009300dc37d8f7b05c50076024801d00ba0bf44a9405d8026007408a80030236017402483af001a04441848a0313a618ec1be82bc809f000c08a811b00263be400682f70aea11646ae81a106fa3f14295853501e6402c852818103d2143c03c82c3088210ec1af847d04390076024801d118e158c2cb87c10ec615ec2a280ce803b030c1d7804922320072024c049022a022c091804f0b2d022e02481150026016403383af0116058c4d2408b822a004c02c8067040a18a412580fc80b33be42774049811a012409188c6809f2dc488d4049811a15d408884a7043a11cc66140138026030c02c804f017225742b180491cfa26d2027c04900b2004c061804f0116128c4db408b8092022c1d7805900a230ec3dd8c85137d022e00980590186258a02cc059017215940458e7d0026016404689ee8117016400980c3130d016625180490026059c02c806f8b2e286c3e087630afe13f408140598706033a024c08d002500b637d8036803b000c139811a8027158c024811b003a004c01682f900b228da016c049005a007424c801300ce0144037857f0f0a1b3c23884fd149101be17c801c8093007400984990afe1dfc6a4805108c500b600e8499002600b408d80030ac602bc05c8a4f12ba1504005828c805b004c00e802d0092000c17c80b912ba031c5274049893235cc33380af0172293c67b853b04e226d2016c049005a041c04a4049803a004c02480370172257452582cf040a26d2024c0370d4a0f54045820512c100b62b1801d00260cec0ca877f1a9203247b18a4b149e0b3c4da855d22de040200ec0130ac6238c7b187c10ec6047c2bf4013802600b402480ff005a012400e909907aa014c0118f43080e24a200ec2f701ae0124016856521320f547b1863b0f82416c3b18185112a24e449680531ae619b48b28e77051d004e082801d0a8a27bc00e81250236000c0378499020a261c2bf81b700250076092811b00de126408285650afa1e0437a810d13de000c00e80b8821b01bc24c85650afa1dfc6a690f30762373c31b8639041e03d407b810501722f1408681250236000c2ba8067216a0c745658875030e19e41198c8909fa12a2086c12500de04140868499076204b4107401d89720072096c11b000602e42b2831d162e002c54a4125857e01ba082d08500df245c037811b05c501be03785651ec618ec3e0905b0ec6063c44a81052232231c0018169127901be092908500de0064096828b162504b605c8019059e051403389f2824b006449f812500de0a2a092c125006e0f544624125824a446410290e4824b0eb400c8273127d048e37d800282031504080886c804f000c4ad40198032009c00141078236000a07fd01709323ee2046cf7b011903ae73e89ee81c708bc47c40e1845e2f7a06eca79001628ba06dc0c301b600344c982dd00a5036e33e856101860b7c0bc86b112e21ef4301837121a9033e0618952818f158443685410cd21d9c848408d8186006401b89ab018600dc4d28145018600dc4b1808d018600dc00c80db00d1025600c803713160f5425e408d85be030c04683bb006e02541d78019006e0b142bb877f1a923ab435a40c385c2000a05dc67d0c450296088821e81330dec07f407180e2074204acb0903a1023601b812c80ab0714011404f85ee0252024c2f704d500b617b802c806f071401b403587721442005c5410af1000e0058003009200d457084fd15dd00d60248035009e151488b877f1a923d9451f400b809e014c024854500aa2b5424985650afa1e0437a9115028e055430a87850d9e1d6c3bf8d4d074207ac30083b12252460c7f9800b0442176c33c8637022e099c2118d990b79002e321800a80ab012402a404f8092000c10289e28093000c28580a5011a012402785651f7e24c2046c049009e1594235808c809302940018205006a014c0248149139e15543088f7d009901260528003040a014c2ba80490186184405d88cf0932180404c40c38006081402985751396124c3028611013102ee1178607191501267118f1f1c3a09041218ebd009200142c88fe8814b013c00180530aaa3df409c820513f21844102804d13a5013e052804f006a158c7df88ec814b00d40018205137d02662548cbe80b3238c7df89b4809f000c2858053006a000c1028611009e15547be82df009a26c45158a250a8a0d42027c9b714ae1514249864302810136301822f1f3e33b2001c00315da013404c8d87016a) (ReplayFast.packedGroup 6 0x3047a640fd85be008a07dc2df01c103a662c8be301d20dda07acf9508c503ce2d18ea704ed03463478bdd039a315a057cf8701a2189c05740ef972e2dd40e38b9c81d7115c75c40e5878603d2013c32f004d00a61e180d8804f076c0778067001a01241db802701de019c006802901d640a4817855f030a076c072801281d7076c0778067001a0124014801301de019c0c883b7042e157c0ed80e58d060d946eb87bd0ee635940298f370059009e01480ef00ce00340ed90e901ca009c024801300761a0c1b4807b0d163032013c0ef004d039607781db01570f0c04dc0d9004500a60ed809b0df602340148e93076e085c05581db0006157c0798173009902ae0148e93076e085c2958d97084a010405382cb01d5026e01480ef03b60edc10b8e930a5640d46cb80e5004500a61db80ef00ce07bc04d8e350a56365c2c08041023202ac014839c81eb328c5f681cd18b9026e0d8809b01de019c006834081df076c01e40eb876e07bc0758217027a0e72075c3b70a561a4c2c040e581ca384408a84a705b604440018cc281c700ac05a40e18056008a01fc43d007e0fca06fc2e907660de4342835704b20b8a001c0031e7d037600181d081b7000c14f40d980060a1a06bc0030665034e001898281a3000c49d40cf80062c9a065c00316cd03260018a6e818f000c56b40c380062cda05cc003124d02d60018996815f000c486409580062b72046c00315e1022e0018af28113000c4ba408780062a82042c003151d01e60018a3480e3000c555406d8006279a02fc00313f9017600189d880b3000c55c4057800623f202ac0031439014e0018b6c809f000c465404d80062c6a024c0031359011e001893480870e8c613403d8006036201dc003157d00de0018b5a806b0b6c00680670a06000c00680670a0a2ac43088f3f0222333200cc00314f900367d5800d00323cb40ac8165076a1aec89087890789006601680030032137c14f40198006003416d82051f5e050c01a80cb148629fc00c8a34806b3ebc0ac8d8706fa1574006820509be07bc105803503820e3201ac205001a0b6c1058d871f5e05642ae84df03de0e247388277015a03ba00cc669097d003600c800d1f5600b60018b3a8057000c021401380062d3a006c01303b6004c17b84df05c6000c1db80471fb2361c06880df049203ec036800d053d009e0ed80238006250200ec00301f22c6a009c01300333e7402b40138026000c2ad858102861bec1028019163e2b4433484bf1531006600183af0ab616040a18d8f016a1bec1028567003229fc5218f630cd222741cf87bb0c96148417983d0803307b400c800301f20ebc7b287bf0e563cfc70f8af08033000c2b38943121a3d8c1cf86690f760f44179864a8027004c35d8f510b61004e00182051f5e050c0098019162a294c0858b1e8033000c7d78143075e421453b847714fd004e0018943123624ec2a381be801b08141be835b0c821e72005c3e10f4e1ea46a487311eee1ad2001c0030026014a001c00d05be002c001801d0026158c2a28019001a0aec7df857b12f21e143c184990dce1c7436786f10d9a017c541401d8032248a005c00b13f2006600c82df001900662b18003003215142bd87810dea12e446385631f7e004c4bf40198032007424c857f0f061b3437887850d9e1c74373800b001a0aec02f89d2803b000c00589528033236c005c08d003a09a400c8055001612640db8a9c803b002c00c805512450056515807b01c1002e005801d093215fc3bf8d490032005402c80231e52298a011c4990afe1e0c36686f10f0a1b3c38e86e70efe353400682bb187e017c5524015811a009a005c00b002a003400c8037003a12642bf877f005616ac011402b9a9235342ad8ff321e635446f180f3030a18d433b90df0cb2021c01e8088802b002c00e800d0032126401b85ab011a019c00a8023945e15fc3c186f100320c4c2218326801700341da8019006e156c02a81c5001616043a1817f1c1a00d2005c00b003a006424c856301b9002e00e808d0032008c08d83b103da006424c857f0efe1e043c28d4d1a921cc47f990f31aa2378c07b80f5030e18e431b800b073e088424c802b04a62aea015c39f02a60dcc33c866904660c2a005c56315da002c54440238932005200ec023011a006401b800d003a01642d5802788b2019a00ec08d11da0074046801900aa00dc2ba8027069200ac2548455121242d40718c88805713f40114027a0c60062011c08d0ac601743c186cd127a19a42f788f8803b00b400cc0190006008c4c980030046003416d90b5003a013c024897e803b000c011800d003a0e041da811505b642d47d7907100761a4c01582c9192100660018023132600341dc80190aba009c2c08d8f1fb2034c08c8299006b084c1658692804f007408a802700ce12640018023001a0b6c85a897f074a01340248034809b1b0c4ac4035800616d41418d8f016a007424c83a5073e0034015822f053a0f0c01a871e809325c402684fd0c2100ae0018970804f007424c80030046003416d90b509be009c024822f19120c7c44583a502c20f0c015804b06863242024c28b12b1009e14580268033000c01189930092007408a8019009f000c0344049803a045400c80670aba07bc00683b90092004c1c490db073a3a4c014c34d0051))) (q (q (ReplayFast.packedGroup 6 0x10c58382db15bd011e01b86bb015e0074053801b002a28345df80b50762011c0a79063165d011e00a8a0d00862b4c0278ae4803b00ec00e80a7003600dc03586bb008e005450680dd1342230c5df8d8d12f5011e1d8856b006e44843368f870d76006c00a8a0d008e05443f881fb031216b45a0804d177e017406f8ae4809b00dc00a804d05b6012c47a90851521011e00d8015141a24cc0238b571fbe2b8c16d90851615011e01b91210cda3e1c35d8bbf00ba3fc48318b4101be2d7200ec01d008e0d4a00ec0b50039029e035895f003600dc00a8a0d0d76029c52b8ddb14d61fc451d80a585b60292053c0370d7601ac4af801b002a28341d08f3b029e152c0fc8a69177e28ec05e88e900770b7c052401b806e006c01d803514ae00dc01d803500d6257c35d86f70de21bcc6a48015141a376c5358151014e02c447440a7806a1aec16f83530152292201dc01b16561bcc6a486f51bc6107c01d40a5806e1aec052401b81721bdc3668733006e01ac00a8a0d2242199c053801b16822d0c060836707e208f44d140a7806e1bdc05c91210cce1b343798d4900d6114c06080a71eca268a053c0b9006e1bdc03586cd2242199c22980c10de6353405340c192be0f8453640b9806e1aec17b80b500d6005405180370132318a05ac4fb006d02be4cf806b806e140c0238f150039011e35d8036802b011c0578f9d133e011c035855b016a1aec7d38f73002a145205ac06b016a011c210806a816b418c1a44015804e3cdc52b806b0df628ec7bd88e9014242cc00a40b1a0aa28aa057c06b008e108400e4047804e01ac7bd8047013e0322035c0370d7601ac2a891871ea216c428a84a51ee502ae6d48d7a81530b045a0406b842201ac3cb8cd0813b023404e82df0d760b8430881110f723e5c54340a790aa2d62046c0a7013a114428480dd09f6418c49f808d05b6421458640a7808e027e842800e813b027c3dd809c813f00dc37a8fdf0672283204ec3b11eaa00dc27d8b588133050c7968108811b418c57240638d1e03140684053831e0634554404d811a277a01dc67f168100d62b781f10a9e423400d8f870d76162c0458467009900765a183f680270b84011801305b6043c001c01d00060992009c03b013200d4170802300a60f0c16d80131aba06847e2852b0a6a044400190a52016027c03182c3013a110421d8cc308fa384204fcbef019a01fc01b401385b6003c01d84c10006044464b824d0025026617080e080df0ba41d98bd2806b0b8401a405381b20b84011402d8026008c015802d00aa036c77c804903aa008c029806f0582003a037c14f0f7a1bc403784fd006d00b600c8013212e008c07c800e803b007400c402b805600b204bc2bb001d025633e84ec811316548984087810e0dcc1b88088810f021c1ba80b48123183c04f408d852e02347f780bd141502360d78fee8117161c2754085878630b202ec62d04fd016602e80bf00b101e663e8c23038e319a038c4311d0d016e02d8d0b0cc620e2036cc75038e317a02fc63b161d016e685805b0832102c60b405b9826104c68d401f9ec20fbc6ac801e80af14bc74a404f86e61ca2026c56f085e00e41a284a480970ecc174854f0d761ab42988ddd05c50106300879680731ecc2b78129085d003e026808b009600ec02f800f0072013c02b837100b600b201cc00f06e2038a007c05f0092015c038800f00da013c02b86110072025c6488be3185a0b4408b8c4a807318441da80570072013c02d82df008202141488078810b008410381a5019901e630883b503ea09dc1ce8d7d044e029c05880790ab20214456862d04560d6c0d485730a7a142c25d4085886e39ea03cce112029010616887871c960b2412b85c309e2008201cc1f3044a0d2c0cd400f80ae01c416f82db00da396c30882df05b603b42ac8057009e0ed403c803901ce07d4148844d001e0d0c21e847b0f0e3a92007c61100b603340078d7d05b100e60768041007207a421f8c910f0e0b247fc800e80f3013c02b82d10152081c648407180ae0b7c0068067035202441fc806d8c06328202fc2db009e015c06c802b00be0dc406386c306d6033a02fcc8700be08bc83f80ce80bf41fc04a404b809a022c02b804f05b6012c04681c500be035c0158c87045e00b202fc08500e20db401580db1fe2021c04c8079029e02f40d68c59008230b2025c04d0116015c16f82db009600ec03d81f7038a0dd45f190c5185a02f4046404b809a022c01581c501b2015c02782df05b600ec025805f0d8601b2025c04b19220474712404b9f5e03ac337804b08660d6a04cc05d004e01e2045c0fd0099016e04c8eb080af0b7c055404f85be0b6c1da804f07863f7406c805701162dcc3548f850b9a407c149805a81171884057404f85b603ec0278f851e4602e478d80c1018e1abc2aa8f45011503067c28f230172189c00f86af01861554065866901e102e60428627003e0162027c04f01b20b6c07d8e231f0a3c7c75e80e501723c6c07f8f2305be007c060805881ff2fb4651827b199502e67c28baf1d7a3c7c78d808501a609bc0f485e30592003a027c2db01f63c8c7c282df009e02be00f80ae809f03ec16f80b900ae0b6c7918ebd1e3e3c6c7c2826f0bc60b240278d1518d20c046a0404f975e039400781e9009d030624884510c4e) (ReplayFast.packedGroup 6 0x7e415082a30a3a3cf42ff85fb00660e3c14487790bfa0112027d08d12c615a44c3817902e64234003831c808b320c0be8c8080733a7c00740379356258c66f8f648063012401a8007118e01744a98061006225fc05c80bd0d7630d2018c2db022205e418e8c4e801b0034033401d815a0072010ccbf002a32b200fc01f17ca2fac0468be6802f0d7400b401f803e32bc0478cb8803f027400a8caa803b11a422740178f420d6a004c00507e5001e01e82df0a9e44847c386bb022217240048531003a00840188037002e141c1578007003e0efc03a403780620074004861100de00bc5f540318042007401e86bb001214c47c391210b920b7c088854f00720b84098812b200e3dcc02b8e311b2a401489c8633224e186c022808b1f12141c0378036804300740e2803d0d7644842a7803905c20084098812b1ee6015c0de805b1c620d4c2838d951f11008600e81c5007a1aec00485311f0e44842e482df022200e417080070042140400b8507037a0abc1d980f31e19001e31d800680434484308806f184244cc6968099011e34cc692849f1fd5007601080070c760072010c009007a0b7c35d8f8722420b84098812b200e015c7188d95200a44e406e912703ce011200ec03d0d76002429882df02223e1c890854f003a3dcc01080170a1a141c157847901ba018c057868b08ea074c11c40218c2201bc6108d33014e02646928d2d1c82100200ec009007a0b7c08886bb094218440378d3c801300f47c391210b920b7c088800705c20024098849f025244e43198619003a008428480dc8043008403584d901dd0086826882d00d50076003803d0c763e1c17091210b92002424f86330c3204a4097861b0166168c89c84a10c2204c416f81110d76153c01c8f8906a6098400e80dd006206f4716856d0a36008402080768063007c73180ef0115007e6528bef039631d200ec03d05c2127c7c48f872242172431986190b461aec2a785031f360dfc1c983970b0614f409f84bb02b60b1a004c03d1f0e44842e482df02221aec2a78039000e0b842178f730a6e007c80291390c66393430d80311f120d4c04583c5009e0e4c06e850d00123fd41f682c703c60072018c03d1f0e0b8400f90050d76153c7b982df0222448401c850709aa142401880dd00b6010401b401f807a1aec02b854f1ee60b7c0889121000e007c28384d509b214243088d9502560074200807312e218ec028401f807a10bc29b86bb0a9e3dcc00382df02223e1c890803900c61a2c02789710a1a184431d8041199900260ee91330012007c00e404f838a06f431d804f14f228cc84d8a28809f014c19a8c7e802f00f435d804f078a0ecc1c98f191f0e448401c82df05c2128409981cf0a1a141c10a80171f160c842738bf4809f00f435d85311f0e44842e4854f077e013c25081330a0e391403ac08b00ea19d2027c03d22420b8435d85311f0e1724027849f0c66186c30c808b1f1201ae2c184cc809f18441df803d1f0e44842e486bb0a9e3dcc0998e4510e6022c03a8ffb003900c689c8d8107fe0072003c03d0d7600f47c3803d05be0b840038611200a1284280850710d214dc0359120800f00f416f82e10072448400384a10a021434283842f0a6e00c4027806b86de018e01e80570b920b7c17083530cea03cc13b8d951c8a379c099404f81ba3e240278353037a31f43268c7a806300f4003850d0a020b7c08880391f2e289454b906312d5001e01e82df0082018c02b803905c2153c890842f1ee604442e48537152a001c09581271e2238c46ca86330c3602cc018850901ba016c01bcc7d009e3332018c03d22420b7c1708f890a2a0d4c045809300d5001e16f8039007a01040318a9522420b840188b85003a396426a80071ab100c601b8f85006100de2a78f7300ae376c28a837f1f360e4c01b801d1fea44e405a8bf51529018e01e82df05c204c424f85830b0e44e489085c90c66168c30d861901820d4c6ed8261152a228429e8df301162fd45bc831500c60b1c06e408b877e378203bc587175a022c274807681830b8401e849f2242172431986190b063c045d684cc8173183c88281ba816b3afc74d8b7b1b2902c6006850300cd02be5c28f25204a0072049c005012613e200ac41b002901fe03f80148153125c00a40a788320052052c4170029027620a80148133104c00a409188220052047c40f0029023620680148103102c00a407d883a0052037c607002901b61bc806e809b1174026403f8b8a00fa01cc039007901ae0f181e7011d005e10a801702f501a609086ac80cb01f400a405d80ba108406e405d80ba0cac034405d81ba1bec7968143133225fc1d986bb22422e8c3338993097e25c202dc065012101460368bee809f01440c787d0802f005c0088112809b00f40704047802a170465a403b8cfa24fa01bcebf221900be0408014803b111c02d801480170dcc33e85670015005601b80350029006e27b802e802b013402380370a9e1aec00e801b00d600ec00a849f1ee9005600a85a08077011c01b80af014e00ec83184fb127d013601b80a7009a02745aa404d806e02948908f87003a3c02023c0a7210a00dc35d801d003601ac00a8a0d008e0264021804d177e2b8c2dc8ad2808f0454057801d014e00545068047009a053c0468b28809b006c00a8a0d217a)) (q (ReplayFast.packedGroup 6 0x29e40018faf000200240068011136e26c4301866900622f6c2738bd880230014006800300022f5c01b8031007a289c1118a32801b00140018faf009100260168352800700b400481c50006028c02680168013000c00d800d009a006c0048379038a43fc0eb8085001d002600d800d0012071483e801b001a013487f8e1500220b6c036800e8023006c83e80810042003c726801e801700f40074001801600640168000801f0fdc0028094801707140084007800e2fca004c00f0025001e0138be8800b00940038005009a000c50c8953031200f400e4007805e00b400b8007007a0054005818902a2002401d8aee801700548318b6a8013005437b86f1031205440198abc800f002c00280dd1fe20b6c088802d19b2001c31d8afe800f002c02f800501ba18ec54a8009000e053c57c4013805600a2004c009002500ee0218012807302a4009403780ca004a003c007009500ce82a801280030004035403180f6004a014c0010051000e0018013805a001c012804d000a00c4009804f00e60204037862f1f9219d416d82ab1ea235fc239827709e6028c5cd4031800200940158086804b0034011c02d003700f400b4013806a008c002803d0082006c0038611002631ca00dc01b000e24aa011c00702d5008600c805a803f0014242401d80b2286a004c07b00110006003801d00d2000402c8121002a001401782b704f10076003801d00d200040908352803b01a40008015006e29ec7f88b4c8003018403180690cfa000466487b50112380c66c864d19a1005e3088050802b00140184013918e24ac0c688ec8023001c050400d800a00ea004c491017e1b9485e4005808a00e4006800500ba0082002c00d001200e40088343008e0014004801103ba01d401c80450f420e9c439801701aa0dba008c061004600340048005000e00e402a804500ce007c3d08873002a44cc713807700220d6c2cd853d02d60074012400d80aa00e4006825500e5003602a8005000e004c01f8e31001a1342009c0330072023c0028012806700e40478052801300e402a8045004e00cc004805700a70774308805280af011402a8039004e00cc0048007024201c46f3808900ad01c602280550072001401380330012004e00980528067009c01c8045004201c401c80270065015e0068082804318440104005800e01d401c8055008a0df40f38611000a0b8c03982b300ad00163088b8504c2097c2c8800507e6007a03ac067076a00e402a802d010201cc7cd8fc9078a079c03b8053171a007a006c03901520032033c0390c2100360168045127e003446d800709be19f4033892306a63e6c34583b5022211cc6a1406780ce19f426f807512561a2c1b38d1880cf0dfc1be8923125605bc02a893c80b3001c033405380a6022c04c807d1971014e65b8053197d00565d68ba7011a00545d5807116e900ee28a802f800e015402c804d012200bc000803b00ca01fc33e8972805f00bc02a804d000e028402c87b11c4e007a017c04d008201e40268611004e00bc0548cbe805f0244003804d00aa23e401788c68123001c026861100aa02845f5804d008101e60498059000e135c02a804d00f1022e5f5809117cd01e630880310142010403c861101423c5c0454093809a018404984cb0c2201045d64093800e0134252408b812e022c04980991845025e69a8d2b013a3072049c09101150026200800907fd023e022805500ee1004004c5910011004620083ff00221672045cd2f00fa3062019c6110065002e215800a806b00d4005404b8096002a043c42f00150216846800a8103448400540779fea002a03acf9d001501ce7c3800a80df3e24005406b9c42002a034c56d0015018e2c2800a80c3160c005405989f6002a02ac50900150136283800a808b140c005403d8a02002a01cc50d001500de2b7800a805b1aec005402b8936002a014c58b0015009e2c4800a8047161c00540198a9e002a007c54d001700dc04f8019022a002c013802c8007000c08a809b0162003c0118fa1009a0e041e240239f5e157435584d9013602c46c38fb10b9207bc1a985b50cea3ad41718399059a391432e80aa801f3d44001c0030d76045400782bb004e043a001c6bb012e1aec01380028027391c0f4400b800e01ac0098007004e0154011803d0aaa1abc3338063005601141d08fcb001601a2009c013000e00e2009c00701c20a5c0098061010e026c3188029056a0212014c027000e008c02280e1010e016403d802901d1018606e863101a500f601e806100d7004c01c40639f9600c2030cfcb0a25013e2018022808b011402a4021809e00845f280a517d5008603e8caf014e008202ec61100e200ca02dd1390d59015e345800117c202ea029c09d17d101460208cd0809f00845f4404982a2054c4db4033806601246578081197101260528091195501160a7802a806f00f40114033996e32b40468cbe80630124018908d12c600cc4bf8037000e231a01bd08505b6261a019c049006226ac02780450c6e18e48468963076201744a983a30ffa44847c382df0cce18844638f55017a1eec85d80370dea1c846e980f703263ecc0fc82a105461474019838f12e21de42df8230808b01744a983a3211a258c3fe80dd0a9a35443dd86f50e42448435d8f8705be199c31088c70cfa02f47d980f5016e) (ReplayFast.packedGroup 1 0x100460052000c03500020014001803d006e00e45f440038006003a002c0030016121c0008037000d000e0178035000a))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok24517 : (runProg 6 (evenMask 217) (s24517,get4 s24517 0) p24517).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H4_R1_H1_R1_H2_R1_H4_R1.H2 := by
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
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z250 := (m.upC 5 0 [4, 7, 21] (by decide))
  have Z255 := (m.upC 5 0 [4, 13, 21] (by decide))
  have Z259 := (m.upC 5 0 [7, 1, 21] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z264 := (m.upC 5 0 [1, 13, 21] (by decide))
  have Z265 := (m.upC 5 0 [1, 13, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z283 := (m.upC 5 1 [4, 21, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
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
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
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
  have Z357 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z360 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z389 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z395 := (m.upC 7 1 [5, 23, 39] (by decide))
  have Z398 := (m.upC 7 1 [3, 23, 39] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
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
  have Z469 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z470 := (m.upC 9 0 [11, 13, 1] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z476 := (m.upC 9 0 [13, 1, 25] (by decide))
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
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z515 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z517 := (m.upC 10 0 [11, 14, 2] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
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
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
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
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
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
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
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
  have Z896 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z900 := (m.upC 17 0 [21, 25, 1] (by decide))
  have Z901 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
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
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z981 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z982 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z984 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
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
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1050 := (m.upC 20 0 [21, 28, 4] (by decide))
  have Z1051 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1076 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1082 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1083 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1102 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1116 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1117 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1118 := (m.lowC 21 0 [20, 23, 17, 5, 53] (by decide))
  have Z1119 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1121 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1122 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1124 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1125 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1128 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1131 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1133 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1134 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1137 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1146 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1165 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1169 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1170 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1172 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1173 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1175 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1177 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1178 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1179 := (m.upC 22 1 [23, 18, 30] (by decide))
  have Z1180 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1181 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1184 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1186 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1200 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
  have Z1229 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1230 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1235 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1241 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1250 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1281 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1286 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1287 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1292 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1299 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1309 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1318 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1321 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1322 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1323 := (m.upC 25 0 [27, 9, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1328 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1333 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1335 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1336 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1337 := (m.upC 25 1 [24, 27, 57] (by decide))
  have Z1341 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1342 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1343 := (m.upC 25 1 [24, 9, 57] (by decide))
  have Z1347 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1348 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1349 := (m.upC 25 1 [27, 9, 57] (by decide))
  have Z1353 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1354 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1356 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1358 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1359 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1362 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1368 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1369 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1370 := (m.upC 26 0 [27, 10, 58] (by decide))
  have Z1374 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1375 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1382 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1388 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1389 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1391 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1394 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1396 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1400 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1401 := (m.upC 26 1 [24, 18, 58] (by decide))
  have Z1402 := (m.upC 26 1 [24, 10, 58] (by decide))
  have Z1403 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1404 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1406 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1407 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1408 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1409 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1410 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1411 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1412 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1413 := (m.sepC 27 (by decide))
  have Z1415 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1416 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1417 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1421 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1422 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1423 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1427 := (m.upC 27 0 [25, 19, 11] (by decide))
  have Z1428 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1429 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1433 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1434 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1440 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1442 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1445 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1451 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1463 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1466 := (m.pinC 28 0 (by decide))
  have Z1467 := (m.pinC 28 1 (by decide))
  have Z1468 := (m.upC 28 0 [29, 30] (by decide))
  have Z1469 := (m.upC 28 0 [29, 24] (by decide))
  have Z1470 := (m.upC 28 0 [29, 20] (by decide))
  have Z1473 := (m.upC 28 0 [30, 24] (by decide))
  have Z1474 := (m.upC 28 0 [30, 20] (by decide))
  have Z1475 := (m.upC 28 0 [30, 12] (by decide))
  have Z1477 := (m.upC 28 0 [24, 20] (by decide))
  have Z1483 := (m.lowC 28 0 [29, 30, 24, 20, 12, 60] (by decide))
  have Z1489 := (m.upC 28 1 [30, 24] (by decide))
  have Z1490 := (m.upC 28 1 [30, 20] (by decide))
  have Z1491 := (m.upC 28 1 [30, 12] (by decide))
  have Z1493 := (m.upC 28 1 [24, 20] (by decide))
  have Z1494 := (m.upC 28 1 [24, 12] (by decide))
  have Z1499 := (m.lowC 28 1 [29, 30, 24, 20, 12, 60] (by decide))
  have Z1505 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1508 := (m.upC 29 0 [28, 21, 13] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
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
  have Z1606 := (m.sepC 31 (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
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
  have Z1727 := (m.upC 33 0 [35, 41, 1] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1730 := (m.upC 33 0 [37, 41, 1] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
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
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1849 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1855 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1861 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1862 := (m.upC 35 1 [39, 43, 3] (by decide))
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1864 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1936 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1947 := (m.lowC 37 0 [36, 39, 33, 53, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1953 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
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
  have Z2030 := (m.sepC 39 (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2043 := (m.upC 39 0 [37, 35, 7] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2045 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2046 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2048 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2049 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2069 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2074 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2090 := (m.upC 40 0 [41, 44, 8] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2158 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2160 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2165 := (m.upC 41 1 [40, 43, 57] (by decide))
  have Z2173 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2174 := (m.upC 41 1 [43, 45, 57] (by decide))
  have Z2175 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2176 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2178 := (m.upC 41 1 [43, 57, 9] (by decide))
  have Z2182 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2211 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2221 := (m.upC 42 1 [43, 46, 58] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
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
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2297 := (m.upC 44 0 [45, 46] (by decide))
  have Z2298 := (m.upC 44 0 [45, 40] (by decide))
  have Z2299 := (m.upC 44 0 [45, 36] (by decide))
  have Z2301 := (m.upC 44 0 [45, 12] (by decide))
  have Z2302 := (m.upC 44 0 [46, 40] (by decide))
  have Z2303 := (m.upC 44 0 [46, 36] (by decide))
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
  have Z2326 := (m.upC 44 1 [36, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [45, 46, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2331 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2334 := (m.upC 45 0 [44, 41, 37] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2338 := (m.upC 45 0 [44, 37, 13] (by decide))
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
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2386 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2433 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2466 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2467 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2478 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2494 := (m.upC 48 0 [49, 16] (by decide))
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
  have Z2633 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2637 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2639 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2645 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2646 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2647 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2648 := (m.upC 51 0 [59, 35, 19] (by decide))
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
  have Z2720 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2744 := (m.upC 53 0 [52, 37, 21] (by decide))
  have Z2747 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2768 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2769 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2777 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2778 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2780 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2783 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2789 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2792 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2796 := (m.upC 54 0 [55, 62, 22] (by decide))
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
  have Z2866 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2895 := (m.upC 56 0 [57, 58, 48] (by decide))
  have Z2916 := (m.lowC 56 0 [57, 58, 60, 40, 24] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2927 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2962 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2989 := (m.upC 57 1 [61, 49, 41] (by decide))
  have Z2990 := (m.upC 57 1 [61, 49, 25] (by decide))
  have Z2991 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z2996 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3000 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3004 := (m.upC 58 0 [59, 62, 50] (by decide))
  have Z3005 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3006 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3009 := (m.upC 58 0 [59, 42, 26] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3045 := (m.upC 58 1 [50, 42, 26] (by decide))
  have Z3046 := (m.lowC 58 1 [59, 56, 62, 50, 42] (by decide))
  have Z3047 := (m.lowC 58 1 [59, 56, 62, 50, 26] (by decide))
  have Z3048 := (m.lowC 58 1 [59, 56, 62, 42, 26] (by decide))
  have Z3050 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3051 := (m.lowC 58 1 [56, 62, 50, 42, 26] (by decide))
  have Z3054 := (m.upC 59 0 [58, 57, 51] (by decide))
  have Z3056 := (m.upC 59 0 [58, 57, 27] (by decide))
  have Z3061 := (m.upC 59 0 [58, 51, 27] (by decide))
  have Z3067 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3141 := (m.upC 60 1 [61, 44, 28] (by decide))
  have Z3195 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3196 := (m.upC 61 1 [63, 57, 45] (by decide))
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
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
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
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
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
  have Z3464 := (m.bitC 14 3 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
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
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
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
  have Z3975 := (m.poolC true [7, 11] [32] 0 0 (by decide))
  have Z3979 := (m.poolC true [7, 13] [32] 0 0 (by decide))
  have Z3982 := (m.poolC true [7, 14] [16] 1 0 (by decide))
  have Z3983 := (m.poolC true [7, 14] [32] 0 0 (by decide))
  have Z3988 := (m.poolC true [7, 19] [32] 0 1 (by decide))
  have Z3991 := (m.poolC true [7, 21] [32] 0 0 (by decide))
  have Z3992 := (m.poolC true [7, 21] [32] 0 1 (by decide))
  have Z4000 := (m.poolC true [7, 25] [32] 0 1 (by decide))
  have Z4001 := (m.poolC true [7, 26] [16] 0 0 (by decide))
  have Z4003 := (m.poolC true [7, 26] [32] 0 0 (by decide))
  have Z4011 := (m.poolC true [7, 35] [32] 0 0 (by decide))
  have Z4012 := (m.poolC true [7, 35] [32] 0 1 (by decide))
  have Z4015 := (m.poolC true [7, 37] [32] 0 0 (by decide))
  have Z4016 := (m.poolC true [7, 37] [32] 0 1 (by decide))
  have Z4018 := (m.poolC true [7, 38] [16] 1 0 (by decide))
  have Z4019 := (m.poolC true [7, 38] [32] 0 0 (by decide))
  have Z4020 := (m.poolC true [7, 38] [32] 0 1 (by decide))
  have Z4023 := (m.poolC true [7, 41] [32] 0 0 (by decide))
  have Z4024 := (m.poolC true [7, 41] [32] 0 1 (by decide))
  have Z4030 := (m.poolC true [7, 47] [16] 1 0 (by decide))
  have Z4031 := (m.poolC true [7, 47] [32] 0 0 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4064 := (m.poolC true [11, 21] [32] 0 1 (by decide))
  have Z4076 := (m.poolC true [11, 26] [32] 0 1 (by decide))
  have Z4083 := (m.poolC true [11, 35] [32] 0 0 (by decide))
  have Z4084 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4087 := (m.poolC true [11, 37] [32] 0 0 (by decide))
  have Z4088 := (m.poolC true [11, 37] [32] 0 1 (by decide))
  have Z4089 := (m.poolC true [11, 38] [16] 0 0 (by decide))
  have Z4091 := (m.poolC true [11, 38] [32] 0 0 (by decide))
  have Z4092 := (m.poolC true [11, 38] [32] 0 1 (by decide))
  have Z4095 := (m.poolC true [11, 41] [32] 0 0 (by decide))
  have Z4099 := (m.poolC true [11, 42] [32] 0 0 (by decide))
  have Z4100 := (m.poolC true [11, 42] [32] 0 1 (by decide))
  have Z4104 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4122 := (m.poolC true [13, 14] [16] 1 0 (by decide))
  have Z4123 := (m.poolC true [13, 14] [32] 0 0 (by decide))
  have Z4124 := (m.poolC true [13, 14] [32] 0 1 (by decide))
  have Z4126 := (m.poolC true [13, 19] [16] 1 0 (by decide))
  have Z4128 := (m.poolC true [13, 19] [32] 0 1 (by decide))
  have Z4134 := (m.poolC true [13, 22] [16] 1 0 (by decide))
  have Z4136 := (m.poolC true [13, 22] [32] 0 1 (by decide))
  have Z4140 := (m.poolC true [13, 25] [32] 0 1 (by decide))
  have Z4149 := (m.poolC true [13, 35] [16] 0 0 (by decide))
  have Z4151 := (m.poolC true [13, 35] [32] 0 0 (by decide))
  have Z4152 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4155 := (m.poolC true [13, 37] [32] 0 0 (by decide))
  have Z4159 := (m.poolC true [13, 38] [32] 0 0 (by decide))
  have Z4160 := (m.poolC true [13, 38] [32] 0 1 (by decide))
  have Z4163 := (m.poolC true [13, 41] [32] 0 0 (by decide))
  have Z4164 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4167 := (m.poolC true [13, 42] [32] 0 0 (by decide))
  have Z4190 := (m.poolC true [14, 19] [16] 1 0 (by decide))
  have Z4191 := (m.poolC true [14, 19] [32] 0 0 (by decide))
  have Z4192 := (m.poolC true [14, 19] [32] 0 1 (by decide))
  have Z4198 := (m.poolC true [14, 22] [16] 1 0 (by decide))
  have Z4200 := (m.poolC true [14, 22] [32] 0 1 (by decide))
  have Z4203 := (m.poolC true [14, 25] [32] 0 0 (by decide))
  have Z4216 := (m.poolC true [14, 35] [32] 0 1 (by decide))
  have Z4219 := (m.poolC true [14, 37] [32] 0 0 (by decide))
  have Z4223 := (m.poolC true [14, 38] [32] 0 0 (by decide))
  have Z4224 := (m.poolC true [14, 38] [32] 0 1 (by decide))
  have Z4227 := (m.poolC true [14, 41] [32] 0 0 (by decide))
  have Z4234 := (m.poolC true [14, 47] [16] 1 0 (by decide))
  have Z4235 := (m.poolC true [14, 47] [32] 0 0 (by decide))
  have Z4236 := (m.poolC true [14, 47] [32] 0 1 (by decide))
  have Z4254 := (m.poolC true [19, 21] [16] 1 0 (by decide))
  have Z4256 := (m.poolC true [19, 21] [32] 0 1 (by decide))
  have Z4258 := (m.poolC true [19, 22] [16] 1 0 (by decide))
  have Z4260 := (m.poolC true [19, 22] [32] 0 1 (by decide))
  have Z4266 := (m.poolC true [19, 26] [16] 1 0 (by decide))
  have Z4268 := (m.poolC true [19, 26] [32] 0 1 (by decide))
  have Z4276 := (m.poolC true [19, 35] [32] 0 1 (by decide))
  have Z4280 := (m.poolC true [19, 37] [32] 0 1 (by decide))
  have Z4296 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4320 := (m.poolC true [21, 25] [32] 0 1 (by decide))
  have Z4324 := (m.poolC true [21, 26] [32] 0 1 (by decide))
  have Z4331 := (m.poolC true [21, 35] [32] 0 0 (by decide))
  have Z4332 := (m.poolC true [21, 35] [32] 0 1 (by decide))
  have Z4336 := (m.poolC true [21, 37] [32] 0 1 (by decide))
  have Z4337 := (m.poolC true [21, 38] [16] 0 0 (by decide))
  have Z4339 := (m.poolC true [21, 38] [32] 0 0 (by decide))
  have Z4340 := (m.poolC true [21, 38] [32] 0 1 (by decide))
  have Z4343 := (m.poolC true [21, 41] [32] 0 0 (by decide))
  have Z4372 := (m.poolC true [22, 25] [32] 0 1 (by decide))
  have Z4373 := (m.poolC true [22, 26] [16] 0 0 (by decide))
  have Z4374 := (m.poolC true [22, 26] [16] 1 0 (by decide))
  have Z4376 := (m.poolC true [22, 26] [32] 0 1 (by decide))
  have Z4389 := (m.poolC true [22, 38] [16] 0 0 (by decide))
  have Z4391 := (m.poolC true [22, 38] [32] 0 0 (by decide))
  have Z4392 := (m.poolC true [22, 38] [32] 0 1 (by decide))
  have Z4395 := (m.poolC true [22, 41] [32] 0 0 (by decide))
  have Z4402 := (m.poolC true [22, 47] [16] 1 0 (by decide))
  have Z4424 := (m.poolC true [25, 26] [32] 0 1 (by decide))
  have Z4432 := (m.poolC true [25, 35] [32] 0 1 (by decide))
  have Z4436 := (m.poolC true [25, 37] [32] 0 1 (by decide))
  have Z4440 := (m.poolC true [25, 38] [32] 0 1 (by decide))
  have Z4451 := (m.poolC true [25, 47] [32] 0 0 (by decide))
  have Z4483 := (m.poolC true [26, 38] [32] 0 0 (by decide))
  have Z4484 := (m.poolC true [26, 38] [32] 0 1 (by decide))
  have Z4487 := (m.poolC true [26, 41] [32] 0 0 (by decide))
  have Z4492 := (m.poolC true [26, 42] [32] 0 1 (by decide))
  have Z4495 := (m.poolC true [26, 47] [32] 0 0 (by decide))
  have Z4555 := (m.poolC true [35, 37] [32] 0 0 (by decide))
  have Z4556 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4559 := (m.poolC true [35, 38] [32] 0 0 (by decide))
  have Z4560 := (m.poolC true [35, 38] [32] 0 1 (by decide))
  have Z4563 := (m.poolC true [35, 41] [32] 0 0 (by decide))
  have Z4564 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4568 := (m.poolC true [35, 42] [32] 0 1 (by decide))
  have Z4589 := (m.poolC true [37, 38] [16] 0 0 (by decide))
  have Z4591 := (m.poolC true [37, 38] [32] 0 0 (by decide))
  have Z4592 := (m.poolC true [37, 38] [32] 0 1 (by decide))
  have Z4595 := (m.poolC true [37, 41] [32] 0 0 (by decide))
  have Z4603 := (m.poolC true [37, 47] [32] 0 0 (by decide))
  have Z4623 := (m.poolC true [38, 41] [32] 0 0 (by decide))
  have Z4624 := (m.poolC true [38, 41] [32] 0 1 (by decide))
  have Z4627 := (m.poolC true [38, 42] [32] 0 0 (by decide))
  have Z4631 := (m.poolC true [38, 47] [32] 0 0 (by decide))
  have Z4632 := (m.poolC true [38, 47] [32] 0 1 (by decide))
  have Z4655 := (m.poolC true [41, 47] [32] 0 0 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [7, 11, 14] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [7, 11, 19] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [7, 11, 22] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [7, 11, 25] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [7, 11, 35] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [7, 11, 37] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [7, 11, 38] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [7, 11, 41] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [7, 11, 47] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [7, 13, 26] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [7, 13, 37] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [7, 13, 38] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 14, 19] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 14, 21] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [7, 14, 22] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [7, 14, 25] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [7, 14, 26] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 14, 35] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 14, 37] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [7, 14, 38] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 14, 41] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [7, 19, 22] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [7, 19, 26] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [7, 19, 37] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [7, 19, 38] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [7, 19, 41] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [7, 21, 26] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 21, 37] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [7, 21, 38] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 21, 41] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [7, 22, 25] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [7, 22, 26] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [7, 22, 37] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [7, 22, 38] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [7, 22, 41] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [7, 22, 47] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [7, 25, 26] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [7, 25, 35] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [7, 25, 37] [] 0 0 (by decide))
  have Z4830 := (m.poolC true [7, 25, 38] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 25, 41] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [7, 25, 47] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [7, 26, 37] [] 0 0 (by decide))
  have Z4841 := (m.poolC true [7, 26, 38] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [7, 26, 41] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [7, 35, 38] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 35, 41] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [7, 37, 38] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [7, 37, 41] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [7, 37, 47] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [7, 38, 41] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [7, 38, 42] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [7, 38, 47] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [7, 41, 47] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 14] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [11, 13, 22] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [11, 13, 38] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [11, 14, 19] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [11, 14, 21] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [11, 14, 22] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [11, 14, 35] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [11, 14, 37] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [11, 14, 38] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [11, 14, 42] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 14, 47] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [11, 19, 22] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [11, 19, 37] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [11, 19, 38] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [11, 19, 42] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [11, 21, 22] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [11, 21, 38] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [11, 22, 26] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [11, 22, 38] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [11, 22, 41] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [11, 22, 42] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [11, 22, 47] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [11, 25, 38] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [11, 26, 38] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [11, 26, 42] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [11, 35, 38] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [11, 37, 38] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [11, 37, 42] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [11, 38, 42] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [11, 38, 47] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [13, 14, 19] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [13, 14, 22] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 14, 25] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 14, 26] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [13, 14, 35] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 14, 37] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [13, 14, 38] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 14, 41] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 14, 42] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [13, 19, 22] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [13, 19, 38] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [13, 19, 42] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [13, 21, 38] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [13, 22, 26] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [13, 22, 35] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [13, 22, 37] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [13, 22, 38] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [13, 22, 41] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [13, 22, 42] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5119 := (m.poolC true [13, 25, 38] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z5130 := (m.poolC true [13, 26, 38] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [13, 35, 38] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [13, 37, 38] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [13, 38, 41] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [13, 38, 42] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [13, 38, 47] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [14, 19, 21] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [14, 19, 22] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [14, 19, 25] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [14, 19, 26] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [14, 19, 35] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [14, 19, 37] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [14, 19, 38] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [14, 19, 41] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [14, 19, 42] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 47] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [14, 21, 22] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [14, 21, 26] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [14, 21, 35] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [14, 21, 38] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [14, 21, 42] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [14, 22, 25] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [14, 22, 26] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [14, 22, 35] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [14, 22, 37] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [14, 22, 38] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [14, 22, 41] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [14, 22, 42] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 47] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [14, 25, 26] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [14, 25, 35] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [14, 25, 37] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [14, 25, 38] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [14, 25, 42] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 47] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [14, 26, 37] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [14, 26, 38] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [14, 26, 42] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 47] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [14, 35, 37] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [14, 35, 41] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [14, 35, 42] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [14, 35, 47] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [14, 37, 38] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [14, 37, 41] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [14, 37, 42] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [14, 37, 47] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [14, 38, 41] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [14, 38, 42] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [14, 38, 47] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [14, 41, 47] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 42, 47] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [19, 21, 38] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [19, 21, 42] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [19, 22, 37] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [19, 22, 38] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [19, 22, 42] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [19, 25, 38] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [19, 25, 42] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [19, 26, 38] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [19, 26, 42] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [19, 35, 38] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [19, 37, 38] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [19, 37, 42] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [19, 38, 41] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [19, 38, 42] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [19, 38, 47] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [21, 22, 26] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [21, 22, 38] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [21, 22, 41] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [21, 22, 42] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [21, 25, 38] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [21, 26, 38] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [21, 35, 38] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [21, 37, 38] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [21, 38, 41] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [21, 38, 42] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [21, 38, 47] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [22, 25, 37] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [22, 25, 38] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [22, 25, 42] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [22, 26, 38] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [22, 26, 41] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [22, 35, 37] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [22, 35, 38] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [22, 35, 41] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [22, 35, 42] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [22, 37, 38] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [22, 37, 41] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [22, 37, 42] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [22, 38, 41] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [22, 38, 42] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [22, 38, 47] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [22, 41, 42] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [22, 42, 47] [] 0 0 (by decide))
  have Z5590 := (m.poolC true [25, 26, 38] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [25, 35, 38] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5617 := (m.poolC true [25, 37, 38] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [25, 38, 41] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [25, 38, 47] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [26, 35, 38] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [26, 37, 38] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [26, 38, 41] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [26, 38, 42] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [26, 38, 47] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [35, 37, 38] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [35, 38, 42] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [35, 38, 47] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [37, 38, 41] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [37, 38, 42] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [37, 38, 47] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [38, 41, 42] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [38, 41, 47] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [12] 1 0 (by decide))
  have Z5958 := (m.poolC false [3, 6] [12] 1 0 (by decide))
  have Z5970 := (m.poolC false [3, 15] [12] 1 0 (by decide))
  have Z5974 := (m.poolC false [3, 17] [12] 1 0 (by decide))
  have Z5978 := (m.poolC false [3, 18] [12] 1 0 (by decide))
  have Z5986 := (m.poolC false [3, 27] [12] 1 0 (by decide))
  have Z5998 := (m.poolC false [3, 39] [12] 1 0 (by decide))
  have Z6006 := (m.poolC false [3, 51] [12] 1 0 (by decide))
  have Z6014 := (m.poolC false [3, 54] [12] 1 0 (by decide))
  have Z6026 := (m.poolC false [3, 63] [12] 1 0 (by decide))
  have Z6030 := (m.poolC false [5, 6] [12] 1 0 (by decide))
  have Z6042 := (m.poolC false [5, 15] [12] 1 0 (by decide))
  have Z6058 := (m.poolC false [5, 27] [12] 1 0 (by decide))
  have Z6070 := (m.poolC false [5, 39] [12] 1 0 (by decide))
  have Z6078 := (m.poolC false [5, 51] [12] 1 0 (by decide))
  have Z6110 := (m.poolC false [6, 15] [12] 1 0 (by decide))
  have Z6126 := (m.poolC false [6, 27] [12] 1 0 (by decide))
  have Z6138 := (m.poolC false [6, 39] [12] 1 0 (by decide))
  have Z6146 := (m.poolC false [6, 51] [12] 1 0 (by decide))
  have Z6174 := (m.poolC false [9, 15] [12] 1 0 (by decide))
  have Z6210 := (m.poolC false [9, 51] [12] 1 0 (by decide))
  have Z6218 := (m.poolC false [9, 54] [12] 1 0 (by decide))
  have Z6234 := (m.poolC false [10, 15] [12] 1 0 (by decide))
  have Z6294 := (m.poolC false [15, 17] [12] 1 0 (by decide))
  have Z6298 := (m.poolC false [15, 18] [12] 1 0 (by decide))
  have Z6306 := (m.poolC false [15, 27] [12] 1 0 (by decide))
  have Z6309 := (m.poolC false [15, 33] [12] 0 0 (by decide))
  have Z6310 := (m.poolC false [15, 33] [12] 1 0 (by decide))
  have Z6313 := (m.poolC false [15, 34] [12] 0 0 (by decide))
  have Z6314 := (m.poolC false [15, 34] [12] 1 0 (by decide))
  have Z6326 := (m.poolC false [15, 51] [12] 1 0 (by decide))
  have Z6330 := (m.poolC false [15, 53] [12] 1 0 (by decide))
  have Z6334 := (m.poolC false [15, 54] [12] 1 0 (by decide))
  have Z6341 := (m.poolC false [15, 58] [12] 0 0 (by decide))
  have Z6342 := (m.poolC false [15, 58] [12] 1 0 (by decide))
  have Z6346 := (m.poolC false [15, 63] [12] 1 0 (by decide))
  have Z6350 := (m.poolC false [17, 18] [12] 1 0 (by decide))
  have Z6358 := (m.poolC false [17, 27] [12] 1 0 (by decide))
  have Z6378 := (m.poolC false [17, 51] [12] 1 0 (by decide))
  have Z6398 := (m.poolC false [17, 63] [12] 1 0 (by decide))
  have Z6406 := (m.poolC false [18, 27] [12] 1 0 (by decide))
  have Z6426 := (m.poolC false [18, 51] [12] 1 0 (by decide))
  have Z6446 := (m.poolC false [18, 63] [12] 1 0 (by decide))
  have Z6502 := (m.poolC false [27, 39] [12] 1 0 (by decide))
  have Z6510 := (m.poolC false [27, 51] [12] 1 0 (by decide))
  have Z6546 := (m.poolC false [33, 51] [12] 1 0 (by decide))
  have Z6606 := (m.poolC false [39, 51] [12] 1 0 (by decide))
  have Z6693 := (m.poolC false [54, 58] [12] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 6, 10] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 6, 15] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 9, 57] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 53] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 54] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 58] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 15, 63] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 63] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 63] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 27, 58] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 27, 63] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 63] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 39, 63] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 51, 54] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 51, 63] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 54, 58] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 15, 18] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 15, 54] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 15, 58] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 15, 63] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 34, 58] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 39, 54] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [5, 39, 57] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 51, 63] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [6, 10, 27] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [6, 10, 51] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [6, 15, 27] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [6, 15, 54] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [6, 15, 58] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [6, 15, 63] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [6, 39, 63] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [9, 15, 53] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [9, 15, 54] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [9, 15, 58] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [9, 15, 63] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [9, 34, 58] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [9, 51, 63] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [9, 53, 63] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [10, 15, 18] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [10, 15, 54] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [10, 15, 58] [] 0 0 (by decide))
  have Z7373 := (m.poolC false [10, 39, 54] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [10, 39, 63] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [10, 51, 63] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [10, 54, 58] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [10, 54, 63] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [10, 58, 63] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [15, 17, 58] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [15, 17, 63] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [15, 18, 54] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 18, 58] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [15, 18, 63] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 27, 53] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 27, 54] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 27, 58] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [15, 27, 63] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 33, 54] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 33, 58] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 33, 63] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 34, 58] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [15, 34, 63] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 39, 53] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [15, 39, 54] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [15, 39, 57] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 39, 58] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [15, 39, 63] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 51, 53] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [15, 51, 54] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [15, 51, 58] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [15, 51, 63] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [15, 53, 54] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 53, 58] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 54, 58] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [15, 54, 63] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [15, 57, 58] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [15, 58, 63] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 63] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 27, 54] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 27, 63] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [17, 51, 63] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [17, 54, 58] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [17, 54, 63] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [17, 58, 63] [] 0 0 (by decide))
  have Z7580 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [18, 27, 53] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 27, 63] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [18, 39, 53] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [18, 39, 54] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [18, 51, 53] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 51, 63] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [18, 54, 58] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [18, 58, 63] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [27, 39, 53] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [27, 39, 54] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [27, 51, 57] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [27, 51, 63] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [27, 53, 63] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [27, 54, 58] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [27, 58, 63] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 58] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [33, 39, 54] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [33, 51, 54] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [34, 39, 53] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [34, 39, 54] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 39, 63] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [34, 51, 54] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [34, 51, 63] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [39, 51, 54] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [39, 51, 63] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [39, 53, 57] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [39, 53, 63] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [51, 54, 58] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [51, 54, 63] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [51, 58, 63] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [53, 57, 63] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [54, 58, 63] [] 0 0 (by decide))
  intro h16 h39 h56 h60 h63 h64 h80 h84 h88 h96 h103 h108 h120 h124 h126 h127
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u39 := negOk (f:=f) (i:=39) (fun eq => h39 ((cell (p:=z) (x:=38) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := posOk (f:=f) (i:=56) ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mpr h56)
  have u60 := posOk (f:=f) (i:=60) ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mpr h60)
  have u63 := posOk (f:=f) (i:=63) ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mpr h63)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := posOk (f:=f) (i:=88) ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mpr h88)
  have u96 := posOk (f:=f) (i:=96) ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mpr h96)
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := posOk (f:=f) (i:=108) ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mpr h108)
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u126 := posOk (f:=f) (i:=126) ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mpr h126)
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u24 := (R u88 Z1201 88)
  have u29 := Z1466
  have u93 := Z1467
  have u94 := (R u126 (R u96 (R u93 Z1530 93) 96) 126)
  have u32 := (R u96 Z1606 96)
  have u44 := (R u108 Z2242 108)
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have u61 := (R u63 (R u45 (R u29 Z3121 29) 45) 63)
  have u125 := (R u126 (R u109 (R u93 Z3141 93) 109) 126)
  have good : Claims4 f s24517 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),(R (R Z4092 u39 39) u103 103),(R u1 Z3 1),(R u1 Z3 1)⟩,⟨Z696,Z5129,Z696,Z696⟩,⟨(R Z1813 u103 103),Z6812,(R Z1813 u103 103),(R Z1813 u103 103)⟩,(R u60 (R u56 Z2645 56) 60)⟩,⟨⟨Z161,Z4432,Z161,Z161⟩,⟨(R Z1015 u24 24),Z5298,(R Z1015 u24 24),(R Z1015 u24 24)⟩,⟨Z1974,(R Z7394 u64 64),Z1974,Z1974⟩,(R u60 Z3009 60)⟩,⟨⟨Z331,Z4800,Z331,Z331⟩,⟨Z1323,Z5525,Z1323,Z1323⟩,⟨(R u108 Z2273 108),Z7618,(R u108 Z2273 108),(R u108 Z2273 108)⟩,Z3462⟩,⟨⟨Z510,Z4960,Z510,Z510⟩,⟨(R (R Z1463 u84 84) u124 124),Z6014,(R (R Z1463 u84 84) u124 124),(R (R Z1463 u84 84) u124 124)⟩,(R (R (R Z2461 u16 16) u44 44) u64 64),Z3759⟩⟩,⟨⟨⟨(R u65 Z34 65),Z4155,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R u49 (R u1 Z849 1) 49),Z5178,(R u49 (R u1 Z849 1) 49),(R u49 (R u1 Z849 1) 49)⟩,⟨(R Z1840 u44 44),Z6870,(R Z1840 u44 44),(R Z1840 u44 44)⟩,Z2734⟩,⟨⟨(R Z192 u84 84),(R (R Z4589 u39 39) u103 103),(R Z192 u84 84),(R Z192 u84 84)⟩,⟨(R Z1118 u24 24),(R Z5347 u84 84),(R Z1118 u24 24),(R Z1118 u24 24)⟩,⟨Z2074,(R (R Z7438 u16 16) u80 80),Z2074,Z2074⟩,(R (R u60 (R Z3078 u44 44) 60) u64 64)⟩,⟨⟨(R (R Z378 u16 16) u24 24),Z4829,(R (R Z378 u16 16) u24 24),(R (R Z378 u16 16) u24 24)⟩,⟨(R Z1354 u94 94),Z5572,(R Z1354 u94 94),(R Z1354 u94 94)⟩,⟨(R u45 Z2301 45),Z7744,(R u45 Z2301 45),(R u45 Z2301 45)⟩,Z3528⟩,⟨⟨Z544,Z5014,Z544,Z544⟩,⟨(R u29 Z1506 29),(R (R Z6298 u16 16) u80 80),(R u29 Z1506 29),(R u29 Z1506 29)⟩,(R u113 Z2514 113),Z3835⟩⟩,⟨⟨⟨(R u65 Z66 65),Z4227,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R Z930 u84 84),Z5216,(R Z930 u84 84),(R Z930 u84 84)⟩,⟨(R u108 Z1862 108),Z7013,(R u108 Z1862 108),(R u108 Z1862 108)⟩,(R (R Z2836 u103 103) u120 120)⟩,⟨⟨Z263,Z4738,Z263,Z263⟩,⟨(R Z1169 u24 24),(R Z5397 u84 84),(R Z1169 u24 24),(R Z1169 u24 24)⟩,⟨(R Z2157 u44 44),(R (R Z7463 u16 16) u80 80),(R Z2157 u44 44),(R Z2157 u44 44)⟩,Z3320⟩,⟨⟨Z455,(R (R Z4878 u39 39) u103 103),Z455,Z455⟩,⟨Z1389,(R (R Z5664 u39 39) u103 103),Z1389,Z1389⟩,⟨(R u45 Z2330 45),(R Z7847 u64 64),(R u45 Z2330 45),(R u45 Z2330 45)⟩,Z3613⟩,⟨⟨Z563,Z5066,Z563,Z563⟩,⟨(R u96 (R u88 Z1641 88) 96),Z6406,(R u96 (R u88 Z1641 88) 96),(R u96 (R u88 Z1641 88) 96)⟩,(R u113 Z2549 113),Z3885⟩⟩,⟨⟨⟨(R u1 Z104 1),Z4332,(R u1 Z104 1),(R u1 Z104 1)⟩,⟨(R Z984 u84 84),Z5249,(R Z984 u84 84),(R Z984 u84 84)⟩,⟨Z1948,(R (R Z7200 u16 16) u80 80),Z1948,Z1948⟩,(R u113 Z2928 113)⟩,⟨⟨Z291,Z4769,Z291,Z291⟩,⟨(R u96 (R u88 Z1241 88) 96),(R (R Z5465 u39 39) u103 103),(R u96 (R u88 Z1241 88) 96),(R u96 (R u88 Z1241 88) 96)⟩,⟨Z2209,Z7495,Z2209,Z2209⟩,Z3385⟩,⟨⟨Z492,Z4928,Z492,Z492⟩,⟨Z1413,(R (R Z5790 u39 39) u103 103),Z1413,Z1413⟩,(R u45 Z2383 45),Z3675⟩,⟨⟨Z605,Z5093,Z605,Z605⟩,⟨Z1734,(R (R Z6780 u16 16) u80 80),Z1734,Z1734⟩,(R u49 Z2589 49),(R (R Z4018 u39 39) u103 103)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z4104,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R Z722 u94 94),Z5133,(R Z722 u94 94),(R Z722 u94 94)⟩,⟨Z1818,Z6833,Z1818,Z1818⟩,(R (R Z2675 u120 120) u124 124)⟩,⟨⟨Z165,(R (R Z4483 u39 39) u103 103),Z165,Z165⟩,⟨(R u29 Z1051 29),(R (R (R Z5319 u39 39) u84 84) u103 103),(R u29 Z1051 29),(R u29 Z1051 29)⟩,⟨Z2041,(R (R Z7403 u16 16) u80 80),Z2041,Z2041⟩,(R (R Z3047 u124 124) u127 127)⟩,⟨⟨Z347,(R (R Z4805 u39 39) u103 103),Z347,Z347⟩,⟨Z1330,(R (R Z5543 u39 39) u103 103),Z1330,Z1330⟩,⟨(R u108 Z2281 108),Z7706,(R u108 Z2281 108),(R u108 Z2281 108)⟩,Z3467⟩,⟨⟨Z515,Z4972,Z515,Z515⟩,⟨(R u29 Z1473 29),Z6058,(R u29 Z1473 29),(R u29 Z1473 29)⟩,(R u108 Z2478 108),Z3763⟩⟩,⟨⟨⟨(R u1 Z38 1),Z4164,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R u113 (R u65 Z875 65) 113),(R Z5196 u84 84),(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨(R u108 Z1849 108),Z6909,(R u108 Z1849 108),(R u108 Z1849 108)⟩,(R u126 Z2768 126)⟩,⟨⟨(R u65 Z221 65),Z4603,(R u65 Z221 65),(R u65 Z221 65)⟩,⟨(R u88 Z1124 88),(R Z5357 u84 84),(R u88 Z1124 88),(R u88 Z1124 88)⟩,⟨(R (R Z2081 u103 103) u120 120),(R (R (R Z7443 u16 16) u64 64) u80 80),(R (R Z2081 u103 103) u120 120),(R (R Z2081 u103 103) u120 120)⟩,(R u126 (R (R Z3206 u94 94) u125 125) 126)⟩,⟨⟨(R u88 Z389 88),Z4840,(R u88 Z389 88),(R u88 Z389 88)⟩,⟨(R Z1359 u94 94),Z5608,(R Z1359 u94 94),(R Z1359 u94 94)⟩,⟨(R (R u45 Z2312 45) u61 61),Z7772,(R (R u45 Z2312 45) u61 61),(R (R u45 Z2312 45) u61 61)⟩,Z3538⟩,⟨⟨Z548,Z5024,Z548,Z548⟩,⟨(R u29 Z1565 29),(R (R Z6313 u16 16) u80 80),(R u29 Z1565 29),(R u29 Z1565 29)⟩,(R u113 Z2518 113),Z3859⟩⟩,⟨⟨⟨(R u65 Z70 65),(R Z4254 u84 84),(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z934,Z5225,Z934,Z934⟩,⟨Z1871,Z7062,Z1871,Z1871⟩,(R u56 Z2841 56)⟩,⟨⟨Z269,Z4744,Z269,Z269⟩,⟨(R u88 Z1175 88),Z5422,(R u88 Z1175 88),(R u88 Z1175 88)⟩,⟨(R Z2162 u44 44),(R (R (R Z7467 u16 16) u64 64) u80 80),(R Z2162 u44 44),(R Z2162 u44 44)⟩,Z3327⟩,⟨⟨Z466,Z4906,Z466,Z466⟩,⟨Z1400,Z5675,Z1400,Z1400⟩,(R u45 Z2336 45),Z3635⟩,⟨⟨Z568,(R Z5074 u84 84),Z568,Z568⟩,⟨(R u49 (R u1 Z1675 1) 49),Z6510,(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,(R u113 Z2553 113),Z3982⟩⟩,⟨⟨⟨(R u65 Z118 65),(R (R Z4340 u39 39) u103 103),(R u65 Z118 65),(R u65 Z118 65)⟩,⟨Z991,Z5268,Z991,Z991⟩,⟨Z1954,(R Z7286 u64 64),Z1954,Z1954⟩,(R u60 Z2962 60)⟩,⟨⟨Z295,Z4774,Z295,Z295⟩,⟨(R u93 Z1281 93),Z5475,(R u93 Z1281 93),(R u93 Z1281 93)⟩,⟨(R u108 Z2217 108),Z7519,(R u108 Z2217 108),(R u108 Z2217 108)⟩,Z3399⟩,⟨⟨Z498,(R Z4937 u84 84),Z498,Z498⟩,⟨Z1421,Z5802,Z1421,Z1421⟩,(R u45 Z2395 45),Z3710⟩,⟨⟨(R Z612 u80 80),Z5103,(R Z612 u80 80),(R Z612 u80 80)⟩,⟨Z1751,(R (R Z6785 u16 16) u80 80),Z1751,Z1751⟩,(R u113 Z2603 113),Z4024⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R Z4126 u84 84),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z767,(R (R Z5157 u39 39) u103 103),Z767,Z767⟩,⟨Z1824,Z6839,Z1824,Z1824⟩,(R (R (R Z2679 u84 84) u120 120) u124 124)⟩,⟨⟨Z176,Z4495,Z176,Z176⟩,⟨(R u93 Z1082 93),(R Z5330 u84 84),(R u93 Z1082 93),(R u93 Z1082 93)⟩,⟨(R u56 Z2046 56),(R (R Z7412 u16 16) u80 80),(R u56 Z2046 56),(R u56 Z2046 56)⟩,(R u60 Z3054 60)⟩,⟨⟨(R Z351 u103 103),Z4814,(R Z351 u103 103),(R Z351 u103 103)⟩,⟨Z1337,Z5552,Z1337,Z1337⟩,⟨(R u108 Z2290 108),Z7720,(R u108 Z2290 108),(R u108 Z2290 108)⟩,Z3496⟩,⟨⟨Z522,Z4982,Z522,Z522⟩,⟨(R (R u29 Z1483 29) u61 61),Z6126,(R (R u29 Z1483 29) u61 61),(R (R u29 Z1483 29) u61 61)⟩,(R u113 Z2506 113),Z3773⟩⟩,⟨⟨⟨(R u1 Z42 1),(R Z4192 u84 84),(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z896,(R Z5201 u84 84),Z896,Z896⟩,⟨(R u108 Z1853 108),(R (R Z6942 u16 16) u80 80),(R u108 Z1853 108),(R u108 Z1853 108)⟩,(R u126 Z2780 126)⟩,⟨⟨(R u65 Z233 65),(R (R Z4631 u39 39) u103 103),(R u65 Z233 65),(R u65 Z233 65)⟩,⟨(R u88 Z1133 88),(R Z5377 u84 84),(R u88 Z1133 88),(R u88 Z1133 88)⟩,⟨(R u45 Z2090 45),(R (R Z7449 u16 16) u80 80),(R u45 Z2090 45),(R u45 Z2090 45)⟩,(R (R u63 (R Z3232 u61 61) 63) u64 64)⟩,⟨⟨(R u88 Z398 88),(R (R Z4860 u39 39) u103 103),(R u88 Z398 88),(R u88 Z398 88)⟩,⟨Z1369,(R (R Z5617 u39 39) u103 103),Z1369,Z1369⟩,⟨(R u109 Z2317 109),Z7803,(R u109 Z2317 109),(R u109 Z2317 109)⟩,Z3564⟩,⟨⟨Z555,(R Z5057 u84 84),Z555,Z555⟩,⟨(R u63 (R u29 Z1569 29) 63),(R (R Z6334 u16 16) u80 80),(R u63 (R u29 Z1569 29) 63),(R u63 (R u29 Z1569 29) 63)⟩,(R u49 Z2524 49),Z3866⟩⟩,⟨⟨⟨(R u1 Z89 1),(R Z4266 u84 84),(R u1 Z89 1),(R u1 Z89 1)⟩,⟨Z959,Z5229,Z959,Z959⟩,⟨Z1924,(R (R Z7080 u16 16) u80 80),Z1924,Z1924⟩,(R (R u56 (R Z2862 u24 24) 56) u64 64)⟩,⟨⟨Z281,Z4754,Z281,Z281⟩,⟨(R u88 Z1180 88),Z5426,(R u88 Z1180 88),(R u88 Z1180 88)⟩,⟨(R u108 Z2174 108),(R (R (R Z7478 u16 16) u64 64) u80 80),(R u108 Z2174 108),(R u108 Z2174 108)⟩,Z3337⟩,⟨⟨Z472,Z4912,Z472,Z472⟩,⟨Z1404,Z5688,Z1404,Z1404⟩,(R u109 Z2359 109),Z3644⟩,⟨⟨(R (R Z590 u16 16) u44 44),(R Z5079 u84 84),(R (R Z590 u16 16) u44 44),(R (R Z590 u16 16) u44 44)⟩,⟨(R u113 (R u65 Z1701 65) 113),(R (R Z6716 u16 16) u80 80),(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,(R u113 Z2557 113),Z3992⟩⟩,⟨⟨⟨(R u65 Z128 65),Z4374,(R u65 Z128 65),(R u65 Z128 65)⟩,⟨Z998,(R (R Z5277 u39 39) u103 103),Z998,Z998⟩,⟨Z1962,(R (R Z7299 u16 16) u80 80),Z1962,Z1962⟩,(R u126 Z2990 126)⟩,⟨⟨Z299,(R Z4785 u84 84),Z299,Z299⟩,⟨(R u93 Z1293 93),(R (R Z5483 u39 39) u103 103),(R u93 Z1293 93),(R u93 Z1293 93)⟩,⟨(R u108 Z2222 108),(R Z7563 u64 64),(R u108 Z2222 108),(R u108 Z2222 108)⟩,Z3434⟩,⟨⟨Z502,(R (R (R Z4944 u39 39) u84 84) u103 103),Z502,Z502⟩,⟨(R u60 Z1428 60),Z5954,(R u60 Z1428 60),(R u60 Z1428 60)⟩,(R u109 Z2421 109),Z3718⟩,⟨⟨(R u109 (R u93 Z660 93) 109),Z5108,(R u109 (R u93 Z660 93) 109),(R u109 (R u93 Z660 93) 109)⟩,⟨Z1761,(R (R Z6791 u16 16) u80 80),Z1761,Z1761⟩,(R u113 Z2613 113),Z4064⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z4140,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R Z774 u80 80),(R (R Z5165 u39 39) u103 103),(R Z774 u80 80),(R Z774 u80 80)⟩,⟨Z1831,(R Z6855 u64 64),Z1831,Z1831⟩,(R u113 Z2713 113)⟩,⟨⟨(R Z188 u84 84),(R (R Z4560 u39 39) u103 103),(R Z188 u84 84),(R Z188 u84 84)⟩,⟨Z1102,(R Z5335 u84 84),Z1102,Z1102⟩,⟨(R u56 Z2050 56),(R (R Z7421 u16 16) u80 80),(R u56 Z2050 56),(R u56 Z2050 56)⟩,(R (R u60 (R Z3073 u44 44) 60) u64 64)⟩,⟨⟨Z357,Z4819,Z357,Z357⟩,⟨Z1347,(R (R Z5560 u39 39) u103 103),Z1347,Z1347⟩,⟨(R (R u108 Z2294 108) u124 124),(R Z7732 u64 64),(R (R u108 Z2294 108) u124 124),(R (R u108 Z2294 108) u124 124)⟩,Z3506⟩,⟨⟨Z539,(R (R Z4994 u39 39) u103 103),Z539,Z539⟩,⟨(R u93 Z1493 93),Z6210,(R u93 Z1493 93),(R u93 Z1493 93)⟩,(R u113 Z2510 113),Z3827⟩⟩,⟨⟨⟨(R u65 Z62 65),Z4216,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z907,Z5210,Z907,Z907⟩,⟨(R u108 Z1858 108),Z7007,(R u108 Z1858 108),(R u108 Z1858 108)⟩,(R u63 (R u56 Z2792 56) 63)⟩,⟨⟨Z255,Z4734,Z255,Z255⟩,⟨(R Z1146 u94 94),(R Z5385 u84 84),(R Z1146 u94 94),(R Z1146 u94 94)⟩,⟨(R u109 Z2128 109),(R (R Z7455 u16 16) u80 80),(R u109 Z2128 109),(R u109 Z2128 109)⟩,(R u63 (R Z3237 u61 61) 63)⟩,⟨⟨(R u65 Z440 65),Z4869,(R u65 Z440 65),(R u65 Z440 65)⟩,⟨Z1380,(R (R Z5625 u39 39) u103 103),Z1380,Z1380⟩,⟨(R u109 Z2322 109),(R Z7811 u64 64),(R u109 Z2322 109),(R u109 Z2322 109)⟩,Z3581⟩,⟨⟨Z559,Z5061,Z559,Z559⟩,⟨(R u93 Z1590 93),Z6350,(R u93 Z1590 93),(R u93 Z1590 93)⟩,(R u49 Z2529 49),Z3881⟩⟩,⟨⟨⟨(R u1 Z99 1),(R Z4296 u84 84),(R u1 Z99 1),(R u1 Z99 1)⟩,⟨Z980,Z5238,Z980,Z980⟩,⟨Z1943,(R (R Z7191 u16 16) u80 80),Z1943,Z1943⟩,(R u49 Z2895 49)⟩,⟨⟨Z286,Z4759,Z286,Z286⟩,⟨Z1200,(R (R Z5446 u39 39) u103 103),Z1200,Z1200⟩,⟨(R u108 Z2178 108),(R (R (R Z7485 u16 16) u64 64) u80 80),(R u108 Z2178 108),(R u108 Z2178 108)⟩,Z3357⟩,⟨⟨Z486,(R Z4921 u84 84),Z486,Z486⟩,⟨Z1409,(R (R Z5762 u39 39) u103 103),Z1409,Z1409⟩,(R u126 (R u109 Z2363 109) 126),Z3653⟩,⟨⟨(R u108 Z595 108),(R Z5083 u84 84),(R u108 Z595 108),(R u108 Z595 108)⟩,⟨Z1723,Z6758,Z1723,Z1723⟩,(R u49 Z2579 49),Z4011⟩⟩,⟨⟨⟨Z141,(R (R Z4392 u39 39) u103 103),Z141,Z141⟩,⟨Z1005,(R (R Z5285 u39 39) u103 103),Z1005,Z1005⟩,⟨Z1969,Z7373,Z1969,Z1969⟩,(R u63 (R u60 Z3000 60) 63)⟩,⟨⟨Z308,(R (R (R Z4791 u39 39) u84 84) u103 103),Z308,Z308⟩,⟨Z1309,(R (R Z5513 u39 39) u103 103),Z1309,Z1309⟩,⟨Z2241,Z7583,Z2241,Z2241⟩,Z3455⟩,⟨⟨Z506,Z4953,Z506,Z506⟩,⟨(R u96 Z1440 96),Z5978,(R u96 Z1440 96),(R u96 Z1440 96)⟩,(R (R Z2457 u16 16) u44 44),Z3735⟩,⟨⟨(R Z692 u16 16),(R (R Z5119 u39 39) u103 103),(R Z692 u16 16),(R Z692 u16 16)⟩,⟨(R Z1788 u39 39),Z6800,(R Z1788 u39 39),(R Z1788 u39 39)⟩,(R u113 Z2617 113),Z4087⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z18 1),Z4095,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R (R Z718 u80 80) u94 94),(R (R Z5130 u39 39) u103 103),(R (R Z718 u80 80) u94 94),(R (R Z718 u80 80) u94 94)⟩,⟨(R Z1814 u103 103),Z6813,(R Z1814 u103 103),(R Z1814 u103 103)⟩,(R u60 (R u56 Z2646 56) 60)⟩,⟨⟨Z162,Z4436,Z162,Z162⟩,⟨Z1042,(R Z5314 u84 84),Z1042,Z1042⟩,⟨Z1975,(R Z7397 u64 64),Z1975,Z1975⟩,(R u63 Z3018 63)⟩,⟨⟨Z334,Z4801,Z334,Z334⟩,⟨Z1327,Z5526,Z1327,Z1327⟩,⟨(R u108 Z2275 108),(R Z7622 u64 64),(R u108 Z2275 108),(R u108 Z2275 108)⟩,Z3463⟩,⟨⟨Z511,Z4961,Z511,Z511⟩,⟨(R u29 Z1468 29),(R Z6026 u64 64),(R u29 Z1468 29),(R u29 Z1468 29)⟩,(R u108 Z2466 108),Z3760⟩⟩,⟨⟨⟨Z35,(R (R Z4159 u39 39) u103 103),Z35,Z35⟩,⟨(R u49 (R u1 Z850 1) 49),(R Z5193 u84 84),(R u49 (R u1 Z850 1) 49),(R u49 (R u1 Z850 1) 49)⟩,⟨(R Z1844 u44 44),(R Z6873 u64 64),(R Z1844 u44 44),(R Z1844 u44 44)⟩,Z2744⟩,⟨⟨(R Z193 u84 84),(R (R Z4591 u39 39) u103 103),(R Z193 u84 84),(R Z193 u84 84)⟩,⟨(R Z1119 u24 24),(R Z5353 u84 84),(R Z1119 u24 24),(R Z1119 u24 24)⟩,⟨(R (R Z2077 u103 103) u120 120),(R (R Z7439 u16 16) u80 80),(R (R Z2077 u103 103) u120 120),(R (R Z2077 u103 103) u120 120)⟩,(R u126 Z3195 126)⟩,⟨⟨(R (R Z379 u16 16) u24 24),(R (R Z4830 u39 39) u103 103),(R (R Z379 u16 16) u24 24),(R (R Z379 u16 16) u24 24)⟩,⟨(R Z1355 u94 94),(R (R Z5590 u39 39) u103 103),(R Z1355 u94 94),(R Z1355 u94 94)⟩,⟨(R u45 Z2302 45),(R Z7747 u64 64),(R u45 Z2302 45),(R u45 Z2302 45)⟩,Z3531⟩,⟨⟨Z545,Z5015,Z545,Z545⟩,⟨(R u29 Z1508 29),(R (R Z6306 u16 16) u80 80),(R u29 Z1508 29),(R u29 Z1508 29)⟩,(R u113 Z2515 113),Z3841⟩⟩,⟨⟨⟨(R u65 Z67 65),Z4234,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R Z931 u84 84),Z5217,(R Z931 u84 84),(R Z931 u84 84)⟩,⟨Z1863,(R Z7015 u64 64),Z1863,Z1863⟩,(R (R (R Z2837 u103 103) u120 120) u127 127)⟩,⟨⟨Z264,Z4741,Z264,Z264⟩,⟨(R Z1170 u24 24),(R Z5398 u84 84),(R Z1170 u24 24),(R Z1170 u24 24)⟩,⟨(R Z2158 u44 44),(R (R Z7464 u16 16) u80 80),(R Z2158 u44 44),(R Z2158 u44 44)⟩,Z3321⟩,⟨⟨Z459,Z4884,Z459,Z459⟩,⟨Z1391,Z5666,Z1391,Z1391⟩,⟨(R u45 Z2331 45),(R Z7851 u64 64),(R u45 Z2331 45),(R u45 Z2331 45)⟩,Z3620⟩,⟨⟨Z564,Z5067,Z564,Z564⟩,⟨(R u96 (R u88 Z1650 88) 96),Z6426,(R u96 (R u88 Z1650 88) 96),(R u96 (R u88 Z1650 88) 96)⟩,(R u113 Z2550 113),Z3886⟩⟩,⟨⟨⟨(R u65 Z115 65),Z4336,(R u65 Z115 65),(R u65 Z115 65)⟩,⟨(R Z985 u84 84),(R (R Z5250 u39 39) u103 103),(R Z985 u84 84),(R Z985 u84 84)⟩,⟨Z1950,(R (R (R Z7201 u16 16) u64 64) u80 80),Z1950,Z1950⟩,(R u113 Z2934 113)⟩,⟨⟨Z292,Z4770,Z292,Z292⟩,⟨(R (R u88 (R Z1250 u84 84) 88) u120 120),Z5466,(R (R u88 (R Z1250 u84 84) 88) u120 120),(R (R u88 (R Z1250 u84 84) 88) u120 120)⟩,⟨(R Z2210 u44 44),(R Z7500 u64 64),(R Z2210 u44 44),(R Z2210 u44 44)⟩,Z3392⟩,⟨⟨Z495,(R (R Z4929 u39 39) u103 103),Z495,Z495⟩,⟨Z1415,(R (R Z5791 u39 39) u103 103),Z1415,Z1415⟩,(R u63 (R u45 Z2385 45) 63),Z3677⟩,⟨⟨(R u108 Z606 108),(R (R Z5094 u39 39) u103 103),(R u108 Z606 108),(R u108 Z606 108)⟩,⟨Z1735,(R (R Z6782 u16 16) u80 80),Z1735,Z1735⟩,(R u49 Z2590 49),(R (R Z4019 u39 39) u103 103)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z4122,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z724,Z5148,Z724,Z724⟩,⟨Z1819,Z6834,Z1819,Z1819⟩,(R (R (R Z2676 u84 84) u120 120) u124 124)⟩,⟨⟨Z166,(R (R Z4484 u39 39) u103 103),Z166,Z166⟩,⟨(R u93 Z1070 93),(R Z5320 u84 84),(R u93 Z1070 93),(R u93 Z1070 93)⟩,⟨Z2043,(R (R Z7405 u16 16) u80 80),Z2043,Z2043⟩,(R (R Z3048 u124 124) u127 127)⟩,⟨⟨(R Z348 u103 103),Z4806,(R Z348 u103 103),(R Z348 u103 103)⟩,⟨Z1333,Z5544,Z1333,Z1333⟩,⟨(R u108 Z2283 108),Z7707,(R u108 Z2283 108),(R u108 Z2283 108)⟩,Z3488⟩,⟨⟨Z517,Z4973,Z517,Z517⟩,⟨(R u29 Z1474 29),Z6070,(R u29 Z1474 29),(R u29 Z1474 29)⟩,(R Z2485 u80 80),Z3764⟩⟩,⟨⟨⟨(R u1 Z39 1),Z4167,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R u113 (R u65 Z876 65) 113),(R Z5198 u84 84),(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨Z1850,(R (R Z6933 u16 16) u80 80),Z1850,Z1850⟩,(R u126 Z2769 126)⟩,⟨⟨(R u65 Z226 65),(R (R Z4623 u39 39) u103 103),(R u65 Z226 65),(R u65 Z226 65)⟩,⟨(R u88 Z1125 88),(R Z5358 u84 84),(R u88 Z1125 88),(R u88 Z1125 88)⟩,⟨(R Z2082 u120 120),(R (R Z7444 u16 16) u80 80),(R Z2082 u120 120),(R Z2082 u120 120)⟩,(R u126 (R (R Z3207 u94 94) u125 125) 126)⟩,⟨⟨(R u88 Z391 88),(R (R Z4841 u39 39) u103 103),(R u88 Z391 88),(R u88 Z391 88)⟩,⟨Z1360,(R (R Z5609 u39 39) u103 103),Z1360,Z1360⟩,⟨(R u109 Z2313 109),(R Z7775 u64 64),(R u109 Z2313 109),(R u109 Z2313 109)⟩,Z3540⟩,⟨⟨Z550,(R (R Z5030 u39 39) u103 103),Z550,Z550⟩,⟨(R u63 (R u29 Z1566 29) 63),(R (R Z6314 u16 16) u80 80),(R u63 (R u29 Z1566 29) 63),(R u63 (R u29 Z1566 29) 63)⟩,(R u113 Z2519 113),Z3860⟩⟩,⟨⟨⟨(R u65 Z71 65),(R Z4256 u84 84),(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z936,Z5226,Z936,Z936⟩,⟨(R u109 Z1905 109),(R (R Z7071 u16 16) u80 80),(R u109 Z1905 109),(R u109 Z1905 109)⟩,(R u56 Z2843 56)⟩,⟨⟨Z270,Z4746,Z270,Z270⟩,⟨(R u88 Z1177 88),(R (R Z5423 u39 39) u103 103),(R u88 Z1177 88),(R u88 Z1177 88)⟩,⟨(R u108 Z2164 108),(R (R Z7474 u16 16) u80 80),(R u108 Z2164 108),(R u108 Z2164 108)⟩,Z3328⟩,⟨⟨Z469,Z4907,Z469,Z469⟩,⟨Z1401,(R (R Z5680 u39 39) u103 103),Z1401,Z1401⟩,(R u45 Z2338 45),Z3639⟩,⟨⟨Z573,(R Z5075 u84 84),Z573,Z573⟩,⟨(R u49 (R u1 Z1678 1) 49),Z6546,(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,(R u113 Z2554 113),Z3983⟩⟩,⟨⟨⟨(R u65 Z125 65),Z4343,(R u65 Z125 65),(R u65 Z125 65)⟩,⟨Z992,Z5270,Z992,Z992⟩,⟨Z1956,(R (R Z7294 u16 16) u80 80),Z1956,Z1956⟩,(R u126 Z2978 126)⟩,⟨⟨Z296,Z4775,Z296,Z296⟩,⟨(R u93 Z1286 93),Z5476,(R u93 Z1286 93),(R u93 Z1286 93)⟩,⟨(R u108 Z2219 108),(R Z7521 u64 64),(R u108 Z2219 108),(R u108 Z2219 108)⟩,Z3422⟩,⟨⟨Z499,(R Z4938 u84 84),Z499,Z499⟩,⟨(R u60 Z1422 60),(R (R Z5817 u39 39) u103 103),(R u60 Z1422 60),(R u60 Z1422 60)⟩,(R u63 (R u45 Z2398 45) 63),Z3712⟩,⟨⟨(R u45 (R u29 Z628 29) 45),Z5105,(R u45 (R u29 Z628 29) 45),(R u45 (R u29 Z628 29) 45)⟩,⟨Z1756,(R (R Z6787 u16 16) u80 80),Z1756,Z1756⟩,(R u113 Z2604 113),Z4030⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R Z4128 u84 84),(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R Z771 u80 80),Z5158,(R Z771 u80 80),(R Z771 u80 80)⟩,⟨Z1825,Z6842,Z1825,Z1825⟩,(R (R (R Z2680 u84 84) u120 120) u124 124)⟩,⟨⟨Z178,Z4555,Z178,Z178⟩,⟨(R u93 Z1083 93),(R Z5331 u84 84),(R u93 Z1083 93),(R u93 Z1083 93)⟩,⟨(R u56 Z2047 56),(R (R Z7415 u16 16) u80 80),(R u56 Z2047 56),(R u56 Z2047 56)⟩,(R u60 Z3056 60)⟩,⟨⟨(R Z352 u103 103),Z4816,(R Z352 u103 103),(R Z352 u103 103)⟩,⟨Z1341,Z5553,Z1341,Z1341⟩,⟨(R (R u108 Z2291 108) u124 124),(R Z7722 u64 64),(R (R u108 Z2291 108) u124 124),(R (R u108 Z2291 108) u124 124)⟩,Z3498⟩,⟨⟨Z525,(R (R Z4983 u39 39) u103 103),Z525,Z525⟩,⟨(R u93 Z1489 93),Z6138,(R u93 Z1489 93),(R u93 Z1489 93)⟩,(R u113 Z2507 113),Z3774⟩⟩,⟨⟨⟨(R u1 Z43 1),Z4198,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨Z900,(R Z5202 u84 84),Z900,Z900⟩,⟨Z1854,(R (R Z6944 u16 16) u80 80),Z1854,Z1854⟩,(R Z2783 u120 120)⟩,⟨⟨Z244,(R (R Z4632 u39 39) u103 103),Z244,Z244⟩,⟨(R u88 Z1134 88),(R (R (R Z5382 u39 39) u84 84) u103 103),(R u88 Z1134 88),(R u88 Z1134 88)⟩,⟨(R u109 Z2110 109),(R (R Z7451 u16 16) u80 80),(R u109 Z2110 109),(R u109 Z2110 109)⟩,(R (R u63 (R Z3233 u61 61) 63) u64 64)⟩,⟨⟨(R Z401 u80 80),Z4861,(R Z401 u80 80),(R Z401 u80 80)⟩,⟨Z1370,Z5618,Z1370,Z1370⟩,⟨(R u109 Z2318 109),Z7804,(R u109 Z2318 109),(R u109 Z2318 109)⟩,Z3566⟩,⟨⟨Z556,Z5058,Z556,Z556⟩,⟨(R u96 (R u93 Z1580 93) 96),(R (R Z6341 u16 16) u80 80),(R u96 (R u93 Z1580 93) 96),(R u96 (R u93 Z1580 93) 96)⟩,(R u49 Z2525 49),Z3868⟩⟩,⟨⟨⟨(R u1 Z90 1),(R Z4268 u84 84),(R u1 Z90 1),(R u1 Z90 1)⟩,⟨Z960,Z5230,Z960,Z960⟩,⟨Z1931,(R (R (R Z7081 u16 16) u64 64) u80 80),Z1931,Z1931⟩,(R (R u56 (R Z2864 u24 24) 56) u64 64)⟩,⟨⟨Z282,Z4755,Z282,Z282⟩,⟨(R u88 Z1181 88),Z5433,(R u88 Z1181 88),(R u88 Z1181 88)⟩,⟨(R u108 Z2175 108),(R (R Z7479 u16 16) u80 80),(R u108 Z2175 108),(R u108 Z2175 108)⟩,Z3339⟩,⟨⟨Z475,(R (R Z4913 u39 39) u103 103),Z475,Z475⟩,⟨Z1406,Z5693,Z1406,Z1406⟩,(R u109 Z2360 109),Z3645⟩,⟨⟨(R (R Z591 u16 16) u44 44),(R (R (R Z5080 u39 39) u84 84) u103 103),(R (R Z591 u16 16) u44 44),(R (R Z591 u16 16) u44 44)⟩,⟨(R u113 (R u65 Z1704 65) 113),Z6732,(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,(R u113 Z2558 113),Z4000⟩⟩,⟨⟨⟨(R u65 Z129 65),Z4376,(R u65 Z129 65),(R u65 Z129 65)⟩,⟨Z999,Z5278,Z999,Z999⟩,⟨Z1963,(R (R Z7301 u16 16) u80 80),Z1963,Z1963⟩,(R u126 Z2991 126)⟩,⟨⟨Z300,(R Z4787 u84 84),Z300,Z300⟩,⟨(R u93 Z1299 93),Z5489,(R u93 Z1299 93),(R u93 Z1299 93)⟩,⟨(R u108 Z2223 108),(R Z7566 u64 64),(R u108 Z2223 108),(R u108 Z2223 108)⟩,Z3451⟩,⟨⟨Z503,(R Z4946 u84 84),Z503,Z503⟩,⟨(R u60 Z1429 60),Z5958,(R u60 Z1429 60),(R u60 Z1429 60)⟩,(R (R Z2433 u103 103) u127 127),Z3719⟩,⟨⟨(R u109 (R u93 Z663 93) 109),Z5109,(R u109 (R u93 Z663 93) 109),(R u109 (R u93 Z663 93) 109)⟩,⟨Z1762,(R (R (R Z6792 u16 16) u64 64) u80 80),Z1762,Z1762⟩,(R u113 Z2614 113),Z4076⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),Z4149,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z776,(R (R Z5166 u39 39) u103 103),Z776,Z776⟩,⟨Z1834,Z6859,Z1834,Z1834⟩,(R u113 Z2714 113)⟩,⟨⟨Z189,Z4563,Z189,Z189⟩,⟨Z1114,(R Z5342 u84 84),Z1114,Z1114⟩,⟨Z2067,(R (R (R Z7422 u16 16) u64 64) u80 80),Z2067,Z2067⟩,(R (R u60 Z3074 60) u64 64)⟩,⟨⟨Z360,Z4821,Z360,Z360⟩,⟨Z1348,(R (R Z5561 u39 39) u103 103),Z1348,Z1348⟩,⟨(R u45 Z2297 45),Z7735,(R u45 Z2297 45),(R u45 Z2297 45)⟩,Z3508⟩,⟨⟨Z541,Z4996,Z541,Z541⟩,⟨(R u93 Z1494 93),Z6218,(R u93 Z1494 93),(R u93 Z1494 93)⟩,(R u113 Z2511 113),Z3829⟩⟩,⟨⟨⟨(R u65 Z63 65),Z4219,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨Z908,Z5212,Z908,Z908⟩,⟨(R u108 Z1859 108),Z7010,(R u108 Z1859 108),(R u108 Z1859 108)⟩,(R u63 (R u56 Z2796 56) 63)⟩,⟨⟨Z259,(R Z4735 u84 84),Z259,Z259⟩,⟨Z1148,(R (R (R Z5390 u39 39) u84 84) u103 103),Z1148,Z1148⟩,⟨Z2133,(R (R Z7459 u16 16) u80 80),Z2133,Z2133⟩,(R u126 (R u96 Z3306 96) 126)⟩,⟨⟨(R u65 Z441 65),Z4871,(R u65 Z441 65),(R u65 Z441 65)⟩,⟨Z1382,(R (R Z5627 u39 39) u103 103),Z1382,Z1382⟩,⟨(R u109 Z2326 109),Z7838,(R u109 Z2326 109),(R u109 Z2326 109)⟩,Z3589⟩,⟨⟨Z560,Z5063,Z560,Z560⟩,⟨(R u93 Z1591 93),Z6358,(R u93 Z1591 93),(R u93 Z1591 93)⟩,(R u49 Z2530 49),Z3882⟩⟩,⟨⟨⟨(R u1 Z100 1),Z4320,(R u1 Z100 1),(R u1 Z100 1)⟩,⟨Z981,(R (R Z5239 u39 39) u103 103),Z981,Z981⟩,⟨Z1945,(R (R Z7194 u16 16) u80 80),Z1945,Z1945⟩,(R Z2916 u61 61)⟩,⟨⟨Z287,(R (R Z4760 u39 39) u103 103),Z287,Z287⟩,⟨(R u96 (R u88 Z1229 88) 96),Z5448,(R u96 (R u88 Z1229 88) 96),(R u96 (R u88 Z1229 88) 96)⟩,⟨Z2182,(R (R Z7486 u16 16) u80 80),Z2182,Z2182⟩,Z3359⟩,⟨⟨Z488,Z4922,Z488,Z488⟩,⟨Z1410,(R (R Z5763 u39 39) u103 103),Z1410,Z1410⟩,(R u109 Z2364 109),Z3656⟩,⟨⟨Z599,Z5088,Z599,Z599⟩,⟨Z1727,Z6761,Z1727,Z1727⟩,(R u49 Z2586 49),Z4012⟩⟩,⟨⟨⟨Z158,Z4395,Z158,Z158⟩,⟨Z1009,(R (R Z5286 u39 39) u103 103),Z1009,Z1009⟩,⟨Z1971,(R Z7376 u64 64),Z1971,Z1971⟩,(R u63 (R u60 Z3004 60) 63)⟩,⟨⟨(R Z323 u39 39),(R Z4792 u84 84),(R Z323 u39 39),(R Z323 u39 39)⟩,⟨Z1318,Z5515,Z1318,Z1318⟩,⟨(R u108 Z2269 108),(R Z7587 u64 64),(R u108 Z2269 108),(R u108 Z2269 108)⟩,Z3456⟩,⟨⟨Z507,Z4956,Z507,Z507⟩,⟨Z1442,Z5986,Z1442,Z1442⟩,(R (R (R Z2458 u16 16) u44 44) u64 64),Z3737⟩,⟨⟨(R Z693 u16 16),Z5121,(R Z693 u16 16),(R Z693 u16 16)⟩,⟨Z1789,(R Z6805 u64 64),Z1789,Z1789⟩,(R u60 (R u56 Z2633 56) 60),Z4088⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z19 65),Z4099,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R (R Z720 u80 80) u94 94),Z5131,(R (R Z720 u80 80) u94 94),(R (R Z720 u80 80) u94 94)⟩,⟨Z1815,(R Z6817 u64 64),Z1815,Z1815⟩,(R u56 Z2647 56)⟩,⟨⟨Z163,(R (R Z4440 u39 39) u103 103),Z163,Z163⟩,⟨(R u29 Z1044 29),(R Z5315 u84 84),(R u29 Z1044 29),(R u29 Z1044 29)⟩,⟨Z1976,(R (R Z7398 u16 16) u80 80),Z1976,Z1976⟩,Z3045⟩,⟨⟨Z340,Z4803,Z340,Z340⟩,⟨Z1328,Z5527,Z1328,Z1328⟩,⟨(R u108 Z2277 108),Z7628,(R u108 Z2277 108),(R u108 Z2277 108)⟩,Z3464⟩,⟨⟨Z512,Z4967,Z512,Z512⟩,⟨(R u29 Z1469 29),Z6030,(R u29 Z1469 29),(R u29 Z1469 29)⟩,(R u108 Z2467 108),Z3761⟩⟩,⟨⟨⟨(R u1 Z36 1),(R (R Z4160 u39 39) u103 103),(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R u113 (R u65 Z866 65) 113),(R Z5194 u84 84),(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨Z1845,Z6879,Z1845,Z1845⟩,(R u56 Z2747 56)⟩,⟨⟨Z194,(R (R Z4592 u39 39) u103 103),Z194,Z194⟩,⟨(R Z1121 u24 24),(R (R (R Z5355 u39 39) u84 84) u103 103),(R Z1121 u24 24),(R Z1121 u24 24)⟩,⟨(R (R Z2079 u103 103) u120 120),(R (R Z7440 u16 16) u80 80),(R (R Z2079 u103 103) u120 120),(R (R Z2079 u103 103) u120 120)⟩,(R u126 Z3196 126)⟩,⟨⟨(R u88 Z382 88),Z4831,(R u88 Z382 88),(R u88 Z382 88)⟩,⟨(R Z1356 u94 94),Z5592,(R Z1356 u94 94),(R Z1356 u94 94)⟩,⟨(R u45 Z2303 45),Z7755,(R u45 Z2303 45),(R u45 Z2303 45)⟩,Z3533⟩,⟨⟨Z546,(R (R Z5021 u39 39) u103 103),Z546,Z546⟩,⟨Z1553,(R (R Z6309 u16 16) u80 80),Z1553,Z1553⟩,(R u113 Z2516 113),Z3854⟩⟩,⟨⟨⟨(R u65 Z68 65),Z4235,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R Z932 u84 84),Z5222,(R Z932 u84 84),(R Z932 u84 84)⟩,⟨(R u108 Z1864 108),(R Z7026 u64 64),(R u108 Z1864 108),(R u108 Z1864 108)⟩,(R (R (R Z2838 u103 103) u120 120) u127 127)⟩,⟨⟨Z265,Z4742,Z265,Z265⟩,⟨(R Z1172 u24 24),(R Z5403 u84 84),(R Z1172 u24 24),(R Z1172 u24 24)⟩,⟨(R Z2159 u44 44),(R (R Z7465 u16 16) u80 80),(R Z2159 u44 44),(R Z2159 u44 44)⟩,Z3323⟩,⟨⟨Z460,Z4904,Z460,Z460⟩,⟨Z1394,(R (R Z5672 u39 39) u103 103),Z1394,Z1394⟩,(R u45 Z2333 45),Z3632⟩,⟨⟨Z565,Z5068,Z565,Z565⟩,⟨(R u96 (R (R Z1655 u80 80) u94 94) 96),(R Z6446 u64 64),(R u96 (R (R Z1655 u80 80) u94 94) 96),(R u96 (R (R Z1655 u80 80) u94 94) 96)⟩,(R u113 Z2551 113),Z3975⟩⟩,⟨⟨⟨(R u65 Z116 65),(R (R Z4337 u39 39) u103 103),(R u65 Z116 65),(R u65 Z116 65)⟩,⟨(R Z986 u84 84),Z5252,(R Z986 u84 84),(R Z986 u84 84)⟩,⟨Z1951,Z7263,Z1951,Z1951⟩,(R Z2942 u125 125)⟩,⟨⟨Z293,Z4771,Z293,Z293⟩,⟨Z1254,Z5467,Z1254,Z1254⟩,⟨(R Z2211 u44 44),Z7516,(R Z2211 u44 44),(R Z2211 u44 44)⟩,Z3393⟩,⟨⟨Z496,Z4931,Z496,Z496⟩,⟨Z1416,Z5796,Z1416,Z1416⟩,(R u45 Z2386 45),Z3707⟩,⟨⟨(R u108 Z607 108),Z5096,(R u108 Z607 108),(R u108 Z607 108)⟩,⟨Z1736,(R (R Z6783 u16 16) u80 80),Z1736,Z1736⟩,(R u49 Z2591 49),(R (R Z4020 u39 39) u103 103)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z4123,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R Z747 u16 16),(R (R Z5149 u39 39) u103 103),(R Z747 u16 16),(R Z747 u16 16)⟩,⟨Z1821,Z6837,Z1821,Z1821⟩,(R (R Z2677 u84 84) u120 120)⟩,⟨⟨Z167,Z4487,Z167,Z167⟩,⟨(R u93 Z1076 93),(R Z5321 u84 84),(R u93 Z1076 93),(R u93 Z1076 93)⟩,⟨(R u56 Z2044 56),(R (R Z7409 u16 16) u80 80),(R u56 Z2044 56),(R u56 Z2044 56)⟩,(R (R Z3050 u124 124) u127 127)⟩,⟨⟨(R Z349 u103 103),Z4808,(R Z349 u103 103),(R Z349 u103 103)⟩,⟨Z1335,Z5545,Z1335,Z1335⟩,⟨(R u108 Z2286 108),Z7708,(R u108 Z2286 108),(R u108 Z2286 108)⟩,Z3489⟩,⟨⟨Z518,Z4974,Z518,Z518⟩,⟨(R u29 Z1475 29),Z6078,(R u29 Z1475 29),(R u29 Z1475 29)⟩,(R u49 Z2494 49),Z3765⟩⟩,⟨⟨⟨(R u1 Z40 1),(R Z4190 u84 84),(R u1 Z40 1),(R u1 Z40 1)⟩,⟨Z883,(R Z5199 u84 84),Z883,Z883⟩,⟨Z1851,(R (R Z6935 u16 16) u80 80),Z1851,Z1851⟩,(R u126 Z2777 126)⟩,⟨⟨(R u65 Z227 65),(R (R Z4624 u39 39) u103 103),(R u65 Z227 65),(R u65 Z227 65)⟩,⟨Z1128,(R (R (R Z5374 u39 39) u84 84) u103 103),Z1128,Z1128⟩,⟨Z2083,(R (R Z7445 u16 16) u80 80),Z2083,Z2083⟩,(R u126 (R (R Z3208 u94 94) u125 125) 126)⟩,⟨⟨Z392,Z4842,Z392,Z392⟩,⟨Z1362,Z5610,Z1362,Z1362⟩,⟨(R u109 Z2314 109),Z7783,(R u109 Z2314 109),(R u109 Z2314 109)⟩,Z3542⟩,⟨⟨Z551,(R (R Z5031 u39 39) u103 103),Z551,Z551⟩,⟨(R u29 Z1567 29),(R (R Z6326 u16 16) u80 80),(R u29 Z1567 29),(R u29 Z1567 29)⟩,(R u113 Z2521 113),Z3861⟩⟩,⟨⟨⟨Z87,(R Z4258 u84 84),Z87,Z87⟩,⟨Z941,(R (R Z5227 u39 39) u103 103),Z941,Z941⟩,⟨(R u109 Z1906 109),(R (R Z7074 u16 16) u80 80),(R u109 Z1906 109),(R u109 Z1906 109)⟩,(R u56 Z2846 56)⟩,⟨⟨Z275,Z4751,Z275,Z275⟩,⟨(R u88 Z1178 88),Z5424,(R u88 Z1178 88),(R u88 Z1178 88)⟩,⟨(R u108 Z2165 108),(R (R Z7475 u16 16) u80 80),(R u108 Z2165 108),(R u108 Z2165 108)⟩,Z3333⟩,⟨⟨Z470,Z4909,Z470,Z470⟩,⟨Z1402,(R (R Z5681 u39 39) u103 103),Z1402,Z1402⟩,(R u109 Z2357 109),Z3641⟩,⟨⟨Z579,(R Z5076 u84 84),Z579,Z579⟩,⟨(R u49 (R u1 Z1679 1) 49),Z6606,(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,(R u113 Z2555 113),(R Z3988 u84 84)⟩⟩,⟨⟨⟨(R u65 Z126 65),Z4372,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨Z993,Z5271,Z993,Z993⟩,⟨Z1960,(R (R Z7296 u16 16) u80 80),Z1960,Z1960⟩,(R u126 Z2979 126)⟩,⟨⟨Z297,(R (R Z4776 u39 39) u103 103),Z297,Z297⟩,⟨(R u93 Z1287 93),(R (R Z5481 u39 39) u103 103),(R u93 Z1287 93),(R u93 Z1287 93)⟩,⟨(R u108 Z2220 108),(R Z7556 u64 64),(R u108 Z2220 108),(R u108 Z2220 108)⟩,Z3424⟩,⟨⟨Z500,(R Z4942 u84 84),Z500,Z500⟩,⟨(R u60 Z1423 60),(R (R Z5818 u39 39) u103 103),(R u60 Z1423 60),(R u60 Z1423 60)⟩,(R u109 Z2409 109),Z3715⟩,⟨⟨(R u45 (R u29 Z634 29) 45),Z5106,(R u45 (R u29 Z634 29) 45),(R u45 (R u29 Z634 29) 45)⟩,⟨Z1759,(R (R Z6788 u16 16) u80 80),Z1759,Z1759⟩,(R u113 Z2605 113),Z4031⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z4134,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R Z772 u80 80),Z5159,(R Z772 u80 80),(R Z772 u80 80)⟩,⟨Z1828,Z6848,Z1828,Z1828⟩,(R u49 Z2682 49)⟩,⟨⟨Z180,Z4556,Z180,Z180⟩,⟨Z1091,(R (R (R Z5332 u39 39) u84 84) u103 103),Z1091,Z1091⟩,⟨Z2048,(R (R Z7417 u16 16) u80 80),Z2048,Z2048⟩,(R u60 Z3061 60)⟩,⟨⟨Z353,Z4817,Z353,Z353⟩,⟨Z1342,Z5554,Z1342,Z1342⟩,⟨(R (R u108 Z2292 108) u124 124),(R Z7726 u64 64),(R (R u108 Z2292 108) u124 124),(R (R u108 Z2292 108) u124 124)⟩,Z3500⟩,⟨⟨Z531,Z4985,Z531,Z531⟩,⟨(R u93 Z1490 93),Z6146,(R u93 Z1490 93),(R u93 Z1490 93)⟩,(R u113 Z2508 113),Z3823⟩⟩,⟨⟨⟨(R u1 Z44 1),Z4200,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z901,(R Z5203 u84 84),Z901,Z901⟩,⟨(R u108 Z1855 108),(R (R (R Z6945 u16 16) u64 64) u80 80),(R u108 Z1855 108),(R u108 Z1855 108)⟩,Z2787⟩,⟨⟨Z247,Z4655,Z247,Z247⟩,⟨(R u88 Z1137 88),(R Z5383 u84 84),(R u88 Z1137 88),(R u88 Z1137 88)⟩,⟨(R u109 Z2116 109),(R (R (R Z7452 u16 16) u64 64) u80 80),(R u109 Z2116 109),(R u109 Z2116 109)⟩,(R (R u63 (R Z3234 u61 61) 63) u64 64)⟩,⟨⟨(R u1 Z408 1),Z4863,(R u1 Z408 1),(R u1 Z408 1)⟩,⟨Z1374,Z5619,Z1374,Z1374⟩,⟨(R u109 Z2319 109),(R Z7807 u64 64),(R u109 Z2319 109),(R u109 Z2319 109)⟩,Z3570⟩,⟨⟨Z557,Z5059,Z557,Z557⟩,⟨(R u96 (R u93 Z1581 93) 96),(R (R Z6342 u16 16) u80 80),(R u96 (R u93 Z1581 93) 96),(R u96 (R u93 Z1581 93) 96)⟩,(R u49 Z2526 49),Z3875⟩⟩,⟨⟨⟨(R u1 Z91 1),(R Z4276 u84 84),(R u1 Z91 1),(R u1 Z91 1)⟩,⟨Z962,Z5235,Z962,Z962⟩,⟨Z1936,(R Z7151 u64 64),Z1936,Z1936⟩,(R (R u56 (R Z2865 u24 24) 56) u64 64)⟩,⟨⟨Z283,Z4756,Z283,Z283⟩,⟨(R u88 Z1184 88),(R (R Z5435 u39 39) u103 103),(R u88 Z1184 88),(R u88 Z1184 88)⟩,⟨(R u108 Z2176 108),(R (R Z7481 u16 16) u80 80),(R u108 Z2176 108),(R u108 Z2176 108)⟩,Z3351⟩,⟨⟨Z476,Z4914,Z476,Z476⟩,⟨Z1407,(R (R Z5753 u39 39) u103 103),Z1407,Z1407⟩,(R u126 (R u109 Z2361 109) 126),Z3649⟩,⟨⟨Z593,(R Z5081 u84 84),Z593,Z593⟩,⟨(R u113 (R u65 Z1705 65) 113),(R (R Z6733 u16 16) u80 80),(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,(R u49 Z2576 49),Z4001⟩⟩,⟨⟨⟨(R u65 Z130 65),(R (R Z4389 u39 39) u103 103),(R u65 Z130 65),(R u65 Z130 65)⟩,⟨Z1003,Z5279,Z1003,Z1003⟩,⟨Z1966,(R (R Z7303 u16 16) u80 80),Z1966,Z1966⟩,(R Z2996 u124 124)⟩,⟨⟨Z302,(R Z4789 u84 84),Z302,Z302⟩,⟨Z1304,Z5494,Z1304,Z1304⟩,⟨(R u108 Z2224 108),Z7580,(R u108 Z2224 108),(R u108 Z2224 108)⟩,Z3452⟩,⟨⟨Z504,(R Z4947 u84 84),Z504,Z504⟩,⟨(R u60 Z1433 60),(R (R Z5970 u16 16) u80 80),(R u60 Z1433 60),(R u60 Z1433 60)⟩,Z2435,Z3722⟩,⟨⟨(R u109 (R u93 Z664 93) 109),Z5110,(R u109 (R u93 Z664 93) 109),(R u109 (R u93 Z664 93) 109)⟩,⟨Z1763,Z6793,Z1763,Z1763⟩,(R u113 Z2615 113),Z4083⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z4151,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R u49 (R u1 Z840 1) 49),(R (R Z5167 u39 39) u103 103),(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨Z1837,(R Z6862 u64 64),Z1837,Z1837⟩,(R u113 Z2720 113)⟩,⟨⟨(R Z190 u84 84),Z4564,(R Z190 u84 84),(R Z190 u84 84)⟩,⟨(R Z1116 u24 24),(R (R (R Z5344 u39 39) u84 84) u103 103),(R Z1116 u24 24),(R Z1116 u24 24)⟩,⟨Z2069,(R (R Z7434 u16 16) u80 80),Z2069,Z2069⟩,(R (R u60 (R Z3075 u44 44) 60) u64 64)⟩,⟨⟨Z366,Z4826,Z366,Z366⟩,⟨Z1349,Z5566,Z1349,Z1349⟩,⟨(R u45 Z2298 45),Z7739,(R u45 Z2298 45),(R u45 Z2298 45)⟩,Z3512⟩,⟨⟨Z542,Z4997,Z542,Z542⟩,⟨(R (R (R u93 Z1499 93) u94 94) u125 125),(R (R Z6234 u16 16) u80 80),(R (R (R u93 Z1499 93) u94 94) u125 125),(R (R (R u93 Z1499 93) u94 94) u125 125)⟩,(R u113 Z2512 113),Z3830⟩⟩,⟨⟨⟨(R u65 Z64 65),(R (R Z4223 u39 39) u103 103),(R u65 Z64 65),(R u65 Z64 65)⟩,⟨Z926,Z5213,Z926,Z926⟩,⟨Z1860,Z7011,Z1860,Z1860⟩,(R (R (R Z2834 u103 103) u120 120) u127 127)⟩,⟨⟨Z261,Z4736,Z261,Z261⟩,⟨Z1165,(R (R (R Z5391 u39 39) u84 84) u103 103),Z1165,Z1165⟩,⟨Z2136,(R (R (R Z7460 u16 16) u64 64) u80 80),Z2136,Z2136⟩,Z3318⟩,⟨⟨(R u65 Z446 65),(R (R Z4876 u39 39) u103 103),(R u65 Z446 65),(R u65 Z446 65)⟩,⟨Z1383,Z5632,Z1383,Z1383⟩,⟨(R (R u109 Z2328 109) u125 125),(R Z7839 u64 64),(R (R u109 Z2328 109) u125 125),(R (R u109 Z2328 109) u125 125)⟩,Z3591⟩,⟨⟨Z561,Z5064,Z561,Z561⟩,⟨(R u93 Z1593 93),Z6378,(R u93 Z1593 93),(R u93 Z1593 93)⟩,(R u49 Z2531 49),Z3883⟩⟩,⟨⟨⟨(R u1 Z101 1),Z4324,(R u1 Z101 1),(R u1 Z101 1)⟩,⟨Z982,Z5241,Z982,Z982⟩,⟨Z1946,(R (R Z7197 u16 16) u80 80),Z1946,Z1946⟩,(R u113 Z2921 113)⟩,⟨⟨Z288,Z4761,Z288,Z288⟩,⟨(R u88 Z1230 88),Z5449,(R u88 Z1230 88),(R u88 Z1230 88)⟩,⟨Z2187,(R (R (R Z7488 u16 16) u64 64) u80 80),Z2187,Z2187⟩,Z3373⟩,⟨⟨Z489,Z4923,Z489,Z489⟩,⟨Z1411,Z5768,Z1411,Z1411⟩,(R u126 (R u109 Z2365 109) 126),Z3672⟩,⟨⟨(R u108 Z600 108),Z5090,(R u108 Z600 108),(R u108 Z600 108)⟩,⟨Z1729,(R (R Z6764 u16 16) u80 80),Z1729,Z1729⟩,(R u49 Z2587 49),Z4015⟩⟩,⟨⟨⟨Z159,Z4402,Z159,Z159⟩,⟨(R Z1011 u24 24),(R (R Z5287 u39 39) u103 103),(R Z1011 u24 24),(R Z1011 u24 24)⟩,⟨Z1972,(R Z7387 u64 64),Z1972,Z1972⟩,(R u63 (R u60 Z3005 60) 63)⟩,⟨⟨Z328,(R Z4794 u84 84),Z328,Z328⟩,⟨Z1321,Z5516,Z1321,Z1321⟩,⟨(R u108 Z2270 108),Z7607,(R u108 Z2270 108),(R u108 Z2270 108)⟩,Z3458⟩,⟨⟨Z508,Z4957,Z508,Z508⟩,⟨(R u96 Z1445 96),Z5998,(R u96 Z1445 96),(R u96 Z1445 96)⟩,(R (R Z2459 u16 16) u64 64),Z3756⟩,⟨⟨(R Z694 u16 16),Z5122,(R Z694 u16 16),(R Z694 u16 16)⟩,⟨Z1800,Z6807,Z1800,Z1800⟩,(R u60 Z2637 60),(R (R Z4089 u39 39) u103 103)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z20 65),Z4100,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R (R Z721 u80 80) u94 94),Z5132,(R (R Z721 u80 80) u94 94),(R (R Z721 u80 80) u94 94)⟩,⟨(R Z1817 u103 103),Z6831,(R Z1817 u103 103),(R Z1817 u103 103)⟩,(R u60 Z2648 60)⟩,⟨⟨Z164,Z4451,Z164,Z164⟩,⟨(R u29 Z1050 29),(R Z5317 u84 84),(R u29 Z1050 29),(R u29 Z1050 29)⟩,⟨Z2030,(R (R Z7400 u16 16) u80 80),Z2030,Z2030⟩,(R (R Z3046 u124 124) u127 127)⟩,⟨⟨Z343,Z4804,Z343,Z343⟩,⟨Z1329,Z5542,Z1329,Z1329⟩,⟨(R u108 Z2279 108),(R Z7632 u64 64),(R u108 Z2279 108),(R u108 Z2279 108)⟩,Z3465⟩,⟨⟨Z513,(R (R Z4971 u39 39) u103 103),Z513,Z513⟩,⟨(R u29 Z1470 29),(R (R Z6042 u16 16) u80 80),(R u29 Z1470 29),(R u29 Z1470 29)⟩,(R u108 Z2472 108),Z3762⟩⟩,⟨⟨⟨(R u1 Z37 1),Z4163,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R u113 (R u65 Z872 65) 113),(R Z5195 u84 84),(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨(R u108 Z1846 108),(R (R Z6886 u16 16) u80 80),(R u108 Z1846 108),(R u108 Z1846 108)⟩,(R u56 Z2750 56)⟩,⟨⟨(R u1 Z195 1),Z4595,(R u1 Z195 1),(R u1 Z195 1)⟩,⟨(R u88 Z1122 88),(R Z5356 u84 84),(R u88 Z1122 88),(R u88 Z1122 88)⟩,⟨(R (R Z2080 u103 103) u120 120),(R (R Z7442 u16 16) u80 80),(R (R Z2080 u103 103) u120 120),(R (R Z2080 u103 103) u120 120)⟩,(R u126 (R Z3205 u125 125) 126)⟩,⟨⟨(R u88 Z385 88),Z4833,(R u88 Z385 88),(R u88 Z385 88)⟩,⟨(R Z1358 u94 94),Z5593,(R Z1358 u94 94),(R Z1358 u94 94)⟩,⟨(R u45 Z2306 45),Z7771,(R u45 Z2306 45),(R u45 Z2306 45)⟩,Z3536⟩,⟨⟨Z547,Z5023,Z547,Z547⟩,⟨(R u29 Z1564 29),(R (R Z6310 u16 16) u80 80),(R u29 Z1564 29),(R u29 Z1564 29)⟩,(R u113 Z2517 113),Z3858⟩⟩,⟨⟨⟨(R u65 Z69 65),Z4236,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R Z933 u84 84),Z5223,(R Z933 u84 84),(R Z933 u84 84)⟩,⟨Z1867,Z7057,Z1867,Z1867⟩,(R (R Z2839 u103 103) u127 127)⟩,⟨⟨Z267,(R (R Z4743 u39 39) u103 103),Z267,Z267⟩,⟨(R Z1173 u24 24),Z5419,(R Z1173 u24 24),(R Z1173 u24 24)⟩,⟨(R Z2160 u44 44),(R (R Z7466 u16 16) u80 80),(R Z2160 u44 44),(R Z2160 u44 44)⟩,Z3325⟩,⟨⟨Z465,(R Z4905 u84 84),Z465,Z465⟩,⟨Z1396,Z5674,Z1396,Z1396⟩,(R u45 Z2334 45),Z3633⟩,⟨⟨Z567,(R Z5073 u84 84),Z567,Z567⟩,⟨(R u49 (R u1 Z1669 1) 49),Z6502,(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,(R u113 Z2552 113),Z3979⟩⟩,⟨⟨⟨(R u65 Z117 65),(R (R Z4339 u39 39) u103 103),(R u65 Z117 65),(R u65 Z117 65)⟩,⟨Z988,Z5253,Z988,Z988⟩,⟨Z1953,(R Z7282 u64 64),Z1953,Z1953⟩,Z2946⟩,⟨⟨Z294,Z4772,Z294,Z294⟩,⟨(R u29 Z1255 29),(R (R Z5473 u39 39) u103 103),(R u29 Z1255 29),(R u29 Z1255 29)⟩,⟨(R Z2212 u44 44),Z7518,(R Z2212 u44 44),(R Z2212 u44 44)⟩,Z3395⟩,⟨⟨Z497,Z4932,Z497,Z497⟩,⟨(R u60 Z1417 60),Z5797,(R u60 Z1417 60),(R u60 Z1417 60)⟩,(R u63 (R u45 Z2394 45) 63),Z3708⟩,⟨⟨(R u108 Z611 108),Z5097,(R u108 Z611 108),(R u108 Z611 108)⟩,⟨Z1749,(R (R Z6784 u16 16) u80 80),Z1749,Z1749⟩,(R u113 Z2602 113),Z4023⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z4124,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R Z748 u16 16),Z5150,(R Z748 u16 16),(R Z748 u16 16)⟩,⟨Z1822,(R Z6838 u64 64),Z1822,Z1822⟩,(R (R Z2678 u84 84) u124 124)⟩,⟨⟨Z172,Z4492,Z172,Z172⟩,⟨(R u93 Z1077 93),(R Z5322 u84 84),(R u93 Z1077 93),(R u93 Z1077 93)⟩,⟨Z2045,(R (R (R Z7410 u16 16) u64 64) u80 80),Z2045,Z2045⟩,(R Z3051 u127 127)⟩,⟨⟨(R Z350 u103 103),Z4813,(R Z350 u103 103),(R Z350 u103 103)⟩,⟨Z1336,(R (R Z5551 u39 39) u103 103),Z1336,Z1336⟩,⟨(R (R u108 Z2289 108) u124 124),Z7718,(R (R u108 Z2289 108) u124 124),(R (R u108 Z2289 108) u124 124)⟩,Z3495⟩,⟨⟨Z519,Z4981,Z519,Z519⟩,⟨(R u29 Z1477 29),(R (R Z6110 u16 16) u80 80),(R u29 Z1477 29),(R u29 Z1477 29)⟩,(R u49 Z2505 49),Z3767⟩⟩,⟨⟨⟨(R u1 Z41 1),(R Z4191 u84 84),(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z894,(R (R (R Z5200 u39 39) u84 84) u103 103),Z894,Z894⟩,⟨(R u108 Z1852 108),(R (R Z6938 u16 16) u80 80),(R u108 Z1852 108),(R u108 Z1852 108)⟩,(R u126 Z2778 126)⟩,⟨⟨(R u65 Z232 65),(R (R Z4627 u39 39) u103 103),(R u65 Z232 65),(R u65 Z232 65)⟩,⟨Z1131,(R Z5375 u84 84),Z1131,Z1131⟩,⟨(R u45 Z2084 45),(R (R Z7447 u16 16) u80 80),(R u45 Z2084 45),(R u45 Z2084 45)⟩,(R u126 (R (R Z3209 u94 94) u125 125) 126)⟩,⟨⟨(R u88 Z395 88),Z4859,(R u88 Z395 88),(R u88 Z395 88)⟩,⟨Z1368,Z5611,Z1368,Z1368⟩,⟨(R u109 Z2315 109),(R Z7786 u64 64),(R u109 Z2315 109),(R u109 Z2315 109)⟩,Z3563⟩,⟨⟨Z554,Z5042,Z554,Z554⟩,⟨(R u63 (R u29 Z1568 29) 63),(R (R Z6330 u16 16) u80 80),(R u63 (R u29 Z1568 29) 63),(R u63 (R u29 Z1568 29) 63)⟩,Z2522,Z3864⟩⟩,⟨⟨⟨Z88,(R Z4260 u84 84),Z88,Z88⟩,⟨Z957,Z5228,Z957,Z957⟩,⟨(R Z1920 u103 103),(R (R Z7078 u16 16) u80 80),(R Z1920 u103 103),(R Z1920 u103 103)⟩,(R u56 Z2852 56)⟩,⟨⟨Z277,(R Z4752 u84 84),Z277,Z277⟩,⟨(R u88 Z1179 88),Z5425,(R u88 Z1179 88),(R u88 Z1179 88)⟩,⟨(R u108 Z2173 108),(R (R Z7477 u16 16) u80 80),(R u108 Z2173 108),(R u108 Z2173 108)⟩,Z3335⟩,⟨⟨Z471,Z4911,Z471,Z471⟩,⟨Z1403,(R (R Z5682 u39 39) u103 103),Z1403,Z1403⟩,(R u126 (R u109 Z2358 109) 126),Z3642⟩,⟨⟨(R (R Z588 u16 16) u44 44),(R Z5078 u84 84),(R (R Z588 u16 16) u44 44),(R (R Z588 u16 16) u44 44)⟩,⟨(R u113 (R u65 Z1695 65) 113),Z6693,(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,(R u113 Z2556 113),Z3991⟩⟩,⟨⟨⟨(R u65 Z127 65),Z4373,(R u65 Z127 65),(R u65 Z127 65)⟩,⟨Z997,Z5272,Z997,Z997⟩,⟨Z1961,(R (R Z7298 u16 16) u80 80),Z1961,Z1961⟩,(R u126 Z2989 126)⟩,⟨⟨Z298,Z4777,Z298,Z298⟩,⟨(R u93 Z1292 93),(R (R Z5482 u39 39) u103 103),(R u93 Z1292 93),(R u93 Z1292 93)⟩,⟨(R u108 Z2221 108),Z7562,(R u108 Z2221 108),(R u108 Z2221 108)⟩,Z3427⟩,⟨⟨Z501,(R Z4943 u84 84),Z501,Z501⟩,⟨Z1427,(R (R Z5823 u39 39) u103 103),Z1427,Z1427⟩,(R u109 Z2412 109),Z3716⟩,⟨⟨(R u109 (R u93 Z654 93) 109),(R (R Z5107 u39 39) u103 103),(R u109 (R u93 Z654 93) 109),(R u109 (R u93 Z654 93) 109)⟩,⟨Z1760,(R (R Z6789 u16 16) u80 80),Z1760,Z1760⟩,(R u113 Z2612 113),Z4052⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z4136,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R Z773 u80 80),Z5160,(R Z773 u80 80),(R Z773 u80 80)⟩,⟨Z1830,Z6850,Z1830,Z1830⟩,(R u113 Z2708 113)⟩,⟨⟨Z182,(R (R Z4559 u39 39) u103 103),Z182,Z182⟩,⟨Z1095,(R Z5334 u84 84),Z1095,Z1095⟩,⟨(R u56 Z2049 56),(R (R Z7419 u16 16) u80 80),(R u56 Z2049 56),(R u56 Z2049 56)⟩,(R u60 Z3067 60)⟩,⟨⟨Z354,(R (R Z4818 u39 39) u103 103),Z354,Z354⟩,⟨Z1343,(R (R Z5559 u39 39) u103 103),Z1343,Z1343⟩,⟨(R (R u108 Z2293 108) u124 124),Z7728,(R (R u108 Z2293 108) u124 124),(R (R u108 Z2293 108) u124 124)⟩,Z3505⟩,⟨⟨Z536,Z4986,Z536,Z536⟩,⟨(R u93 Z1491 93),(R (R Z6174 u16 16) u80 80),(R u93 Z1491 93),(R u93 Z1491 93)⟩,(R u113 Z2509 113),Z3826⟩⟩,⟨⟨⟨(R u1 Z45 1),Z4203,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z906,Z5208,Z906,Z906⟩,⟨Z1856,Z6984,Z1856,Z1856⟩,(R u63 (R u56 Z2789 56) 63)⟩,⟨⟨Z250,Z4733,Z250,Z250⟩,⟨Z1140,(R Z5384 u84 84),Z1140,Z1140⟩,⟨(R u109 Z2122 109),(R (R Z7453 u16 16) u80 80),(R u109 Z2122 109),(R u109 Z2122 109)⟩,(R (R u63 (R Z3235 u61 61) 63) u64 64)⟩,⟨⟨(R u65 Z434 65),(R (R Z4868 u39 39) u103 103),(R u65 Z434 65),(R u65 Z434 65)⟩,⟨Z1375,Z5620,Z1375,Z1375⟩,⟨(R u109 Z2321 109),Z7809,(R u109 Z2321 109),(R u109 Z2321 109)⟩,Z3575⟩,⟨⟨Z558,Z5060,Z558,Z558⟩,⟨(R u96 (R u93 Z1582 93) 96),(R (R (R Z6346 u16 16) u64 64) u80 80),(R u96 (R u93 Z1582 93) 96),(R u96 (R u93 Z1582 93) 96)⟩,(R u49 Z2528 49),Z3880⟩⟩,⟨⟨⟨(R u1 Z92 1),(R Z4280 u84 84),(R u1 Z92 1),(R u1 Z92 1)⟩,⟨Z979,Z5237,Z979,Z979⟩,⟨Z1937,(R (R Z7173 u16 16) u80 80),Z1937,Z1937⟩,(R (R u56 (R Z2866 u24 24) 56) u64 64)⟩,⟨⟨Z284,Z4758,Z284,Z284⟩,⟨Z1186,Z5438,Z1186,Z1186⟩,⟨(R u108 Z2177 108),(R (R Z7484 u16 16) u80 80),(R u108 Z2177 108),(R u108 Z2177 108)⟩,Z3352⟩,⟨⟨Z478,Z4916,Z478,Z478⟩,⟨Z1408,Z5754,Z1408,Z1408⟩,(R u109 Z2362 109),Z3651⟩,⟨⟨Z594,(R Z5082 u84 84),Z594,Z594⟩,⟨Z1712,(R (R Z6749 u16 16) u80 80),Z1712,Z1712⟩,(R u49 Z2578 49),Z4003⟩⟩,⟨⟨⟨Z139,(R (R Z4391 u39 39) u103 103),Z139,Z139⟩,⟨Z1004,Z5280,Z1004,Z1004⟩,⟨Z1967,(R (R Z7305 u16 16) u80 80),Z1967,Z1967⟩,Z2999⟩,⟨⟨Z305,(R Z4790 u84 84),Z305,Z305⟩,⟨Z1307,Z5512,Z1307,Z1307⟩,⟨(R u108 Z2225 108),Z7582,(R u108 Z2225 108),(R u108 Z2225 108)⟩,Z3454⟩,⟨⟨Z505,Z4952,Z505,Z505⟩,⟨(R Z1434 u32 32),Z5974,(R Z1434 u32 32),(R Z1434 u32 32)⟩,(R (R Z2456 u44 44) u64 64),Z3733⟩,⟨⟨Z671,Z5117,Z671,Z671⟩,⟨(R Z1787 u39 39),Z6795,(R Z1787 u39 39),(R Z1787 u39 39)⟩,(R u113 Z2616 113),Z4084⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z4152,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R u49 (R u1 Z846 1) 49),Z5172,(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨(R Z1839 u44 44),Z6869,(R Z1839 u44 44),(R Z1839 u44 44)⟩,(R Z2731 u125 125)⟩,⟨⟨(R Z191 u84 84),Z4568,(R Z191 u84 84),(R Z191 u84 84)⟩,⟨(R Z1117 u24 24),(R Z5346 u84 84),(R Z1117 u24 24),(R Z1117 u24 24)⟩,⟨Z2071,(R (R Z7436 u16 16) u80 80),Z2071,Z2071⟩,(R (R u60 (R Z3077 u44 44) 60) u64 64)⟩,⟨⟨(R (R Z377 u16 16) u24 24),Z4828,(R (R Z377 u16 16) u24 24),(R (R Z377 u16 16) u24 24)⟩,⟨Z1353,Z5567,Z1353,Z1353⟩,⟨(R u45 Z2299 45),Z7743,(R u45 Z2299 45),(R u45 Z2299 45)⟩,Z3527⟩,⟨⟨Z543,(R (R Z5013 u39 39) u103 103),Z543,Z543⟩,⟨(R u29 Z1505 29),(R (R Z6294 u16 16) u80 80),(R u29 Z1505 29),(R u29 Z1505 29)⟩,(R u113 Z2513 113),Z3831⟩⟩,⟨⟨⟨(R u65 Z65 65),(R (R Z4224 u39 39) u103 103),(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z927,(R (R Z5214 u39 39) u103 103),Z927,Z927⟩,⟨(R u108 Z1861 108),Z7012,(R u108 Z1861 108),(R u108 Z1861 108)⟩,(R (R Z2835 u120 120) u127 127)⟩,⟨⟨Z262,Z4737,Z262,Z262⟩,⟨Z1167,(R (R (R Z5392 u39 39) u84 84) u103 103),Z1167,Z1167⟩,⟨Z2156,(R (R Z7462 u16 16) u80 80),Z2156,Z2156⟩,Z3319⟩,⟨⟨(R u65 Z447 65),(R (R Z4877 u39 39) u103 103),(R u65 Z447 65),(R u65 Z447 65)⟩,⟨Z1388,Z5638,Z1388,Z1388⟩,⟨Z2329,(R Z7842 u64 64),Z2329,Z2329⟩,Z3596⟩,⟨⟨Z562,(R (R Z5065 u39 39) u103 103),Z562,Z562⟩,⟨(R u96 (R u88 Z1637 88) 96),(R Z6398 u64 64),(R u96 (R u88 Z1637 88) 96),(R u96 (R u88 Z1637 88) 96)⟩,(R u49 Z2532 49),Z3884⟩⟩,⟨⟨⟨(R u1 Z102 1),Z4331,(R u1 Z102 1),(R u1 Z102 1)⟩,⟨(R Z983 u84 84),Z5242,(R Z983 u84 84),(R Z983 u84 84)⟩,⟨Z1947,(R (R Z7198 u16 16) u80 80),Z1947,Z1947⟩,(R u113 Z2927 113)⟩,⟨⟨Z290,(R Z4768 u84 84),Z290,Z290⟩,⟨(R u96 (R u88 Z1235 88) 96),Z5464,(R u96 (R u88 Z1235 88) 96),(R u96 (R u88 Z1235 88) 96)⟩,⟨Z2189,Z7490,Z2189,Z2189⟩,Z3375⟩,⟨⟨Z491,Z4927,Z491,Z491⟩,⟨Z1412,(R (R Z5789 u39 39) u103 103),Z1412,Z1412⟩,Z2382,Z3674⟩,⟨⟨(R u108 Z601 108),Z5092,(R u108 Z601 108),(R u108 Z601 108)⟩,⟨Z1730,(R (R Z6779 u16 16) u80 80),Z1730,Z1730⟩,(R u49 Z2588 49),Z4016⟩⟩,⟨⟨⟨Z160,Z4424,Z160,Z160⟩,⟨(R Z1014 u24 24),Z5293,(R Z1014 u24 24),(R Z1014 u24 24)⟩,⟨Z1973,Z7393,Z1973,Z1973⟩,(R u63 (R u60 Z3006 60) 63)⟩,⟨⟨Z329,Z4799,Z329,Z329⟩,⟨Z1322,(R (R Z5524 u39 39) u103 103),Z1322,Z1322⟩,⟨(R u108 Z2272 108),Z7608,(R u108 Z2272 108),(R u108 Z2272 108)⟩,Z3460⟩,⟨⟨Z509,(R (R Z4958 u39 39) u103 103),Z509,Z509⟩,⟨(R u96 Z1451 96),Z6006,(R u96 Z1451 96),(R u96 Z1451 96)⟩,(R (R (R Z2460 u16 16) u44 44) u64 64),Z3758⟩,⟨⟨(R Z695 u16 16),Z5128,(R Z695 u16 16),(R Z695 u16 16)⟩,⟨(R Z1812 u103 103),Z6810,(R Z1812 u103 103),(R Z1812 u103 103)⟩,(R u60 (R u56 Z2639 56) 60),(R (R Z4091 u39 39) u103 103)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p24517 ok24517)
