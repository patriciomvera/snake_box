import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H4_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1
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
private def s37297 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3162439) (lf 1152999579059339272) (lf 57349)) (node (lf 1351717) (lf 954875282128011340) (lf 1108013059601661984) (lf 1351717)) (node (lf 117111747322053) (lf 100067235512366) (lf 117111747322053) (lf 117111747322053)) (node (lf 15638241477) (lf 1130494775330652172) (lf 15638241477) (lf 15638241477))) (node (node (lf 1122313) (lf 3277175) (lf 1153051256106614792) (lf 1122313)) (node (lf 1044931881915957384) (lf 918829986595848208) (lf 140753461706862) (lf 1044931881915957384)) (node (lf 114912724082885) (lf 7379517376979811090472) (lf 114912724082885) (lf 114912724082885)) (node (lf 909415) (lf 891797948437413910) (lf 909415) (lf 909415))) (node (node (lf 11678113930) (lf 954852741401444376) (lf 936831195797438484) (lf 11678113930)) (node (lf 12282405043) (lf 756688308737998872) (lf 12282405043) (lf 12282405043)) (node (lf 14967038151) (lf 8265060175009817395246) (lf 14967038151) (lf 14967038151)) (node (lf 17248985321) (lf 140748495478820) (lf 17248985321) (lf 17248985321))) (node (node (lf 118209782145159) (lf 918826688060915747) (lf 8707745990788493377558) (lf 118209782145159)) (node (lf 516139) (lf 8264916049926136627228) (lf 516139) (lf 516139)) (node (lf 16980386013) (lf 1008911878103760960) (lf 16980386013) (lf 16980386013)) (node (lf 3522833) (lf 114362363895876) (lf 3522833) (lf 3522833)))) (node (node (node (lf 1597575) (lf 3375445) (lf 936831194992132104) (lf 1597575)) (node (lf 8412526037914533249156) (lf 123156242088032) (lf 882802294994272292) (lf 8412526037914533249156)) (node (lf 1035945575395639430) (lf 138550545711156) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 7986798631) (lf 1107970729880502284) (lf 7986798631) (lf 7986798631))) (node (node (lf 110512261111943) (lf 3441023) (lf 1044912086343483404) (lf 110512261111943)) (node (lf 11068532865973856059404) (lf 1008911876090232848) (lf 140753461166136) (lf 11068532865973856059404)) (node (lf 7449698375) (lf 9298077839840896450600) (lf 7449698375) (lf 7449698375)) (node (lf 24696946792) (lf 137999849668640) (lf 24696946792) (lf 24696946792))) (node (node (lf 14161191059) (lf 819740898585133084) (lf 140747420729364) (lf 14161191059)) (node (lf 93091568025198314593337364) (lf 8264952076524132401176) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 15101239449) (lf 8265006135112823734324) (lf 15101239449) (lf 15101239449)) (node (lf 14020088513050138345532) (lf 1130537658029604902) (lf 14020088513050138345532) (lf 14020088513050138345532))) (node (node (lf 31337759285257) (lf 1008913530458210348) (lf 1107975676205760544) (lf 31337759285257)) (node (lf 4362575925) (lf 7896026204447548293148) (lf 4362575925) (lf 4362575925)) (node (lf 15034212566) (lf 137998641618964) (lf 15034212566) (lf 15034212566)) (node (lf 3178789) (lf 1130531063107223622) (lf 3178789) (lf 3178789)))) (node (node (node (lf 4630683653) (lf 3375457) (lf 140746615422984) (lf 4630683653)) (node (lf 127005875364007) (lf 10469212176) (lf 1107999868549251108) (lf 127005875364007)) (node (lf 15638012103) (lf 12885934144) (lf 15638012103) (lf 15638012103)) (node (lf 15638257865) (lf 1130533258372415502) (lf 15638257865) (lf 15638257865))) (node (node (lf 13624270987) (lf 98966985670672) (lf 140751448145932) (lf 13624270987)) (node (lf 25841409253391) (lf 6420169582758764707864) (lf 1044949476047650886) (lf 25841409253391)) (node (lf 8929188018558074372242) (lf 7822230229749414133804) (lf 8929188018558074372242) (lf 8929188018558074372242)) (node (lf 64328208916533) (lf 129752774836256) (lf 64328208916533) (lf 64328208916533))) (node (node (lf 83418980840614172431630340) (lf 13087653934) (lf 936857584076898324) (lf 83418980840614172431630340)) (node (lf 65424633258023) (lf 7896125281440327368728) (lf 65424633258023) (lf 65424633258023)) (node (lf 680011) (lf 963869284760207412) (lf 680011) (lf 680011)) (node (lf 17248821441) (lf 129754184507500) (lf 17248821441) (lf 17248821441))) (node (node (lf 1269899) (lf 1008905283517022260) (lf 130853695766560) (lf 1269899)) (node (lf 8523341871) (lf 7896161312436369653788) (lf 8523341871) (lf 8523341871)) (node (lf 843877) (lf 137997836353544) (lf 843877) (lf 843877)) (node (lf 3522861) (lf 135253890130038) (lf 3522861) (lf 3522861)))) (node (node (node (lf 4764803079) (lf 3342697) (lf 1071931485487300616) (lf 4764803079)) (node (lf 57727112224777) (lf 13690830864) (lf 9003074048749571244070) (lf 57727112224777)) (node (lf 876619) (lf 123159664394326) (lf 876619) (lf 876619)) (node (lf 8389501005) (lf 1130531059751780372) (lf 8389501005) (lf 8389501005))) (node (node (lf 112711552835723) (lf 10939990040) (lf 792723703900438542) (lf 112711552835723)) (node (lf 7010555477762724118670) (lf 105563317338136) (lf 140753059315816) (lf 7010555477762724118670)) (node (lf 14832803989) (lf 963864886713696300) (lf 14832803989) (lf 14832803989)) (node (lf 69826975031351) (lf 137999715598372) (lf 69826975031351) (lf 69826975031351))) (node (node (lf 7822122132367603810436) (lf 15033720928) (lf 140747554947094) (lf 7822122132367603810436)) (node (lf 31339772813337) (lf 112160655638556) (lf 31339772813337) (lf 31339772813337)) (node (lf 2056395) (lf 963870384271835190) (lf 2056395) (lf 2056395)) (node (lf 3547567) (lf 16846028856) (lf 3547567) (lf 3547567))) (node (node (lf 35736342732825) (lf 954868685058244672) (lf 1107993268392067104) (lf 35736342732825)) (node (lf 140750441922736) (lf 116559507521576) (lf 140750441922736) (lf 140750441922736)) (node (lf 1925283) (lf 1062934733338279944) (lf 1925283) (lf 1925283)) (node (lf 3473723) (lf 1108015261108060268) (lf 3473723) (lf 3473723))))) (node (node (node (node (lf 548871) (lf 3342663) (lf 666607515399782408) (lf 548871)) (node (lf 88255274414891845003001860) (lf 1008918473160097859) (lf 140753326932000) (lf 88255274414891845003001860)) (node (lf 8412670170696942895236) (lf 116559910174766) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 15906676901) (lf 85221546852364) (lf 15906676901) (lf 15906676901))) (node (node (lf 22541666230281) (lf 3187075) (lf 666609712812425228) (lf 22541666230281)) (node (lf 90068884478223274941366282) (lf 864790088797028368) (lf 114362363183160) (lf 90068884478223274941366282)) (node (lf 121510062301381) (lf 9297978760649094119464) (lf 121510062301381) (lf 121510062301381)) (node (lf 7449960495) (lf 1130531059885998102) (lf 7449960495) (lf 7449960495))) (node (node (lf 18143082831885) (lf 1134990677302861848) (lf 738671705165398036) (lf 18143082831885)) (node (lf 16308953267) (lf 7527046284777389129752) (lf 16308953267) (lf 16308953267)) (node (lf 135804116066455) (lf 9298167915131978907694) (lf 135804116066455) (lf 135804116066455)) (node (lf 140753999134952) (lf 91269867438118) (lf 140753999134952) (lf 140753999134952))) (node (node (lf 7896026202252887867526) (lf 92369916510248) (lf 1062963871335940118) (lf 7896026202252887867526)) (node (lf 94905178124558540946620442) (lf 8264925057125391384604) (lf 94905178124558540946620442) (lf 94905178124558540946620442)) (node (lf 14832803997) (lf 9298113888429124780108) (lf 14832803997) (lf 14832803997)) (node (lf 3326229) (lf 1062957274601717828) (lf 3326229) (lf 3326229)))) (node (node (node (lf 1335443) (lf 3539285) (lf 738665108095631368) (lf 1335443)) (node (lf 88858040197222780681601030) (lf 10200743952) (lf 1098975077108449316) (lf 88858040197222780681601030)) (node (lf 57729259986953) (lf 112162400469046) (lf 57729259986953) (lf 57729259986953)) (node (lf 15638257863) (lf 137998239006734) (lf 15638257863) (lf 15638257863))) (node (node (lf 110512261243017) (lf 116561319460899) (lf 140746883858444) (lf 110512261243017)) (node (lf 95119232770189) (lf 954875276826345488) (lf 1044949475913433156) (lf 95119232770189)) (node (lf 7449665551) (lf 8265105207707556298792) (lf 7449665551) (lf 7449665551)) (node (lf 111830139851395719213236274) (lf 10402332704) (lf 111830139851395719213236274) (lf 111830139851395719213236274))) (node (node (lf 1220629) (lf 900809546141335580) (lf 792724803814735892) (lf 1220629)) (node (lf 134702322573461) (lf 7527091320773662916632) (lf 134702322573461) (lf 134702322573461)) (node (lf 1843401) (lf 8265042163909842763828) (lf 1843401) (lf 1843401)) (node (lf 1153060609606975724) (lf 140754334040102) (lf 1153060609606975724) (lf 1153060609606975724))) (node (node (lf 10330428900450345582600) (lf 810743601377476654) (lf 882796790993436704) (lf 10330428900450345582600)) (node (lf 4094074925) (lf 7527136358968959959068) (lf 4094074925) (lf 4094074925)) (node (lf 1585320401457348640) (lf 16846028827) (lf 1585320401457348640) (lf 1585320401457348640)) (node (lf 3326245) (lf 1130537660177088582) (lf 3326245) (lf 3326245)))) (node (node (node (lf 11074084997) (lf 3490145) (lf 936838891573641224) (lf 11074084997)) (node (lf 8486285992611741450374) (lf 819740897712504848) (lf 96768163774502) (lf 8486285992611741450374)) (node (lf 128107132035269) (lf 123158724870216) (lf 128107132035269) (lf 128107132035269)) (node (lf 1049465172316979368) (lf 1130485979774369812) (lf 1049465172316979368) (lf 1049465172316979368))) (node (node (lf 42332338626571) (lf 105557613084688) (lf 666610812324053006) (lf 42332338626571)) (node (lf 11142328842320922066958) (lf 7379400274593406222360) (lf 1107999870830952518) (lf 11142328842320922066958)) (node (lf 64327135158293) (lf 7084369473998944649260) (lf 64327135158293) (lf 64327135158293)) (node (lf 16443662517) (lf 138005084799008) (lf 16443662517) (lf 16443662517))) (node (node (lf 99516339626131) (lf 12214362166) (lf 140751448211476) (lf 99516339626131)) (node (lf 93696104730989123407855638) (lf 954846692342661144) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 1827037) (lf 7822284278442500816950) (lf 1827037) (lf 1827037)) (node (lf 3195139) (lf 134152230699035) (lf 3195139) (lf 3195139))) (node (node (lf 85835946946058649289785356) (lf 864791194952532022) (lf 107756703383584) (lf 85835946946058649289785356)) (node (lf 105565935550638) (lf 8265105201110486532124) (lf 105565935550638) (lf 105565935550638)) (node (lf 106994141370981130044981282) (lf 1130494775062216712) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 3522863) (lf 1130533264412213352) (lf 3522863) (lf 3522863)))) (node (node (node (lf 4764917767) (lf 3457393) (lf 1153029265873731592) (lf 4764917767)) (node (lf 128104447402149) (lf 16912449552) (lf 135251742343224) (lf 128104447402149)) (node (lf 1053954476615417994) (lf 15033417824) (lf 1053954476615417994) (lf 1053954476615417994)) (node (lf 139104127639757) (lf 1130537656821645332) (lf 139104127639757) (lf 139104127639757))) (node (node (lf 774704907278172292) (lf 878294296514854936) (lf 1044931880103510030) (lf 774704907278172292)) (node (lf 8781505959783715618958) (lf 117657945423896) (lf 140753461969006) (lf 8781505959783715618958)) (node (lf 121510330671253) (lf 7379508373079091216430) (lf 121510330671253) (lf 121510330671253)) (node (lf 16577880279) (lf 1130512369127571492) (lf 16577880279) (lf 16577880279))) (node (node (lf 7822230220957885309060) (lf 16912449603) (lf 9076536757075279380502) (lf 7822230220957885309060)) (node (lf 35737953542185) (lf 138548935098396) (lf 35737953542185) (lf 35737953542185)) (node (lf 6510321749) (lf 7527172407557188288576) (lf 6510321749) (lf 6510321749)) (node (lf 3227913) (lf 138004547862584) (lf 3227913) (lf 3227913))) (node (node (lf 53330676293661) (lf 963875879145463872) (lf 1062958370958917664) (lf 53330676293661)) (node (lf 581699) (lf 95669054717996) (lf 581699) (lf 581699)) (node (lf 7315726437) (lf 1130537656016338952) (lf 7315726437) (lf 7315726437)) (node (lf 3375425) (lf 1130537662861443182) (lf 3375425) (lf 3375425))))) (node (node (node (node (lf 1106053) (lf 3391821) (lf 8559955857719852957704) (lf 1106053)) (node (lf 125906229469349) (lf 1008922871206674499) (lf 140753863868448) (lf 125906229469349)) (node (lf 6912925767) (lf 11677974574) (lf 6912925767) (lf 6912925767)) (node (lf 9003074085041038983332) (lf 1130512367516958732) (lf 9003074085041038983332) (lf 9003074085041038983332))) (node (node (lf 79790579942186610048679940) (lf 3416479) (lf 8559955859918876213260) (lf 79790579942186610048679940)) (node (lf 11745452171) (lf 1135006070465789968) (lf 140750776483896) (lf 11745452171)) (node (lf 121509793800333) (lf 7527172394363048755240) (lf 121509793800333) (lf 121509793800333)) (node (lf 131407344877742) (lf 1130534358420930582) (lf 131407344877742) (lf 131407344877742))) (node (node (lf 1224996691971784716) (lf 10469531676) (lf 882786895388737556) (lf 1224996691971784716)) (node (lf 64325255864371) (lf 9297933715856727310360) (lf 64325255864371) (lf 64325255864371)) (node (lf 1761493) (lf 7527091336166825705524) (lf 1761493) (lf 1761493)) (node (lf 1007731) (lf 1130512369261789222) (lf 1007731) (lf 1007731))) (node (node (lf 18143619768341) (lf 819749701120606252) (lf 1153052356557783062) (lf 18143619768341)) (node (lf 2056383) (lf 7822230220953321111580) (lf 2056383) (lf 2056383)) (node (lf 1826911) (lf 9298167931624653324364) (lf 1826911) (lf 1826911)) (node (lf 3326231) (lf 1130537660042870852) (lf 3326231) (lf 3326231)))) (node (node (node (lf 872488965) (lf 3473751) (lf 882780298318970888) (lf 872488965)) (node (lf 88859811120685952352403462) (lf 810731499300257808) (lf 1062939679261130788) (lf 88859811120685952352403462)) (node (lf 12101532526851584983048) (lf 138550679928886) (lf 12101532526851584983048) (lf 12101532526851584983048)) (node (lf 16040911015) (lf 138000521609230) (lf 16040911015) (lf 16040911015))) (node (node (lf 7379454317793297612932) (lf 107212852920336) (lf 747674507715854348) (lf 7379454317793297612932)) (node (lf 130304007577741) (lf 1135023662652096528) (lf 1107999870696734788) (lf 130304007577741)) (node (lf 14027423944) (lf 1134999473530830888) (lf 14027423944) (lf 14027423944)) (node (lf 16577880275) (lf 138001863180320) (lf 16577880275) (lf 16577880275))) (node (node (lf 29139004497941) (lf 1134996726765027356) (lf 891794094777892884) (lf 29139004497941)) (node (lf 134152566751380) (lf 7527136356769936703512) (lf 134152566751380) (lf 134152566751380)) (node (lf 1008923978503880856) (lf 7896125296833490157620) (lf 1008923978503880856) (lf 1008923978503880856)) (node (lf 14093884496544902529118) (lf 138001864065092) (lf 14093884496544902529118) (lf 14093884496544902529118))) (node (node (lf 10268876937) (lf 1008901984982138926) (lf 1071947978161569824) (lf 10268876937)) (node (lf 8389107757) (lf 9298023790048298139676) (lf 8389107757) (lf 8389107757)) (node (lf 15101321425) (lf 698134917183275016) (lf 15101321425) (lf 15101321425)) (node (lf 3309863) (lf 127557308735592) (lf 3309863) (lf 3309863)))) (node (node (node (lf 13221601413) (lf 3195235) (lf 7305658325498614562824) (lf 13221601413)) (node (lf 31338833174565) (lf 85770362912784) (lf 140749300875302) (lf 31338833174565)) (node (lf 128106595131529) (lf 117661435084876) (lf 128106595131529) (lf 128106595131529)) (node (lf 1941613) (lf 1130493676355878932) (lf 1941613) (lf 1941613))) (node (node (lf 42334217707533) (lf 116559171977232) (lf 96766552965134) (lf 42334217707533)) (node (lf 97318524510351) (lf 8264843990133075312664) (lf 9076861042636729712710) (lf 97318524510351)) (node (lf 12544200348022960848916) (lf 7896071249239915102252) (lf 12544200348022960848916) (lf 12544200348022960848916)) (node (lf 16980549813) (lf 17181138976) (lf 16980549813) (lf 16980549813))) (node (node (lf 117108525703317) (lf 13422362691) (lf 96767089836054) (lf 117108525703317)) (node (lf 855784546461073558) (lf 1008889887871205400) (lf 855784546461073558) (lf 855784546461073558)) (node (lf 1810587) (lf 9298059833138968330294) (lf 1810587) (lf 1810587)) (node (lf 3293443) (lf 138005219508342) (lf 3293443) (lf 3293443))) (node (node (lf 85837127663780156267462668) (lf 1008906383028650038) (lf 129749620293664) (lf 85837127663780156267462668)) (node (lf 11806208975238779568160) (lf 1134992876461064220) (lf 11806208975238779568160) (lf 11806208975238779568160)) (node (lf 1876163) (lf 137997836550152) (lf 1876163) (lf 1876163)) (node (lf 3359031) (lf 1108013062084804712) (lf 3359031) (lf 3359031)))) (node (node (node (lf 11208302727) (lf 3178869) (lf 1062963870396416008) (lf 11208302727)) (node (lf 97318121808009) (lf 783720896249823248) (lf 140750777352262) (lf 97318121808009)) (node (lf 59928551710733) (lf 7379472340983537303592) (lf 59928551710733) (lf 59928551710733)) (node (lf 139104127393965) (lf 137998775877654) (lf 139104127393965) (lf 139104127393965))) (node (node (lf 7527046286980775231620) (lf 810737553325326360) (lf 140751448162318) (lf 7527046286980775231620)) (node (lf 106114751783081) (lf 6420223625954293252120) (lf 1153052362329145452) (lf 106114751783081)) (node (lf 65426781003847) (lf 7527091332868290822190) (lf 65426781003847) (lf 65426781003847)) (node (lf 135805189939383) (lf 138002669273124) (lf 135805189939383) (lf 135805189939383))) (node (node (lf 47832446984199) (lf 1032259) (lf 1044931880640380950) (lf 47832446984199)) (node (lf 11511056563710617616424) (lf 6715371533333206204444) (lf 11511056563710617616424) (lf 11511056563710617616424)) (node (lf 6241820749) (lf 7896125303430559924288) (lf 6241820749) (lf 6241820749)) (node (lf 3178765) (lf 135250333057080) (lf 3178765) (lf 3178765))) (node (node (lf 53330676293649) (lf 1135012670153392192) (lf 140750776483872) (lf 53330676293649)) (node (lf 1630403) (lf 109962706092076) (lf 1630403) (lf 1630403)) (node (lf 7852630117) (lf 698136016963354636) (lf 7852630117) (lf 7852630117)) (node (lf 3522881) (lf 1130538762775740532) (lf 3522881) (lf 3522881))))) (node (node (node (node (lf 1597573) (lf 3539277) (lf 675614713043927048) (lf 1597573)) (node (lf 125906229436549) (lf 116559172321364) (lf 936839992964333604) (lf 125906229436549)) (node (lf 1035945575462789314) (lf 112162266251316) (lf 1035945575462789314) (lf 1035945575462789314)) (node (lf 7047274567) (lf 1130531059214909452) (lf 7047274567) (lf 7047274567))) (node (node (lf 79791760605869320014209030) (lf 3539325) (lf 96766418747404) (lf 79791760605869320014209030)) (node (lf 59926403915789) (lf 1008906378532012048) (lf 17181573176) (lf 59926403915789)) (node (lf 8707800064226900869260) (lf 9298059825442386935848) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 131407344877742) (lf 140754333909014) (lf 131407344877742) (lf 131407344877742))) (node (node (lf 1543675923) (lf 878296495806578716) (lf 1062930883167911956) (lf 1543675923)) (node (lf 64325255864341) (lf 6715425574329711493144) (lf 64325255864341) (lf 64325255864341)) (node (lf 1761481) (lf 7379562419573154644020) (lf 1761481) (lf 1761481)) (node (lf 2072701) (lf 1062940781927301158) (lf 2072701) (lf 2072701))) (node (node (lf 31338296188951) (lf 918841537910636588) (lf 891802890870751264) (lf 31338296188951)) (node (lf 1400987) (lf 810733703289798684) (lf 1400987) (lf 1400987)) (node (lf 778327) (lf 1135023662786642004) (lf 778327) (lf 778327)) (node (lf 3440925) (lf 114362497417243) (lf 3440925) (lf 3440925)))) (node (node (node (lf 1409392645) (lf 3440987) (lf 1062924286098145288) (lf 1409392645)) (node (lf 100616656707719) (lf 954846689523597328) (lf 1044949473765949476) (lf 100616656707719)) (node (lf 110514274869385) (lf 116561118134336) (lf 110514274869385) (lf 110514274869385)) (node (lf 9076870068535266164902) (lf 138002669092878) (lf 9076870068535266164902) (lf 9076870068535266164902))) (node (node (lf 1006739467) (lf 92369915805712) (lf 1071933684510556172) (lf 1006739467)) (node (lf 1062946280693907596) (lf 138546921832464) (lf 9076861041537218084932) (lf 1062946280693907596)) (node (lf 5839167571) (lf 6715425585324827770924) (lf 5839167571) (lf 5839167571)) (node (lf 68727329415221) (lf 13959913504) (lf 68727329415221) (lf 68727329415221))) (node (node (lf 46731190509573) (lf 11543085091) (lf 140747420925972) (lf 46731190509573)) (node (lf 31339772796967) (lf 9298023787849274884120) (lf 31339772796967) (lf 31339772796967)) (node (lf 1007709) (lf 8265096207105371308084) (lf 1007709) (lf 1007709)) (node (lf 115457101795695841518534718) (lf 16846028976) (lf 115457101795695841518534718) (lf 115457101795695841518534718))) (node (node (lf 221203) (lf 864790095440904244) (lf 107763951239200) (lf 221203)) (node (lf 4362592303) (lf 7896125283639350624284) (lf 4362592303) (lf 4362592303)) (node (lf 17248821469) (lf 698139315229851656) (lf 17248821469) (lf 17248821469)) (node (lf 3391789) (lf 130855843618926) (lf 3391789) (lf 3391789)))) (node (node (node (lf 1105927) (lf 3178857) (lf 1071953477465128968) (lf 1105927)) (node (lf 57728185999399) (lf 12080021520) (lf 936857585284857894) (lf 57728185999399)) (node (lf 15638012041) (lf 117661971955796) (lf 15638012041) (lf 15638012041)) (node (lf 68726792478797) (lf 137998641856532) (lf 68726792478797) (lf 68726792478797))) (node (node (lf 81000834017446539126980612) (lf 123158389325840) (lf 1044913185855111182) (lf 81000834017446539126980612)) (node (lf 105015240155279) (lf 94568200896536) (lf 1062977069367787624) (lf 105015240155279)) (node (lf 14295916741) (lf 7896125292435443646508) (lf 14295916741) (lf 14295916741)) (node (lf 139104664330421) (lf 1130494776941264932) (lf 139104664330421) (lf 139104664330421))) (node (node (lf 117108525670533) (lf 13691805772) (lf 1044917583901622294) (lf 117108525670533)) (node (lf 1107989974220062870) (lf 98966515908636) (lf 1107989974220062870) (lf 1107989974220062870)) (node (lf 1826971) (lf 918834387998048310) (lf 1826971) (lf 1826971)) (node (lf 3416479) (lf 138001863180344) (lf 3416479) (lf 3416479))) (node (node (lf 120956816408724) (lf 1135007169977540662) (lf 891820483057057824) (lf 120956816408724)) (node (lf 141300197744817) (lf 100066832859176) (lf 141300197744817) (lf 141300197744817)) (node (lf 1892547) (lf 114359612276744) (lf 1892547) (lf 1892547)) (node (lf 3277113) (lf 1130534364192292972) (lf 3277113) (lf 3277113)))) (node (node (node (lf 13355835527) (lf 3309941) (lf 8707908112678497615880) (lf 13355835527)) (node (lf 792726454291169416) (lf 1008900880973791248) (lf 17181573296) (lf 792726454291169416)) (node (lf 12249052438445024641036) (lf 6715425583125804515368) (lf 12249052438445024641036) (lf 12249052438445024641036)) (node (lf 1135037413930401964) (lf 138000521674774) (lf 1135037413930401964) (lf 1135037413930401964))) (node (node (lf 3154255887) (lf 878307490654584856) (lf 1153051256509267982) (lf 3154255887)) (node (lf 105564995961000) (lf 7379454317788934766616) (lf 105564995961000) (lf 105564995961000)) (node (lf 12617996332616565440534) (lf 8265006131814288850990) (lf 12617996332616565440534) (lf 12617996332616565440534)) (node (lf 2023669) (lf 1071946881670430756) (lf 2023669) (lf 2023669))) (node (node (lf 100615582834835) (lf 783718705078321192) (lf 114359276077078) (lf 100615582834835)) (node (lf 516157) (lf 756690507761254428) (lf 516157) (lf 516157)) (node (lf 6241755165) (lf 9298113881832055013440) (lf 6241755165) (lf 6241755165)) (node (lf 3375377) (lf 17181925432) (lf 3375377) (lf 3375377))) (node (node (lf 1351843) (lf 954873083104755784) (lf 134154378182688) (lf 1351843)) (node (lf 46734412161093) (lf 123156845821996) (lf 46734412161093) (lf 46734412161093)) (node (lf 7852564517) (lf 698140415009931276) (lf 7852564517) (lf 7852564517)) (node (lf 3227973) (lf 8707493781512778776584) (lf 3227973) (lf 3227973)))))) (node (node (node (node (node (lf 155653) (lf 3211591) (lf 5534689829625983565832) (lf 155653)) (node (lf 29140078370853) (lf 954875276826345539) (lf 140753058463776) (lf 29140078370853)) (node (lf 8412670172896167502018) (lf 105564793733166) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 15638241445) (lf 96767426265100) (lf 15638241445) (lf 15638241445))) (node (node (lf 13745036271623) (lf 3309943) (lf 1153052355618258952) (lf 13745036271623)) (node (lf 1044931881915941000) (lf 1135002771930857488) (lf 140753864360052) (lf 1044931881915941000)) (node (lf 114912724082829) (lf 7822239234749645635624) (lf 114912724082829) (lf 114912724082829)) (node (lf 1040495) (lf 1130512368188047382) (lf 1040495) (lf 1040495))) (node (node (lf 11678113926) (lf 954870333587488792) (lf 8707538824106122330132) (lf 11678113926)) (node (lf 12148170899) (lf 6420241640352802766872) (lf 12148170899) (lf 12148170899)) (node (lf 16577650887) (lf 8265096203806836424750) (lf 16577650887) (lf 16577650887)) (node (lf 2105589) (lf 140754334023716) (lf 2105589) (lf 2105589))) (node (node (lf 819738705199775878) (lf 918826693899681832) (lf 936857584211116054) (lf 819738705199775878)) (node (lf 516123) (lf 774704906270769180) (lf 516123) (lf 516123)) (node (lf 15101304989) (lf 1135012667670364224) (lf 15101304989) (lf 15101304989)) (node (lf 3522835) (lf 138002669535300) (lf 3522835) (lf 3522835)))) (node (node (node (lf 1204363) (lf 3391829) (lf 8707538817509052563464) (lf 1204363)) (node (lf 8412526040113556504708) (lf 123153758814275) (lf 891809494249029668) (lf 8412526040113556504708)) (node (lf 1646665) (lf 12080627764) (lf 1646665) (lf 1646665)) (node (lf 6912794663) (lf 1130538755796418572) (lf 6912794663) (lf 6912794663))) (node (node (lf 92919001325701) (lf 3473791) (lf 1071933684510359564) (lf 92919001325701)) (node (lf 11068532865973856010252) (lf 1135012667535654928) (lf 936857587298123844) (lf 11068532865973856010252)) (node (lf 5033746447) (lf 8265096200508301541416) (lf 5033746447) (lf 5033746447)) (node (lf 7986913395) (lf 11812429856) (lf 7986913395) (lf 7986913395))) (node (node (lf 12013723795) (lf 864776894657355804) (lf 792723704303091732) (lf 12013723795)) (node (lf 93091568025196665124454420) (lf 810731504266543128) (lf 93091568025196665124454420) (lf 93091568025196665124454420)) (node (lf 1745097) (lf 9298023803242437673012) (lf 1745097) (lf 1745097)) (node (lf 114852565098911132447113276) (lf 1107976778201088038) (lf 114852565098911132447113276) (lf 114852565098911132447113276))) (node (node (lf 31338296188937) (lf 1135014320024813612) (lf 140748494503968) (lf 31338296188937)) (node (lf 4362575917) (lf 8264961085922410414108) (lf 4362575917) (lf 4362575917)) (node (lf 1843297) (lf 137998775836694) (lf 1843297) (lf 1843297)) (node (lf 3195173) (lf 1062958374113345606) (lf 3195173) (lf 3195173)))) (node (node (node (lf 4630814725) (lf 3408225) (lf 6125057697579801018376) (lf 4630814725)) (node (lf 127005875298439) (lf 756690501989793808) (lf 140751448342564) (lf 127005875298439)) (node (lf 13490512009) (lf 112163608428616) (lf 13490512009) (lf 13490512009)) (node (lf 15638257833) (lf 1071941932995690510) (lf 15638257833) (lf 15638257833))) (node (node (lf 7453250302387237781643) (lf 107214463729680) (lf 8707908114877520871436) (lf 7453250302387237781643)) (node (lf 34637770711055) (lf 6641530511643681980440) (lf 1062963874557165638) (lf 34637770711055)) (node (lf 1744981) (lf 8264952087519248678956) (lf 1744981) (lf 1744981)) (node (lf 13724936101522781798452) (lf 138004547862560) (lf 13724936101522781798452) (lf 13724936101522781798452))) (node (node (lf 83418980840616371656237060) (lf 12080930868) (lf 1153030366190682132) (lf 83418980840616371656237060)) (node (lf 65424633159703) (lf 918817895323631640) (lf 65424633159703) (lf 65424633159703)) (node (lf 679963) (lf 9298167918430513791028) (lf 679963) (lf 679963)) (node (lf 141304157438144) (lf 138004548419692) (lf 141304157438144) (lf 141304157438144))) (node (node (lf 1286173) (lf 1008905279020490804) (lf 134152230699040) (lf 1286173)) (node (lf 12953575607) (lf 8265096193911231774748) (lf 12953575607) (lf 12953575607)) (node (lf 942181) (lf 738675560167014408) (lf 942181) (lf 942181)) (node (lf 3359023) (lf 138005219770486) (lf 3359023) (lf 3359023)))) (node (node (node (lf 1543626759) (lf 3285391) (lf 140746615619592) (lf 1543626759)) (node (lf 57728185999369) (lf 14227767312) (lf 9076861025044543668262) (lf 57728185999369)) (node (lf 614411) (lf 138552827412566) (lf 614411) (lf 614411)) (node (lf 8389500973) (lf 1062934734143586324) (lf 8389500973) (lf 8389500973))) (node (node (lf 95118293049477) (lf 10201096216) (lf 936838891976294414) (lf 95118293049477)) (node (lf 8781505959783715651750) (lf 109961363914776) (lf 1099008065410072684) (lf 8781505959783715651750)) (node (lf 16443416773) (lf 9298167914032467279916) (lf 16443416773) (lf 16443416773)) (node (lf 65427854778423) (lf 882795697320525860) (lf 65427854778423) (lf 65427854778423))) (node (node (lf 7822230220957885309074) (lf 15033172035) (lf 792723704437309462) (lf 7822230220957885309074)) (node (lf 35737953558569) (lf 116558702215196) (lf 35737953558569) (lf 35737953558569)) (node (lf 1663131) (lf 9298167919530025418806) (lf 1663131) (lf 1663131)) (node (lf 3383707) (lf 127553751547960) (lf 3383707) (lf 3383707))) (node (node (lf 53328528777241) (lf 954868679756505152) (lf 140750642249760) (lf 53328528777241)) (node (lf 17181450416) (lf 123156577386536) (lf 17181450416) (lf 17181450416)) (node (lf 1990819) (lf 1130533257969762312) (lf 1990819) (lf 1990819)) (node (lf 3506491) (lf 1108015258960576620) (lf 3506491) (lf 3506491))))) (node (node (node (node (lf 548875) (lf 3424585) (lf 7231790284410349322248) (lf 548875)) (node (lf 99517413531813) (lf 1008918479804039244) (lf 1108016358136594464) (lf 99517413531813)) (node (lf 8412670172895966150788) (lf 117659421818926) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 16443547845) (lf 882790748511567884) (lf 16443547845) (lf 16443547845))) (node (node (lf 40133852274697) (lf 3219847) (lf 666609714423037964) (lf 40133852274697)) (node (lf 11745468587) (lf 900818886352863248) (lf 1107993268392067128) (lf 11745468587)) (node (lf 130306155323589) (lf 819747499614322728) (lf 130306155323589) (lf 130306155323589)) (node (lf 8523735143) (lf 1062934734277804054) (lf 8523735143) (lf 8523735143))) (node (node (lf 18143082831881) (lf 1134996726496591896) (lf 747678904554356756) (lf 18143082831881)) (node (lf 8929043885775664726162) (lf 7822194189957278826520) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 9076798001593970114710) (lf 1008901982499110958) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 2056315) (lf 137999849816102) (lf 2056315) (lf 2056315))) (node (node (lf 963870386017198214) (lf 107213659029544) (lf 140751448227862) (lf 963870386017198214)) (node (lf 1564851) (lf 783712105525526556) (lf 1564851) (lf 1564851)) (node (lf 16980353229) (lf 954875279644983372) (lf 16980353229) (lf 16980353229)) (node (lf 3162391) (lf 1130533261996294212) (lf 3162391) (lf 3162391)))) (node (node (node (lf 1597587) (lf 3359063) (lf 747672307484590088) (lf 1597587)) (node (lf 88859811120685952419553314) (lf 756688302966505488) (lf 140749300858916) (lf 88859811120685952419553314)) (node (lf 57729259970569) (lf 116560447045686) (lf 57729259970569) (lf 57729259970569)) (node (lf 15638257831) (lf 738675560569667598) (lf 15638257831) (lf 15638257831))) (node (node (lf 756688309476966532) (lf 89620398407696) (lf 792723703766220812) (lf 756688309476966532)) (node (lf 130303739125925) (lf 1008918473160097808) (lf 1062963874422947908) (lf 130303739125925)) (node (lf 1504262754990112838) (lf 9298122875837170237480) (lf 1504262754990112838) (lf 1504262754990112838)) (node (lf 16577896691) (lf 16844783648) (lf 16577896691) (lf 16577896691))) (node (node (lf 15944596496403) (lf 918841536836894748) (lf 9002758786880050085908) (lf 15944596496403)) (node (lf 134702322458773) (lf 7822239225953552613400) (lf 134702322458773) (lf 134702322458773)) (node (lf 15101141145) (lf 9298059832039456702516) (lf 15101141145) (lf 15101141145)) (node (lf 1153060609606975708) (lf 11812429880) (lf 1153060609606975708) (lf 1153060609606975708))) (node (node (lf 84122774184073) (lf 819750800632234030) (lf 891803990382395424) (lf 84122774184073)) (node (lf 4094074909) (lf 7822284264148849655836) (lf 4094074909) (lf 4094074909)) (node (lf 1585320401457348640) (lf 138005084799003) (lf 1585320401457348640) (lf 1585320401457348640)) (node (lf 3162407) (lf 1107994370387132486) (lf 3162407) (lf 3162407)))) (node (node (node (lf 13221568645) (lf 3514795) (lf 8560027915313891016712) (lf 13221568645)) (node (lf 8486322021408760414342) (lf 864776894657298448) (lf 1044931881714122790) (lf 8486322021408760414342)) (node (lf 114912455598217) (lf 138551887888456) (lf 114912455598217) (lf 114912455598217)) (node (lf 7449976939) (lf 81366008160276) (lf 7449976939) (lf 7449976939))) (node (node (lf 15944059559941) (lf 109962102112272) (lf 675618011578810382) (lf 15944059559941)) (node (lf 11142328850567594852366) (lf 7526974227183351070744) (lf 140751448621126) (lf 11142328850567594852366)) (node (lf 51132995510293) (lf 8264961094718503436332) (lf 51132995510293) (lf 51132995510293)) (node (lf 139104664576181) (lf 135250333057056) (lf 139104664576181) (lf 139104664576181))) (node (node (lf 117108525670547) (lf 12886237248) (lf 9003056024455457079316) (lf 117108525670547)) (node (lf 100617327796375) (lf 8265105198911463276568) (lf 100617327796375) (lf 100617327796375)) (node (lf 1810643) (lf 8265006136212335362102) (lf 1810643) (lf 1810643)) (node (lf 3219847) (lf 134152231018612) (lf 3219847) (lf 3219847))) (node (node (lf 85837127537679366701088780) (lf 900827140072210486) (lf 108856349229088) (lf 85837127537679366701088780)) (node (lf 1581121) (lf 963856090620674076) (lf 1581121) (lf 1581121)) (node (lf 1892581) (lf 96767426232328) (lf 1892581) (lf 1892581)) (node (lf 3391797) (lf 1071984265065775208) (lf 3391797) (lf 3391797)))) (node (node (node (lf 4765048839) (lf 3482023) (lf 936857583271591944) (lf 4765048839)) (node (lf 97318121824393) (lf 1032208) (lf 17181311032) (lf 97318121824393)) (node (lf 1679437) (lf 16912466044) (lf 1679437) (lf 1679437)) (node (lf 139104127639725) (lf 1130538756333289492) (lf 139104127639725) (lf 139104127639725))) (node (node (lf 918820095354028164) (lf 774708756306296856) (lf 1071953477867782158) (lf 918820095354028164)) (node (lf 8781505959233624260750) (lf 123155503644696) (lf 140753864622196) (lf 8781505959233624260750)) (node (lf 134704470204565) (lf 8264952088618760306734) (lf 134704470204565) (lf 134704470204565)) (node (lf 16577880247) (lf 114360215437339) (lf 16577880247) (lf 16577880247))) (node (node (lf 1237015) (lf 16913031292) (lf 792724803948953622) (lf 1237015)) (node (lf 35737953542169) (lf 10470015004) (lf 35737953542169) (lf 35737953542169)) (node (lf 6510321741) (lf 9298059838636526469184) (lf 6510321741) (lf 6510321741)) (node (lf 3260681) (lf 130852286480440) (lf 3260681) (lf 3260681))) (node (node (lf 35736342700049) (lf 1008911880586788928) (lf 1071965570347876384) (lf 35736342700049)) (node (lf 614467) (lf 98967589650476) (lf 614467) (lf 614467)) (node (lf 7852597349) (lf 1130538755527983112) (lf 7852597349) (lf 7852597349)) (node (lf 3408193) (lf 1108016360619688046) (lf 3408193) (lf 3408193))))) (node (node (node (node (lf 1138821) (lf 3440973) (lf 8707529810309797806088) (lf 1138821)) (node (lf 125905424130181) (lf 1008922877850550356) (lf 140753998102560) (lf 125905424130181)) (node (lf 5839052807) (lf 100067638165556) (lf 5839052807) (lf 5839052807)) (node (lf 1892455) (lf 114359612309516) (lf 1892455) (lf 1892455))) (node (node (lf 79791760533807327459983364) (lf 3441021) (lf 8781316788803793485836) (lf 79791760533807327459983364)) (node (lf 15772016811) (lf 98964502642704) (lf 127557308317752) (lf 15772016811)) (node (lf 130305886822541) (lf 7822320299542938452008) (lf 130305886822541) (lf 130305886822541)) (node (lf 131407344877742) (lf 1130537656955863062) (lf 131407344877742) (lf 131407344877742))) (node (node (lf 1224996691971784712) (lf 13087506460) (lf 891794094777696276) (lf 1224996691971784712)) (node (lf 29140480991253) (lf 774702707247513624) (lf 29140480991253) (lf 29140480991253)) (node (lf 15101255881) (lf 7822239241346715402292) (lf 15101255881) (lf 15101255881)) (node (lf 2072827) (lf 138002669289510) (lf 2072827) (lf 2072827))) (node (node (lf 13745439023113) (lf 864785697394393132) (lf 747687700647411744) (lf 13745439023113)) (node (lf 1466539) (lf 7896017197248293535772) (lf 1466539) (lf 1466539)) (node (lf 6510338135) (lf 1008918475173527628) (lf 6510338135) (lf 6510338135)) (node (lf 3424537) (lf 1107993270875504708) (lf 3424537) (lf 3424537)))) (node (node (node (lf 1409359877) (lf 3490135) (lf 891787497707929608) (lf 1409359877)) (node (lf 100617059377319) (lf 819738698689216528) (lf 1107975676205924388) (lf 100617059377319)) (node (lf 1477237857281671176) (lf 12214845494) (lf 1477237857281671176) (lf 1477237857281671176)) (node (lf 16577781959) (lf 85221681070094) (lf 16577781959) (lf 16577781959))) (node (node (lf 900812294652502150) (lf 1335312) (lf 96766418944012) (lf 900812294652502150)) (node (lf 130303739076749) (lf 116556688949264) (lf 140751448604740) (lf 130303739076749)) (node (lf 15034097868) (lf 8264925065921484406828) (lf 15034097868) (lf 15034097868)) (node (lf 9224480056519836713138) (lf 108856349032475) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 46731190542357) (lf 1135014318951071772) (lf 114359141859348) (lf 46731190542357)) (node (lf 1098977826827436180) (lf 7822284261949826400280) (lf 1098977826827436180) (lf 1098977826827436180)) (node (lf 778333) (lf 8265060178308352278580) (lf 778333) (lf 778333)) (node (lf 14093884496544902529086) (lf 108863463579718) (lf 14093884496544902529086) (lf 14093884496544902529086))) (node (node (lf 84122707067016) (lf 1008913530592428078) (lf 1107976775717404704) (lf 84122707067016)) (node (lf 8389107741) (lf 864776898818342940) (lf 8389107741) (lf 8389107741)) (node (lf 17248821471) (lf 1130480481410842632) (lf 17248821471) (lf 17248821471)) (node (lf 3326247) (lf 138004280246376) (lf 3326247) (lf 3326247)))) (node (node (node (lf 11074183301) (lf 3260771) (lf 8560036922513145774088) (lf 11074183301)) (node (lf 22542605918217) (lf 11274616848) (lf 1044926379994841126) (lf 22542605918217)) (node (lf 15638077641) (lf 123158993305676) (lf 15638077641) (lf 15638077641)) (node (lf 8389501035) (lf 1130494775867523092) (lf 8389501035) (lf 8389501035))) (node (node (lf 42334217805837) (lf 116561319460880) (lf 78069083930638) (lf 42334217805837)) (node (lf 105015240155303) (lf 9297861658262689251352) (lf 1153051260267364422) (lf 105015240155303)) (node (lf 12544308438262509879316) (lf 8265006130714777223212) (lf 12544308438262509879316) (lf 12544308438262509879316)) (node (lf 16443547829) (lf 17180876832) (lf 16443547829) (lf 16443547829))) (node (node (lf 99516071190661) (lf 13423370312) (lf 82467130441750) (lf 99516071190661)) (node (lf 1107989974220161190) (lf 92369446043676) (lf 1107989974220161190) (lf 1107989974220161190)) (node (lf 1827027) (lf 900819989488533558) (lf 1827027) (lf 1827027)) (node (lf 3318163) (lf 17181311131) (lf 3318163) (lf 3318163))) (node (node (lf 121506572181645) (lf 1008906378532118582) (lf 130849266139168) (lf 121506572181645)) (node (lf 1441187619047702560) (lf 94569274638376) (lf 1441187619047702560) (lf 1441187619047702560)) (node (lf 1876131) (lf 1130511267736879112) (lf 1876131) (lf 1876131)) (node (lf 3424567) (lf 1130538761970434152) (lf 3424567) (lf 3424567)))) (node (node (node (lf 13355786375) (lf 3195253) (lf 1071971069651173384) (lf 13355786375)) (node (lf 128104984289445) (lf 810742494416699408) (lf 127557308907624) (lf 128104984289445)) (node (lf 59929625468997) (lf 7527046293573482151976) (lf 59929625468997) (lf 59929625468997)) (node (lf 1135037413930598604) (lf 747682760361295894) (lf 1135037413930598604) (lf 1135037413930598604))) (node (node (lf 918828892453707908) (lf 878300893584719896) (lf 8707908115977032499214) (lf 918828892453707908)) (node (lf 106114751766697) (lf 6641584554839210524696) (lf 9076897092324469669996) (lf 106114751766697)) (node (lf 47834326425623) (lf 8264961095818015064110) (lf 47834326425623) (lf 47834326425623)) (node (lf 1112522164304265398) (lf 1044925283906158628) (lf 1112522164304265398) (lf 1112522164304265398))) (node (node (lf 10256632912558071889926) (lf 1597566) (lf 1098975076168925206) (lf 10256632912558071889926)) (node (lf 11511025036863824265240) (lf 7822176177757792567324) (lf 11511025036863824265240) (lf 11511025036863824265240)) (node (lf 8389369941) (lf 8265060184905422045248) (lf 8389369941) (lf 8389369941)) (node (lf 3195149) (lf 138005219033144) (lf 3195149) (lf 3195149))) (node (node (lf 303139) (lf 105564056043584) (lf 127557308317728) (lf 303139)) (node (lf 1663171) (lf 112161729380396) (lf 1663171) (lf 1663171)) (node (lf 7315693637) (lf 1130481581190922252) (lf 7315693637) (lf 7315693637)) (node (lf 3547567) (lf 140754334679156) (lf 3547567) (lf 3547567))))) (node (node (node (node (lf 1138823) (lf 3359055) (lf 6124994647185017716744) (lf 1138823)) (node (lf 6641602578041397330052) (lf 116556688949315) (lf 8560036937906308562980) (lf 6641602578041397330052)) (node (lf 963880284776317062) (lf 116560312827956) (lf 963880284776317062) (lf 963880284776317062)) (node (lf 7047274535) (lf 1062926485121359884) (lf 7047274535) (lf 7047274535))) (node (node (lf 79791760605869320014209028) (lf 3359103) (lf 76969572302860) (lf 79791760605869320014209028)) (node (lf 11068316684945203691532) (lf 100064014286864) (lf 1062977062656868408) (lf 11068316684945203691532)) (node (lf 8707854109071898132620) (lf 900812292907139112) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 7449976937) (lf 90170355646496) (lf 7449976937) (lf 7449976937))) (node (node (lf 82814444134824463330082835) (lf 783715955829489692) (lf 1071938082556870676) (lf 82814444134824463330082835)) (node (lf 64324987297813) (lf 7084360455804573614104) (lf 64324987297813) (lf 64324987297813)) (node (lf 14430052505) (lf 7527136372163099492404) (lf 14430052505) (lf 14430052505)) (node (lf 14020088513050675347548) (lf 1130533259983028262) (lf 14020088513050675347548) (lf 14020088513050675347548))) (node (node (lf 31337759301641) (lf 954857689941966892) (lf 114360215437344) (lf 31337759301641)) (node (lf 2056363) (lf 7084369465202851627036) (lf 2056363) (lf 2056363)) (node (lf 8523604055) (lf 1135030259856408672) (lf 8523604055) (lf 8523604055)) (node (lf 3473693) (lf 114362498113606) (lf 3473693) (lf 3473693)))) (node (node (node (lf 2483134469) (lf 3473755) (lf 1071931485487104008) (lf 2483134469)) (node (lf 127005875314855) (lf 1008889885857349648) (lf 1062963872275464228) (lf 127005875314855)) (node (lf 14027399367) (lf 117660629778496) (lf 14027399367) (lf 14027399367)) (node (lf 1908841) (lf 1044920335231418382) (lf 1908841) (lf 1908841))) (node (node (lf 5033271307) (lf 107213926793232) (lf 140746884055052) (lf 5033271307)) (node (lf 1062944631225090188) (lf 85772107743256) (lf 1153051260133146692) (lf 1062944631225090188)) (node (lf 7718232147) (lf 7084360466799689891884) (lf 7718232147) (lf 7718232147)) (node (lf 64329148440629) (lf 16846028832) (lf 64329148440629) (lf 64329148440629))) (node (node (lf 46732801187861) (lf 11544059948) (lf 7305793440084505690132) (lf 46732801187861)) (node (lf 31339772698647) (lf 864774699795087384) (lf 31339772698647) (lf 31339772698647)) (node (lf 778323) (lf 9298113875234985246772) (lf 778323) (lf 778323)) (node (lf 17249050849) (lf 127555161251944) (lf 17249050849) (lf 17249050849))) (node (node (lf 221195) (lf 900818892459933748) (lf 108863462883360) (lf 221195)) (node (lf 8523358271) (lf 8265060165114212745244) (lf 8523358271) (lf 8523358271)) (node (lf 141302345474257) (lf 1130484879457419272) (lf 141302345474257) (lf 141302345474257)) (node (lf 3440941) (lf 138004682899566) (lf 3440941) (lf 3440941)))) (node (node (node (lf 1006706695) (lf 3211625) (lf 114358336552968) (lf 1006706695)) (node (lf 57727112241161) (lf 12214255632) (lf 1062963872409681958) (lf 57727112241161)) (node (lf 8560226109437932765320) (lf 123159530176596) (lf 8560226109437932765320) (lf 8560226109437932765320)) (node (lf 68726792478765) (lf 1130511268542185492) (lf 68726792478765) (lf 68726792478765))) (node (node (lf 81000834017453136398098436) (lf 138551552344080) (lf 1071934784021987342) (lf 81000834017453136398098436)) (node (lf 131403519221903) (lf 95667712540696) (lf 1071984268622545000) (lf 131403519221903)) (node (lf 14295916693) (lf 8265060173910305767468) (lf 14295916693) (lf 14295916693)) (node (lf 9298262528114529304756) (lf 96768030367780) (lf 9298262528114529304756) (lf 9298262528114529304756))) (node (node (lf 117110136348821) (lf 14228414548) (lf 1062931982679539734) (lf 117110136348821)) (node (lf 9076653868811560468630) (lf 100066027552796) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 1728715) (lf 8265096208204882935862) (lf 1728715) (lf 1728715)) (node (lf 3449251) (lf 108862053597240) (lf 3449251) (lf 3449251))) (node (node (lf 120956816408716) (lf 100066497904694) (lf 114362363183136) (lf 120956816408716)) (node (lf 12953567408) (lf 105564391079976) (lf 12953567408) (lf 12953567408)) (node (lf 1892515) (lf 138002669043720) (lf 1892515) (lf 1892515)) (node (lf 3359035) (lf 1099008061853302892) (lf 3359035) (lf 3359035)))) (node (node (node (lf 11208417415) (lf 3342709) (lf 1153049057083326472) (lf 11208417415)) (node (lf 1044931881915957412) (lf 1135001672419213328) (lf 140753059053672) (lf 1044931881915957412)) (node (lf 12249124496039062568972) (lf 7379508369780556333096) (lf 12249124496039062568972) (lf 12249124496039062568972)) (node (lf 9298226494919463764140) (lf 85222217941014) (lf 9298226494919463764140) (lf 9298226494919463764140))) (node (node (lf 95667109314694) (lf 900809545872900120) (lf 1153052356020912142) (lf 95667109314694)) (node (lf 105564995944616) (lf 7895963151853741735960) (lf 105564995944616) (lf 105564995944616)) (node (lf 12618104422856248672278) (lf 7527172397661583638574) (lf 12618104422856248672278) (lf 12618104422856248672278)) (node (lf 17249001705) (lf 1130534359360454692) (lf 17249001705) (lf 17249001705))) (node (node (lf 100615582834823) (lf 819747502097350696) (lf 1071939182068695062) (lf 100615582834823)) (node (lf 499755) (lf 6641602571436743295004) (lf 499755) (lf 499755)) (node (lf 8389369885) (lf 954868682575216704) (lf 8389369885) (lf 8389369885)) (node (lf 3408145) (lf 891820483057057819) (lf 3408145) (lf 3408145))) (node (node (lf 1368227) (lf 963880284506996808) (lf 135253889826848) (lf 1368227)) (node (lf 97926681079912863791333380) (lf 138550008840236) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 6778560549) (lf 85221546655756) (lf 6778560549) (lf 6778560549)) (node (lf 3260741) (lf 639585916024897544) (lf 3260741) (lf 3260741)))))) (node (node (node (node (node (lf 90119) (lf 3260743) (lf 666607513789169672) (lf 90119)) (node (lf 88253503491431971867082756) (lf 954875284275494988) (lf 1071986461069115424) (lf 88253503491431971867082756)) (node (lf 7822338331541218279556) (lf 109962840309806) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 16443613413) (lf 96766419492876) (lf 16443613413) (lf 16443613413))) (node (node (lf 22541129293831) (lf 3342711) (lf 1153056753664835592) (lf 22541129293831)) (node (lf 1400875) (lf 95665967710224) (lf 140753998577782) (lf 1400875)) (node (lf 112713566560397) (lf 7896026211044618059816) (lf 112713566560397) (lf 112713566560397)) (node (lf 8523735087) (lf 138002669158422) (lf 8523735087) (lf 8523735087))) (node (node (lf 95667109314694) (lf 963853888912908312) (lf 8781325800401094754324) (lf 95667109314694)) (node (lf 16308936883) (lf 6641602569237720039448) (lf 16308936883) (lf 16308936883)) (node (lf 14430036119) (lf 954858786970566702) (lf 14430036119) (lf 14430036119)) (node (lf 2007273) (lf 96768164585510) (lf 2007273) (lf 2007273))) (node (node (lf 963853893275631750) (lf 918841537642201128) (lf 1153030366324899862) (lf 963853893275631750)) (node (lf 1007679) (lf 6715398554930970476572) (lf 1007679) (lf 1007679)) (node (lf 14832804045) (lf 9298077857433082495048) (lf 14832804045) (lf 14832804045)) (node (lf 3277077) (lf 1044942876092203076) (lf 3277077) (lf 3277077)))) (node (node (node (lf 1335435) (lf 3424597) (lf 8781325793804024987656) (lf 1335435)) (node (lf 1368103) (lf 123158389571680) (lf 114361021792292) (lf 1368103)) (node (lf 57729259987013) (lf 105565330604086) (lf 57729259987013) (lf 57729259987013)) (node (lf 16040927463) (lf 140754333827084) (lf 16040927463) (lf 16040927463))) (node (node (lf 110511187370117) (lf 3506559) (lf 1098955282677235724) (lf 110511187370117)) (node (lf 97318390292645) (lf 105561572507664) (lf 8781541999571487998020) (lf 97318390292645)) (node (lf 7449862215) (lf 9298113868637915480104) (lf 7449862215) (lf 7449862215)) (node (lf 7852679219) (lf 16845766688) (lf 7852679219) (lf 7852679219))) (node (node (lf 14161207443) (lf 864780749122306076) (lf 936838892378947604) (lf 14161207443)) (node (lf 93091568025198314593222676) (lf 7084369463003828371480) (lf 93091568025198314593222676) (lf 93091568025198314593222676)) (node (lf 14295834777) (lf 864790092957876276) (lf 14295834777) (lf 14295834777)) (node (lf 141304224719085) (lf 1130538757541249062) (lf 141304224719085) (lf 141304224719085))) (node (node (lf 10330320810210796666888) (lf 94568939765804) (lf 96768163627040) (lf 10330320810210796666888)) (node (lf 4362575901) (lf 9297978754052024352796) (lf 4362575901) (lf 4362575901)) (node (lf 193520556818524) (lf 137999849668635) (lf 193520556818524) (lf 193520556818524)) (node (lf 3260709) (lf 1130533262130511942) (lf 3260709) (lf 3260709)))) (node (node (node (lf 9463472261) (lf 3440993) (lf 792723703497785352) (lf 9463472261)) (node (lf 6715398561535624495238) (lf 783712100156669968) (lf 9003074047650059616292) (lf 6715398561535624495238)) (node (lf 128106595147913) (lf 116561655005256) (lf 128106595147913) (lf 128106595147913)) (node (lf 15638241449) (lf 1130534357884059662) (lf 15638241449) (lf 15638241449))) (node (node (lf 1155085) (lf 100066497314832) (lf 9076861010750892507148) (lf 1155085)) (node (lf 61026049777679) (lf 6715317487938654404632) (lf 1071971073811923014) (lf 61026049777679)) (node (lf 64327135158341) (lf 9297969755648862617644) (lf 64327135158341) (lf 64327135158341)) (node (lf 13724904574675183108148) (lf 138004682096672) (lf 13724904574675183108148) (lf 13724904574675183108148))) (node (node (lf 86321931657363) (lf 12080144436) (lf 1044949472692207636) (lf 86321931657363)) (node (lf 93694038668630720082395158) (lf 8265096191712208519192) (lf 93694038668630720082395158) (lf 93694038668630720082395158)) (node (lf 614427) (lf 1135006070600597556) (lf 614427) (lf 614427)) (node (lf 3162371) (lf 130853696135278) (lf 3162371) (lf 3162371))) (node (node (lf 18143888187405) (lf 1008913530995081268) (lf 135251742343200) (lf 18143888187405)) (node (lf 12953575599) (lf 9298113862040845713436) (lf 12953575599) (lf 12953575599)) (node (lf 827459) (lf 1130493675550572552) (lf 827459) (lf 827459)) (node (lf 3408175) (lf 17181925584) (lf 3408175) (lf 3408175)))) (node (node (node (lf 2617368583) (lf 3375473) (lf 936856483759947784) (lf 2617368583)) (node (lf 97318121824421) (lf 14362001424) (lf 1153052357631524902) (lf 97318121824421)) (node (lf 15772262603) (lf 14362329174) (lf 15772262603) (lf 15772262603)) (node (lf 7315497005) (lf 1130533258775068692) (lf 7315497005) (lf 7315497005))) (node (node (lf 112710479093893) (lf 13087473688) (lf 96766553161742) (lf 112710479093893)) (node (lf 8781442908838841073806) (lf 112160387203096) (lf 1108015264664830060) (lf 8781442908838841073806)) (node (lf 14295802005) (lf 1008900882987483180) (lf 14295802005) (lf 14295802005)) (node (lf 13798732086116386390070) (lf 1130511269615927332) (lf 13798732086116386390070) (lf 13798732086116386390070))) (node (node (lf 7822230218758660702340) (lf 15033983072) (lf 738672806019235862) (lf 7822230218758660702340)) (node (lf 35737953558553) (lf 117658213859356) (lf 35737953558553) (lf 35737953558553)) (node (lf 9224371956932425629850) (lf 1008906380545622070) (lf 9224371956932425629850) (lf 9224371956932425629850)) (node (lf 3178761) (lf 138004279394360) (lf 3178761) (lf 3178761))) (node (node (lf 35736342732817) (lf 954870336271843392) (lf 114362497417248) (lf 35736342732817)) (node (lf 1597507) (lf 138549740404776) (lf 1597507) (lf 1597507)) (node (lf 8929278100447367282850) (lf 1071941932593037320) (lf 8929278100447367282850) (lf 8929278100447367282850)) (node (lf 3522875) (lf 1130538762238869612) (lf 3522875) (lf 3522875))))) (node (node (node (node (lf 548883) (lf 3457353) (lf 7305577260705321746440) (lf 548883)) (node (lf 125905692598437) (lf 1135019269370642508) (lf 140753461166112) (lf 125905692598437)) (node (lf 1630279) (lf 123156980039726) (lf 1630279) (lf 1630279)) (node (lf 16443547813) (lf 1130511268005314572) (lf 16443547813) (lf 16443547813))) (node (node (lf 40134926016521) (lf 3375485) (lf 7231790286609372577804) (lf 40134926016521)) (node (lf 11611234443) (lf 918833285130780688) (lf 140750642249784) (lf 11611234443)) (node (lf 114912724033677) (lf 7379562412976084877352) (lf 114912724033677) (lf 114912724033677)) (node (lf 8523735087) (lf 1130533258909286422) (lf 8523735087) (lf 8523735087))) (node (node (lf 18143082815497) (lf 1135014318682636312) (lf 96766955618324) (lf 18143082815497)) (node (lf 1482805) (lf 7895981166252251250712) (lf 1482805) (lf 1482805)) (node (lf 15101255893) (lf 1135002772065714222) (lf 15101255893) (lf 15101255893)) (node (lf 1024123) (lf 1130511269750145062) (lf 1024123) (lf 1024123))) (node (node (lf 963870385950048390) (lf 783720904101576748) (lf 8707908120375079010326) (lf 963870385950048390)) (node (lf 1564843) (lf 7084360458003596869660) (lf 1564843) (lf 1564843)) (node (lf 14832738461) (lf 8265105227498765598796) (lf 14832738461) (lf 14832738461)) (node (lf 3211543) (lf 1071964473856475204) (lf 3211543) (lf 3211543)))) (node (node (node (lf 7158066364012550996100) (lf 3408215) (lf 96766150311944) (lf 7158066364012550996100)) (node (lf 88859811084653856798556166) (lf 774702701744422928) (lf 114360215601188) (lf 88859811084653856798556166)) (node (lf 1477237857281687620) (lf 117659958689846) (lf 1477237857281687620) (lf 1477237857281687620)) (node (lf 16577847527) (lf 1130494775464869902) (lf 16577847527) (lf 16577847527))) (node (node (lf 900803497552822404) (lf 83567380201488) (lf 936838891842076684) (lf 900803497552822404)) (node (lf 97318390243469) (lf 1135019264605519888) (lf 1071971073677705284) (lf 97318390243469)) (node (lf 1504262754990112782) (lf 9298167911833444024360) (lf 1504262754990112782) (lf 1504262754990112782)) (node (lf 16443662547) (lf 107756703186971) (lf 16443662547) (lf 16443662547))) (node (node (lf 29139004465171) (lf 954852741669879836) (lf 140749300727828) (lf 29139004465171)) (node (lf 99517749035156) (lf 8264961083723387158552) (lf 99517749035156) (lf 99517749035156)) (node (lf 1843353) (lf 900818889976905780) (lf 1843353) (lf 1843353)) (node (lf 1153060609606910172) (lf 16845766712) (lf 1153060609606910172) (lf 1153060609606910172))) (node (node (lf 10268893333) (lf 864786796906020910) (lf 114360349671456) (lf 10268893333)) (node (lf 8389107765) (lf 7896071240443822080028) (lf 8389107765) (lf 8389107765)) (node (lf 193520556818464) (lf 138005219033115) (lf 193520556818464) (lf 193520556818464)) (node (lf 3211559) (lf 1130538759688732742) (lf 3211559) (lf 3211559)))) (node (node (node (lf 10000375941) (lf 3539297) (lf 792724803009429512) (lf 10000375941)) (node (lf 8486322024707295297670) (lf 954848888546885648) (lf 1098975077242667046) (lf 8486322024707295297670)) (node (lf 15638012101) (lf 13422805064) (lf 15638012101) (lf 15638012101)) (node (lf 16040960235) (lf 85222083526676) (lf 16040960235) (lf 16040960235))) (node (node (lf 24740957921293) (lf 109964249595920) (lf 738668406630514702) (lf 24740957921293)) (node (lf 11142328850567594819598) (lf 7822122132363240767512) (lf 8781695123058330501190) (lf 11142328850567594819598)) (node (lf 64327135043605) (lf 819749698637578284) (lf 64327135043605) (lf 64327135043605)) (node (lf 16980549861) (lf 138005219033120) (lf 16980549861) (lf 16980549861))) (node (node (lf 86321931657349) (lf 12885450816) (lf 9076861015148939018260) (lf 86321931657349)) (node (lf 105015642742935) (lf 963853891597418520) (lf 105015642742935) (lf 105015642742935)) (node (lf 1810635) (lf 9298023804341949300790) (lf 1810635) (lf 1810635)) (node (lf 3260675) (lf 138005085290612) (lf 3260675) (lf 3260675))) (node (node (lf 85837127663781805736280084) (lf 954870335600754742) (lf 13959102496) (lf 85837127663781805736280084)) (node (lf 11806208975238779568160) (lf 9298167905236374257692) (lf 11806208975238779568160) (lf 11806208975238779568160)) (node (lf 1925349) (lf 138000521560072) (lf 1925349) (lf 1925349)) (node (lf 3424565) (lf 1130534363923857512) (lf 3424565) (lf 3424565)))) (node (node (node (lf 9597689991) (lf 3506545) (lf 1153030365385375752) (lf 9597689991)) (node (lf 128104984289447) (lf 900812289282998288) (lf 140750643134532) (lf 128104984289447)) (node (lf 59928551710789) (lf 6641602578033813061672) (lf 59928551710789) (lf 59928551710789)) (node (lf 139104127590605) (lf 140754333892628) (lf 139104127590605) (lf 139104127590605))) (node (node (lf 918828891447050372) (lf 878296495538143256) (lf 140747018272782) (lf 918828891447050372)) (node (lf 97318524526761) (lf 138548666662936) (lf 9076861061328427384936) (lf 97318524526761)) (node (lf 9003002017000365523092) (lf 810743598894448686) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 16577781943) (lf 114360216412196) (lf 16577781943) (lf 16577781943))) (node (node (lf 47832447000599) (lf 1032227) (lf 7305658333195195957270) (lf 47832447000599)) (node (lf 31339638497305) (lf 6346436651858344083484) (lf 31339638497305) (lf 31339638497305)) (node (lf 8389402717) (lf 900825487046672448) (lf 8389402717) (lf 8389402717)) (node (lf 3293449) (lf 138004682096696) (lf 3293449) (lf 3293449))) (node (node (lf 53328528744465) (lf 1008911876090257472) (lf 1098987168514752544) (lf 53328528744465)) (node (lf 680003) (lf 100067101294636) (lf 680003) (lf 680003)) (node (lf 7047258181) (lf 140747891343368) (lf 7047258181) (lf 7047258181)) (node (lf 3473729) (lf 1130538762373087342) (lf 3473729) (lf 3473729))))) (node (node (node (node (lf 1204357) (lf 3457357) (lf 9002677715489687502856) (lf 1204357)) (node (lf 99517413499013) (lf 1135023665269669972) (lf 792724804888477732) (lf 99517413499013)) (node (lf 6912794631) (lf 105565196386356) (lf 6912794631) (lf 6912794631)) (node (lf 7449944167) (lf 138002669076492) (lf 7449944167) (lf 7449944167))) (node (node (lf 79791760605864921497911300) (lf 3473789) (lf 738667307118886924) (lf 79791760605864921497911300)) (node (lf 1417261) (lf 864791188308672528) (lf 129756331606072) (lf 1417261)) (node (lf 8707854109071898132676) (lf 7896107275837910876200) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 16040935598) (lf 1107970730551590934) (lf 16040935598) (lf 16040935598))) (node (node (lf 1224996691971768328) (lf 756694358065217564) (lf 114359141662740) (lf 1224996691971768328)) (node (lf 31339638464533) (lf 7527055291976643887128) (lf 31339638464533) (lf 31339638464533)) (node (lf 1843415) (lf 7896026217641687826484) (lf 1843415) (lf 1843415)) (node (lf 2056435) (lf 1044926383417786406) (lf 2056435) (lf 2056435))) (node (node (lf 31337759301653) (lf 900827139401121836) (lf 96768029392928) (lf 31337759301653)) (node (lf 1466523) (lf 8264952078723155656732) (lf 1466523) (lf 1466523)) (node (lf 794719) (lf 9298167936022699835476) (lf 794719) (lf 794719)) (node (lf 3375389) (lf 1130538759554515012) (lf 3375389) (lf 3375389)))) (node (node (node (lf 2483101701) (lf 3359067) (lf 114358336356360) (lf 2483101701)) (node (lf 96218610196615) (lf 864774695634010128) (lf 936856485638996004) (lf 96218610196615)) (node (lf 114912455614661) (lf 109964048269376) (lf 114912455614661) (lf 114912455614661)) (node (lf 16577781927) (lf 1130511268139532302) (lf 16577781927) (lf 16577781927))) (node (node (lf 900812294652502148) (lf 548880) (lf 114361021595660) (lf 900812294652502148)) (node (lf 792728653582860428) (lf 1135030259721961488) (lf 8707908145663846449220) (lf 792728653582860428)) (node (lf 15034097864) (lf 9297942734051098345516) (lf 15034097864) (lf 15034097864)) (node (lf 2007157) (lf 108862053597216) (lf 2007157) (lf 2007157))) (node (node (lf 46732801155093) (lf 11275624488) (lf 1062930883168108564) (lf 46732801155093)) (node (lf 134152566636692) (lf 7896071238244798824472) (lf 134152566636692) (lf 134152566636692)) (node (lf 761939) (lf 9298077846437966217268) (lf 761939) (lf 761939)) (node (lf 14093884496544902398014) (lf 138001998282822) (lf 14093884496544902398014) (lf 14093884496544902398014))) (node (node (lf 1269787) (lf 95668451393582) (lf 140748628738080) (lf 1269787)) (node (lf 1564735) (lf 7822320292945868685340) (lf 1564735) (lf 1564735)) (node (lf 141302345490641) (lf 698136016694919176) (lf 141302345490641) (lf 141302345490641)) (node (lf 3162411) (lf 129756331991148) (lf 3162411) (lf 3162411)))) (node (node (node (lf 13221666949) (lf 3309923) (lf 8707610875103090622472) (lf 13221666949)) (node (lf 57727112241189) (lf 11543085072) (lf 1062940778772758566) (lf 57727112241189)) (node (lf 14027399305) (lf 138552156323916) (lf 14027399305) (lf 14027399305)) (node (lf 7315742797) (lf 96767426330644) (lf 7315742797) (lf 7315742797))) (node (node (lf 80999653353768227677749252) (lf 117653516083216) (lf 891790796242812942) (lf 80999653353768227677749252)) (node (lf 97318524477583) (lf 702645113209454616) (lf 1153052359779008582) (lf 97318524477583)) (node (lf 12544308434414017740820) (lf 864785694911365164) (lf 12544308434414017740820) (lf 12544308434414017740820)) (node (lf 16443416757) (lf 17181925408) (lf 16443416757) (lf 16443416757))) (node (node (lf 117110136316053) (lf 13691543628) (lf 882787994900365334) (lf 117110136316053)) (node (lf 1107989974220161174) (lf 94568469331996) (lf 1107989974220161174) (lf 1107989974220161174)) (node (lf 1827019) (lf 7822338321638029361206) (lf 1827019) (lf 1827019)) (node (lf 3326211) (lf 17181925552) (lf 3326211) (lf 3326211))) (node (node (lf 86321998758028) (lf 1008913531129298998) (lf 135247849521184) (lf 86321998758028)) (node (lf 1441187619047669792) (lf 95668786282536) (lf 1441187619047669792) (lf 1441187619047669792)) (node (lf 1925351) (lf 891797947497889800) (lf 1925351) (lf 1925351)) (node (lf 3178809) (lf 140754334580840) (lf 3178809) (lf 3178809)))) (node (node (node (lf 10134610055) (lf 3228021) (lf 1107999866670202888) (lf 10134610055)) (node (lf 128104447385737) (lf 918828887084204048) (lf 129756332163180) (lf 128104447385737)) (node (lf 59928551661581) (lf 8264916056523206393896) (lf 59928551661581) (lf 59928551661581)) (node (lf 1135037413930598572) (lf 1130494776001740822) (lf 1135037413930598572) (lf 1135037413930598572))) (node (node (lf 1171471) (lf 864780748853870616) (lf 1153049057485979662) (lf 1171471)) (node (lf 97318457409704) (lf 6715371531134182948888) (lf 1153056760375722092) (lf 97318457409704)) (node (lf 65426780905495) (lf 819750798149206062) (lf 65426780905495) (lf 65426780905495)) (node (lf 17249001717) (lf 1062939682415673380) (lf 17249001717) (lf 17249001717))) (node (node (lf 84023517546404981246148614) (lf 774711497837576227) (lf 1107982275423682582) (lf 84023517546404981246148614)) (node (lf 11511056563710617518104) (lf 8264898035527627112476) (lf 11511056563710617518104) (lf 11511056563710617518104)) (node (lf 6241820701) (lf 918839885556187200) (lf 6241820701) (lf 6241820701)) (node (lf 3244301) (lf 17180327963) (lf 3244301) (lf 3244301))) (node (node (lf 319523) (lf 105561572532288) (lf 129756331606048) (lf 319523)) (node (lf 1728707) (lf 116559775957036) (lf 1728707) (lf 1728707)) (node (lf 7315693605) (lf 698139315498287116) (lf 7315693605) (lf 7315693605)) (node (lf 3178821) (lf 140754334695542) (lf 3178821) (lf 3178821))))) (node (node (node (node (lf 1204359) (lf 3457359) (lf 675614714654539784) (lf 1204359)) (node (lf 8412526040113757855906) (lf 1008923977362178134) (lf 1153012775078117412) (lf 8412526040113757855906)) (node (lf 1035937878814244998) (lf 117659824472116) (lf 1035937878814244998) (lf 1035937878814244998)) (node (lf 7449927719) (lf 1062934733606715404) (lf 7449927719) (lf 7449927719))) (node (node (lf 92919001325703) (lf 3383707) (lf 891789696731185164) (lf 92919001325703)) (node (lf 11068532865973856059428) (lf 918839882200645648) (lf 1071986461069115448) (lf 11068532865973856059428)) (node (lf 8707854107422429315212) (lf 7822338313941447966760) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 24696963180) (lf 137999715434528) (lf 24696963180) (lf 24696963180))) (node (node (lf 10134659219) (lf 810737553593761820) (lf 1098959680723746836) (lf 10134659219)) (node (lf 93089501971846011145191444) (lf 7379508360984463310872) (lf 93089501971846011145191444) (lf 93089501971846011145191444)) (node (lf 1761433) (lf 7822284277342989189172) (lf 1761433) (lf 1761433)) (node (lf 14020088513050675347516) (lf 1071947981182058534) (lf 14020088513050675347516) (lf 14020088513050675347516))) (node (node (lf 18143619751945) (lf 954870334929666092) (lf 1044925280483049504) (lf 18143619751945)) (node (lf 2056347) (lf 7527091322972686172188) (lf 2056347) (lf 2056347)) (node (lf 1040479) (lf 137997836312584) (lf 1040479) (lf 1040479)) (node (lf 3490077) (lf 138002669551686) (lf 3490077) (lf 3490077)))) (node (node (node (lf 4630618117) (lf 3539291) (lf 1098953083653980168) (lf 4630618117)) (node (lf 127004935774343) (lf 1134990677302771728) (lf 1071971071530221604) (lf 127004935774343)) (node (lf 128107132035271) (lf 123158187999296) (lf 128107132035271) (lf 128107132035271)) (node (lf 7047028777) (lf 1130531059349127182) (lf 7047028777) (lf 7047028777))) (node (node (lf 9597722763) (lf 95668450738192) (lf 1062963870664851468) (lf 9597722763)) (node (lf 1062946280693858444) (lf 6198808653873847435288) (lf 1153052359644790852) (lf 1062946280693858444)) (node (lf 16309199059) (lf 7379508371979579588652) (lf 16309199059) (lf 16309199059)) (node (lf 68727329300565) (lf 127553751547936) (lf 68727329300565) (lf 68727329300565))) (node (node (lf 83417800140907063963435012) (lf 13087637548) (lf 936856484565254164) (lf 83417800140907063963435012)) (node (lf 65424767508519) (lf 7822320290746845429784) (lf 65424767508519) (lf 65424767508519)) (node (lf 778315) (lf 954862085505450036) (lf 778315) (lf 778315)) (node (lf 17249050817) (lf 138004279984232) (lf 17249050817) (lf 17249050817))) (node (node (lf 1286299) (lf 954862087988478004) (lf 13960085536) (lf 1286299)) (node (lf 4228309039) (lf 9298077833243826683932) (lf 4228309039) (lf 4228309039)) (node (lf 17248821457) (lf 1130485978969063432) (lf 17248821457) (lf 17248821457)) (node (lf 3457325) (lf 134154378502260) (lf 3457325) (lf 3457325)))) (node (node (node (lf 1543577607) (lf 3260777) (lf 1044909887320424456) (lf 1543577607)) (node (lf 31338833158153) (lf 12885426192) (lf 140751448358950) (lf 31338833158153)) (node (lf 1663051) (lf 138552693194836) (lf 1663051) (lf 1663051)) (node (lf 8389501029) (lf 1130512368053829652) (lf 8389501029) (lf 8389501029))) (node (node (lf 95118293049483) (lf 734172511369134104) (lf 1107963581577822222) (lf 95118293049483)) (node (lf 131403384938639) (lf 98966247473176) (lf 1099005866386817128) (lf 131403384938639)) (node (lf 117112149942421) (lf 8265096202707324796972) (lf 117112149942421) (lf 117112149942421)) (node (lf 2023543) (lf 138000521789476) (lf 2023543) (lf 2023543))) (node (node (lf 117110136283269) (lf 14227767363) (lf 1071939182068498454) (lf 117110136283269)) (node (lf 35737953558581) (lf 105563585773596) (lf 35737953558581) (lf 35737953558581)) (node (lf 2056403) (lf 9298113876334496874550) (lf 2056403) (lf 2056403)) (node (lf 3482023) (lf 138001997414456) (lf 3482023) (lf 3482023))) (node (node (lf 990878240020267148) (lf 900825483422752832) (lf 1044942872669356064) (lf 990878240020267148)) (node (lf 140750441922736) (lf 109962437656616) (lf 140750441922736) (lf 140750441922736)) (node (lf 1990891) (lf 1044920334828765192) (lf 1990891) (lf 1990891)) (node (lf 3391803) (lf 1130537662727225452) (lf 3391803) (lf 3391803)))) (node (node (node (lf 13355901063) (lf 3162487) (lf 9003074032256896827400) (lf 13355901063)) (node (lf 8560081976655523119240) (lf 94566456066064) (lf 1071986465498316908) (lf 8560081976655523119240)) (node (lf 12249124504285601153036) (lf 7822230227550390878248) (lf 12249124504285601153036) (lf 12249124504285601153036)) (node (lf 1135037413527748780) (lf 137998776074262) (lf 1135037413527748780) (lf 1135037413527748780))) (node (node (lf 9597698182) (lf 918823944382414872) (lf 675621310113693716) (lf 9597698182)) (node (lf 1466419) (lf 8264898033328603856920) (lf 1466419) (lf 1466419)) (node (lf 14430134471) (lf 9298059828740921819182) (lf 14430134471) (lf 14430134471)) (node (lf 2105591) (lf 1130537657895387172) (lf 2105591) (lf 2105591))) (node (node (lf 118209782161559) (lf 864783498371137576) (lf 140747555143702) (lf 118209782161559)) (node (lf 499739) (lf 7379472334386467536924) (lf 499739) (lf 499739)) (node (lf 15101305045) (lf 8265105220901695832128) (lf 15101305045) (lf 15101305045)) (node (lf 3440913) (lf 1130512371275055172) (lf 3440913) (lf 3440913))) (node (node (lf 1400995) (lf 1135017068199903304) (lf 17181573152) (lf 1400995)) (node (lf 97926681115941660810297348) (lf 11543756844) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 15906709733) (lf 738675560435449868) (lf 15906709733) (lf 15906709733)) (node (lf 3293509) (lf 792711608869699592) (lf 3293509) (lf 3293509)))))) (node (node (node (node (node (lf 286727) (lf 3293511) (lf 6051198663690790535176) (lf 286727)) (node (lf 88255274378863047984037892) (lf 1008918477656555596) (lf 1108015258624950304) (lf 88255274378863047984037892)) (node (lf 8412634141899923931268) (lf 112161863598126) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 15906676933) (lf 138000521592844) (lf 15906676933) (lf 15906676933))) (node (node (lf 40133315338247) (lf 3449251) (lf 8707502790911056789516) (lf 40133315338247)) (node (lf 3154485291) (lf 819754091852234768) (lf 891820483057057848) (lf 3154485291)) (node (lf 130305886871693) (lf 8264961092519480180776) (lf 130305886871693) (lf 130305886871693)) (node (lf 909359) (lf 1044920335768289302) (lf 909359) (lf 909359))) (node (node (lf 9346855575561) (lf 1008913529116033048) (lf 1153003977911222292) (lf 9346855575561)) (node (lf 12282388627) (lf 7084324427007554584600) (lf 12282388627) (lf 12282388627)) (node (lf 16577650839) (lf 963865986225324078) (lf 16577650839) (lf 16577650839)) (node (lf 2105577) (lf 138000521805862) (lf 2105577) (lf 2105577))) (node (node (lf 963870386017198226) (lf 954870334661230632) (lf 1044949472826425366) (lf 963870386017198226)) (node (lf 417835) (lf 7379481341585722294300) (lf 417835) (lf 417835)) (node (lf 16980353237) (lf 8265096220299510841420) (lf 16980353237) (lf 16980353237)) (node (lf 3293461) (lf 1130531062973005892) (lf 3293461) (lf 3293461)))) (node (node (node (lf 1597579) (lf 3473749) (lf 1153003977105915912) (lf 1597579)) (node (lf 30239724216359) (lf 702645106632753168) (lf 1044931881579905060) (lf 30239724216359)) (node (lf 40136939708425) (lf 109963377180726) (lf 40136939708425) (lf 40136939708425)) (node (lf 16577798375) (lf 1130484879860072462) (lf 16577798375) (lf 16577798375))) (node (node (lf 110512261111941) (lf 3539327) (lf 1107962482066194444) (lf 110512261111941)) (node (lf 97318390292621) (lf 1008916274136809488) (lf 1153030369411907652) (lf 97318390292621)) (node (lf 6375923727) (lf 954855488435683368) (lf 6375923727) (lf 6375923727)) (node (lf 7986896979) (lf 3758358555) (lf 7986896979) (lf 7986896979))) (node (node (lf 7748434236364146507923) (lf 864776894858919964) (lf 9002749779680795328532) (lf 7748434236364146507923)) (node (lf 99517816152213) (lf 7379517368183718068248) (lf 99517816152213) (lf 99517816152213)) (node (lf 1745049) (lf 7822320306140008218676) (lf 1745049) (lf 1745049)) (node (lf 9445872513900345131228) (lf 140748629696550) (lf 9445872513900345131228) (lf 9445872513900345131228))) (node (node (lf 10330428900450345598984) (lf 107213927465004) (lf 91263223513120) (lf 10330428900450345598984)) (node (lf 8389140541) (lf 819740902544556060) (lf 8389140541) (lf 8389140541)) (node (lf 1585320401457348640) (lf 11812429947) (lf 1585320401457348640) (lf 1585320401457348640)) (node (lf 3309861) (lf 1130534361642156102) (lf 3309861) (lf 3309861)))) (node (node (node (lf 10000343173) (lf 3473761) (lf 738665109437841416) (lf 10000343173)) (node (lf 8486322024707362447522) (lf 810733698323546128) (lf 9076861023945032040484) (lf 8486322024707362447522)) (node (lf 14027399365) (lf 117661166649416) (lf 14027399365) (lf 14027399365)) (node (lf 15638012073) (lf 140754333843470) (lf 15638012073) (lf 15638012073))) (node (node (lf 15944059559947) (lf 105564055535632) (lf 1153051256375050252) (lf 15944059559947)) (node (lf 11142328850567594852390) (lf 7084252369413516525592) (lf 1098992671576195142) (lf 11142328850567594852390)) (node (lf 46734814781461) (lf 810742499382820908) (lf 46734814781461) (lf 46734814781461)) (node (lf 16980549875) (lf 134150821412896) (lf 16980549875) (lf 16980549875))) (node (node (lf 99516071190675) (lf 12215148598) (lf 1062963871201722388) (lf 99516071190675)) (node (lf 93696104730989123407855654) (lf 9298113859841822457880) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 104576584825608356753915930) (lf 7527136373262611120182) (lf 104576584825608356753915930) (lf 104576584825608356753915930)) (node (lf 3187075) (lf 138004682637422) (lf 3187075) (lf 3187075))) (node (node (lf 33537050976269) (lf 98964502642723) (lf 17181311008) (lf 33537050976269)) (node (lf 12819292335) (lf 954848891365916700) (lf 12819292335) (lf 12819292335)) (node (lf 942183) (lf 747682759421771784) (lf 942183) (lf 942183)) (node (lf 3457327) (lf 1062977065811017832) (lf 3457327) (lf 3457327)))) (node (node (node (lf 2617434119) (lf 3408241) (lf 8707745983091911983112) (lf 2617434119)) (node (lf 92919941079177) (lf 15033171984) (lf 127555160834104) (lf 92919941079177)) (node (lf 13758980235) (lf 138553498501216) (lf 13758980235) (lf 13758980235)) (node (lf 68726792233005) (lf 1130534358286712852) (lf 68726792233005) (lf 68726792233005))) (node (node (lf 112711552966797) (lf 756694357796782104) (lf 114361021612046) (lf 112711552966797)) (node (lf 8781505959783715651726) (lf 116558433779736) (lf 140753327751276) (lf 8781505959783715651726)) (node (lf 16443416725) (lf 1135001672554086444) (lf 16443416725) (lf 16443416725)) (node (lf 13798700558169410289718) (lf 891802896575283236) (lf 13798700558169410289718) (lf 13798700558169410289718))) (node (node (lf 7822230220957683957892) (lf 16912769148) (lf 936838892513165334) (lf 7822230220957683957892)) (node (lf 31339772715033) (lf 123155772080156) (lf 31339772715033) (lf 31339772715033)) (node (lf 1810525) (lf 1135007170112225334) (lf 1810525) (lf 1810525)) (node (lf 3211529) (lf 129752774836280) (lf 3211529) (lf 3211529))) (node (node (lf 53328528777233) (lf 963875879145439267) (lf 1044943972181000224) (lf 53328528777233)) (node (lf 565315) (lf 11275321384) (lf 565315) (lf 565315)) (node (lf 1876069) (lf 1130534357481406472) (lf 1876069) (lf 1876069)) (node (lf 3350935) (lf 140754334613612) (lf 3350935) (lf 3350935))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3375437) (lf 936830095480487944) (lf 77978150488493595035746308)) (node (lf 99517145063557) (lf 963886874261880899) (lf 1108019656671526944) (lf 99517145063557)) (node (lf 5839069255) (lf 138550143057966) (lf 5839069255) (lf 5839069255)) (node (lf 15369543845) (lf 891797947766325260) (lf 15369543845) (lf 15369543845))) (node (node (lf 40134926082057) (lf 3391869) (lf 7305577262904345001996) (lf 40134926082057)) (node (lf 15772000427) (lf 954862082686615568) (lf 114362497417272) (lf 15772000427)) (node (lf 130306155323533) (lf 8265006128515753967656) (lf 130306155323533) (lf 130306155323533)) (node (lf 16040935654) (lf 1071941933532561430) (lf 16040935654) (lf 16040935654))) (node (node (lf 10035172900632860393480) (lf 10940022812) (lf 81367618813972) (lf 10035172900632860393480)) (node (lf 31339638579237) (lf 8264916047727113371672) (lf 31339638579237) (lf 31339638579237)) (node (lf 14430150857) (lf 7379517383576880857140) (lf 14430150857) (lf 14430150857)) (node (lf 1040507) (lf 891803996086911014) (lf 1040507) (lf 1040507))) (node (node (lf 1253401) (lf 878300894926897196) (lf 9076861016248450646038) (lf 1253401)) (node (lf 1564827) (lf 7379508363183486566428) (lf 1564827) (lf 1564827)) (node (lf 16980353181) (lf 963882478899740748) (lf 16980353181) (lf 16980353181)) (node (lf 3277079) (lf 1130534361507938372) (lf 3277079) (lf 3277079)))) (node (node (node (lf 1089541) (lf 3424599) (lf 74770549047304) (lf 1089541)) (node (lf 88859811120682653817520134) (lf 783709901133381648) (lf 1044925280483213348) (lf 88859811120682653817520134)) (node (lf 1477220814650114056) (lf 123157516910646) (lf 1477220814650114056) (lf 1477220814650114056)) (node (lf 16040911047) (lf 96767426281486) (lf 16040911047) (lf 16040911047))) (node (node (lf 900812293645844612) (lf 107212584452112) (lf 1153011673955860492) (lf 900812293645844612)) (node (lf 130304007577765) (lf 1008922871206674448) (lf 1098992671441977412) (lf 130304007577765)) (node (lf 1504262754990080014) (lf 1008898683964227624) (lf 1504262754990080014) (lf 1504262754990080014)) (node (lf 16443662515) (lf 107762541953056) (lf 16443662515) (lf 16443662515))) (node (node (lf 46731190509587) (lf 1008895937198424092) (lf 882786895388934164) (lf 46731190509587)) (node (lf 134152566751396) (lf 819738703521300504) (lf 134152566751396) (lf 134152566751396)) (node (lf 1646745) (lf 7822338320538517733428) (lf 1646745) (lf 1646745)) (node (lf 1139548161054703836) (lf 107763951951940) (lf 1139548161054703836) (lf 1139548161054703836))) (node (node (lf 10268893321) (lf 954870335063883822) (lf 1044926379994693664) (lf 10268893321)) (node (lf 4094009373) (lf 8265006121918684200988) (lf 4094009373) (lf 4094009373)) (node (lf 193520556802080) (lf 135250333098102) (lf 193520556802080) (lf 193520556802080)) (node (lf 3260711) (lf 140754334302278) (lf 3260711) (lf 3260711)))) (node (node (node (lf 11074117765) (lf 3162467) (lf 747672308692598792) (lf 11074117765)) (node (lf 1384489) (lf 1008892084880637968) (lf 1107982276497424422) (lf 1384489)) (node (lf 13490495625) (lf 116561923440716) (lf 13490495625) (lf 13490495625)) (node (lf 16040943819) (lf 137998641659924) (lf 16040943819) (lf 16040943819))) (node (node (lf 42333143965709) (lf 112163272884240) (lf 747675606019473422) (lf 42333143965709)) (node (lf 97318524510375) (lf 7895909108658213191704) (lf 1153049061244076102) (lf 97318524510375)) (node (lf 12544308438262509879364) (lf 7822284272944942678060) (lf 12544308438262509879364) (lf 12544308438262509879364)) (node (lf 16980549845) (lf 17180131355) (lf 16980549845) (lf 16980549845))) (node (node (lf 99516339658901) (lf 13087801408) (lf 747680004065984534) (lf 99516339658901)) (node (lf 135801968320663) (lf 9298167903037351002136) (lf 135801968320663) (lf 135801968320663)) (node (lf 2056413) (lf 7896107283534492270646) (lf 2056413) (lf 2056413)) (node (lf 3285391) (lf 135251742646390) (lf 3285391) (lf 3285391))) (node (node (lf 85837127663781805736280076) (lf 963877534855512118) (lf 127550328602656) (lf 85837127663781805736280076)) (node (lf 1441187619047702584) (lf 1008892086894460956) (lf 1441187619047702584) (lf 1441187619047702584)) (node (lf 1990885) (lf 85221278416904) (lf 1990885) (lf 1990885)) (node (lf 3522869) (lf 1130537662458789992) (lf 3522869) (lf 3522869)))) (node (node (node (lf 10134560903) (lf 3424627) (lf 1044949471886901256) (lf 10134560903)) (node (lf 128104447402121) (lf 1008898681950502928) (lf 114362498285638) (lf 128104447402121)) (node (lf 42336231399437) (lf 6715389554328785485864) (lf 42336231399437) (lf 42336231399437)) (node (lf 139104127590573) (lf 85222217744406) (lf 139104127590573) (lf 139104127590573))) (node (node (lf 918828892453707914) (lf 783715955561054232) (lf 1071971070053826574) (lf 918828892453707914)) (node (lf 106114751783085) (lf 10201579544) (lf 9076870070726705397868) (lf 106114751783085)) (node (lf 1761367) (lf 7379517380278345973806) (lf 1761367) (lf 1761367)) (node (lf 16577650871) (lf 114360216150052) (lf 16577650871) (lf 16577650871))) (node (node (lf 47832446984211) (lf 1335422) (lf 96767090032662) (lf 47832446984211)) (node (lf 35737953443865) (lf 6641584557038233780252) (lf 35737953443865) (lf 35737953443865)) (node (lf 6510321693) (lf 7822338327135587500096) (lf 6510321693) (lf 6510321693)) (node (lf 3326217) (lf 138005084799032) (lf 3326217) (lf 3326217))) (node (node (lf 53330676293657) (lf 1008913531800387648) (lf 1107994367903711264) (lf 53330676293657)) (node (lf 1614019) (lf 105564659515436) (lf 1614019) (lf 1614019)) (node (lf 7047258149) (lf 140754333794312) (lf 7047258149) (lf 7047258149)) (node (lf 3506497) (lf 140754334629998) (lf 3506497) (lf 3506497))))) (node (node (node (node (lf 1335429) (lf 3490125) (lf 1153002877594271752) (lf 1335429)) (node (lf 125906229502117) (lf 1135023667417153620) (lf 747687701855387684) (lf 125906229502117)) (node (lf 98531217821732469624815622) (lf 109963242962996) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 7986815079) (lf 1044920335097200652) (lf 7986815079) (lf 7986815079))) (node (node (lf 79791760605869319544422404) (lf 3506557) (lf 747674506507845644) (lf 79791760605869319544422404)) (node (lf 24741897609229) (lf 900819985864507408) (lf 130855843250232) (lf 24741897609229)) (node (lf 8117504253868195217548) (lf 8265042157312772997160) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 16040902830) (lf 1130538756467507222) (lf 16040902830) (lf 16040902830))) (node (node (lf 1204243) (lf 774708756574732316) (lf 1044916484389994516) (lf 1204243)) (node (lf 64325255864357) (lf 783709906502271000) (lf 64325255864357) (lf 64325255864357)) (node (lf 15101255833) (lf 819754096684089396) (lf 15101255833) (lf 15101255833)) (node (lf 2056427) (lf 1130531060959739942) (lf 2056427) (lf 2056427))) (node (node (lf 18143619768329) (lf 918828892922937388) (lf 90163711868960) (lf 18143619768329)) (node (lf 2056371) (lf 9297969746852769595420) (lf 2056371) (lf 2056371)) (node (lf 8523620447) (lf 1008922873220038740) (lf 8523620447) (lf 8523620447)) (node (lf 3391773) (lf 140754334285892) (lf 3391773) (lf 3391773)))) (node (node (node (lf 4630585349) (lf 3391835) (lf 1044909887320227848) (lf 4630585349)) (node (lf 127005338443943) (lf 918817891967762448) (lf 936857585150640164) (lf 127005338443943)) (node (lf 13490512069) (lf 112163071557696) (lf 13490512069) (lf 13490512069)) (node (lf 15503777959) (lf 1130512367651176462) (lf 15503777959) (lf 15503777959))) (node (node (lf 1138699) (lf 1597456) (lf 140749300662284) (lf 1138699)) (node (lf 1062946280693907620) (lf 123153758814224) (lf 1153049061109858372) (lf 1062946280693907620)) (node (lf 123159329734856) (lf 783720901618548780) (lf 123159329734856) (lf 123159329734856)) (node (lf 68727329415253) (lf 138001997414432) (lf 68727329415253) (lf 68727329415253))) (node (node (lf 29139004465157) (lf 11274838056) (lf 1071938082557067284) (lf 29139004465157)) (node (lf 1499191) (lf 8265006119719660945432) (lf 1499191) (lf 1499191)) (node (lf 761931) (lf 918833288486420532) (lf 761931) (lf 761931)) (node (lf 14093884496544365527102) (lf 13960085659) (lf 14093884496544365527102) (lf 14093884496544365527102))) (node (node (lf 237595) (lf 819754099167117364) (lf 11811618848) (lf 237595)) (node (lf 4362592311) (lf 7822338307344378200092) (lf 4362592311) (lf 4362592311)) (node (lf 15101305041) (lf 1130481580922486792) (lf 15101305041) (lf 15101305041)) (node (lf 3375405) (lf 138004548681836) (lf 3375405) (lf 3375405)))) (node (node (node (lf 13221798021) (lf 3342691) (lf 1044931879700856840) (lf 13221798021)) (node (lf 31338833174537) (lf 11677319184) (lf 140748628885542) (lf 31338833174537)) (node (lf 128107132035209) (lf 13691240524) (lf 128107132035209) (lf 128107132035209)) (node (lf 7315742765) (lf 85222083723284) (lf 7315742765) (lf 7315742765))) (node (node (lf 81000833945388945089052676) (lf 123151745310736) (lf 114358739009550) (lf 81000833945388945089052676)) (node (lf 131403519221927) (lf 92369177608216) (lf 1153056757825585222) (lf 131403519221927)) (node (lf 12544308438262509764628) (lf 7527172396562072010796) (lf 12544308438262509764628) (lf 12544308438262509764628)) (node (lf 139104664461493) (lf 747687708499165220) (lf 139104664461493) (lf 139104664461493))) (node (node (lf 99516339626117) (lf 13690830915) (lf 114359275880470) (lf 99516339626117)) (node (lf 1107986125593821334) (lf 95667980976156) (lf 1107986125593821334) (lf 1107986125593821334)) (node (lf 2056415) (lf 8265060179407863906358) (lf 2056415) (lf 2056415)) (node (lf 3350935) (lf 107762541953080) (lf 3350935) (lf 3350935))) (node (node (lf 990878240020267148) (lf 1135007172595253302) (lf 17180327968) (lf 990878240020267148)) (node (lf 1441187618913452064) (lf 98967321215016) (lf 1441187618913452064) (lf 1441187618913452064)) (node (lf 1990887) (lf 1130512367248523272) (lf 1990887) (lf 1990887)) (node (lf 3211577) (lf 1071986464089030764) (lf 3211577) (lf 3211577)))) (node (node (node (lf 11208351879) (lf 3277173) (lf 140751448113160) (lf 11208351879)) (node (lf 128104984289417) (lf 954857684640038928) (lf 130855843790958) (lf 128104984289417)) (node (lf 12249124504285601153092) (lf 7379481348182792060968) (lf 12249124504285601153092) (lf 12249124504285601153092)) (node (lf 1067481769849749676) (lf 96767426347030) (lf 1067481769849749676) (lf 1067481769849749676))) (node (node (lf 1140973575) (lf 864774695835664408) (lf 9076861011850404134926) (lf 1140973575)) (node (lf 105564995961004) (lf 7084306412609045069848) (lf 105564995961004) (lf 105564995961004)) (node (lf 12618104422856248672326) (lf 7896071250339426730030) (lf 12618104422856248672326) (lf 12618104422856248672326)) (node (lf 16577896681) (lf 1130533259848810532) (lf 16577896681) (lf 16577896681))) (node (node (lf 10256777044238889312262) (lf 774711505823563816) (lf 140749300744214) (lf 10256777044238889312262)) (node (lf 11511056563710483300376) (lf 9297915703657241051164) (lf 11511056563710483300376) (lf 11511056563710483300376)) (node (lf 8389369933) (lf 7896161332227578953792) (lf 8389369933) (lf 8389369933)) (node (lf 3260685) (lf 17180876856) (lf 3260685) (lf 3260685))) (node (node (lf 352291) (lf 918844288233209928) (lf 130855843250208) (lf 352291)) (node (lf 1613893) (lf 117659287601196) (lf 1613893) (lf 1613893)) (node (lf 7852564549) (lf 1130484879725854732) (lf 7852564549) (lf 7852564549)) (node (lf 3195205) (lf 5460866824533992112136) (lf 3195205) (lf 3195205))))) (node (node (node (node (lf 1335431) (lf 3539279) (lf 7305586267904576503816) (lf 1335431)) (node (lf 8412490009117514285188) (lf 1135024762163740739) (lf 96768029556772) (lf 8412490009117514285188)) (node (lf 8486466154191170060422) (lf 123157382692916) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 7986798663) (lf 1130533258238197772) (lf 7986798663) (lf 7986798663))) (node (node (lf 110511187370119) (lf 3408255) (lf 114358604791820) (lf 110511187370119)) (node (lf 11068532857727317475340) (lf 954868679756480528) (lf 1108015258624950328) (lf 11068532857727317475340)) (node (lf 8707854109071898083468) (lf 8265060171711282511912) (lf 8707854109071898083468) (lf 8707854109071898083468)) (node (lf 24696963176) (lf 91269867290656) (lf 24696963176) (lf 24696963176))) (node (node (lf 12013707411) (lf 819744752848519196) (lf 1107966880112705556) (lf 12013707411)) (node (lf 93091568025198314593337380) (lf 7527082313574408159256) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 1843413) (lf 7896071253637961613364) (lf 1843413) (lf 1843413)) (node (lf 14020088513050675216444) (lf 1130534359494672422) (lf 14020088513050675216444) (lf 14020088513050675216444))) (node (node (lf 31338296188949) (lf 1008900885470511148) (lf 1062939679260966944) (lf 31338296188949)) (node (lf 1126004372394033306) (lf 7822239228152575868956) (lf 1126004372394033306) (lf 1126004372394033306)) (node (lf 15101321431) (lf 85221547401228) (lf 15101321431) (lf 15101321431)) (node (lf 3522845) (lf 1044943975603830854) (lf 3522845) (lf 3522845)))) (node (node (node (lf 2483200005) (lf 3318163) (lf 1107960283042938888) (lf 2483200005)) (node (lf 100617059360903) (lf 83571339624464) (lf 1098992669294493732) (lf 100617059360903)) (node (lf 114912455614601) (lf 138551351017536) (lf 114912455614601) (lf 114912455614601)) (node (lf 13282128667113555558440) (lf 1062934733740933134) (lf 13282128667113555558440) (lf 13282128667113555558440))) (node (node (lf 13624254603) (lf 107214061027344) (lf 1071971069919608844) (lf 13624254603)) (node (lf 1433647) (lf 6346382606463792283672) (lf 1153056757691367492) (lf 1433647)) (node (lf 16309215443) (lf 7527082324569524437036) (lf 16309215443) (lf 16309215443)) (node (lf 68727329169461) (lf 138004279394336) (lf 68727329169461) (lf 68727329169461))) (node (node (lf 83418980840616371656237074) (lf 11678277678) (lf 9076680871163843870740) (lf 83418980840616371656237074)) (node (lf 65424767508503) (lf 7822338305145354944536) (lf 65424767508503) (lf 65424767508503)) (node (lf 778267) (lf 8265105214304626065460) (lf 778267) (lf 778267)) (node (lf 141304224555201) (lf 129754184122395) (lf 141304224555201) (lf 141304224555201))) (node (node (lf 1269907) (lf 954870335466537012) (lf 127555160834080) (lf 1269907)) (node (lf 8523341879) (lf 918820094346887196) (lf 8523341879) (lf 8523341879)) (node (lf 1153045214564942032) (lf 85221278220296) (lf 1153045214564942032) (lf 1153045214564942032)) (node (lf 3506477) (lf 138005085552756) (lf 3506477) (lf 3506477)))) (node (node (node (lf 2617319431) (lf 3309929) (lf 1062924286098341896) (lf 2617319431)) (node (lf 57728185999397) (lf 13422362640) (lf 8707908129171172032550) (lf 57728185999397)) (node (lf 630859) (lf 14228111444) (lf 630859) (lf 630859)) (node (lf 7315693645) (lf 138002669142036) (lf 7315693645) (lf 7315693645))) (node (node (lf 112710479093899) (lf 878287699444989976) (lf 140747018076174) (lf 112710479093899)) (node (lf 131404458745999) (lf 100065759117336) (lf 1108013065641574504) (lf 131404458745999)) (node (lf 14832804037) (lf 954857687458938924) (lf 14832804037) (lf 14832804037)) (node (lf 69826975162455) (lf 90170355810340) (lf 69826975162455) (lf 69826975162455))) (node (node (lf 6641530511650192507012) (lf 14362001475) (lf 1107967979624333334) (lf 6641530511650192507012)) (node (lf 31339772813353) (lf 109961632350236) (lf 31339772813353) (lf 31339772813353)) (node (lf 1728667) (lf 9298122883533751631926) (lf 1728667) (lf 1728667)) (node (lf 3514795) (lf 13959913528) (lf 3514795) (lf 3514795))) (node (node (lf 18143888220177) (lf 918839888039215168) (lf 1062957271447273504) (lf 18143888220177)) (node (lf 17181450430) (lf 112161460944936) (lf 17181450430) (lf 17181450430)) (node (lf 1925315) (lf 1130531058946473992) (lf 1925315) (lf 1925315)) (node (lf 3440955) (lf 1108015258624950299) (lf 3440955) (lf 3440955)))) (node (node (node (lf 13356032135) (lf 3252619) (lf 9076861008551869251592) (lf 13356032135)) (node (lf 1044928033423917192) (lf 864786790262095888) (lf 1108015262517346412) (lf 1044928033423917192)) (node (lf 12249124504285601103884) (lf 8264952085320225423400) (lf 12249124504285601103884) (lf 12249124504285601103884)) (node (lf 1957999) (lf 1130511268676403222) (lf 1957999) (lf 1957999))) (node (node (lf 95667109314694) (lf 918841536568459288) (lf 675621311724306452) (lf 95667109314694)) (node (lf 3691421747) (lf 9297915701458217795608) (lf 3691421747) (lf 3691421747)) (node (lf 14430134423) (lf 900815591442022446) (lf 14430134423) (lf 14430134423)) (node (lf 2023657) (lf 1130538757407031332) (lf 2023657) (lf 2023657))) (node (node (lf 118209782145171) (lf 900827139132686376) (lf 936856484699471894) (lf 118209782145171)) (node (lf 1007677) (lf 7895981168451274506268) (lf 1007677) (lf 1007677)) (node (lf 15101305037) (lf 963875881829974080) (lf 15101305037) (lf 15101305037)) (node (lf 3457297) (lf 114362363183131) (lf 3457297) (lf 3457297))) (node (node (lf 1466531) (lf 109964250038344) (lf 1062977062656868384) (lf 1466531)) (node (lf 97926681115943859833552900) (lf 98967723868206) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (node (lf 16443580645) (lf 747682759690207244) (lf 16443580645) (lf 16443580645)) (node (lf 3342661) (lf 8707502788712033533960) (lf 3342661) (lf 3342661)))))))
set_option maxRecDepth 524288 in
private def p37297 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x1a42a08d41103d6079455d541195c2077c5ae50b5821242d20b4c72d02d1503e05e80eaa81b07040de80ea897b12f43594873911621caa05c0bd01f90a360fe828d0059502619e822ea80f0f141ed5405857e1a4aa01c01f0bc950061f78407002611a29ffc3e900d6105a43bc86310ed4ff6180839ea7f706bc42e53f980aa05829fbc1fb0c6217929fac22f09ff1a5c3b24125824a13fc26047a38f464fce4458766a7e31a5c42c53ef9ede0c5473453ed899e224c412c88710494fae3869314a7d30fbc22793e7809610229f2c5e50e2a1ac42b253e387720f3a9f0c3e707f54f7e4448800a7bb0cf464053db83e6081a38ec70d0e394f660e28a42a1ff06740cb81a321fd1c6e386871aa7af1c543568564a7ab0c542f7803f04114f4e1b987ab11121f529e8c6d90e554f3e08e816081e7117c2b5847881df03bc00980f2a77f0ee49df53cd8762199c39053cb874e15b42c993c183e24e962d591b187a611fe424884b0fdd11ee23d853708fd46ae2b485a4a1ab1c4c2c386cf0e5d433e2bb866126291cb60f681e7157505a60b48ad103ca2cda0b4c1df03d62eba0b1c58b0e5902d60b1801502d102ce05a80110165217603780b28e9701542024749801e1d2c3a440bf817e120c076410380fa040a3ecc5ab0e6e1e4e98688408f0f0bbc1ed4753908a1d3e443879282070fc428486330841021e30084028107180c1348648800f017c030805b021a001c86a91bb2356016404140858bde081a003c10d00ba017c02d8059000e432c8a7915101070b54081400987e24e92003c10d00be016c02c8007278246f486b81030012433c16d91b080130b5c16a90da800f002408680850106021c02f805b00b2001c00093c1237a435c8d682d503f618dc9e4824923e6099430a91cd233617bc31f885b10ba1d2c3a787a30fb2081c1ba829507960bda09ec7a7027a1d4c3c353c983f618ac1368248a78f1b9c2e1863ea78b0c041a953c380aa05929dfc3a707a51f5e9d687d6a773222442c5399852a0bda8f5c3a3260947a643187d88013043402e805f00b6016419b8009277e432c8a7915105aa21fa004c337021a0214043805f00c2016c02c80070002479486a91bb23560b540fd824d048a172c2ea86130c6218ac13291eb23ce46642f780090c7e4e6442d874b0f46081c14a8299277247a29e0c05927554efe9df805f021a01648d693ab87e24eaa9dfc337021a016c02c887f277e46f416a90d6a77f18dc02c93bd88764e829ddc3ef03f2015c01653b9891619da9dbc48b09614ed69d9863e9c8b1d4c43c4e439c8a390c2b253b3a75a216a9d8c60f00ae101a9d7c83f0ff94eb644587a2a757141421d841aa75310f49d3c62927414e96282843b083d1ea608f839e801318542f680070002002431f80d110c2081c3abc7570f511e263ab87888187070406142d385a60b3c1cf40c1818203f29d1c3f108354e861f8841ca73f18dc171539b87e24e6a98ec0230319207698e881ca73b1934347539b8c6e10729ccd1d910fe46a29cbc1fb04994e562c181daa7270a2c17682e683b316240ec539187e210829c7d37b0b554e3617983daa7170fc49c4c63708414de60de937890ff07ec31b824c8eeb21fc3ba40098c2a00229c3c1bd03b5206e44e881a8ff705043fd878590c61e123e7c57f092d1d863b087cea70b1c4c396538391161fda9c0c637049520ae44e882aa6ff1d1c421475d8eba20729bec8910f714dee98888429067212c419475b8eb620ba9b8c1bd26e14de62c681daa6ef0bc41ee53758ffa20fc3d353738b16127297fc58d25fd4dc62c781da8013002400085ed07f64dbe31f936d8fee222c42d536b838203f29b4c64d0ce94d9e17883da9137226c34e53658f9a221c449536385160b8a9b0c5d70bba1a3a9afc5cb0b9a1a3a9aec75f112d4d6e062865126954d6634f889b913622744325357a662198c9aac8950d3a21a63ae8868a6630ebc9985353a61a22329a8c70f0b3a1a0c398534f81ca076a9a6c1fd03fe0e7a9a5c28b05714c16387868326094d262338564a68f1c4c338872ea64b1c34992534584aa46829a1c07501f91ed63b183d08f2f1fac3a3c8910f2d0a263a387b505114d0610582b48f9722443e5533f87e60fd42b2533d919a232c016533b85fe0c8299cc4b909a54cde25c84faa6274c4c350533580fa1072999c66305414cc62bd86630e414cbe180932d85160e7a447c1b70af607323b1d3110fd51d6638683b10cc61a7443288670ec61d6440d888f0e424c1e2999306a6572d7c5718c172653053c1eb53278572082c17c53258af61c7a991c60b08114c863d0869791121eaa34ac6950baa1a5a080c1010036040a98fc8a7079e1fc63b087f08f931d843e4484f8e8e213c2e4531ba6361cda98ec86b11454c6e45187c790d61f1a98cc2cb10ca1f0e44e87c2a62f047401653158d3a1c84989c86726232244447530f80da03f2986c89d11354c2e06282b8a613226c45187630eba223440e8721260f14dc25653058776167439b930387a64c0644d889d0fd14bfe0de80e703b54bf61dc83a5036e0f4c06687ef039e1d7e3af879ca5f706dc06681cf02221dee3cb88910ef54be62ca85aa83b306f40a881d887af06f40ec43d587ae0de41ea45af836e15bc1d281e9039916b62d785330b594bde1b283b707a9) (ReplayFast.packedGroup 6 0x48e430c88612916092403b90e3095248f4778948f2475508e8b3807b29dd093691c863b04fe48b4824824d00f6508ca78c7e70ede53bea1b82d8a9db041c04a42d980c20b62a75d48b0f15508e91c886129b253729f9c68324791e2e03d81fb069e508a126d2390c7609fc916904900c20fa48b3819b29d6000404b802f000600dc01990ad246a44949f9824d2482519c77694a2849b41240cd81fb00c20fa491286350f16528c42d888b0fee51ec126948b85aa0b5ca45547ba44a412491c801b28f251ec92c478b866e528c42c88890f1605caa51c3ef24721864a218ef10bce528c91d54eba092459c91c806107d21dbc3f3880910c2519c92094430bd653a637c923ea78f218444293c6a9cf1dbc3c8946e85b3000416c8096884318cc1f88420a713016402f93892431539692086fd2485538e03e841aa9c348e403f947d2432521491f442180fe1082a6fc547105f20bc4438838a9bb48fc3819242a9b71344411889110861692a6cc5eb2885524e30b946aa7e748e421483e909861394a499235006e0ff49f98096a9af1ecc2e487e710ad535621193a0a93f01f4a4f44db89b6159299ad33522cd534e03c940aa9a30fc403e8509083d514e0339452a967095c02f8621296510761f8807f0839533e3128648a99b09dc32454cb83420c64a6354c98bee133436254c784ae531619e93d30131530e0118104a98306c402380b0a8ab1804a2a54bf8f661b143f3887aa92b01aca4a545589ca51523edc89d0fb60e22a5ed49327d248d2a5dc19b297551a627a833f28d131f62668c7ca977095c04b84ff29730ceca4454b78362011c05654b58c8e02b29c0c1fb270152ce04c86a30dce50243d954b18dde0d5aa57d125245a48fc19a8319163952b61f78408a9574494a54c19f23355256a448099066e525492041d78b12075aa53c8890f15529619d822ea947124c205549787de0144a4b48838b8a170c2e084f528ce0cfc40388830dcd524e27284e7292648d204cc1f50131528608c8174a93f18a41f8844128b5527616a93c8a93717642ed802ca9330afc07f548187d20d0ca3394892902201aa4bc493080d124624884850ac952562838188a92717dc91f54098fce2212428c88b10a21722441c83f110539160fd824a8ffb39143fe487d911221f204dc1f500be0266310940880030264000809aa9230f9c01b83fca91f1934349545587de5152a46c293073d4fce9f987f6a8ff07d43108343045d48e6a3f9238a91748f425490e2a8ab0154a2a548983ea188c117547f8e0e490aa2ac44d08114fd60fa819b06764fd404c54378346466a92cd43723364964a3f904900e24864916825928e248fc038921900de459c008801d06760664a429455224a1eac0d884e5111205943ea830d06e551fe085842921c601e491b525980b25224824807300e201b490c925921c651fca1a888910b218faa44d19b2476042c87192250d3648f416d8100a86b07d4a1a548790be18faa42c33b06324f4ca2a547d8022008430584e30811518e2728160a86f016491a9437209200dc215919b0216438c03b807900ea486492c923722ce096ca3e819728c50a9e153839ea9074e0c401545183ea066419d825902e651441175481907e1ec2a1bc059246a01cc91b807124b2486403690e3286e51fe12c922ca86f07d4a1b947d884a18faa3dc2b101da11ac2499235006e0feaa3cc011003617a491d85ed056248d424980ec9de317a431f46998c5a1bcc2ee86989ddb4f7c42c42d9a33600cc892811d006e48d41f790ad005e3bc4776810b244a438c05e802d03fe07f41cf82d928514f9e1f8843927cd51de03f939a8d571aac30585e4a8d3519ca348174a8eb48b4a39c199233551c630584e327d14c8e1f79322a8df01740ba8003012d51b61a19454a8d7108c21b863f0bda48d2856c035006242b2a34d44f1009519e30f84f5082d5196a21806128c7217c04b9461907e1db2a2fc1af00de02c21acc63300e6107a1abc35707160d629eac1f327a951560fa9454a8bb0afc34a545b8a0a107aa2cc0110309515e0fa8257045a13fc04b54558c36019c117441987e21062a29c1f50232065419d822f02ea51463d7944f90c61e3aa26c07908390576107815d06694e0603f938083170114055801b01d9061e0c5801d030d4676a26944f233a09748e7544f84c2098c8cb544da06e40bc12f9028a89748448d1831b22415126802903d063640a233ec1f9009e086a0edc0df03b519e633e85cd0cf1511e386857701a24f3433382a1288b22543dec86b0f791f063f987c0a887186431f54418c1e088a26ec4dd0ac91d663418758a87f034485e543d91c207ac4a553158e1e1a0c98a543b878e0d42a1cc11d03094a5e94992970d364a52a1bc859111250d63d580f9045950ce56d81ed181950c607c868721dd4c6e165870f263550960688bba8f7350943dc542f8c9a1cf433a52598c32186c92c420783e600ec14c8206a85b04740b250b5a16a439aa15c15b066150a605e80faa84f02f407652738d3649caa12c891113d505e0a59416a84718d4126542185e60f8aa0dc72d2835507e45387e587121fcc3f24349869222843e9c8870fa550761f7860b0816162427583d6a8372baca0cc1df16cd505e2c483d6a82b5054a0b81f115c1505e575941583da07ac61e5413878a)) (q (ReplayFast.packedGroup 6 0x48e4204885d0f65201620d923707fa01ac4029218a47310240d787b2a44b09ac057441ba44a0fc420487b300de141420d52358d9e1d0a912c4430811459e0379438845f186c0fa8883045d438e03881fb04d60b5412447b3a44a10243d9807122ce01a48719236a44b10243d9807107fa438e31b8443274142b61f884ef08351ece8b3921900ce1ecc2119475243248b491c840900ce0ff412c807324861c0ca5b923f290a4492777c15f1047008c074480180e61f8e31793a08f6748e420483fd06b2490430b84430f6601cc9168885273648621acc44307e2140c1ac47918c321e449dc94428fab181ca4b478b878e4cba1fec3fd245a1f5421194ab081248b40c7878b10011f563ea922d07fa48dc41194aa8f3b1e741c4884b0fc51f5690c87d508124494023807107fa063c77750498c621a3a400d47322cd1f561fe94a924591ece20492390bd617b491f947124691eae3f387b288430964210479183ea0fa43d58801045e105c19b84cb89de06221fec3fd246e48b491c86192092108c212923509ca1024a38923f099648640d8878b22ce011c12c833b08421eac44487d506e60c3492181650dfa045c3c892408f17011c3c544cb881206c402384caa093412490c922d1047208c20481b12472186412c863f10b222243d5842122ce01bc08e9494a093102403881b1008e3bbe9128eeb84d602aa1fdc03d01a20fea411c4092472179c2f694bc8f1f1a8c27a83430f1d1f66025844f28bd1db62cb87d887fb48b48929239246e186420483fd084a48d4a38923f0eda06bc8b381190f2253923fbc25929091e46351833f09ea1e3e0ba86e728121e423b6d125245a102491c9237084a48d4a38923f0096108c3b6921904b252148b3878b80de02b23b6c409084648e491b8425246a012c265c0710f1602c21fed22d224a48e491b861908123bbc775876d22ce06bc3c792350bda208c90c8259110a510c02083e910b6216444588890fee20041fd83fd082e132c263859908be20be2a3882f09f5221612c809911074fc431f482388121db48b381af00de48dc40292251106208c8714883881201bc16a80ab10c3004c07f482383f6522c25482490c6248f2402c78b08111e3e2049471089e52ba3b6d22d224a48dc2048119104649043b6921900e21e3c40292248edb48e412c876c900b48dc31a880490470fa4a34480583f653ca3c7d125245a48dc204824f0eda48643c5c26b24491db691c9481290a53a492045c3867e13d46a7441d85aa0402204d23920921024131922c83b716340ed4409a09248e41258423085610a491a923707de102402c805f00ba48648b3863728b510268249239049610ac91a83ef085248dc21185c309ca015420485cb266a412491c824b085648d41f785c309ca108c02a84090c1648fc2e58429246e48b43b684ef0a06490419f94b3083a48623b6d049245a066c91c824b085648d41f785c309ca108c02a84090c0e172c2f38429246e107c03f92592432186c21087ab1112466c3b28091000651422e1c24b0846412491c842b246a10a491b83ef0b861414a7145c3a45a412489281a1049648e4214923722ce04642e184ef0a06490430b833f02ea1e443f388850dce1a8ca6e45c38496108c91c9049085248dc9169125034210ac91a916729c20fbc31d841f0c6618dc920835704fe0cfc0d98af489d3210c26ec89110450f363cb83cc849b13a426e424ba09248e4125824d09de140c282924122ce48b419f819b0b861f9ca7345c38c2e4f1a16cc3e707f9093612583f120924e2491c922d05b2490430b824b049a18dc90c80990f66490c3f388610c7e17ac381923e85b3489482482d900be017402d921922ce438c16a878a85b3092c319824d849a4124a1b824b07e2489482492390002025c01b8033215a48d4892843709ca1d2c20f849328f24962126c24b07e2489482492390ede09343f3805900be017402d88612432459c871863705aa107c3c585c2849b092c1f8922524721dbc3b687e7107e21843d882d900fa09349208617013251ac90c8637083d093691c863329a251ac30a861b247a093490c46e583ea08ba16cc76d107e1ec43b787e710c2092c1f8923922ce108490c807f0c6e0b6420f85c3a9264902210c1f50c36529216cc4210497092c91b424d85ae1e2a125c24b243248b48248061049a1db42e1883f24821ec404c424da45a4124a1b922d0496486412691672092018491c861905b2000437280750fea438c44494348dcb412403083e905b2000404b801128f642b22e1c1f5247218643b7876d0fce20fc43087b1045a0afc778923b0d0e48f4316948e849b4124030819b29760ceca5c80030f5e218c3c78172849748b48248061247218641f485c309de105c4038801107e222442f876504964904a2188832845092e91c861907d2412403085c309de105c40288630f1e200444487651006222c3fb81fb049a48b4283863522ce066ca378001012e0cdc01790ad28f6092a2e1c24d245a412491294a322ce01eca75924129e207ec91c861910c22214a459443049209142e18631066e4fcc37254a3849a48b4824819b2946490427a8c950a5e2beaa51c1fb049a412403083e9244a18d4a7787e70ede000404b802f006e00cc8569235224a1394a51885b11161fdca3d94f3a9160922a77c63503f6) (q (ReplayFast.packedGroup 6 0x1cc22194b6887306c4023841d24c6516ca5b80b300de093c13b8271253e0d5c8c792ed248e214c2f787ad275a10e421292e525724f3427292f3080a0c5c24682090076431221cc33b164e0664903441d80e23baa064d3ad0411029e94f80a701924bb412c841d24c5032622c806d014e093c0578049248e0324976887f24c6094494f40c984be4a7a053c06d110209dc13592ed24c64a7c87184392572029c064842525ca4b44a5b914d274648642779453231d0326053843925722204138924704ee4bb4a5490c5007617bc94f80c9008e4b948a6922d0f4e4ebc9f094a388d612c2053c4392572220421180a7019110e64408271248e09dc97685ef21c64a7c135926300da52bc21180a908724b44a51806b045e216419d84e1231e008c3c854af91024a7c13b92ed00da09ac9319347809602b40c79471296e06bca57488180da220495c804b089e02ba440c881005e01240238045248e453486285fb28b604f6059818f035e4a7c903918f062a071408c813d04112a5e3c287a4910301b40578423019111460258451015d032603680c925da09dc22c80ae81934d1c1f394a90bda431401e81b1035e453494f918f02322204931835703ea019c21087ad27061d249f080c928b62a5a440d45b1101438e309861b21c6498a9a3c06d015602b413b826b25da498c9a3861b0046528c42c84e125a252ce21f92e4a8b711549725347a5ca52a4862826b04e2491c01d85ef24c64a7c03694b3087e02a4968806b28b64d1c3c8918ea96717bc30d80ad296645349da922ca96706ac8c7806728af0ceca2b54afa31e45343fb92f2a957053ca40545b8bda516aa54c06d2815529624684b6a94709c492385ef0c7d526693f82db2851127e30d825b0459126624c854d093d514634b84e12472008ca2853478c4601ac0fa83e90d2e4f7c2709239082e02dc0b7874489c3188c0358697293208b216ec2dd268d136e27084da82e704640ca8172a93b1b1c2f254978b521f744215495823a4f0aa49c3010659522e31a8248a913148c0b0548585261792093c127005951ee0d8947aa907175433954818b1a0f5aa3dc4c302c151e615f82f4a8eb4d8437954738e8e16baa35c067084151a61e283dea8cf17b431f54658afe1252a2dc8592885515e2f6822ea8a30cdc0c4544d8bd618faa23c277016551062fb82d8a86f311ca1ac16d184d508e27294aca83315542df5409867e2b7a9abd357243d4fd62c681dca7e7520c20b53d584d601c49a74a9786762a5a9e8c52729594f362759322a78f01cc9d153b980e64c92233c467018548ce7738ee90ac9003ea27800ea2cb45941a19232a2d30cec19e9168a76317f432453ab80de0612322c6450dfe1c1435985e4a72b1d041f1538980de06bc0565357a44e096490a534f85ae4d1e3188248a66b17b4a2153338e0e48aa998c70107c54cbe31b841ea64b18a420f53098ade16a297ec70d26114bee02f9456a4b310a4a32524384ae4fd2867c70d219d49063869356913b0ebc97d43fb87ce0fea442c61b1109224602f94c691170ec4a23488987624cca443c1e525f9106e1f7841a910301dc912486f8c4a5332435c33d2965218e02f94ca8d570fbc355485780d6520242ac3e928cd214e03594b8810b07cc042484b83da5062424c70d279920fe38993d0839b06dc0e6483d8b1a4d3a391c70d0e4508160f98204841307cc10441cf836e073a0e8c1b703a107260db81c8839706dc0e543ff87ce0ffa118c1f5046108a60fa8228882f0fa420b422d83ea08b2115c1f504551cce38787328e731c3c39c47358e1e1cd2398c70f0e611fce38693308e3f1c3438f47218e1a1c8239bc70f0e6d046e3f9811a8f3f1fcc3cf47818fe61e0240bc84b10911f9e42588168eab1f9c3aa476f8fce1dba3a8c83f0ea1201e41f8806902b21ac40a480d90d620323bfc86b0efd1aa644386a89017221c40547cd910e1f323eec8910fb91d36448874c9023224440847df913a1f7a3e8c89d0fa120ee43188808ee7222c3b9474591121d12354c86f0d51172642b85c8907321542e4483790a617222a3c83d0a8d20d641c85468fc320ec2a347df906a151a3eec8370a8d0e263ef83888f071f841c4474d8fba0e2208dc7830235003e3a6800e8e8b1d1400747518ea2003a3aac755001d48fe2ee867483af06f40eb523d8c5e106291cc06b291148de1f8944c8beb07e4a2044bd8e2a12f2103c5f5040d04961fa812482c71c4c0b1522d84be4f523a5c3ef0e951e1e1e28786a43301f49d5408787de021a004c07d0011020e3158082a33706f49ca4127837e049a359c7150d6509260fd8248848f07ec123446987e611a20eac1bd03a907760de81dc844707e4111422183f2088210ec1f90439087e0fc821e848b07ec122440587de1012205c3ef08151cae389872a8e531c4c39447278e261c9a20fc3f1083d0c2e0ff830a89830fd4260421b83f2086a397c7130e5d44961d99324880f0fbc203440387de100a57dc63329a121fe03b949c90bb01fc43f480587de4ec23d9c58b268d106e246840688130e4c1c6835287fb106c20487b307fa093c91c851910b9106e20487b300de0ff41279239015600540c243fda432146420d923707fa10248cd880524721ecc0378afb245a067ca1c9124a47700b42ec824895f7104c57d5219900a) (ReplayFast.packedGroup 6 0x53eca30885f28021854a2d860f00ae111ca5684e3289a4bcaa7dd2f5231e003c83f94fb29ff017c030926325a253fc97255278a0a10dc99754ff8c6e0022a7dd401001e41fc25290c50062516ca71d4fb01294bd6a00800f20fe1294862803128b60174a7192f525c953f627193d980ae52b297ac76727064f642de92f4a7b3220497684b529fa111c9ec54fda802003c83f84a5218a00c425984b508d6111c9f092b8a9c753a404b540191024bb4a71918f29fa491c2f79400a9fb003c83f94e3231e017425290c50846220497692e508524b4421592b929fa00c4a2d8fe51fc2183c402805709021224a568a9709ca45340c9809127461d9434b94fea9c72204976800f20fe4b9421494e2a8031294862800f20fe53f4018945b00ba5004a92d4e901215006007907f11024bb421592b908524b449728423094a4314018945b1fca3f843b38765275a1a5c10494ff2a4a549c54b84812742172c2ea9400aa4f122426f84030e96182c8a6831b25e553fe44092ed25de003c83f807f00f253faa92c00f20fe2204976842925a2108c9d154ffa4c6549487b4a978a0213f42b244a591024bb4a2d800f20fe1294211842908564b9496892b900a21234a6e8805080a179c2e5860b248e130c272800925e600d48a6918f0636064c08c8809952e0822252d27f001e41fc252805b21ee017c931805905aa50a2252c4a511024bb440492470bde53fc977861528b6003c83f8097290f5184a4344a5a5ca1294968800f20fe481c0cb9219231d202625292d11012534c87b4809a4fe003c83f805b29fe516c40494ef01292026007907f00b6013c44092ed25de1d94a30869710be20249319525858a127aa7fc4a525a2003c83f8037257200d4923860f25ca537621a841a894b12940178051009e013495c924729ba4532a73c193012d5376a2d800f20fe0184a6e946129fe025aa6ec88125da17b4a2d87a729ba4a7a252d2ef094a539a404d2ef11024bb430a945b055a099410f85e70c7d1296007907f25ca5494977800f20fe018444092ed0c2a481c40484a50942105c97280c528b63f7c7f19527229a067404b876727064eb4a8d92b9091a503ca138295010a0f5c92385890c1e102aa93d2ef11024bb430a800f20fe01849038809082e129425092e5018a516c7ef8fe32a4e54ac95c85ed26de546aa95c4472799546e2f6951aaa4f4bbc007907f00c222049768615240e202425284a1082e220497692f30bd64b940628fdf1fc6549c42d93832a364ae424684472a5313943a5552791024bb497985eb25de1854a2d863e90134b94007907f00c2516c404876f2a4e025c0d1929eaa4f003c83f9525806a00dc92392b92a47183c223841aaa43541c94f551f8c02112420d551d80aa4f3220dc0510835546e16c93e10ae212e423e88150fc1545618b9514aa33003c83f80950122066c0d0918f229a527ca2a92d1084e4ae2a8bc07d274d540630e8031020e5402a8ac5f90411544e18a8c7aaa231124324550f86020d52a86c2092a171f5c1b94a97952e0502a84c61d04594e669cc8204aa0f003c83f95058346481aa81c225253e463c1ab833b1901540616284ff812a13fc11654ff833a481aa7ec00f20fe53ee0869206a9ef0b5407f545ba8b64bbaa79c6290c91516e007907f29e64b44a7b800f20fe53ec923825324c601fca2d54fb8c52093c30192e5087a1922a7cc637049153ce007907f095243dca7994f7a5da098c94f54f5854a0e7aa79c00f20fe49fc43f926329e3095c94f54ef8216481aa75c00f20fe53a60cb9206a9cf12a487b54e580e202c2430c8610159538e90c92d0a9c31c1497954dd80820c5410454d180ce0cec372400f801e49faa65c505278d531e2de84b4a97b209441a54bb8c1a0882a54c043084a52a410440c98192216aa5cc301078e0d52a59c5cb274152be301821ea9534eb442d9442a8b74ea497253d98bda4ae29dac315245a1f5c1bb4b27891a4b9209ece45049208843c5821e814f183c110400f827a498c9ea92ef014e43dc0078b268873012c22580ae8073183c10f400f827a498c1358071001e431402294b3015d003e09e926304d64e0419b80710872453405390f7017200e4972843f265e02bc05984ef009601240c7817d2572491c8c783e703e6018c08c800f02e94d1e156821ea1c743148a6920703aa04249ec413da8b604f2775c049043504f609e8225253e3bac05981af231e0d5c19d8c269dd74a7c09e8439229a093c13b827125da491c30d878da45a17bc9da413d814e43dc0328439229a108c972929f027a4ae4020878d248e17ec128831504121e8434b8eeb016609dc976861b08421094116918f25a20b14004862f25dd3bae3c69247027a4ae42fd929f04a210e48a68041062a08243d094a7014e43dc03281af231e0cec0b9478d8872453409e92b900820f9c211929f014e43dc03281f5009209c4057945f00e6463c9688119067610940b992ed0f1a180c3a4821f01720ab4862413d88464b9494f82250872453405390f7027a491c40282710c1e12343ec93e9218a463c1ab81d7240e0cec08481c5149104f621c914d08464b9494f947125e60c6402580a721ee019401f85f904a208243d086971dd64bb413b8601027a106c8624eeba68e1084037918e964f12a496848818e0e4bd221cc43925a2)))) (q (q (ReplayFast.packedGroup 6 0x129406a822924c6188c007907f00be0ddc22047c58e9a1f14165476ba8c2217ca2144418d2e11023a4c2c1248e17bc97685f929c10b6e93f82db05e90b7603c87e285831294007907f05820b7421187e325a210a497686250c06192216ec2c1094a0b74968844d8c5e1f8c28c939085bb003c83f8749229a00cc25280d50452498c31182c1253e068497d82bf2986129406a822924c6188c007907f00be1d248a6803306ee4a7c0d080970eca4f7c20b84ef0d2e48e419b876727060b743b592ed0582062422692b90ee65382226c60300ae11323b9c4cd2881113622693d08e931294160800f20fe0354114926300be0ddc94f82dd023a1dcc3b295070e92025a3b9c11d094a035411492630c46003c83f805f06ee1a5c9ef9239082e0cdc277818c8ed7548425280d50452498c31182c1001e41fc02f8377253e0b743b5914d0066025c97d8765057e1a5c9ef9239082e0cdc277931d020a03523b5c2c106ee0354007907f2a62047497985eb24b21d2601b80312572431405e93ba8583003c83f80d500ea463ca7482c125c91abe01b925888c74e0c02f81f5006e17b43a482d927c2118c2b884ad0eba1f82160c4a501aa08a4931807925a2188c007907f00be0ddc16092ed085210f43d88441845a0afc080443d86ee003c83f9461012e00dc01892b92a46431216ec4a501aa08a4931918f001e41fc02f8377253e540c429819b0f62518404b80372572111c97242c1894a0354114926300f24b4403a918f00220ddc3018221061a53ac94f885306764f4a114c07705b903561bb80d4838f518442f81778c3618fa06ac2c1001e41fc87b805b04524ae401b9535012a1d9434b940124c6035419b83570dca48e40e340d581aa05da210d45d045905de94f82c1001e41fc87b805b04524ae401b9535012a1d94a5386972802498c8c788530676490c21092d10c264bb40bb929f2802498c8c7833b001e41fc0cd8ade81ab035494f82c1001e41fc87b805b04524ae401b9535012a1d94a5386972802498c21e918f10a60cec921842125a2184c9768177831e05dc22085c589de106206ac0d5023a0b04007907f21ee016c11492b9006e54d404a876527be50049318183030e01f427792d10c46105a21ec1ad01a90b0e19d8a5a858343dc007907f29de1294007907f04524ae421592ed0c4a109c9688423083213bca4f918f2802498c87b805b05821d94a539207032e05dc19d929e858308a495c800f20fe109c968842b25da527c8c7803721ee016ca92422981aa5004931800f20fe43dc02d8fdf1fc608a4862837728aa1394976843d248e00d416086af012a108c593874a858317bc01a861b00b61d9c3b293ad0d2e0214104849f0dca0bfc1d482c1058617063ed87b7054110f606a84e504524314593840a86ef5004931800f29e241fa114c22925da035402a8377279a4bcca0092630c36003c83f825b21ee016c25284e5295a172c2e6860f248e10f43d69405045910f6007907f00624eb4a8a929e86ef5004931800f20fe08a4976861b21ee096c21194ed0eca1a5c02d86e528c2217c94f940124c6186c007907f04b6035402a833b231e18fc08e85e70bde17ac92392f3065613ac111840b25fe059a114d45501a90816027821e838f186c968949f25d90356007907f21ee53bc93f914d038e03541e5800f20fe4a7c0d0940124c6095c01990f700b602443b5946123d2217c1149247040a4ae41bb830d06324bcc306821d04e64bb430d842b28cd081602b82050be908a63b591e9001e41fc0d0831506ed08161868376838f03548a6800f20fe4a7c0d0940124c6095c01990f700b60a5493f82f30d5e02443b393ad040a491c15690e281ab4b94a6a85c50b824534007907f253e0684a00926304ae00cc0fa90f700b63f7c7f1927f0452025c97d87670eca0afc16082c30ee64eb434b82f905ee1b9414a8339040a491c156820b218a02e408380d50e92071c0e2812d0fb62a243f483d2840b0c541024229a4fe4534a6a85e7001e41fc94f940124c6095c01990f7094a108ca7e92ed0c4a10f432487670eca09cc9d68697248e08a418a82bf273153f621185e70bda17bc2f592b9248e53f497954d5a29a003c83f929f034250049318257006643dc02d94d529de0242a6ad40124c65464976861b229a003c83f929f0342095c01990f700b61d94a30869710be10848c794d524b24b42a6ac4a50c5e01f4a6a863eaa334b9493f914d001e41fc94f940124c6095c01990f7087a1d9c3b293ad0d2e54dc15f8228887b003c83f805b29de5462114d40124c6003c83f825721ee016c11682290c460cec968918f087a545aa9bc2f905ee09cc14a93db248d54d635790f6a94b111ca5253d98c1e4f62357c00f29de41fa185c6af061504f63078057027954ce124878b1c8954c6029860d06560882a97c82d09ed53fe0288404a84710dca115401a80249faa7dc5eb0066538e0d092588817183c02b840aa8b700dc04b5401894a0b5c34a52f58aca048426052efa8c2217c007907f0852510a252d2ef25ea463c007907f29fe003c83f945b094a4314a00885f28c2538a977d2ef28b6500444092ed29f6491c2f7952d8c2a18faa71c03129c554aea4394ed8062016ca7654fba8024bbc44092ed0c2a516ca7d946110be54aca3392b8aa574bbc44092ed25ca) (q (ReplayFast.packedGroup 6 0x55345af81e72a6d553644a87bd111a4c349238bf10a86312c52f955311120e04a0f55258cc60ec4101952516be0f7caa688950f7a0a8caa9c0c501a24de4621554d8e4215b4a9bc74118915496331951987621fcc0669552a657498c61a82f1248731349238bf1180a150c625866307621a1492192ef0a664faa2a1d24717e2150c1d78b5f0752305c2c79263186a54649958c48aa331cfc83f532ba48e2fc42a183af16be0ea42c795192655150e9318c350e7a150aa90c60d0c121cba2a1c54324c630d42c5872b087a1b446138c1705fe31341df952128d23012a90d24717e20a1ca908c490a86058c328870f0b2e1a1439b889f2a9a1d3406281b72ab554862a19263186a058c2c5872b0ca2491c5f88c4d2a4a301492182870d1a10f428a86d1184e311c60b859b0dc2407ca9081b7113e2d7c9be9379018a5582a92d4691869150e9318c351886557c44f854318921cfc626843d0a2a309c623859b0dc251a4a90cc0524861a3439c45438a86163ca924543a48e2fc49318c350e7a15aca908c45189a1c3c21e8c27077e0f7c1e28c05050e55749c2872b0ca21ad43689537182e1edc3dd82ff0fb620940db854316be0f5c09484d2aa4354845af81d92a322b8aaafd24717e255749318c351022557c39f8c490ad6558e332954eaac30a1c150555fa48e2fc4332937d248e2fc4aae92632a6e30d2aaec0c501a6556e9b88b5eaa9b4df49318c35248e2fc4a9bc3df078a55341505263aa6e498aaacc6670aee1c8aaabc577109155563e687baaaa75114151555182521342aa7c45f08f955361438c04aa971cec83f55498776551e34195458b3a226aa9fc7212a7e2232a9dc51f1889491e923953b24c5550e41284d2aa831fa4a9fd30d283d54f611f943aaa7754dc923553986d24f8aa9bca5f03e214b4624541f8b3a507a923d24716be54dca908c48aa6f30d49ca8a5f189a30d41778c050d0a1d0408086952a6b03e487d552596be54860f38a5ea48f491c61a551983da297a95cd2b9114950de1d686bf0e3d491e9238ae314be07b46248c4d0e82406c9218c05248e2b8c342843d0a3e14546138c45286e311c2cd84b90dc21ce4419c83309f54a7e44d869d0a7a4a7c433550ba18a3112a83d40507c553c610583030659491e97f818f038653c4186814f265607542c1858f1896541c15682b1248e12dc19a870325cd541e1ed83e307161c0c9e854f183b2311460b950518961afca785505a9fa540e39e83e2a9fb1cf4a0254f1982e4bfc62181d9188a15c41d694fd112e53c440b812907ae160c6248c4d0b2e1692a78c57129e153f69238722a9e3224c41284d30972147462354ef86d20f3aa75d30d283d53a618083308aab155424d54e18c0e52b287bc2ff21ed53561e794c38ec61c82a4fc683113552664408476a1ef1afc87b54758cc211da87bc3ad21ee1c7aa2ec631048d5106129924a90531e7c414541f8d061cda989d3130e3550169b8858f05624e12a00c3b30af6194439053d1829e0cc29e6c20b27324ee639282b6a733082c197501b85de406a98ec6b506610d1e1138346a62f117c25652fd82aa0cc2979c07700594bbe342889aa5db027414152e5a5fa1cda968c8972573205c2d2489b91361cda94fc81108f949fe3169474a4c72b8c0f58a5ea48f1984621501f8e1e1b8417f901ea4870f0460252078c6610628c7c651057145b63468736a29b04c40e650f7a6ca0c82871c737103a12b2862c15b07ad41fe368872aa0a31b3c395501fa83e1ce280dc3c507c13f962c183d69fc71b8439a4fdf875215c4069813b03a1207e9af94ce8f931f2440f4b27902a1e6a419c833114922063f388968fc3183410e446988d215923a4c895102a11f2275c3c307b51296029821a889b08cc17044458c060872220c07d274510f61e183de86ef0ddc21e806b00d2406a21ec37720a2019c80f437780ba017c030916c85bf06aca1c42dd8092087a16dc44527710b06a8a83172a15074e0268167037a074c2b2400f9102003a154c11d035a0622114c075262d0356311822c801f08a4007907f0582491c06a805f0881035606a82db25a10356976800f20fe186421482dd005e00dc01980312572453486280d525da003c83f84290582491c42f952105bd035616092470c1e4bb4114837701aa12940078fe51fc25134979832b09d6088c20582ad087a0a0403b82a8887b088c07380b485bf10f497242a9817a183c1f781f9005a047c0a3822305520e7c16f80fe85bb0b04923822905ba1106220926285bb4bb4007907f08520b743b2844d0d2e0ddc429929e889b03549768619001e41fc21482dd0eca4f7c20b84ef231e0ddc34b844d24c648e419b849f057e01d4a61818c889b0b0492382290883099493f42dd86ee003c83f9521012d0b06976837701aa03d4252867f001e41fc7ef8fe3006a0b6c968806108520b7403b92630582110404b42c18bde00d43b38765275a1a5c0428209093e0ea414382c08883035403a94eb231d0b7697682db25a20b74862800f20fe0ddc2148035253e1104a828006888317bc1bb92ee85bb0354a4c84a4800f025c003800085b70354252807908990b0630d805f093e1b9417f83bd0f8908a625280d504520b7421d92e484531d24007907f0582491c01a837704521e849ed8295094a0b6c06a4229a5a2) (ReplayFast.packedGroup 6 0x4e7c91b539b888e122c7f5c4e308053c8e7f586310c5a3c8a7f5cfeb0c6a3c72697c061082d2e460df81bd00a60582521c64d27ed1dbe12a8eda8893181cadb43fb9ea63cec22483fb0ede3ccc45c8dcb00963cbc2128b908edf0fec7a98f3b14861dbc6e54a4387f611247a98f3b0092110c76d825527363c123b7c25b1e0a18dc9de8f3687f73d4c79d84492b7e0fec0178e03000a0e643b784231486372c21584291e5e3cdc799805700aa122c15a8edb1caa100cad482090f4e518469795c58baa19da521c1bd0096011c7978e55084a3ccc75181c526d638bc08495c50146290aae2c1bd2b8a39dc0c88abaab8b06fc28281848edf1dbc5c8c12b1e6d1dbe7a98f3b089200bc7018dcb0ede57145c88f2aab8b571404a55bf8bda17bc79780571db53d2e30b863e9723518442f8767275a2e4479785ed1e6e18fc30a86191e8a57047994b9180ae015476d922d1ca91dbe030805f00ba3ccc7828e770c6e002479b43fb889200bc7a98f3b1c0600141cc85e70b96181c30486051e5e0ad47a5876f17223cec6e5842b1db60a0c1fd87a72a2a3caa1fdc1bd28c24ebc9f08f3707f60254030805d1e66002473b43fb87f6033c5b64b919e963b6c79781bd0aa20e542af80471caa13b419984cd06362e4466080cd151d1dbe76d8f2f1e9615441ca855f04c2372c0238e5509da0ccc266831b183511260e081bf089200b41f88f331e6e3d4c79d80052b763cbc212812b1b9617b4701803d2b7e130c16c87ff0ede22e40e094ed01fa38baadfcf371ea600140e081bf089256fc01648b984c63caa224c0051e6e56ec7978b7d1ea63cec701839903f20ad445c8423084a3cccae092371e8a112471748b99e7607e476d81fb1e0a09540de812b04fa25dc48a80cd117156fe79d95bb1e5e17b4701803d037e06f41f88f33084a3cac0958dcb04c649640c781a102c23952095c455025556ee30384472b6f122c20355a989ca138c72a831b1e95526e18b833d136d2df60df81c129351fe62548e2e889312a49d08f328257150c751400588920014797805700963b6c6e5812b03e70974795412b87320ae42248f411c060014797805700aa3954025802f1ea63cdc79d8edb040e1e9ca30829903e6372c0de84472b5234bc79983e900c210a43fc809516fa04ac06387509a5f002491b8d2eab533cec6e595a908523cccae0869b1e8956a676d82991b9606fc3fc8c71031e064cad481831ced3d4e3838f529a5f39dc71781072b7d1fe6add8206800b380c7a0844907320ae42b1855107ee17cc23a849d2b6e0a6476d80531caa01246e583f7005e06f42a8855f2b96571c9f087f90ffe1dd43b795cd043a18347a584ed099a34bc5db80cd02620012ae6c0531caa01246e5802f049e572400355c7884610ac21395c71e75572e0248dcb00a60e54ae5842b1e761c1419855cb80a639540248dcb005e4f843fc87ff0eea1dbcae580052b8b0434751400581260014ae280d6ab97014c72a80491b9657260ce8ea2ab6f15442b183f7093a380c7a08399057256daae3d3a71e6557160e28ea2ab87150c76055c188761f8aadfc05d03260242adec47508564f82addc7a728c2001a773cee3084e3b9aa50c05d03265282adbc47517e5265e281835492570704082444987320ae42b181bf0aa207047a08e0312563b6c14c84492b6e1272224cedb053206fc0e0899708ea3cdc79783ef005a07ec2e98f05080e112c2248dcb04fa094c4bb492b9c063d041cc82b90ac606fc0de8551038207e49dd802d093a3cbc23a89991256033446755b9837e070410f81f90ba200b24cbc1bf0382265c4cc802cab6f0fbc49d802cab6b521c04a483f8b0e20fa09ec63700fe04f2960c1f1258156ce06981ce964f15ac06981cf164e1b5aad8c56f229956be9b8804d2b0956b60f481ef144d56ae2cb870f036e15bc3ee55a9847609f2ad3c32b2afd1b5e2b5954e8d971b2c36b85e4ab4b022408a55a3850e03e498d55a18b26165c6bf559f8ade079cac9531b87821a3498d559d8b2a566e2b781e72b33564cacbd37f0b551e063c0884cab2b182ca8e94ad054703940ee429f85460dec14f5593875e03340e755918b2e3102ac7ca5d2583079c5ae48c7924a079c46352a9896a1262837d2a920de109c960558d8b121cec828558b84720d5aac4c68524f9561e2c79384ab0b163c1eb55838dfa0d5a9b2c14f06690c969b28324ab03181433a85dd0db555fe3068222aafb163c99442e9847209e2172c2e9071a0b920ebc15103ad21262b592d1109155ee1198356aaf308cc20482e2aaef198caa455758b064ca2ab9c73b270955c69b8848f02c555be9808734aab71604aad556d850e222aab5c3c505e955a639e83dea6cf0f149b355678e820f7aab2c0770489550eaa18892a5cb1a0c972555f818a0a6aaaec14f03a91f26304821e85970b2c3e484aca63b04a498e555b8e7e4e12aaac5770e41554e14385c08d631ac42605243818a490aaa6c7db0f6e0a72a9bc3a905fe0d7c101831d2aaa0a8aa92c6090439542e9b2831ea4c711f429e85a4a48704a40ea4543a4c630d42a183db078a490a995c88d261a491e1df941e8a8731342a18c4b26562f749238bf10cc60ec49318c3514be0bd41e29525182e54dc39087f30ace15cca858b5eaa6f498c61a924726560bd41e28a5f07be))) (q (ReplayFast.packedGroup 6 0x3a2e03783fb008a093c0d78459016138760de894f122607a44b24de19c3a093c6f0862b08b24ec26f0ce9f1d52093c1288de09cc73bcc1288f149c7f38fc12f82591dad38fe76f82551e1138761278ea91d7a097c6f0ce9b10963a8a550c94f03ca244a546c1bd25822a824c6c48f2819246e15995b89097012401d4809a82228a23b7c5fd29e51dae0de941b14511da60df81c12b6d0b0e79d876f1e09035e316869280770abc3e440059f6a001448d82c31f46018401d8f8901ae3bd4021800508463ed40de84531f8e09843b48097012a1dac4258ec08ed714a4002476981ae3bd40028fb508a63f1c13082c31f4600ec7c485fb08461daa161c00508763ed206bc0051f6a2024161803b1f1200147da84531f8e17b421180491bc2186406b946110be3d9c131863e81af00147da84531f8e035c16180491bc2018401784230ed2025206bc2c300923784008804f1c3a041c06b42c3800a3ed416184531f8d0b0e0028fb50586246e22a8de0858700147da82c3101310ec7d142c385861da61318f668587186401d8f890bda001421182c32a56186471f806100763e2401b800508461da43b2960301291da6030869726d6040403b82bf045a3c62228c2bf0ed10b0eaf88e1c807700142238fb4800b3ed4002801100763e24ae1891b1e320b0c71f807900da01d47d18de11d1610a47e3951f0c025154a3e8e1d295a398c7ed84510062130c08c81931dea094c2fc831b10110b0e48d8f192b8600ec7c4800500b200447da82c31d1601bc03e8de11f4610a47e3951f28aa51f470e8031020e3f84228d4550c02547c1ca95ef07320e5413982b9066217d2161c45102d6246c78c838f072a3d9c1a882c288a300ec7c48fb508a238740848ec09237570c01d8f89000a01fc0388fa31bc210a47e386010c5619241368f408ed31a5c116403bab8600140088021007637842158427006e3f1c7d195f500fa3c6474587691dea094c3828f671fb6066c19d82c08ed318a47a080b98c0609cc324403b87ee00140088fb50ac61544036807100e601bc71f8fa3084a3f1c01d95f32bf500ee7458f19073206f41c7839503823bd401d8e1d01d23d9c1a882b704a20cec13b8bd880773b040df81bd072a00ec73181b102c2057c273832e807704240de81c5148100160de8395000a3f1c9d48e1d00763e2405c936b1c7e570c2158de1008e01247318ef51d823d9c19681c502120c5452340b9a6d600ec7c493a91c3a00147e38399037e0704ae1842508563e8c6f083f10fc600b4aec82bb1c7e07ec78c8399037a0e3c7eb82eb058a22f448d80cd131900ee05c8de100763d9c056818f038206fc1f7802d03f63c640028fc728e252dc9c48fdb1cc61fdc74540b98172035e9b58e3e817307040df83ef007600b40fd8f19275238740028fc707320e3c07a8107267a10a47d187e31fae0bac16288bc80774ea470e81c1037e4eec77a803b000a3f1c02580551bc2398c1308a8d08d64dac71f80b9020e016c760819d038a024406b87750ed11e8e3d1922c951b0154731804b1bc20e649d481c1037e4eec15d8ef51c3a06f41ca936b1c7e041c7f5860b1fb60ccc18d8a4714e6034c5464feb838206fc9dd8ef50096378402a8e63275238747da81bd072a3fac7ed833306363b0408681c5148d4ea60028fc71f6a11447c493a9008a378421595c2a75300147e38fb527523e8c3f18fd70c2a0fc42288f890bda06fc0de81c116fa03a4afa802d246e0a5478c81f91c7e3bd403282c500860954ad453a9800a3f1c9d495c288a3014422853a99f6a10a42128de11f120114228c48d281900167da93a908a23e8c6f096012a223ed42288de127523e8c70e800504da3c649b58e3f2bae041c52f55119f6a11446f093a91f460704aff8f890c0254443128fd7095203f471f55f7809a03a2aebcfb5000a38fcaeb8de12bee57f4059852d096d575e0358e1d037e0704aeb8427020e3e24a2a93bb1fc1580e0868ec09fc33bd41298e631ece068404887670eca4eb434b951501323f6c37c8fe0ac03547c7c495ff884e570aafec563073206fc1c78551038212749dd86012a220aec312862b05d60bd2228c5630aa257dcafc84512bf7127425855f9808a02baafbc399037a070413a827707f60adc02280e8abeb06fc0e081fb00fe00b2ad4d5a927b557ce02795f1837a07047a082ad01d157be1988220abb306fc0e095d88a5714ac28b8418abcf2df49d04aa1837a579c0de8aa0abdb15ec1d98720abd73cec2148f32a9f301fca7c55e98f7a1fb2af3ca4103d2299aa31c1bf037a518aa47c62f291d11be23787deabcb3a8c1fd8e03021a04246e5806d1c5d563e29684b49543563c55055b78ba2174c0164e2b9df212a4715444b8c0e012c22595b6abc706c422a80b087c31cf41f055e18ba2177c33b55b9809256e2aefc62b276157763778354abb706fc0e083ef009600b2495c399071e24aaaecc1f9009200b2aebc1bf038237f49dd95caabab1b1c35955d3856a19e27f5c4471fd5574623f92f8ab9f3d6c2138f5692570b8c49555cd8bfa154432485d50e0a1c1c3958672ab9700c401b8e0aab8f0e5413484452b721b440298330ab534c841164dfd806a00c46fe55a78846109c3f18f9ea7ef014cad353bd89de34ba9cfc6250d1d37b63838dec820b0e641c781c1020a) (q (ReplayFast.packedGroup 6 0x1dc03a80050c9a13fc228801102de129c316939c82df001432680f503e600c404a87670eca1a5c9ef816f1ce6127c15f80d71d2a026473d416f8c32105c2cc83e9000a193433f81f3036a215427986ab093e48e415f816f01ae36bc23195bb1f251aae33f80051e464e72228cf9f1c2e3c5474380310c46215c04a8fd10eca114406b44ff800a19341fd84a300ea01dc30e81f30d5613fc3b78f9f1e2a3a1c42b80d71fa11dbe30e86ab07f6016400895e503e61dbc3d89461012a0004ae580310066063ca318df48edf07cc30e84a30d5613fc002864d07f601d403b80d70ede3c3c740946d1f551dbe1fd84a300ea01dc02c95e503e6129c01880950eca4f7c73b88551e9d13fe1fd807500ee016415f84ff1f3e3c3c3b7849e89ff0fec02c95e51172385c78a80310c4613fa45cc3fb00b21dbc24f8f048edf0fec02c95e50f62518404a800100621dba355cfb108523e6a253ce171bf237fc710842910ad128e30e8f3307f6016400895e503e63cec2148dd500f6128c01880950eca51849ef885f1c5e0fec03d80050952129c747864d2091129e02c801f10aa129c45c82251e4607cc0028f811f723f0432686ab29b23ef245cc2251e46004400295bb273a3e32253c1f32669128e30c842903e600140da8d9f1be222e43b3876527064f7c20b84a3094e384cadd95cb2a36382a6eac3fb002200146ea95cb006256ec7094dd59c5e10a41fd80592bca07cc04a87650d2e0e3c1cc82e1000a12a47a28f050c9a035c7a780991e55370e2f693e08c3b3cdc1fd807f1b860e3c03c839905c200440f98005291e112430e8f04889310d4224461d9e8a37f41fd80592bca18743d89461012a373e79d842b1e5d187630e822d1b8f0b147174dc3871e0fec03c839900fe0b8402c81f3000a3cdca4782c31e8a3cbc7828e2f1e76380c2159500858710d416148b9800253b43b74559a71e1c82161c48b100907ce002855903e622e41618dca917322e479d41f39b8e189c9ce8f450586093c0f987691b960fec6e1807f1e6601dc3fc4dc79b8e0b0c12781f30ed2372c1fd807b1b85371e6e382c31b9618ac6e14dc7849e17f40f9876907f6004411080210586372c0fc8399071e0e542af83551b8601dc12382e70c9a179436486b29b873c1412b8f2a8ed3013c3b441f38586372c0f98eda9b73014c01d4db180ae00ea2acc559000922f6158848f01dd212e4258dcf117a37722acc2c3049e0e546dc860900760abc029821d06621c142ac8a45948a36c46ee45598ac615642a88db9049e00ec02b804f092e00441618dc31bb23d7c1318fb09b870abcae386789b7315641618dd90ab23d7c2ac825d07f9246e48d8dc31b8e09446e74db580aa518a3fec7fd29911dbe6fd81971bf1156616185591b7e1564127876f0c1200ec1578053043a0e54198870515433aa41318ebc948b29146da476f8ab2093c3b784532bbe246e48d825d04ae3b5a48dcf0904a63b7a3b7ce9b04c23af22acc2c3049e1dbc229891b0ab2004401d884b909637922accdb912361dbc21d8453049e37849a78dd50ab209845504de59ec6098476f484b84c6212a6eac38f072a182401d82af00a608746ea82fa9b73246c3b78453049e36e401d82af00a60bec2298db90c12093c10e838f072a3756198870307bd36e66dc8f1504a63bca6dcc25b04c23b5a6dacf6304b63c2248dc76f08a60b0c6ee891b1b63371c12c8dce92371dbc161824f037e06f448d801100ee26346da8db1021229040e28db90a5e522248dc43b1baa37849a78db5095237923b7c91b1c12150c127876f058618f46ee4e0992364edc2a1863d0a86093c3b78399071e3e14a3b8f1504a63bcc01d82af00220bd4ad3936b05d5246e2a1891b1c124edcae74e098a86246c1618dce9237093c1c7891b055e0beca6383de948b098c12b8f1492370b0c12788bd1096577cae6848b1236094412e8dc692373b9c6e148bd84be098c6e1484b9bba097477942c3849e0b0c4258e09148a577c45e891b1c3b563c0594e09917a093c161884b1c7e398c70487071e4d382612782c3109622f471f8e6304a21c1c7804a45858622f4127884b148937860e094f6954338ec7cf84a91f9515662b185590aa2157c7159232948b115422c891b87fa097c7d848bd8586378412788bd148a246c5508542923701c40fd95db071e0e5448d9381271614144cb4aa188864f547b58f5b1c120b545504e0980e24f547b581c101f62a862548e32948b17f4315864908ae3d7a45ec1c1117a4c3c71948bf835602aa45ec24f0586212c71f8f631e1237841cc81bf037a0e3c0e080f5154201bc76082b11c12042470e82eb1ed60b1445f8a45117a071401680471cad38762fe8e1c9d8317f41cc838f05ea0bec175942f07bd387622c886e9543378473d8395071e0d4407a82c3037a070455081091c12011415880e895430b0c127884b1c7e3d8c7848399071e296c113834314ae3dc4175862727390b0e79582c3072a0e3c70e807106a200441ed8aa12bca3a2e4c68f36954329741b18a5a92373d8c7ad84251ead1da630482b3043d0b0e1fd80450ed22df4127891b037e0704550802d03f60b0c22c8648954337841c783db116e06f45504e1d9bc20e3c1ed824f037e070403783fb008a246c74582c303f600b40d7806f037e061405885131c39) (ReplayFast.packedGroup 6 0x162c2c39346a73732cc0668d9f0392340c09486d91c771cbc19a86511c754e2e3898d9aa6b7054c1965347874a0ccc2fe8d9f19b545b62ce916ca67b3b549a65335844e30ba997cbf91ce62d9a996c291073d1d9675188a682870fe423d413f87160e4c3b240038286000c09f53278a96156c24e531d84020cd2987c1ff1e754bce7688ed50f154bbe062872126ba1aaa92ed3110e8e15ec355935b0e4115562a485549f034c443a3857b1baa223c35591250e420e4c09480c50d6a3e02912cc69074e4c128a6c717051e0e7a10bc2170da60cba1a0c341058d439603680aea18b22245fc4feb8cc60a1c14e4fe3896a46f27f0c0e727e93e063288f809fb7557c0ee4fbd8af60ecc7de81cc9faf08540a983349d8349748c5833b25312206aab88811d813f460ab82a29f974394ab292489f8f09ec03882829f83089c8d34fbda6ba44927dcc7bd0f353ed60808f1521a53ec60a4815700593eae0678f329f471e5c1e94ec18aee199c7604f9f804e03f27cdc3b918193e4e97f8b669f1b1a1c6064f89844a4f127c2c331065e2e441cf44ad81f212b27c0d32706693dc690692030d364822797c39307323cba050c235014209fa7b3c393065d3d8e2e985d107260a44198832f00a6051c0164f5f8ae61c82359c3050d651ff63fe80409eb700cc7abc1a104c649627a9c32f0662014c10f4f4f876e0f4a4d0c99f134217927a2c66319b53d0635a86d50e3e44942b98bc29e770c0c0164f37a65a4d3418285e49e672054aa74f2787ae3c9c9c34f2fa69a52141cf4f2b809e52ba72ac3b91ca93c9e02680ec9e471e5c1ea4e55876e33ca199cbc30bfa361a0a0ce550665003600681409e3304048688f1581f23032787c58d23fa123c9c34f09891e12ca782c66124113c062c69387091e46f277ac07104893bce25991fc9dcf15cc33187209dc7056c0ee4edfa6223b5e1d38e7a9d830344aa74e2f8cce38ba751c7f107a13a56343869c9d1f039c15c4e8b85da471a743c04f268d3a060ad80e703b939ee33095549cef15ecac94e738fe615ec9ae95929cc70dbc1ea42418bca38cc12083529caf198c9044e5587260aea71fc2bd05760a2c17c4e3b84020a7a719c6eb0dda1792717c0d1054138ae10582829c430344ad24e1787824bba3b6c70f0ed92c9e1d78b269c2717eca544dd98daa37626d3c60b1b4d383e1e0916c8bf317ac7a544638bf2118a174c09d05d1382e0f195b09c131674ad1471183e256b2354c3ab2299001e0188006823706e408d42898e221aa20fbc1f705111fde0ca87f69c070ebc6f24daf877e36ba355c3b30d552a362d18a8c9bff09b4aef40d580d603523b9c573286d0106020877285bf01bc16f4dfd876255626fcc5892189215602a9422907b01f4a93406980d22152253c1bd10790ca630484a6823f0ca408f403980ae00e26fac58f0e5537c603f932e8beb015c2fa4ded8ad616aa6f2c5792b6537862cb949e9bbb4e1cad780ec9bb30c04a154dd5876615ec3a39311039a4c748924dcf8ae604cc1d981cc9b97055436c83309b8f08cca1d4daf8b363f8a6d3c4030b1a56526cfc5752b2517f62bc85fc948f165c2d4476586061d924c6c59326110d0698687370e6614fc1a087da92570d8c1ea48b983de16b23fcc5a90f261cd2226c3c708991f561dd92ee8a8f117c2b885468f4f1b44394476f8726082c15b476585c60b9c05e92f28d5715ec0e7424d80aa0934a70461d8ce2058a2fec0cf039d13fe038922489e70124138803a894f013c1598222861700d42f79258823f047c185449f80be127a251c62f0d1d118e18d820888a30b141758c008897181c9cd43fb867608ba0b7c48b0ce504ae2fd816e80031144000807308860fecaf3410584f602ba000c0011b963cdc082800508963ccc7978425025504160828f3a87f7004402283fa82df010c0b744518002372a082c105000211646e54105800a17f400081050c5619241378dec820b0014082824b8c9a4e7a082c0011b963ccc7a281051e663d1403687f8836b0084a01416fa7c24dd49ed40019ea60002082c92b0ff1035e06b8a310266291a06bc13b026a289a04ac7a1294e05d2000c005012a000421187d51b9d000679d8095010207cc00281bd0382035c1f88001005e00dc01a95f502de114407881050566092a082c60729b9000604a80050002004474540018002035c082800507320e3ca47936b05c1041600080d7012a02040f98399071e0b8c7828f371e8a06d4027827d087604146e38c76836b2634002400181ae000403f936b1c5e042c7514001812a035c1f895f5009a39540f980d707e257d404a804f00fe00140de80010ece4e0c9d681b508c657041fe8085052a03ba231c07f07e257d4027808107320e3c9b582e7050653e2000d5c90001114677182810ed1035e06b8094836b11ac6e1816e81af3ccc0308005037a070406b80051d1618646d380c503e606d40de8051009e56fc7978edb08a203bc14a80850f421e9c9ef93af082e4f8422f85992a351146002848f1e6d05be24784931f01035e0178037006a3cbc76d8493056603c204ac4a3012a0fec1cc838f00ee0b8c08040958c3a57ac25180050c9a0fec03a80770c3a0164af281f308a205bc7078f0f1d0200c404a87650d2e127ca3682bf01ae3eaa0b7c1f32bca0fec02c861d0946))))) (q (q (q (ReplayFast.packedGroup 6 0x2fe40668b668dd306dc3ce4247a35e40bc8d3825b239d05760d9851d031904fe6b986e90416091c389815d037a1e2c2c794850e5e19ac337877b26ca4e6409f89ef13aa3604483413f86060e2c0ff828b05da43d410582b5037a3f1c09f86251e6d35ce123815d290a1ba4105877b26ca4e64180858f0e5e19446b98e550ca2438c1ea87e90fda4c344348e95283e342a7e3c0dd05623f1c01650e3a1c60d94aa48d64a1c755245a84d81991e0d948db4d7399f2352c6c083bd0d0a5512182d405238d0576123815d290a1ecc9dd877b175e1ba49cc830127164e720aec24729e619bca4287b30dd235cc871828b04160bb415a939902ba0e2c182940f01d64cc49c950e39ae61ba4176828b04160ad4a4293bb04164e6419a8303288135ce1238d73074a52143d986e927320c0472a83d30fd61d1c8714d73848e53cc32894850f661dec374820b1ae615e40678dcb049204a419a54f3848e52149dd86e90e5e161c1059399066a3d9c18182bb288301340b053c9896e47f29d4c0f902214a7e14582ed056d48561e08685253d438e1d285fd18a5415e2ba94f8a09b4134913944120ad4136826825b04c248527c2c59d21c51ba6123877b279254449dd86e9048e1b443d9939c991f163c9b882b10e5d1ba67c293a90dd2323a7c2c6d105161c4c18083c7065e3e1415790d48dd32cdc3748c8f0e261e2c2a894f303e554469e4877b05f154062ba83a529f304cc0e654f7855a0cb2a79c65129db1b4439754a9896646f2a42c6d1048d4f460bd953ca7931dec8db93bb187a2bac1b78be2a7771dec99acd9318794cc6170802714854136822825520994bbe0999338a1eb0854a4250ed8bb2177c34750e9842a52a286cc6310d213e4ea2e91d28ef7091c39e877b048e0f7c1c58e818da21e9c157832e8ef7540c1234249819e072a123c249048e0f14a79476f876617f2374c3671a95091e9dd824729da3602359c3b3111d091e12483c3071a0e2c63382470ef61acc1059399056e18141f187010ede0a0c03893970baa3e4c33946b384920f0c3bd82471dea3a0225fc4bf0dd21b24359477b848e09241c5877b04164e64998827a8ef709241e18be3185e091c1f191b7234a0cf412c91c50df646fa123c24907860bcc1ec8be321b2091cab28ef50c561dea86cc249078630bc12482f317c60f648da82271819092612494f2a0d746d419e91d6a057109483542498f0e0922800c30106a10aae155839e9ffb22347fdd30d1b5d3f2e6e68f2d04c63cf2740c225048e55943158be31e2a3a027dac25f1c253a067fe8fcb04c643a23b7c20b07661dbc9cc832d0d6a04a4892935d111d1dbe2bd83b307261dbc9a0865125dd2df67968f0704ae3732124d3bb04920f6c61e4aa1808a02b220ec5891d010b7e7bc8fd504be3c0a152cf791faa098c6f74249a9ee4f4416f8fb517c60f7c1808217054a0d5431a86eb0df6092403881b5229a2a846df42a5860207ec03d93c9269e09240808ffb083a467410a82a5055e2df41cf8ec31d7e1a6c7624ffb8bb20c040bc9001233a085415682a5005a2df47fd500183560cb410a82ad054a57640168ffb873e1584061477b9e2a1dea7dad4f705be55945f182470c563bd47da8f151ff6098c86c477ba00243d413190ec85bf4f443bd902b07be0c041a986ef06a21bec37a94f906620b7c522502ba9ee2f8a3bdd4f70ef62f8c6178c0d266a469c74fc36715d51dee9e894f71d3d043e355877b021d3a7e1ef8be30a3a3034617902b044e3a7a815d02b185e089c8d3914f067e1bf48d9502ba056544416f950120520a941cf8dc104ae3a82a88c331065a1c04152839f1d423aac12c8ebea0570c0c0c6806f2056540699a91a6a0571c1c8d75029a052097412b9192a05340ac1289028a35f46bc12c8257206d46be8d78263205553e6180914d06a6085c37686f50d220cbc0fc82a51c660e7c51289b30d0a3b12193c327073d4f46a7b82f8883b107410a93d0a9ef0bcca79d3bb187953b667c86850e863e8aa6ec06f03113e061d98f80a953011415a54a780f64d3aa4fc0711c89523e0238334a9131944350548581c60ad2a31c16b266d3b8e2c48ee2a86f0f4c3f4942fa61a45b27a7c301042e1e2c38a8f4ea81b0edc1b283d0a8070e9498253d1808e0cb29d4d3a906de0d9464353a9965a0d8c57e538b95a20d945d15347874e1c7a6c9d42f1b2548965fc8d9f18b5364e6c99305074a2d9a7ebc59b1c1d3e8e34a920c9e9f0c043c583c70e2e090271dc6d51b2f055419a4d93a776364cabe8ce507461b445e780cd1b2e1fac71d8d6506020cc419793a904021e6c3de829b07020f4a71dc6d119ca2f3c6cb87eb07463d3a6e5cf330f35365e06683a30e8e4df49a393a91c75364e9dd86d11b26053c2c782b3a6ca0774159872e9b27365c9dd86d10f66364c7eb922527162f3c0678dcb1aca1e2ca068dfa9b971b443d98d93074a17f43a387eb1e9d365e91294030602319c3688dcb27a20cc40948bcf1a16365c1d283b90aea3e8c0e65403a80650be0a795852775500e72a93bb0da22f3c685940319ca0a1c06683a507a6221c3f5856726fa1cbca11c6510541500e5e783a50da21ecc9db8d92a7b71b4c1088334a777489463353b79f4617f29d8c20f06594ea60948155039a07242ba80cd19b94e7625991cca68f) (ReplayFast.packedGroup 6 0x1de492e8be2a54319449c2525d878a4dda3bcc77917f1463e33686cd0e4d438e2c581630e5619a4336949c8a6731a42998c3c8ef31de45b3504f8c5217923bccf15019a3e343bc453387720f4c3f487eb261a1d1c7078533039d3796ab08fb91bc90e263e6838899e7413c67983bf1a15407e84d910f1ddf013477749a187662682800c3071b8d2f3e9828bce9f570ef4342859b203d3c6611282c68693198caa34137877e1b841a48dae825b04b409b87549b271f9444c871c99a73eac44a4a258c060882166c68525410b261668381059127be142918f0e4126863a39311111e0c64892477b896a0ff2376c31b2249158e1d5857502760732169c3b707a10a6e1d9925c84331dbc9ae8e7a814f015c0534205804a005c075413f827e0864102829b0ef60f1c1808713037a3f449a6856304660b4c1a986d1065e084437586ed1c6626844f791eb1449158e09f8219040a163c3bd83010da25102102c29b0ef60f1c180820504660d4c37e82191b26162c83f42d385e213aa102c13f05360864389877b06020f1c10282d305f6426466d86d10b165102169ccd3027e0a6c10c87130ef60c041e3820509d60f7c6c9858b28821b6439282d3037e158c24e803927f20cb2169c3010b16510436c8713078e4d347e882d306a64004a1580150022509437881849b27086414d877b078e04fc3898301040a438a669c13f05360864389877b06020f1c1028f1926ce371c9ad8d9302f605e44f789eb19a600b46fd932c9e3304fc14d82190e261dec18083c7040a55a409f82fb1b26334c84c4205a66a03a478c81c104094cd6027804d0659438e09f8cdb0966427a3bdc2190da24e74871813f043254fc9b8877b2135334e66980cd175d438e10c858b0e5e1944a8f933521c554fe6179555043254fc2c786d10e5e4e7424793352a8a4732aaad51f18794e76a8f9335187a30bc9ce954586ca2baaa9fc219027e03bc2c5951f266a1b443978651091e4734871d0e3187954ae0999004aa4f19fc44d5335a66a547e10c829b2a370f14ab44205a65a0812a88c3bb283d53e61d1829ca9e717bc104548d87460a82a42c01102c151063df872ea8574f3c829542580321b2c1988053065d0816afb8204a81f006c00880eca7770cbc1088676a737009c00c80e89e333c6407481c1073d4d6e107935aa7171b642c3872e9e6f011427f47798ef204422adc585093a156c2764e958ca2551a10ccc6718d24e6c14d83c71d2a04fc61e83a70e863b54768830124962fe43f586631fa24df49048219110d3a569cd829b078e0f7c27582f1060204fc74a81bd1fa24e2c79b93bb0dfa0d4a9ddc1bd05a6198c76153b1829e0814aae539b827e3a546fc8c2f17f231a462d83bf0762198c2b9953ea72701ec175538b84321efa9aac3bf2a8d4c1e31e86a0913b05b463047798ef2227440d93068433181433a415782ae086419a47658eca1cda997c3b10cc62224862d4450e39414e1968d4b043d3fae30486748da71b8439c46c986021b4c36482409fa31c5ca464f898baa19d278cc393052203a402693b099b73c645c080cf19b53c6606694249dc716347e84d9f8e8e564a14dc13f0536367a2a2c3a307a50a6e14d873d0a89395606886650ae24852702c6d92855282e33186851fb1281e35a812926711cce5038a0b005908166a5820506590a6e2a2829b027e1d0c5fc8c0d18ce38141e18dd918d20ec41438c5b0cc61a142b98733111a1c82702cc2f18d20ec46e5c70d050e1a141a0932e8ebf555ca22875e8a8b04fc2a28d9f85ee3c626a5c32d0c1a0cc2681c07d03110b2e1e080f90d1a167422f82ca99f30ec41508723a88a1c8a2a2c29b0a8a1b446fa4cb382525612443c32f073e0804142829c8a8b319c09f829b17f215141d88c0d050e31a4331868519661ccc3db888d218a221c390473393aa1c3498687c306821ccc1638c2f0dba3e22659c685050e0ec4386838b07860cbc617820106821edc7f54887818a15cc7718c5a8a8b04fc5fc8c0d18ce31a41d886630d0a4d542a247bf865e18247a94783818a4de23afc0d10cce0a7a2a2c6b50e4615cc36a8c5a8a7309ec1418071272d0a6e14d8b6686670a842e087bf0a8a1f9c23e429b9d2a414c09f81b7066632cc17b8f37075e0334143829b1caa0bf4443872f0ca20a843df87bd0ebe564c29c8d4b07721e0a443c287019a0ebc0db85670b16221c0778e051a9532ce1998e95027e33e465983a5019a0bdc84c80ef0b16340c68587eb24950cce74a873d066534062bc80cf24290cce09f8d011d2a414c41f87290e5619442c5833317f1340674a873d1a01340e09f8cb3075e1d1c9be939a9a0304fc65980cd1d2a414c41f87290e56340c32885670b16367c6e58d0086670ebc066828706664da67dc82a0a66318249b44e2f9c5e1c82997c66310ca1a721a0c3c10f860d02925c3bb07a50a6e1d787950f6e0724925829a9cab0ebc1978331040204a472a531d850e0a6a72ace550391492e094931c9a970bf418087db077a352a8d7c76307a543d604081a49c5f14cc39b4dfd876237f4a228e2ea0a71b4474a504f877a0f046b250438ca2058a199c3af1b3e0cca7e3c88d261a3f5a79bc13f17f13a5609f8d729cab3ee414d4d8184be492a6b9d32f18cd043e066810e93ab0f04634479da09e410c12f90528ef7)) (q (ReplayFast.packedGroup 6 0x290285ec251232942e62b6856b18a93cee0de934d1e760e7a858c3a7235e4d1a800cbdb03e2294a1b1cbd506c6300278ac959127a555c4b54e81aaae29a270dc3b9277e15145fd4347877a0d1a6c4c56d0ad615a46c44de58b46505451481ef14b933ce40b85ac99b7022c2174bc98b2613da0b3c01d0022059a3cbce030f2e15123dcd5610f72383a4e0c3bb18d126ce06986651bc922762a892a103e5218670793531cf51f1e97f94a88f8b05ec11f83568f7719f425281d48f6f307c5fc820317c50cce1998c2e8da716249c345c180da21822a5c2330812113229fc52f09690e2619d91608667227457542cb925e07944f542c78d7e04ec80a42a38026004407e41d3896642f2075c0eb18d107462ce80f9071103ae0e881d32b0e1944aa480eb1879074e0758e9f066503ae0e88333200210f4151901b19e6541c80d8c0d0d0a10f4617861d2ad20f8c1c582f31d022f8c60f822706be03ac0e982b1058e042416487c711461b4c28e8bc8858f42c4a2e90b883a74a74a2e925481d755a41c583e31d020bcc1c6901f2036187421e87130ca24e14394854b0a9215340759257048a3bd403d81b281d754c415d81d3009a03aa151c1d12a360ccc0e89001087a0a8cabe95870ca24dc40628cf307c630bc17a9585028a04a4ad78df52afe1ad429f8bf9058e0a1c4e289c12abe0b2c699453f83a20a8c6fa90012afa561c9b883e305ea56140a295af2afe18144d989b12abe509c33b864d0d063c5425990ee858f0ea417f870f0d0a0a1cab085c10f6e1eec29f930d0f861f3439c82c7067a0c82151c33303a24004a8d8e1b17f24c7c21e8c2f077e1c3c6068685050e170460f83df07c60e2c17a8bf9263e0a8c368872b065e14bc2c58211096e336c07786770c9a42fa2e0c28705fe0ea43e281090b81386e0db8b6685472fe40b187a719b603bc60f8e1b05454c7e328866502c6314a800c1d106660f8c1ef83c3078a3034a0d8c2f1bea561ca02958526e21ad43288bf90252031480086d1183d400617f83a92ac21eec57587cd2ab10a8e1d482ff0b81074663381d106660a8c74f92ff20020e9c1668c52a003074461e43498a5e150a151c1d1187a0eec1a48bf8829b16340a682a29e8305e48004e9f987a07945b34dcba63e36ba675d37d11110b3634190ce83a30ccc6e58c6707be0f0c1c583e305e6406c74f82cd03a24bfc7a08ceb029e53dcaae4f41983e314caae85770cc2031490a41d197c630346178227183e1a145b383b30af6568c7a0833102524cd444f88a30e8e1f1c0e881090591568e446930d266b36bc28e8c60859b406c1f182f307be0f0c5f18c0d185e0d7c11382cc9d3f30345f18c2f044e3a7c166c2cd28ba495a6e5cbf918ce0ec41ef83c3078a30bc6e58c0c866731a499a8333293a30f2199c43d0666475c617835f17c550be098942e9f830d7c7e055958fc2549433e85f5094a156aab5d56b07bd364e1d48297062e0c3c6c954d78fc254943944e9584064652690c3c307c10cce12783328a670e84190433398d20ccc2998d2107763a54ac34d2186660f2c09f94d71a860e9c69054d7a93a0cca115c1f529ae08aaac7c7e92acb4c34a8853e58c664f92aa2c4b907f2133a3c1c13526711d3614383a90e990e26346931686671e0c61e8533284237d492e901f087a0e246348cf3266a55141998c0caabf037caaf4333a66a1c3cac281452b5e4dc480f95870ca255941998c52aacb04fcac3832901be25844b2955fa1c600b4753c643013a08f413f438998d2303499a95450e1e33cc35a8bf918b62bac61783a9050e04d41b083211d4e0e22aacc36106415556009802302c9551617f8c2e86672fe462d83a9050e15c40688332a96b5614ad781649a17146425b4783987a5084633925d0a662fe4331843d19e630bc3c195471a151e0e99a82ff17f21c341d88663050e3b3ca5a87830b8152d633c92091e8b223c6c8866519c5223e3308f448ddb1bb444754378c1219ca07dc025003e03ea996c023003a03fa10cc3b3043114ce634853317c527be17f89ee8a6714cc09f8b67183e0eac9828c3ca0a304a418e4f9b86120d4a18fc2ff063d36361768233078e4d8a3b2c3bb0ec92f266c680cf1791342625a91fc93ab52d413c47798bb6178434740eb804603aa299c53313aa1de25c4c67f0e6127be1b0831c93ab0f1417683da8a672f8c5b3813f183e1de44f78c0d1712275461e83ab0a66033c1e98c530fd619c43a390d50ac6316a5c4c2f32a051b4e2cd86d293df31a44f78f9b17120e941e58d09027e33ac3a1924b20a2475a7cdc13f183e27bc7cd83a1286d27be634813f183e1de46069545187a2d9c17983ab036e27543878c67185e15ec17f932d0d560314aaa889f262227bc3a6555593aa45b2aa2cc3d2a7f0bcc27553b7874a4edaa8fc6cf0f6552761d09304a85f04d45e1542b875a39eaa12c0b5221d4e762b1935d0ee54dde1b583cd0d514cb6a1787949d472684751522583f207ec13d505193421faa80fc58720a12f3e2e58690826f05b409b4baf860e0d523bccbf90ef2407c09f8b9507522f3c5d7501fa6ee033499a901f075e31a41dd83d30fd61d1c2939224a03f407c1b58aeaa03f04fc996901ea6ef1de461e5335827e307a996c13115d5463e21184b49ae7162c8c74d21a60a34823bccd730e7a) (q (ReplayFast.packedGroup 6 0x201e2118267049e377c6de842528a6374c6dd837589ca4f621b9c24f0c261b9434b88590f5e47a42e5827304ce1c5c38988070faa0dd415f82ed0cea0dcc6a88ddf1bce1a6c6f143738c26099c12783731bbe3bc46f143738b96184c0cd92fb19de0dca403c61304ce093c7d08fa7100e51347d786f51f51201e6eb842b1f3a3df402b95bb0d363e921bac24f0c261b9434b88590f62201ca3087af23d2513c139826706ea1f526a8c267049e066c21483732c960c342fa4cef861a00bc11147d59b7a3a24214944d1d321bd4749437599de108c9ff859906ea33d434186fd1fdd0dd621183750d0e379c0cd852f165d0dd63468de71f9a066c77887d506e933be3898cef2cc6379c7e6819b085251bc1ba85431aa255bc6a956638d0a598c6a94cef99de598e37e8fd5085237ba4e7c2670502190c4e749fb9f2e109c6f749cf83f20e5c1c8835104ce0a0430186ff0e2e1c542ab855d2ca217941f8850b0e0a1c1c32389fb1e9a596c7d789cf084e39fc7ac8f9109ea21aa4e7cdd11b7a0cf427a89ceacb737ac7d684271f29532e19e83431cf93d366e48f11084e3c324ffcf0b1cfa3d7442b8f7293f7155c2ae83f10a160e5c1c88351139627ec4ff86e11ee63c943c7c33b1d2d099e13882670dfa3d52133d65b29963d34211827104ce093c1c887132cc61e3cb2c96671f5e59a62de83db0e85599e2128f309c933eb42128f948f1f155c2ae850b00920e5c30793d9080e51c426184e50662088c7f0878f1a2b3dcc7928e97174339ac3fb8ff08f1f0e5c198964d07220d446af8f0b1cfa3d7472c8f6f068613d408c878f1a2a04c45d04d5fac9a357c73a8f111ca63c8419f84f5063234526afc33d1abe3a4c7248e830bd60c6435194bf2471357ea3587af1076357c27a8fa90fee39726afc33d0e26514c6af8d150dce1ae473456658c1e2152b31c0731e9a108c1388049015a3a941c8807307b6153c21194b707ae598428b93c6acc342fc74f8a66acbf1d0c384565d82d22bac61e81e116cd596e7a6842300924e22b2ccf9d084a3e0aa65c27504e23cf27a6c27504e23cf47a6827104ce093ca6545098c66142437944418a0a1102b2bc5431d41532e34b8f071e5a51ac73c96571ea20cf491c8f350886532ab2bc6971e5a51ac73c869706b2141c0d78f3501aa48e415f83370d323d1c25494511c613d36138826704ea093c42c8f3d1e0e186ca268f4d0c7e17b4a388f30acab3f4cb29c6fd1fa9594638b871503f20fbc30785e4ac9f1c0c7cb564d8c32186c788564b9f423e1c2138ddeac9317b42f58f90ac8f01c40248267015d59163309602955b19943318aacac8717b42129442ac830c643fe563f83ca17f2b1ec6850ed958ee1d886632c05552e2c0954aa613205c98456398266078c359937f131940068008be2a7a74f4c91c5637899a344ab1ac25124a158ce03680acac6309cc795562f855a00e2049c031021a024a795c2ad1e55533622b94cca7ff188c9ff549f866e527ab16d197234e094c817562b8e8e58a642192f8aadf0eec2cd956f2495589e23a8299197d5896af295f887bb576c1ee52eb87fa4bac18b9298a90b0074a425623abb60f7ab10d5970395587e2b48593267213a42d3561d8e7637d2b0dc73f0e5505061058140a6f715ec2d2937b224904de17f8136a5fb0c0497e56198e7a4e12b0bc68325f2585634e8869108d584e23f85acac231cf480f560f8c521062aa1c7730d7e550ab06c3ab0399582e1e087f8ac13086c10e80110b963912b03c7f107a909262bc8248a16b42d48de430b84c20c2a0edc1bd03b545b61e0916c88c700fc2314e0b8756382ab02c03507f91e460358790a8a301d4a2846458c8619123c7c06b0f1d580e2b68558ac03244c0f188e4abff1414af355fd865e547419655fb87621c7aafbcc251b5e3102afac52f0a3a107a91dc1fb247557ce2cb859318c957c62718330abdf165c53555eb80f650e2985cdd50d560e4c98555e780fa107aaf2c01b002203a2aefc6370bc9495e92b8404abb70e2c19755d98b2e575e1dd93a4ab9f16b423f83d4ab9b008c00a80ecab9704840b055b383f256caae4c58f0e5d571e1dd876cab87078c45855bf8116069aadcd3d9055a1262adbc3a5039d56ce0fe82b6942f15b42b48a16a4970e9c92555b18c1219ea000c65100015566aac8a52955315ac2b48aa8a53b4a748f955ada39a47cc13190349d033a0452a4ddd8b1e4dc405e8ddcab5317fc301832eab4f1804a564d75976635d40678aa4ab470eec858556187860f1442e4bb78ade15ac2b48bb6a4af015c92b555f8b46506c51481e3148155660f38b528d971b2c39747f98b2e1fe2987ca5303da2b5a7d8d30f06620cbc0fc8fb0a9ef163424a545d83f207ec13f5335a66a2952917c1f9245d4cd65208e0314c14c7e0678b54a543182416e4bbd8ada15bc2b58bbca53b40d421591daa4a715b42b58aac978b15b42b78569178948be0fd8278a4371d1c70152178c0e100a66bc47519ad427e86b909f020e40d282ec07320970124057479d99922a54acd8b9a8e231c4482e904b04aa09843ce505d8e22098c12c879ca097411c12d92168e231c44825825104ba1e72825d25304a64172388d22f2436095c82541698b461c440b48a4b03c628d292bc05100aa05028d7c5d7098142fe9608a5d03d2) (ReplayFast.packedGroup 6 0x273c02f822f1c460cdc0c781a31d6e141468149cf823a014c38b8561073a155c2a781f91e223c941f88afb27ca14bc1088164855310ac2f68391072e1b7430b83530c7e216c42c93830d2e026c7888f2100fa010472985050551171621585ed006e093c38b87150e2618344e786170c7e216c42c885f27061a5ca30949127c2026c261846b0db6083c105832b0cf6394c78d81a10b8a025c700805b284e38b24e7c60d085617b438b85610e2a0e742ab854f0e2607e44e783f10bca4f94309863f10b6217c9c19461292221ac261832b0db5273e37c8fac90d73c94735805f0f230684711442190d6273c21487d5049e10843c88cff1e421c0c7944cffaca218b479286130bd65134351885b10e633fc9ec84471e2533fe26184e50d8a0c647294791881a594431d86390df23c842f58f13088e548c9ec8e0109ca00c4a718e528843273c435965104ce18ec14087d50122108431685070df25944309824f072e1e4419885f5055e0ab46f98df71c3e063c67f4e1f88521a1c97d4df7806200cc6fb4df39fd253ec7334cff885212a467f944d10b2217ca2894611c4e37cc0d0800699ff1a6c7ee4791885204740d684e527b2111c7dd8fbf095217ac71c80750f21108643589cf0852018420696510c26099c31d82810faa093c31c8cff1c3e3fc4210944c9c3f1c0c7fa4cff8852018444285e90bd62e8434a8fdd05da17d49fb830d1cca068444849cf90d6099c31d82810faa37244e787031bdd273e035965104ce093c6f485eb19fe4f6426184e51b760c644e78deb01321a8ca5f4cff888e376a4e7c62d139d21aeb2882670c760a044358dd713ff18bc4e7ce931bcd21ae3ea82670c760a0421ad651174210d47888fa500be17a434d8fa70c5a3eb4442842327b213942718e5d10c63ea221ad6510c1e0fbc38b8561073a155c2a781f927ca18bc21a8fed0d36003a21ad6510c5e10d47ec8f1f0bd2017c442842327b259942718e6710c63fa221ac3f70d363bb47db843527b259942718e6510c63f72210c8590d2e10823eac26710d60a047b287d50e263de47b085bd0e860bc434a486b84e63cb2403c68319fd1f567b6869b17423da2048c267049e1c541c8839706a2273c13980911ba23c2c7b28e7d0c361f547b9880710d63d64a3389ff06ee3d724ffc61b00be216442f869727be518491c841702da388a435d6510c5a3db402b82731eca3d8434d95bb1ed1201e21584291eb23d7431996508fab099c0488dd11e16017c73e89cf04e63d94127839728da1ec434b946110b21f544038423085610a47ac8f5d2cca17d4af893d8900f17e47b793f71cb200cca7347d5939e09cc0488f65049e099c6e882af1ed2201c21487d51eb9201e36e89ff0fab215c34d8f6c8b8b00c42f495bc86e711d49f04091939e09cc133824f06e61f544038f171d12017c310809b03361ec4a308e1f1f0e00dc04b84232c9622441868e8d012255fc1118fcf0b9617144354e8d8022014c73090ad28a5387e12782731e2e026c3d89461033602442fa830d112102461398f1700be093c15682ed1c3200c40488107020238f2403c9cf06e6201c5d08e1f0d363c6a70fcba10faa093c02f809b0f62518434d8e8d033622441868e1f1c463e2a70fcba1049e17d41568e1f006202440868ec29ddb3c4c7868f1105863c6a403c373139e1f541cb839106a2093c4034d5f80be2212403c6171742201c78d8e751e3e17a4776863f10b24f7c0348d5e9ddb10a46afc8571e21201e5d0861700be026434b8859100e3a447468ef10852215c7414ba18e2e1c4c5d0480780be026434b88590f62518430b819b11220c344038885012e001c77885e7005e088c15782ad1c3d201e0cd8891061a017c04c87b128c2388c2118429100e215c7c793d92cca138c73387f71fd1215e38b84a2900f1b742ab855d0a163df49ec84c309ca138c6af47d584e6099c1278ddf1b9236f430d87d51d26379c3178dd710ae13d44034e938e2e1c4c34d8de317430abc7f547d5849e51b434b885904ce1c5c38a81f92ca2374cb218dd707e217943048de30d361a3c6f34373939e09cc1cb839106a2099c127871506e61f541bb8dea8fab1c543ea8f2506ef18cc1bb47d580be33bc30986331fa63a5ca35819b0f621a5ca3088591c463e543ea842327b213942718ba09c4710aca2d4cef80be0fc438b871503f259442f285e719de388c1bb83fb1d2d388e38a8e2299df1c546778e2386ee3f4a677c71508563e541bbc5030de50dce4e78273072e0e441a88267049e1c541b9965106ee596c7a6964b0de659342778cef1aa310a42158f7c99df099c4038dd686ef0ddc7118cef1bbe3724a2b8dd299df388c6a88cee9c471c547448e971d0639fcb2686f309de105c6a9ceed2c85354619d819b1aa2214ca358fa09aa31c543d787b1289e5184a37809709de00dc3798f9499df3c5c73a8f111e1a066c357c5ed0d5d0dce1338377139e09cc127861306e63c5c6e48e751e223c942148cef28c2217ca2686f91e4133be0cd8429000e025c70080371e1a548c78943738c26099c1bb89cf04e6093c1b9862d1fa637ac74b8fad085251ac0cd87b10d2e518442c87d5800e025ca268e2300663fc415693f71cd50dce309826706ee273c139839707220d44127863906e60cec7418e910faa216434b868701a9)))) (q (q (ReplayFast.packedGroup 6 0x8c61c883971eba07d612c817386760d445ec40918062063c186806f00e2024421281f5058608c41cb81731cfd0b0e1cb8f0d02e706c40b94231867609649e941f5872e06c47ac8173a8e20cc2048c03100da01bc0388059001602440b78f171d1207d415f8f650c460cec11887af289e05cc0d88e6083eb3a2478b83910aae1c5c1cb855d03ea1a44316835b1fa6142c7b284f5067a30b20face3d09523f320b7c03100e201b4211800707360e44301886f05d612d4ab382f8812300c403680911e7a18947a384a91c61024601880210e2e1c540fc85e50c063cf2018c0070846412a005c423000e002c82e84e080170ddc05b8423000e02447c3880527b200c46d8800d1f92002c2f884e31f9d00c605b8f3c801b001c2b0854f1b6258bc24d400b812202dc1bb8f870c1e108c20d8e19006259443178fcd05863f243258007007207e41338f1703ea155c1f8854f0e2e15841ce93e51fa64f64261880508d6184c053830d052a59942718e611f9e1a8c362887110f6002c427878901160032005c87110ea213c3ba800b01b102461bb8423012218f40b7443580fe57020b7c3f1081a001c38b8561073a155c2a781f909f6183c053965127b2099c9f2830d0c5e130c284816f1f763fb42718fe90d461b14438869728da4864748416f83f2183c133840d000e1a6c0b78db1086a3da2284ceed0d363c7a27dc8571f1e1a6c7c58ba11e6102461bb840d08460244b2796488123001c05393d90daa0242270c3771ba6108c6ed96510c5e379c00380390c1e02dc6ef839b0586106c74982b886ef0ddc21581f909c2108c27d87150e2e0fc42f2862f1bce3a4c6e644fb800e4172270c3770856108c30686090b9617b41f38391072e48dca59805900fa01fc0398dbd1b92378c6f48db70c36215c6f3864b058a13846f58351069d13860fa86a3068617243d58230897704245304377800e02dc1bb8ddf0846417205bc1f90c0602da1bbcfb3084648647b2800707220e5c744819b01263c5c1a8825706760d3c7e986211d1a095c389800719122bd44488527061a320ca5d86bf1f9d0d3e38a837681274e044cb8df0800f001c049834f04ca3cd2210c05d0336388a1a7c1f9000e099c304863704ca09a479e8f430e2e1a6c3478f46867310ec2a18ebe86573f3c7c38fd31cc21a8cb2042678e2e1c541f895de8127099c049800704ca3732154c5070551084e9ec84e52be1024e049800704ca09a479e41bb8e2e4122049c00704ca093c30c84290376183c0498ef102df1c5c3898f4302de3ce2049c213000e06ec214806104ca217ca308f392a463a9470381a30125084e00382651e5906ee00382651e5a084c2148619049e1c2c19c8037065636ac35781a103750cae2f68037049e0d3c1959259006e10a430c870b034236840ddd64310b621649c193df0376370c69785710972134c22f859929790d3e30687150e261b6c261964326da06ea19cc00704ca3cc2154c7150c6a0d3c37942898df23e52109c00704ca3cc412780070852018413294d910be51847118f2d000e09940d18ea48083109402041bb8bda10aca48411b88563e0a048c5e90bd63f747df82c31f51015e9b68176800f099c1c8839701221f54003811b03760a0478b965306a63f4c1448fa10426015c19c82d90552398219cc71305e610dc9ec84e30a3e597a109c3f12ca63f4c19e87170ac21c542a781f91f0e084c10682af055a0bb42f28fc9093a3864317847519e23f343428d58842701f47e987150e260b64730886305523f3c00a820f04261b6c293851103110b6608e8505035a340a154c1a110c622447e7830d2afd0a2612787d5000e06ec78b811b04ce594c7e9809b0f62518402f840d05123e1cb25803705510a260dd800702361f5413382811e2e594c20696510c720a24176869485133f4c2fa830d05122242154c0970513068c75f41bb8c8607e430180b704e6046c3ea87170e2a59442f281bb045f1c1c7d741bb87220e5c0dd84270dfe0d4c7a8864713960cf43838f2883771c1c7cb411b800e099c6ef81038e0e37ba05bc7170e2a0fc482740078faa0244133863b050210840038dc91ba602dc6eb850500fa099c4ff9390816f099c12796430bda109403588851bd60f9c30d81f51b3a05ac385885b10b2217c9c1869727be08b43728417057e0cdc19c84ef0b321a646f384a909421a246db885100ea50a427084bb1b6602dc01e875105b24f842b88547106a046c0208288800f1084133863b05021f54048816b049e1c2c08183e90c3201842148007006e17b4b21925910b6216442f81a327061a5c9ef949127c2105c2b884b908be16640dc88350eb613ec04d8ea0837306e40dd8da503ea1d42003c4290c323c341548f95045e10a4030861910b2217c34b93df28c208b43728417057e0cdc27786991f1e12a471a80752852383475881a3000d0aa604d93f10551040e210809102063df490c8f828553186c117cef117423e2a081c7d50122093c2f6842b0b8a0aa4117938310b618fc0bb964d02063c92117c24f01221f542e282a9085617b4a4884c3045e518442f863f02ee171c79089cf2c82394a117c24f01221f542e282a9085633fc435822f1e420104729422f885617b438a805f045e388c19b81a10a12397267fc5ed08565244261824f01221f542e282a9023a) (q (ReplayFast.packedGroup 6 0x2c161806900d63edc00395311f7e17dc0018475037232449c1885b08b2590c7d9422f994a198464e41b9807a0dca035c7170e2650da034ce5f001701ac24f845500160a94005806b045e1ad438482890bd601a421081b91ef1108624f806b08aa37ba0dcc619000618fc42c93df10b64e0c42f8f9700c251841f4870b0842138401b8da3055206e2035c49f08aa08bc14485eb00d2000c38586fd1b5a3e547b9806b1bd6590c42d885910be4e0c9ef946109c1127e14480690006001c389849f0b7a128437e806b9ee6098c12c8deb00d63c92250cc991936325c2b685970b4a2104421930d26221cd439883790d361c8224fc0030b890a26034800b2ca908be034800b045e3f3c37c8fd2845f01a411785ed05125922117c06900061c2c250885b10b2217c9c193df28c208bc7b78dab1f22127c2708de908aa150c76444e18c3200dca4884211a5e4f8425c859908be15c4417422f80d2000c00381f90c1a54c4270822f1f2a3d6472d854708aa374c019c0610066068404b45478d2e1c5c38a897f1936179431a862d1e1a3e3c34680d4845f001ca9880030df23dcc7358547045e37aa250c61900061284270863e8b8b150c76a454780c21e42270c06909c21be47b944e18006098c12c84e11b921154b2b44e180d61be46f544a180063dbc31f849f84c609646f4806b1e4108be22a85431d9906ee25087de810707b42d3406b88aa591a034c0030e2e020c03481bb00d63e3c381964920921712035c1bb093e01a4041800307221c4c11784e10b7a1d0c1ed850900d6150c755406b8bda01ac2a38dc889c317b4270422f800608bc2e1c5431d8908be2f686dd0006001c1c88397045e0d542a18eab0006001c117854300d6170c19f8e708b871b742ab855d081a142c6a784f51cea4f5473c41bb893e020c36e800b081a000c003855707220e5c2ae8fcd1eca06ec1178e890a160d542e141bb9eca1b741c883971bbe06ec78b85e786a6095c9ee449f80d2020c36e800b000e0e4438983970b7a1c0c22a87430a460f2c24f8fcd1f9e377c7b281bb1e2e0d4c12b809b067a1ebc6448c8323d21afc1b8449f80d2115438180830e2e592424f85e720923e3a2f3c717209213866f38f6d09c23b1224fc0690e06592422a80830006171424f86951eda01ac78f45c59e1a01ac7ac449f857e127c6e48f0b0a8f1384750449f80d6374424f825b0d2e2164b21406b80d62212284c71706570b5c86c40318062378a118c52908d612ca117c04908aa517a034c08300163f547f78f971eaa08bc7f3935f0bda000c00382311d0e389423a8dc30fea4e0c9ef885b00d2510c74c832b294e3ca2195c2591ef108c6003802f007a087c1568e24845f2e847aa4083810608bc34d8f5517423f9a117c0830e2616f43818743045e592434d854681071b7400580830b96000c0038fd50e063d941958053043e171438985bd0e860e441ed8fc91eca16f47c380070ac2153c28482ad1d7e12d46ef8e19093a068c086852f08ea28da117c3910461020e00580070e2e1c540fc822f0bca06d400c821f0106179c3818fd48bcf1a6c00395310016184c2f385f117420ab47c58f691cca37dc2f68f568c27006422a80ae8be3001c3094083800e07e438a87170bca006411081b500160e5c041869b0be20cc4af186139bc62e842f345f18d36001c00580810bce2e84b2485468bcf3f2c341898a8107001c00c8221061a087c0018f871f9e1a8c3fe8e612bc6377c04185c79f9217165d08f3c810719442b0854f0e263cf41568ebf1c3212740868082845f187c36e800b07d2000c00387130bce182430685470d36192c7c38fcf0d463d9475f832b0a12377c01b81a3045e200c1a485c4845f187c9de822e8b8b4e0c42893e10cc224222a3c00b0006001c7e48f8b1fba1a8c7a18f691d86590473284e11d26142622a84fb836202ca270c263006e068c92c422f80d212a47448e3d00ea06b4a1c400b88a6002a04dc2570135020e46d8661119d002e00584e1045e001c30194cf0102000c1cd839101060b8c5be8c9b0d0a31da270c0070c06533c7a3822f897612c2081c5431d49036e76284a91c5100c65d08dcc8017040c00384571c39000e001800b000e029c21193d928aa036a005c003001608bc00180310e0e27ea25dc0070ac2153c5d08f2b09390b0e00385610a9e125c3b4849481b70e5c36a833080070b0c018800b0846001cb258ddf0072029c40293d9052a0c3423584c31f66548c2728e191cc237dc75f810d038a067406d80030f0a1dda161c00b00620e7421193d90a3e0b0a1cecd511bae10946e9435b9d6e10a46e042c3801600c48c7809084632e841ed41f5a836557c533416f9bca505453340919bb610a47ce40318016001c0248031012228940b78fa100e201bc74182311e2105be0038091014e0124512816f1e62109479e416f800e02440538049144a0884304821b006201b403780710ac2153c156849d02de10947e48e3d1c3211d425d8ebe82df0e441cb8f871e1a39fc0fa8f58812300c4036800b08460244161835b073a0ddc301886f02de38e21cec00d10090ddeb2c8fb286b7002c0488f9c8587002c018809100da01c47ce839107360b8471c869502df12a47dd40918846001c059800b01220b0c7d0816f1e690b0e018806f00163a0c0388f11000e) (ReplayFast.packedGroup 6 0xa2614489a10ff64c4414491250bee0ffa13ac5df0ba211ac23a867323fd091e034842307e2084c8f391f1085640cc1f8802100321bf438191ef239647b405786a30bda070c1f8824f048e466413891ba848f0fc4015801900860c5ca8a87a510ee5324362947b2225084e1f882130e0e47c2109c213084617642e884270e0e410437f87052426484432491d7049e09d413791a3236a41ac021923926425452109c3ef0e0e478a0fbc42b205503de07b870301d503de1f983ef07ea1614276849d0252194415286b280d301a409680f714264e7416141b9898e1f7a096c2131d723aec20691fc81ef148c4a940698af64be4198824703720f941f983ef1082210c423884d0f86206c3a3931105121dfc43486b30d564494af68129018a00c435a86510fea1ffc2ad849d1152153c2a888d31ce6194c0638595133a03dc35c86a5137e05044c3806901f21a1c164811304b61a7a034c99d076606dc38689af03ee01a43c587e513ca0edc4e640f78bee1ff4427812d0d0203dc20a84ae866306e419888430e8e4c4435584752bd90cc62bd92f8848f16b40dc895310860a2419841b992a6148c12383390372115c50942478842254c19c83b30af6070c2ec802b004200641f983ef08aa114c297852306e616b40b0890311a616544218e732c064dec3a3899d0ca21ad435586a9018a26fc24e81410a9e15441238986867310840dc89530af6176401083f307de4e7419c82c30b2a16ac421874726221acc3558dcf224a57b409480c50d6a194424e854f0aa21154229852f11e622bc73988ed028223a4123d533048d0ce64a9857b036e1c3423685950b562104421874726221acc35591252bda13243ef84710671115e22b8a0488db254c1d9857b06e5115e1d9857b2c8a39ec330853d293106e621081b907de16d42dd8eb11d5e4cfa210c3ef23b50dce28c85290a5e148c50e8907142612e41b9440d8b7216cc99f4373a0ae04cc3cc882509a10ce66e7852f11fd0cc62918a0486570eec1e842c391b204fc4e242a5a6ba57b2144c74726221acc2669124845f1ad40948fbc842716f476885bd0b6216dc76a933e83730fbc8f1418b899a0ffa05cc5cb2b8902de02e80350336097404b40938db24bf2035c3b10cc615b4390406985de0a6a01dc1e115ad00c62f981b8801b19345e78672800f1604b0d4003800e000c0538397001a111c109400d806200347df40318e063f12006c003000e029c1cb86b506621394205800d1e71002e1df876c80130ecc3da95ec8007002c01d8009000600c47d080691bbd00c60038603016e375c22b94cf00d63e9a001c0090076002c0498fa10016000c320800b1eba180c01887170e2a07e42f280b91e6a180c0058f7d000e12ec743898508ea384205cc00703f21c5438b86030bca002c7be82571e6a3c4425d887f1d0e38dc7088475020e233a001c003000e062c05c8f3483173d741c883970c4e18ac7d685e71e21024e01d8009016e000c19c4009831600ec004822f0016024c6eb426780de22fa117c22f10ae379a117c003087e20042e14093800611542a18eb68013062c01d800b00123e9c01885e90016000c7d78f350a123c4402f8f5d110a1bf47d64009831600ec01885e910ae10ec31d8003000e0e441cb8f6d04c608bc004809306a23a4478f8c81067e33ba117c6370c663c7c6af8fec831700ec34d803080d7012433f8003000e0e6c1c8964721ca3c4471b82eb058a3012034c00700ad00c600580311f4a2e8479a4031816e171c38b84a300622e84001843b0a863b0a02bc43f20b900c60fc80570062099c3048f428063000c783825b006210fc08140579e62015c2f680032a5a3d1a02bc003000e216c9c18f430ed2381c01e8dc308d601aa01dc7170e260b0c144800b1f3a02dc7d9832b1ec2002c7ce80b71f6600ec7c185ed00061c5c31782a50d223ce415682d71c2a3c4c02b81b880773e0c0058f9d016e3ecc1618003000e1c4c01d8e1503163edc23a80691f7e0dcc650866318e501a67c185ed08ea0f9c7b0869b1f7608bc03482a584c6096479c8ddb27aa3c4a117c7131942361413184431bb5062e38b87132b6100ee0058f9d016e3ecc003804f043e18347df87691f6e3e0c2f683e71b520b0c001870b0e263d8401d8069193232c465084430a5214bc291846d08e614646ed8cad15fe3294655859703361314a6f84f880d33f1403486fd1f8501a62fc86a30c2e21640348c7312ea196442740698cb6199c4c0884e8077001c027821f0cfa0e5c7b08d4b04c6376c79c82a500d1002e00582c30076062c1178fb286571a6c7dd422f8e2e3ce41178fb70d363eec1958f1304b23d821b9c60d000e087c0248f6104c6376a117c7170e261824157867a8077002c7c1803b0317002c210403b86e600ec094800b0586001c2a787130aba062c30684ed1f7e1334117418b80163ecc1b985f30016000c003840d1d0e38540c581b8881b002c79c437380160b0c38b8713051350dc7db418ba706216cb214069855a062a01dc00700d2014c00582c3081a000c14483731c2a108422d8c9108ea3edc01d8f3886e7001c00587691f6e0dcc79c44218e0e3f121b9c00b0586103400180070e263a1c156860308b63264648866718e10a26034805300160b0c0038f3905123854156821b03160a960a780ee8513))) (q (ReplayFast.packedGroup 6 0x4b44b2897300321e1239ac3a129dd17ce30e87030f650066096801912c9170e31d9358803300642e14339904a204a0ddc59b0e1e12e42b485a510824c3441587350e6213dc1c181ba825b14b42f98965025a22dc00c87a5067223e23d2c1eb11c917ce2f985d90f0a25ca3c8d6130a891e161dd85908e670eec2cb86218ada18822c8c5970b2216b233dc8430b59192e1dd86338b2e189e1d2856f2749184ea3988428be30e841b583d08bcf165c2efd2b91c1d176600c894e8b2353ac42044758d061db2109c3a5065500f639e861c8033006401e879112ca17c410982ef07c61cf42f34213928200643c889650be21e444b2891312e615bc0104019807a4bfc876801904261e444b2864b12e625644a083c10d0a226c328866112d611c62c79618854b0224089402b8786543a013c5971c1d00861e0963c803300f43c3803d0bb200ac0108019004e4e5ca9f923a84270f14177936281e346cc90582c521b900f601e80f1122500f63c8896508e203c41099601007a15bc15288430e8e382c2c888c311760ebc0e69057025211d446945918f22259423880f1042615bc15288430e8e21049869601007a564c4d38e0b131e15bc2c8899d283e11d41bc85d182520732152c79112ca11c407896010b59084e47688df2b3a22ba01ec0f108e21e444b28213054a00f448c846d8b2a58ea152c46d126656744d142138c4e084c15245b986f2507a2c8d05706f20ebca0f89a6893f0ebc82b42758e7a1e9a078c5df0ba209d42c780f1093d09d62c880f181e21e4413a85b9096a14642d045918f2225942c88a170b2a1cca2c8c589037a09d499f96110c261e444b28591127a58ec4b5461388e21e442f989648bd3367c4214549a6ae1e141288d80892b55ac1f144718a5e03c43c884b488db17a445843f38b2e385a1f7d2d100d50a9649981e3121903c60788275054a16e431942a581e2177c2e883f307de152424a86750c661e4423840f181e217642e88613054a19221f8d071084e150c8fa42a5854a578430983f104ee49d21f8c3ef054a578495583f1258603c4838842708d9184e2ef85d10cee0a9407883f107de4b0c95592d9084a11b64fb89950032009c076943f11990a96078879112ca0064013867b054a11b407693710be2184a33dc651054a1cf43d5446d932a19944fb40f18bbe17441f8801907de19dc3da845b01e20ff410f827124ea49cc876927681e3177c2e8867708da03c439e846d87de0fc43da85df0ba219dc15287d525864aac96c8703252a19ec97140f180320fbc013958725ce03c423687a521811f562ef85d10cee1f523dac7070bbe174433b87b50fab0a9497347b58bbe174433b87ab8e0a1ca206dc0db1d6d0fd61e0868d01f23e1213ac27507e919ee18b8fb487eb0fc433d879107ea1eac7d283f121da3e9c25a84530d363e821fac55707e643b42a787130bbe17441fa87b51c8619d47208e470e0e1a6c71e47b5800643b42548efb0cf60e5c3c8802b003212d47f7845308aa1c0c7e68de71eda0cbc297852304c205946f947ab8e26177c2e886748cf71c4c2ef85d10a9e0fbc1f9867b0cea12523d2c299133119ee2ef87130ba219ec1528fb68f231d04a3489730042009c07f86830f4a1e444a047a5a1da43ea3c8c0f9116d1e262b984b9026a550a3c2d24904aa499a109c8af0426237a3bbc81723551dd60f1840d1c151c2e834870b20d91cce2d2884326223c52385c42520f50a9615289a30cca2832362cdf509ce561235cc3b907a51abe1798e2a8d4b58542d64699825203140e545e78bce244a344c3791cf5196e1ce964a8cb30ebc4d9464b8b2e25ca320c665164d170e2e1894e8c6b1cf421e46338bbe17441f983ef2736125c24c858b0ce917c62f889128c4f07b4ae14621874e4e92309c3f107de476c8f2842523e517ce47281ed116d17c60f388b68bd300f446d45e7807a25aa2e3c42920c9171640a88468b8707c445b447f88fe0f422ddd21b108516e60de858d267d16d6787958688e311c42da851d0b4116d62a3802b2c2252d22a3c6d10a131cf46fa44e98b0a055427644e18406487a262c563097720a426944a38d7e4472250c0c52a9d127e33b961888f739ec3308895102a11ea23ac3ef07ea1b642c384ec88e708ccabd86ff04fd11c638981bd0b1e4cfa236d2b308ea430222bc3a72819108618083c306a110561058334881b4dfc2d643ffa05258b21f2c84326221dca1b9c1e3026658821b8c1e70b4d0ce60f5894e866304240858ff885933ffc086908685870bbc9a542a58cc2198c4cc4289aa2a1f5c1b8427580423e7a123c4e909a1084e0f3803c81ef162c3954069a7e6370a01ec12d00d2108c1f8802100320fbc109803d23b247742149031015e0fbc01e83f123b201a410991dd01ee16b442187470d6610a481884232622449412391c9035e45543fb91a904d646e2123c021003202b207bc2c3007a0fbc1f891d900d2084c8ee84292062070c186939d1426091c07b9110848f00ac00c81b102bd03de0988527120d00f60348213084600841238427084a40dc8e7803d018a1aaca5b87470f3e445c42188990b5a449418c82c2807b01a412384250426108c2139037239e1c6401580210032009c850803d04ea52dc9c480ad222e45640c781190512210c2d682c311b21ccc9ce80f71425) (q (ReplayFast.packedGroup 6 0x370206dc0b100ea0b7ca3b863b0006155c1c8854f0e260e5c2ae80db048a024432d87030b7a0cbc3a1835b0dfa0f2c285805505ce13940d694ad080a0d542e5848d272e4e1c0b3450b8006142c2148f5d1dd2214472e81a32769142e0018dc51ba236ec12f82b5833e4ed2122c391072e08de038826b27f60912093c0030ac2155c2a7855d1dca109491940db80ea036c2de8f3881b70e441ed886e81871c5c86c40b180ea0b7ca3b81fb0c760e6c2b083970aba02c416b82d5046e01c41358f372982030c09394c706ee036a093c0190fb2012c093423781620b5c03a82df28ee0b54a63809101b7150c06d40b180ea0b7ca3b863b07221c4c11b83db01623f2c3a18003072e01d4381832f05be1c4c2de852d0a2a147c0488af9192a324c63d8789193105ce2b9954281630e441ed823700060e5c03a8703065e0b7ca3b863b00e253042ff8003073615842a787130e8616f429680b1009601141bb82b5092e05cc2a1862d1d850b9e27293c30a620474285423780ea0b7c11a823710c60e6c1c882e710d618ec0018283046652dc00c839107b603d438a871703f61794001839700ea1c0c19782df28ee153c2ff83d710de14b4308804b0159184631d80030e2618441bb86511a5634b46878b8f077e0ecc2ce92e490df01d4389874290d70e44389966890c7006438a871703f608dc9af85e490af012c202485385e21d0a428c0031eba097c7744245a9160d541224835a76648b2417c33b18f11fee001882f0ff63b82417c00304be096476c482986ba0b4a403cfbf1ec23a143fb8e5e8ffb0bb405747fb84be095478547e59d560c5c76447d79f520c5c7ae47b1867e39d2316c62d0cc6198465f462d9a6a199466246239eb20c5c7c842df85be1c1c03a45ff800617fc7708efd063239422ffd3ef062e0c6c72c44cb80e209bca604451832a2b7221cc05508710b7e03a94c71f6509b63318c30848702b402381dc8237046c6ed423d800617bc2f58efc836b000c77d82611bcd05ce001839b0ac2153c38984972ba502de34386831a0d026e343880680eb3de40b98def036a08f47ea8075016e000c78185ef04ba00d4214944310b64eb4121407580063c0c11e8fd50bde06d403a8f7902e637bc12e8ff50c2e026ca3b8faf08520c2ca21818f0336068442c8e991cda4f7c08e84cb1a5d026e11e8ff50e123f547bc80031e0605cc6f7825d1e5209fc04d87f50f5a10ac9d68f97245a5474736423d8ff600640da80751ef2000c78181731bde097401a8717072e15743828ff32a2a1e8434b809b1e5207ec31586451c8906d60da823d1f5e37c431b8391072e57fcaee423d803206d40fd87170e2a08f47ea862b0bca11441368f5484870b7c104423d80063c0c0b98def1ef20c2c0d18ed4836b0cdc7bc80031e0605cc6f7825d006a0e441cb8f2906a60d4457d824280eb3de40018f0302e637bc12e803507220e5c03a8337047a06d4794835100fa090e7d792390f5a4eb4a8a8ff30dee0b7ca798fd4836b01d47bc80031e0605cc6f7825d0e2e1c5411c807f04863ebc0da84511faa10a45ee44519ef2000c78181731bde09741cb85ff0c0256a47f989fb062e31ea11ec391072e0d4c04cc07b06a901d67bc80031e0605cc6f7825d0e2e1c542ab855d00ea01fc03d8faf1d32066c04c8ff50a160cfc27a8c851a9e08f44fd8429036a18047ea409980fe3ebc6f780031e061bfc1858fd480eb02647fa8075016f0d3c7d740759e52188c04c8ff51ef2000c78181731bde097401a87150df23fcca8a87a10d2e0354a688e9900ea141c72386f3058a18b47f740999e5201647bc80031e0605cc6f7825d006a1c5c04c87ad275a54547f980b700ea01f47238faf0fae12a43fa8fef273e09fa05bcf7900063c0c0b98def04ba00d4794805901321eb49d695151fe61ec4a30833d1d3202dc3eb84511f5d1f5ea3e89fa88a33ca41cd839100f2391c42b84511fdd05ce0b98f5485bf000c78183170df23fca0b9c2df02e609dc7ea87e51e521f5c7bc80031e060e441cb94b71cda48b43d0869728d63a640d79389002a012c7cb84251f5e0d64282835303110b7e0b982771faa1f9479482df0fae3de40018f03072e0074008809d00e601bc7d78e99084a214c7cb87ad28fa4eb4197922d1cda10e6272816482e71f9479482df1ef20e441cb843900de05cc74c443985be3de40018f030a9e0e5cafc8439015d1f9616f8f7900063c0c2a783971e6e09ac27f84399c4a011c736832d03ba0c545b781c51da90b7e7e28f7900063c0c1cd85610a9e0e5c12787e505be0944736832d1e520c5479b80711bfe389421c8fe705761274b138f968faf3f147bc80031e061ff412782df04a23ca479b80711bfe10e43eb47fd9ef2000c78183970ffa3ca413584ff008e39b419695128ffb3de411288291faa09dc3fe48299ef2000c78185ef0c3618fc42d8859275a1a5c916946b1cda3a64401c04700de06ac05647ff80e209aca6047fd8fea1fee37f8ff48feb0e441cb86dd06a64f723f2c24f00063c0c7bc825d04a237bc794807129811f5e7cb8fe700063c0c1cd85610a9e389415d849d0532335a0e5c13303951f561c9832c8f6b080c14f47ab8f56454c8178193221d1eae87f9009032240723d3c01528b11e965aa81e315b117662b485aa825b1b449b240198bb2) (ReplayFast.packedGroup 6 0x1584054801f0052061407d4611837a1c4c9a645e5a12a0c5c84d456186a2005c9c480fb83f205f40fd81ff287603ec2b080f9127d1586869831721990d4613381f903f609e413f81ff0ac20bdc1e383508ac307ec0ff83c306a31bfc1a9417d84ce07ec0fc856107860f1c308826706a215841e183c703f605f41ab86f70c4505f63168017003e02b40c783370bfe099c12785db03fe07e40d5817d065a107c2f286452136422484e9095062a4f4a322c017004a03a4a4080ec8bcb07ec0fc91a723261794885462d8ac20f0c1e382670c8e188e17b92248c230bdc13c45e5862a250a2b0c35103f607fc37c835286a3470c01280170bfe42940748ec906a20bdc7648ec703fa07fc1e3839e86a306f42f24267926a17fc0fd801703fe07e4012861101d203b40de858d0ac20bec1e183d706a24d3413390291d5515862b091b68c2307ec0fc9095212e094484d45ff9276033406880c5121e4de44aa4107820e41022fcc663121517961e1934c8ab303142ac937911f915860fd81f9217a46922aec977019a24522acc8dd019a23aa2abc2332789142e06880cf170513ee5568a750cc229ea276c4ed204245e40d0910089db13b4807819b226513b60ca819320b5131609f8aa6897719c474744998e1a15cc3ee445188f21504268439d8b261762011c023003a09121cbd4dd002a4e221c8c0cd26d2567a1bbc3a729860f4a1adc3bb03c20e842bd937686b31944b0c434f89760732185c3bb0ff10b7e2ba813b09890b6619f833b249d0ad68ba833d22d50a3618a8450814b029404f802c838f17b402f825b038e388a00cc0bd009a0062144c9bb026224a208dc5d50602175c2e5811a84bb00e4950849884533c8cac941c982620dac79181c880f301e49d14019803208a2122c0191f61090600c86ca847b006479d42378032438a0dac0190d91062e00c8f2e827b00647a741278032290a08dc0190481043e00c8e328207006432240c980320a32061c0190bc900b600c802c812f186c02f85ef04ba00d406186e50206025c1b080c902ed040e2f794868187186c2f7825d110502c60d6850500fa50e2048c2650279015e138805680eb01d416f80b101861bf438181b50122040c7b98e4908820d640398e971e4a0cec11b41038dfa043a048c07505be02c40618103036a049c04885bd0316046c6e8842b1eb1046e0da80c305be02c40818075012216f4093818b073a1fec11e839707221b741a98bd905b2046a0c5c7fb031613ec11ec6dd072e0e441a98003065e1fec2a783d70bfe0a2463f81e916dd062e0018397065e153c2ae8f6f1eb210947ae8073298213b42ff8c7d1cb1049e11e80910b7a1fec31d800307221c4c1cb827f0dfa12dc3a1835308d60f2c122812705123b847b78e591eb200fc23193750315049e3fd863b000609fc04885bd0dfa1c4c3a183cb048a0e5c1c88353065e200ca5b811b00e6304c09387d7084a188a144c003072e0cbc3fd854f0aba13b42ff82b51ca2394c7348e5b00860cf414442b58006067c9da8ed91dca3bf419e9636848b000c7b98eff1c9201cca5b82b51cd506d603a82df0162030c08180910b7a153c185804b036a4e2437e94a5270e07d40d8809d046e046c68a41b58616000c1cb832f00ea0b7c05887fb07221f641a882450dfa3a5c7b98f25036a20ba185c003072e0cbc03a82df0162030c08180910b7a1fec31d83910a9e09fc37e8353021e091415483d70bfe2dbc63f81e90882142a154c4e5035a5252122cbd90237532c3d88f0a821f0e5c1c883530c76000c13f832f0ff63dcc79281b5021e31e4220878e821f37ac2148fac8123024422087031e2602441c8839706a20d3c3fd863b021e046c039823729961e3c7b9423780060e5c197839106a2304ca5b85fe821f000c1cb832f07220d441a7810f046e532c60985ff00aa13940b2801d296e09fc5ec423780060e5c1978f731d2e06d419d81991631043e08781b310aa172c28e8418836b000c7b98eff062e3fc2087c0730a4e57d42e593e6812318ec789809106ee012ca389389021e06c4403410f812218ec1bb804b015a000c1cb80910c760ddca38832f003a10e4403410380ea531c75d40c381620b7c03a85430186000c7508e9d1d5638a42f78065110a040a061c2df01621fec31d8003018609fc2a180751d423aac3fa81038dfa3b3206dc56d0b2e1562061c2df01621fec31d807500060e5c03680db04f6530406140db80da020407a854305be02c43fd80030a9e1c4c1cb94b7065a036c7508e9d1d560f5c727861b245a0c549d68d2b1a5a2e3c68c885b0af65134ad140db80060e5c196854f0e263a7475583d71c9e0c546958c7b171e2a2c179810f1979030e1968c7b0e0617fa058c0b101b6040a058c0b107220e5c11b824501b602c403a82df28ee1c0c0018397065a17fc6748d2d06160aa403d80c3049e4d3c34681b48617000c1cb832d0366150c7388b1d1b82064c72740c38006030c7ae8ee91f523eb472e88350bf1030e11e80032886216c9d680c31b8a37449168dba81871a340618df31ed9091603a8003072e1ffc12282e78e060cba122c07505be02c406d82450e0651dc2a1863b0006467475b8e9d1d621f947094245a8ee0e441cb805509ca52b42e582452786007408e93970dfa0d52122c003031e150c75b8e9d0616)))))) (q (q (q (q (ReplayFast.packedGroup 6 0xc161ae82ff0a650be69a291b2840b0c14308886b07460c143088763040a24ec97f82f9295121ae1da83d30fd24c34a88896e8ff715bc3fd8863876e16549d24305860a243a1e4c6d10f650c16428830500021d8c165856f074a0f24b1581ce879307f40fc80c5019e03341e4895490a300044a543c9879224ea41ac3a52bb10c163b18001059624bc4f5940314410b2e16581f1118d08169b885e10ba608141828f0f0ced00063b180010c2225841e283b50b1e25bc49f85970d0a1bde1ac889a80031d8c000855d906a2582000c6f70e2600040af82f1002e009407483c5269a37ec2ae873d113900061e282ef00011bde3b18961106a55a41da86f6906b079c4874205ab0e0812417c56f2b31201e1d185692bb11fee48f80cd13211fd61d585fc8fcb0f1c4e447db87760ee44da4469898211a20e4c3a503911f5e4d6868513e51e3e2cd8e168ec7552c09546e9aa8e27ca1e4c67105750be61ec83b50cb60f241e382f90dd2258437bc93f12de243c2b7963c8dd31d0c0fd80170052323cac286d1246a1bd4380816506ae06aca2e43c987b20f241ec865b05da252c49a896f128e563c495465b929622cc0f8896087ff07ec0fc83fe86a30f2c0b0c3510a5a058216fc4b905bd17ee3cf88990fe508be0ff81f9065e08bc19645e5aba20f5215ad06b2425094e12785d3002e007c0fc85e5031e4894917864704a60c3471d94ad056a52dc19a42b583f607e438086f724a248ac935928524da0cf42fd80432a19094e91286ff02be0d442f29225245e07ec12981ab06ae0ad446289d103e2196a129c5e5244a48bc12785f9031e06bc129468d8ada57422fcc707244915662b69346879b0e941e69500852f0a5c3ed42d98b1e0772129d26b03f607e48bb9251245644b4033833b062a00fca6282c1250a1bdc9414183876259120afc3db078615640ff81f9065e0cb40af825303f60ad437a83e282bf07ec0fc818307c609e40af42b58bf20b6415a916e85b30d0c16c92488bf349a416c91748307007c01481ab0305094e1ed855903fe07e41e18991065e0f144d589db0bc2176c2e986d104a515860fd81f9245658d49354559927615841d886e9025617e42ac83db078a1d8c4d4897913620bfc101835f2a161a323b1c6e90f1e089c2ac81fb24a21d8c926478f8bf224d23b1c5f903f607e40afc70102bd1ba62fc855907b60f0c0fd81f9132226dc4bd8203245648a4380854884a71a4412986752b111a362b695fa8bf315842ac893b02562584912856d0c76198c9894561aa06259a2acc55912ce15641ed83c50bc2176c2e994130cea24ec4b7868d127d156635a873d1bea0f6c395858b2c220f141e183b5127625bc4a1870f075225544ad8947127e243c7ef82ff050e1ba2129c66313ad057e2a48934800307f40ff95b300020e7a095c52d06a2174c2f1812b0a3e1b6c2b08017005205940af88f11216240435f857304a6239c91782f105e622ac47788eb050e17e46fe855919f1094e48586bf03f607e43b1857f07ae2374163813b224e094c8954763921617842e981fb03f219cc47e866124c24914129907c8ac3005c00f85290159057e00b852d003e14a4056852d02be147c00b802902ca14543eb90ff0f560664251c19f20050a263a0843c82bf14b400b802902be160c144415f805214b400b815f06a21d0409585d3003e178c0fc851f0a521b6c3b194ad015a1e3c459808b289623c21a8c52d02560d442b0851f11ea27c44dc85d3002e00a42f186db02ca128c4f045618a5a147c09587e506a2099c455856111a11f9613388c08faf007c014818486a30d443d8890f03c2252a3d8c52d11c11e3e0fc9031200a512481e84cd13791d8e00b802902ca174c2f186db11f627f44dd89f9094704d4251435b93be07ac47e426784ce0d462c1852d002e00a4144c51f02ca0f5a133c52d282200a4296801702be04ac2ed85d3003e178c28f85150a521b6c144841f12ce02b4a56835b04ce0d4488e86bf13750d6e4f0835b13790a26296828912011c5e29484b08e2b14a4324462d8c5a252a37dc3a10776563ca7746ed8bb6174c0fd81f9234646d412a82532406471ca6690408dcb079498246cb8e8e4c444d086ed232d1b262f085d325fe19ccad9468d8d0a198c93e465b83f607e407d91c7236e46948ca87010df6470ca4d91c48c5b079448746238cc624ea198c9310cc6245a164c331059117fe331868525e117960fd8017003e07e44ea922486b72854496835b14310c8635a83208ac3259c4b783bb0ee61d8c2f84289825623c4485939d11b9099e0998135123904ae28f85d3002e14a4a5680290a5a059439d801f03f202b4a5a820504ce23ec14488cb1252077c8889089200a442406780cd011204aa133c73b0a5a00a428f94b5040a14a400b801f015a099c2ed8515083e174ca56816503f20d4447888ab11ba04ec2b085e5084e4444086908c8bcb444c086908e86a307e41a881350ac2179488981a3226117962139111034644ba2b0d00d2016401c21290110e0a402418b901486a3230448e808b03be54aa133c51f12b5081600b802501d21874102417d875607849bb4161802e00a40ff81f9065e0cb436a816081f707fc0fc817d0d6a0cbc4a1835102fa099c2ff81f9061a158405485e501f6005c014850f02ca191207dc35104ce) (ReplayFast.packedGroup 6 0x214179867512de24fc2ff893a810b0f141e1853307b225bc0fd8947126a081449f407f8bc2176c0fd81f90d221a1403f934d1ed63c741288ef880ff1de47b682511e3d01960a786452ab9018e0fe81f90575017e86f81072151015e39e82368093162c397403f8c7a02342194033869a0d2c1cf40318232018c3a240138026478444892010062108c212842b23de47ec81f8033238a51dc02b82f880672244900801323c200c4215903f23f610948f780332342015c8e24033a3aa00c4211801323c22244900842523de00cc215903f00e651dc8d994b7223e48b43d0869729a200fa018d1fb0026478402f8891240217b403291ef0c324dbc024903f0026478401b8891240200c41188dc280cb10ec018405f80be40fc024c885006300c481f804900bf2244900826323a9012602491fb1122480400991e1006240fc01b885b2706528c6e140498026478444892010bda510c31f91ef00672244900861b113900c68e28891240200c48d9803323de591c8d0826b0c3201c4a60911f0f1a4752019c89d00632244900803104b24752018c033234200c400784f3238900c601991a10092004c8f091c523f609c402b80b321ca47bc53680af21ba017c9c18031214e0ab4a0795e52956086a02fc7ad01f20352019c89124020954019885b00fd00ce02f91ef002647840218891240209549c193ad1b86021423582950122216434b8095001e02e48fd8225087e48dc86e806500650256448920104aa004c8f08043275a02149c186651b850246448920100ff004c8f085ed02ed017e00991e11122480412a8d5327fe13bc448920104aa004c8f091d50086017c3d693831b8611ac25891fa80bf2244900923928d60cdc8af8035835e0e5a019d1b3241603c4a844013802600cca2a9200806702fc00980552a3a483c2f5803323aa017c048903f012a468401a9515275a216c04b94e1001e1a6c90580b1288647bc03f87e2816310a48f7843523f5025e2728012812b0dd4009409180be004c3ff91c480bf004ca8e920f23aa17ac8d984e527b2468402f83fb012e457c81f81ab0121017e00984e527b246848d991d500665474907805f207e10a401a91ef2a2a02c43d0915f0d2e51aa02fd1b3002613948ea81b10122457ca3587ad275a017a048c055295a174c08e806f012200b202fc01309ca4f648d0805529c2003c3a58033040e017c853409180aa1d2c0ed93ce80674754127801300aa098c12f8259207e46848d9886f0c1e4f640aa82208027224490091c523aa0254009824f04c6097c12c903f234246cc025947110de183c9ec821f044201c43fe92fd1de9004e00991ef012a02448af80ff23aa47144489201223e00cc9078f5b0fee40fc8d9804b09fd00ce04a801323de47544489201223e51c4271903f27b210a401987a32341025600991ef012a47544489201223e108c227903f04c600cca30885f289a483c38192128123024407fc891240217bc2f591a11136483a048d1d51122480488f801323de3d6c81f804b2711004e8ea91c51122480488f8ecb086e004c8d0809127b246cc271920f0fee00fe220915e802710dc8ea91c51122480488f803f04be004c81f804b28e2483c9c4915f0fee06548d982c10c6e09aca4f4013812a4754448920101fe46cc009809681ff10dca3b4095a3aa47144489201223e3b2c30c861b0c2a47bc8d9920b086e024441e8df127aa0b5c8d0915f09de40fc42e922d00ba064c08c8337012902fe22391fa80bf12348fd4013884622449008255044a017c21491ef23f602fc009801100a2570485382990f421a5c11682bf01fe03c214cd11f08c6081c907844b001d02fe7658ecd0892003c28082950532429c20d848d0b9653fca0780bf09be2a5c20f45018892003c448920104aa447c01f8ecb1d9a02143d08697045a0afc441862f0d2610642e6850110e91e3612f878c913b51dc8d9489b89c64f62448c7072425221622a91fa91071a6c905487f8aea04ec269487780224e8a43ac407295a122424084d90ac921be02494e490d72da43b98b6290a3382c9bf880080772d4c01d8bda87f7019c1fd46c980021b22155c003055520060f1898c8123000c04841cb8aea072a09bc361026d008e00a802289970f0c9e2445988b2132a3f2c3a52c7d062e1c6818a887f10fc40047d780063bda3bcc0031df51d8e0018edc8bc70a646c943418e1e0d021fdc25907f506d61e381b48a0f485c92b447f855e56e21cdd2c11d3d062e1cd818a87131ecc33880e71fc254c471f433b88fe16a20b0c1610cb50b9e389839e856b0afc2f085db00531a4c343920c8013475c004921303f646d419e8029078e24fa014c00924260ad44d5400983f646d42ed85e300520cdc37980090a0e0e22004c1fb236a07e48d1876305ce19fc2f085d30dfe00247b887d712fa3a2c33a402985ce00a43f287d6805300a419d86ef13550cee0fd91b5078e0ad4909850722c2002419d894680130b9c33f83b50bc2174c37f92031ee21a6c3398f0f0012243a3b1c2550dfe480a15ac1fb0dba0ad41e382e70d06276a014c1fb236a176c00f80290bc624fc1e3818d0de645849098343128d18462cb964485cf1de4906877905ce0f648e042e780021d0c09581f903fe0b9a299c5e10bb6504a102c685044e4992000c8b310a200043b1865b0409)) (q (ReplayFast.packedGroup 6 0xeecb0985f082b305641eb858912b905660ac835086730ce42d2415982b225721a8c12902d605b42c9895d116a25242c48df9282e07b49c38945018a0d444ab80df005a16b40f683ed07d22104422882b0e9e2f240d486dd2b1624da1a8c3e707d615ac2d483398b8a11e214cc21f05f2087c2c983e907da13e43ad88450b5908be3a180ea844b05844b1856912e2166c38783e707da0ce41178351044a208414c422f898613bc0b083e707d208bc7bf8f7b087614c2117c4c309de05841f4835b045e3e621adc447098613bc0b08530867325c42b4859b098613bc2d3884106a205841f383e91d6608bc75643318ad20f9c1f681d50252536a17cc1ed11690a660c884d0845f10dc298421f82c2258a0ffc3e707da0fac17c416192e20cc41f383ed0e1e0ce42cd81ff036e15d41a8882102c2134426786e1025204ec35a894929d225120ffc911043e15fc0ff83390b360dd41ad421f83fe087c4b4895703fe0cc41f383ed0532204c41289110b0608ba14cc3e707d651d210fc299000e1ad4aad865106620f9c1f683eb099e209c40a847712ad07fe19c859b07d20fac0ff88211036087a0ffc3390b360fa41f581ff10621d7410f41ff866215cc2b383390b360dd414c83e707da0fa427b86e106ee001c35a81ff02520f5c21e892086ef10f44ec43758e820a621adc29906620f9c1f683e907ae04a421e84d1104220ac27b86e112910d461f683eb0e1e166c3ef416187da0fa40b043398a2a257a198c51f12b90be62b882e388f20ce4268429985322532112c3ed07d2089216bc6d90f650b2e2b9826712890ad60289322855b1cec30e4299845a25c214ac4192746172c008840684cf0f9c1f687730d7e4fb20b0c1612a5d095604583e707d20454217880b0ef9094e1dd817c848321dc202423d9cf6559444642378d061d92118c1e1079908beaa883d6845b0eeca0f881d044108960b0882d09f108862ce83e907d6087e34184aa843723dc4f181d9124d081e2bb866106ed081633095ec835302241b681a883ff135429a84d683fb16b43c095a483f707ec95b8427259d07ee2158429254d07e64358b5883b7008429b83f4836b03fc0d5d37f0fe905de2bb8a4682e71fc497b416187d60fb43ee415f878e55e209ec3b32c0504ae3b98173112e14ec40b85d882370bb4226411987460f3a087c3c305e2371cabd823307261b745c482e2820f165c62f4103881a373a07fc56b148d03ee1d195d881e3131469440d58ae60d7c87b40c390ca219c98693111c5d02fe370830a81635224ae440aba6b2507a02bc05701562b2409d8b3c815704c409a8bb480af2e3c58e81331a4d000600080568033000400c40a58002029204bc001023502560008240812300040da408d800204f2042c001021d01fe000810280cf0004061402d800200b2032c06728fd000600081fb00ca07e42a4870700ca00042b0406580020194364893500fe094c4a5407f80021b240af4065926a019400085f90002471a032c16100020f8c3a0855d1165018e331856d27d500a695992e1085641da012c66327d5005e1e0856d2c7900262b692d10ee50006004800112cd0026000807f0012009400b874302560d441178924803f04942b2401780fe252c000807f00ca00243a192ff004a07fc0fc83a7002e1f6c09583d31bf21fac19793110d6a39ec85885731401005e03292ff004a002403f800105da1d0c00b801f025655d405583ff13062624330857707760dda012c07f116600940f587b10cb5009603f88b30c5a01fc03280010bc2174c97f867300c603144ef85770cc2553c012881110ce1a72012c68313e50026032807f11660004012800906a218b42f085db23fa1bb44be82ed005226b2004c2cb1daa3b4415a80092699009600088b300fe01942f085d3037a4bfc339802501d602140f882b500124cf2042c9df0cc20252012c5d30bc219cc00b81fd003e00940959575010a19841ad82b501610216a1e920880cb01fc459800105ee02140468091012e264c33185d30bc219d4904826700ca50f204bc2bf002e07f400f8025012e198c133806511d607ac058c0091daa08f204bc5d30bc219d490481eb04ce01944704091811a01fc00085d30bc219d445980eb012e0e9c0f880fb2412198c04840979326198c04ac65b2411023603f82fb05ee000404688528123267c4c8856d03e2218a046c0851166005c00f8025011a0244095824500ca37e44d286b511d6266c1dd81eb0ae642c2048c08d010a01fc4598663074e005c00f802502560914032919b0d6a031438e932f11320e043f8943d0a890236042807f002e007c01289930cc604ac122919b0d6a0314046932e810b01fc17b800105f622cc00b802501d2021442983511326249433180cd0fe622543de8889011b0e043744085811a0e9c1a88084811b174c2f086751326249433180cd218d02162e985e10cea03ac16580fb241242a433183310ff6264a03fc0010bc2176c2e98085011a02449a6869100fe19d449f896f141624ea03fc085011a01fa048c0010bc2174c048800503e619d41798934812302340428663127601fe1798935127e01fc4b7408d800217842e982ef0cea02343118004811b00042e985e105de19d404281fb269a023431187d71e3609447b4408d85e224d2042c5d30bc20f1429983d90002) (q (ReplayFast.packedGroup 6 0x30ec0b9c1730ade15a40a8951f178105ce26a95f3274a0e945b241518ade15ac5dc411194ca16ec10f8151051605cc5a58d7d027e34fc1b583d50fda1dfc9b880c50222045407a808919520bb408d8187066645420b9c21f02a20be40b98a64883f31442b593a50742307220dc6d1191e52a20b9c5bb086a05cc5a08b4d07f715ac18441738b1e06f40b983fb25f221343f883d506d6107a1fdc56b1b1e52746984173811a53b41fd865102e615ac6f08d8e82e74be420d8173109910d62dd8d711afe56842b585ab1082206c986870f13ce491ca0f845f26a2585c21a83830fbe197c32a86a708ed1586337866b00cd054653281510b761f1a0a8ca650b76087c97f8c8f0da231842b08c0b2be616241d081508b7716ec5a581eb1af916ee0f881ed166916266a08d310af715ac010456199ee076c6bf455d8b2a03e4343931682ef079c3b7937f02ed15661d581ce89bf4dfc3f2421f843e318a1f4c5cf247d0d0634282870682223210fc4df0a5a087a1e7c3b30af619846698e7a8187030c34e421f843e31821cfc68300c5087e10f83cb073e57cc2b6878707de2fda10fcc61043e30ec53281f10ada0fa41fd8b6525f2210c426874726221fc4359855907aa04a435a831929d2307210fcc3b14ca07c410f92ff079d087e0f883a7043e31421f4c3a70d1a0f4a1cfc3e9073e31822a4d44511110e7e1cf853794ca14ce0f38b64873f14cc1cf44ff81ca4de21cfca6509fe4de4062839e8a67302c97f8c5118ca12ee33083f287eb009c9a9877287d30fa461d83f518c1112622484ba8a1f1d1c985450981f2302a280c50101a2033c5bf450199b203345dc44ff98163144ab68bf687d30fa463044f389661a5405b91f689bf137c63144e381661c4226fc4df15d1135e26b854489bf0fb453283a709aa07ac1e984d78fd24c34a888c6489ab0eec63244778dce20ec23b44c58d2a02dc8e0415186fa3192018c151006108ae0a8822a898705443aa44bb82a220e223cc1510b9111de0a8883688c70544427444982a21d421f6cae908920fb461d444b904606121f6cb6507da2994203878717ed0fb622583ec8227022c089444b94ca1d0408080b70d2a54d460543798d0a1984867869d06f60de498c444987da112c224444f87623b9a225d2ff233603146328bf70cc61a0caa3869d070233ac433439f98ca302c5fb83b1073d11261f6919b018a3194628843f8cc215dcaa7880f102a4c3444a8689283d10de2bd86a8886b1a2c398861f095510be421884d1342581a20fc3091a81106e1848d60880f077c739434785fe0d1a0e8c1d1103a45b2031c3b100c50ffe1d6964487db0fb463043cf8b2a0f3a1fdc3b718590fb653283ed282a318caf9856d187631941d395d687db318453283ed07d2318c1f683f5abe61e1c1e7429b8536210a1f6c1ed15d10fae1808dd487d3318c605801718c90f9e07382c2879f58ec5fb43cd805657ac265439f8b3a198c3dc43978f2e19940698e0307023ee4a46437d87764c0c70743778e82406a1a5c28b1b1a113433f80f5262d062630e92350f65048e1a5812303110dd6420930d067316e4b22433187724e920c4c07b03110c2634195c685f30a2c1c482ed09750b2e39f901a853316ec6f642678b2a17620a8c15112e1087e2ca964482a3087c0a8856f04ce0fb41f595ab2c51099e0a8821f03ce22d212ac6d529d1091e18495d48147028c7a0809d0059027e04f8237a6e2039606f80e5005908b6028941c82b30eb4308415182b225c410f815112be08b428e88e2845b257c2cb82f90ada16a4423880d07ce0fa445a8cdb0a3225420a8c15902a2091c4828a1f043e25c448888d503da165c1168a0f196608da116d611045a27a2123c15112e2087c488824712d2095447182672c222572133c5970a8e251409a823684ab0be4471424792d205444b8821f048e1e140f881ef115907fe32881fe848f24449b8815111ee091c4b8821f119207b406281290b2e08dc12a89e30a1e2772123d585122105464b8821f1222165c123812902a20a62123d58512d108de1f383ed0ad2091c2ec4225874208da10dc6b50a1107feac387032b9105660ac891082c307c42d64159843e056410d816103fe56142c983e707da04a40a8826729b6280a0ffc15904360584ac2812902a24dc406281ff12b905861128969059605841f383eb03aa03141988a0908f205840ec8a1107ce0fb44078813261a209426786b50d7e270c51194e91b5e274a198c22512d20b2c4ab859303aa03141f383eb067108964b482cb07ce0fac0948151044a03141ba859306620ce4501433186ea164c165833086eb058450881ff14110cc61f383ed29b508964b4814f02a20584198822514210cc60a8859306622572165c1610ada15dc504426782c2099c50885711411089611289c284cf15a42b58a028437056410d81d912ba25a4a5582ca844b15cc133421b82b2086c0ec9585025208942c9829987ce0fb44ae856929b508960b088d704431cf4075421b82c2086c4f6822d1445086e0ac818f044a086c2b489f50b261694420881b044108960ac829903b2089214cc1f1116908962c9822507da0fac1c18385292e15a44ae4225845a164c1f683eb0b5a210442687f107a60dfc1be87df0ad2286a0acc8e31222087c14c822502b10d6e0f795ce86a3) (ReplayFast.packedGroup 6 0x1c412280dd0371011e02387d521d107460e886728bcb1794384450fa802143a0e8c51103a20564020873d0c22295c0108a6a8b7716ec8be46978ea656fa1b9c56f06e51a460ed8c6a8a03082c28041598a32056223fc0f9182105660ac81d1067d056602087870a3207442d181591fc508fe0cd900482b30564020873d0a222f1438385190a3a074417980b308fe168c25b95ad047d11fe2d184b50d2a0bcc23f80b323ee40d48ce809b01161a42349c07700da0a02348caf100422c02346c5cb290519262e785d70c9108fe5de823e8d1712d485a45c7837e1ea20dcc20b1ece4d020acc04102b21cf41f1815929fa01020acd2ff0b4612cc2888d8900821e1c34a815903a2040485a9431018a06e211fcbe700422f520acd2ff03a2168c25991fd008205643c386950b4612cc179851103a214748fb85190e0e171c059929d0135056697f804103a2168c0ac82ef2951060611f8181296105660e885a30966040486b80f91822303c5ff8159180d06e66088c0f087e06e2344c02118bd169e1d683ab1761162609a85890b4d19d609a85a7063a1d8442646458c8a480a02bc78b1529010633985110a32168c02b874307921b4438c80408c2f4c2445245f78bb24dfc6e74069806e01a2283c0f91805010602b830d03a213bc2d184b70a0e47e48ed85f70dfa1c1c00991cd23e61a8c30b80410d8519ce0e88519067d15862b094ec867f168c684404190e221e443993df10fa4ebc42d80410dce479419f850522ad19be1d396448cd7168c77945078806182c283465f87a618de1dd83b7186506e6603802118ad02562c5809481e715bc0db85950bfa033c22f824906fe06e407940578a32015a0bec3b702f9015e288805683ff15b42b78bb080af18dc0ff81d100ad196e2b78569175519562b7856916c5191621291f08c6f168c0e884b50e8647f2316cd7b1a4a158c5d946239a8a36642b18bd080af14742f98056867b0cf4559461fa5c21a6c97345f98b464f2222bca4b0ac62a2219eca5115264e7455c4057816a168c27784b70bf2445437e87430e0e1c0c02b80130e3247cc8fc91cd0c2e17ac35183190d8621c443d887d0eae1b9c916833f067a0ff48ab91ad100a591c28281f681c3115c070802c81af035c5268a3902622a3a20bc595262d032615c82bd00a6032202cc74b29fe0752020c4252c86010420b8d2f049e445402c94c12069186e3f788171bd9185655483088bc30e9c1db85e088af115c01646118ada15a45584497877617c2126c4b5092e093424d45c79b4e141a193c003064d07de83781f70b8e4a8a307c5ff165e0d7459145ff86ca0dac68b412b826a04aa0fdc1fb0e1517962e586da88af0324233441b874220a2071c0dd01c50b9e18382e683ff147497f81d103fe17fc5778c570ad6106c62f8df918460dac2f2441ba5fe06f42d184572b9e31ac1b5841b184517fe0ff851d25fe07442ff8df9260a0e841fdc3fb183117fe0e887330b2e4bfc2d1834500425764ae385ab074219fc42687f107aa17fc97b836f0c1e106c5ff8c131b1a2f5a307c5a30e8617e22ffd2ff15da106c56e44578b5a210c42693110fe21dcc22b93bf184630cc0468c1083ff310497f8c370ad6074452388431022168c2fc874326e2031461b81ff0dad17e668591fc8bc316541fac36506750d162b4856b189d0b36ab486d104ea540c15795da844f089c1a241d18b46074428e81f483a314740e887871bc907460e88a5725fe2984af78a6b0ad6177a0e8c5e103da074428e8adb25fe07b4572854715de12ec57641d183da4bfc1668adb15de074457242cd8bc254140ec92ff059a31546038c5718320fd462742cda5fe168c080869509660b34a188c0e859b1a54a188bff18220eb416645e18a3a37922edc597004e1e4c8d545098b92087c2d1861d096617240888a652036142408090d68a031f549dc8334816f02dc296821f0222163c2e493852ad20f143288a650a0203aa2e9d585028a163c9c380011d4e03922e4c21f0e7a044205bc21f02221cf42e48495043e04442a39611296a163cb0c93870b9257342478a6526ce4cb428480b68b930444a82821e8b8b007400881648b77064c89c40b7816e1a5487745898ea606a2280d5f31816385c63244c58d062d32088c4c50222299461d81eb0a5a2ba2279c10b20b1135e3348084898b087c0888c3b09ae552c262930518c9135e61d821f02221cecac386512a923192263c46310b1107e1d193a482e703bc28090a88223044463040e381c600b2088ca65022207c461d41118222087c532841f02e6135a262c3a507422e4a20fc111043e29945d695a10ade20bc2d58cd110861d1c20f8d710ce21ecc86a86d11aee158c68f441f82222eb453284c7043d0446088841f1876149c6328bf7100e316220fc21f098a0be40888c3b09aa57cc10f82b3083d02c631d870101610ace2c7814f0da20aca262c4f305ee1312279d2ff09e5131e2b792f91082210c3a388110b2a15bc0db80cf0bfa1fd412486d701e6117c1bf8d1f0ca21f7c9c584c71aed135e26b83a3260a56745e544d796fe192c670411194ca16ec0888c3b08ef135426b8bf6886b0e8c2b580d10cca11dc6f6853d08fa20643f887c1086911de1d18843109a4df43f88435886a0e042a2443581a21994150411198c2044453285bb043e)))) (q (q (ReplayFast.packedGroup 6 0x5cc0e580b7005629ac2b585930106211c3bf884309ba07b411385470e7a58446fa8c230d6a0a945f3925d0f061d82152c1ed0ad638842c48cde844f15ac2c9808310864c443c6402b8f8e04540e580b70b2615ac2d48843108e4c444348a6b044e1e1c2a3802b054a15ac5f38c6b05e6198438d86a10d6a18ec02342a58ad6164c2d488450e9e210440d81a70493157467a402b8f0e045405b85930b52211c3bf81bd07860c0410b914d010a00ac265807b28720614a788be708fe0a92113c56b0b2616a442193110f021cf4b088df520361ad46088689100a308a102c367044d07f66fc8c5e834f05b40d341cb822a072c0f6820501de142c1248bcb1706164c0c181fd17a22de439e925d096509260f682490b262004acd83731086337c3a396110f4509260f6821f0b923384b0890b70cb211f41788d06840b072c0f6856b0a12164c04188411086211c40d87470efe08143c382490aba2e2a124c0cf04921dbc09995a506fe1cf4b089421194d0dfe6588d9905e61b5434c420583da15ac33a8b6a839715ac08a8a5114ca06dc0f188010b262104421874709ba4c441028ab90e7a584455981cb097204cc82b84d106fe11ba0b9c66702e5201e6158805826a587a3ffc16d14b5199e08a8667016d1ff637088328ff700ac26587a700f650e482947f785e20f823efc2ef1a4105ce33381728fb70bbc27547978ad612fa0b9c11514ca07b453285c90a1205ca394cffb10811aa61d4836d04061ed414e80c5070e1f7a34cc20b03721a6419a467590861d1c3548c228ccf164c2b584f18b4a2104421930d103612fe387845f0d064d44a0f84ab09e20e0c3ee4375ab5e50b4ac24115822a2b940208375022a07bc62b91eb17e505fe1b5866682af1bbc1e381bd012e0c0425f94b903023f44033817f0122352c0ab802d065e0a44193437586ea045461b466786ca34421bac375022a143a0d3c08906ce069a308c73d20fd0dd61ba811518ad0dd60208375078a04542cb8bf32c7655a462a45e98bd216b2305cb09146e566c565447d8ad6380c3cd877f1c4211f465341cb8ad629440e58ab28c0f1ad41d48710822b04543038ae1008228a46f2843515b1181e1ba83c5022a181cab48aec8c0f04540208ad9110228a2238c6070c161ca219cc58f26e256bcac2901f0c210456020856b06ea04540f68a6b1bca29541e286652ad229a41d89314822b01041ba811517fa29ac0688667086a31ac620873d24ba07f45f34115808215ac1ba85970b56210c4088675022a1fdc2cb85ab109a1fc45f787db0616398c36e8bd325ee155c5f6411586ea010433a856b0b2e16ac42188110fee0dd4020856b0b2e16ac33a83c510824c3408a82f107c20ce45fd41158ad6165c2d588470efe01045e98089022a1e5cb0b865108e21df233ac56b0b2e16ac42687f110864c449be8747266a295474086650cea2974378c3bb0a8919d6b08873d0a8e298c92e8a590cea294a226c23304fd0a4e119844d05ca0a4c37884088fef0344ab147db8fb62fba3f6c3c727f91f9e2ca85a4882f03d420b47e38aae51023efd05105b11f6e24b8bea8ceb0ea4101836d053a0e1c33a47d78a222fd23eac3a316a91bc6378868e882f19fc20b47a1a48e2d6a031c68700c51bde57281e316c10dd63d086f706ea301a37bc7a118ad143e53081ed15c90dd61ba87a115c90dd628787a106ea078c5b08597004e229440b87d50d0a0f042c785970ded1f5685c85a48f431e841ba87b194ae07b456d47a18f620dd43d087c783da29aa3e0c56b102e1f9c93147b195de1e86013856b0f411ea61d988608f43165c95c47318b2e4ae43984371a6fe0dc223ec0cf039704cc1b981cb0a7a14ec3cd8799102a209423e87a109a51e8e3558e0319cd1e8632887a08bf317e45de47a18d6a1ca2374d37f093d0dd6374837518ad1ba61ba8c070a1e00841a29611217117e6b088bb686eb17e42b587a106ea1ba406886670cca585c68646678ad6199a374c7a1008217e437443758f4201042fc8cb5196e165c1ba80fe8f4317e42bd87a10f4655b463547a380822ff23d0c57b00822ae453e95ef2c751ba63748a828f2f034498f478d98d6555c5fe47859baa2daa3b2c76515dd1e06635942b18451df6330866517f51de61c587be8bf3143c39e85190bf11d965b5877518451d863448d048a17142c52880d314f912ce2d1869509664ba434186871716190465b47578d061a1c58b47558b2a37b23a9c683182117de0f185f68ea311fc535410383c6040a0dac1e703691d2e8b49164839307840e443ed8e320fb2375c3c327f9125e0f784968b4f0e842d3450980821422123c6eb048d046e145811a8aaf0f1c2ab4097878e025a365c3b30d95178e38685e28e9307949db4391875e0e42114c1e504511d1612f82c086e315bc1b8472f84be4ed220fc569083d1c761dc83bb18211b261b286c88e230d8499d470b9a9a555c664450f8082143a374ca7115021ba454246678306555c333853d0e911bb62b58569167d1ba62cb81828dcf0e8ca0646db8772151236bcb031c062b02364c3a505a51a9e0998d1c8ce70e8c9f14611a0fe57340b2450f8b4612cc17b8de52379091696292db084a4ab2111c22300a6013c16c41c78856071a0e8c68300150106020878703a10376988850e808f082c715804704f6) (q (ReplayFast.packedGroup 6 0x178e2b783a527810df61d1837c8b8f04a47f043f58b260edc1d3856d07e90c96391829c86231dcc35f813b064905e60bc8bae84b70a1c331870d04b60c3c2f1955284b71c34aa68311218a0a720c6c0150022063212cd05f23a2067489a425784b6095c12c826320a9095e92f825720f1096e94d905f04b649522bcc5cb0831047608e93f88aef0e941be4249aad21b4412445358a6a068c0cc90248a6b41840cb917a869f15d41809493065e04a435a834e8a27162c30844d58ca253e2263c6d1060202143f140958cda0252262c2870db657a4a7c42238b1e548411144b3861a138433e90b288ff1f2c3f5867288fb0eec6e543cf8e4a1efa1bcc30127610b2e1fc852f1891054e0a3815300590036575800d15ca11f4165837915da28a41e78aba86f3167c1bc846e88fb160c165859f0e8216fc1bcc51309610d9607c8ada85972b941b2821f15de166c3a0847d15da19841bc901b0596289c3d48a2e88fb0d94577919b018a10fc57643798cf203bc06790c686cb2b9439f8aef08fa406c1bc86950d060f8caad800705e60abc56b85b10a521c14059836488fb104439f80ef019e0de42d890c088231cfca83841088df160439f85be842b0854016445f850e4c6a1decffd2aad003657583bd00190de62c0837888930794561441788be1a0c7c243bd95c22b94404919b018a160c57783bb087e551c57686512ae50de639d87170b7d04262bb866106f2042490a437f878e08cc0428f9a86ef2af41b48ac281a70a4479340b9854658ca006caeb001a034c05c43398d2a436a165cabb1a022b6a069c0d305961cfc1bb40d3aab6001c30286770c9a552cb08951b067202d40698b1516862b2c58f8b3f0d0a04ec88d40d3aa96584405a80ef019e034c5818b13157e2c1458586850276424a19cc73f067102e6006837f0171034e06986591575034e3328ac101a61b5a05cc73b06ee2b8405c8ae4872f0d7456240b981720e5c56c40b995761cecb0e95870d9a02e433b864d0779104639d8338877b587436686c70316563439d954b0e265614ad78515296a50b42e285c727220f1c3798013241a45841de91f081a71e6c2bc80d31e650dfe572800d0e760dfa1dec4f509890dfe006837f0a525014258927885cf0a2c1e382e686ff0ddc00685290b024e143958705238e0abc17680b3233a28ac5808af7157a0eec3a443778d2a1d5c906436587fa41cc13092da847b2b1c599813b16350036575823d15da003433c83650e82395c5844365847a003433c8aed0e823c12067c36501a2033c55f4365944e034c516400d95ca2bb4330857706ee00348cd80c515b64854577400d95da0ddc330836506fe1a143a09209001a48321bfca2f04322b021b2ca3f04322b5211ecaef15da2b8457283a704790b4eae882d2844b05b4614417f818a056e331806b02a351143da40b18822104c224402b8056315c01581150b2e0dfc1de80b102a207bc0f18d711a8e2ea409b83652b0a346c25c815b1add0546015811502220dcc6a3864b173a05fc184856902a105fe2cb817f044a34421b9c597077e1b841b285350ff105466fc8d54816300ac1de80b103de30da058c3bd06fe0544058837286171a0c34e4253ab921944b0b40b1805630dc1dd825301620d140b9830b0eda213436e86850fe2301c731855717bd094e0158351183105460a883bd06fe00ac12980830252105c5b081730c2630da129c253082f15bc5b0425396c230dc1298c1882a30ef401581151ae2054418443bd8056045420b8c510b2e00ac23783bd0ded11be2cb846f0a6a0d94614446f82e61ca461444178c6a0dfe1bf802b0a1d0ef66148daf026e05b437088a118321d6c6fc9337189d0dfe85c802b06e631541bf8733186d0dfe015817310824c340138c0718aa210c988806b17e636bc3ed8c2886e700ac08a8c5086cb36bc0b687fc858b0b148ae435b82da3092124c77904e9081635f878282e7164c2d440b186023812023c3bd040900ae01581ef02e6135402380b106b60d9421a8ccc8163011c01588b910864c441bf8173016211f423741fd85221fb2058c047005622e442687f102e607bc2634047805607bc26a81150796044445c884d0fe2398c42388690b260dfc0b981fd0492105c1b995cf06ca322c6b386d105da37d40588046882f07bc2ff95ce849322e4420881b06b60d9412441fd805607bc45c884d0fe2398c420881b02e607f45f3811b082e36320fec37f005607bc08a83cb022222e442687f1108613742b581730be211fc25981fc8be300ac26a88b91082206c0b985f106d6157467645f186b600aa2d7c71d0be1142e5fe86e7186513560b98a6a88fb0c040de83c71fa21e342c7809129da4eeca20446f822a00ac0b981ef0ad611f42c985a9109a1fc40f7846f1845131e5fe86db182111f66a084d50b2a11f2259c30104160cb4503939888ff398c5f3447d83de186c2f8437f822a00ac0b9837e88df0dac1ea437f8ad60dfc237859316d618dc1d281ef274911be0f78bcb1ac20e941b282d30fde205c3aa437f83de15ac3b28c650b2616a4421874708de0dfc5b5446f8ad6164c0f785a910860c045b58dd518d50dfe2d7812901050dce0f7866e805700ac0b98c408697131c31f42a585da0d2a113c0ff1082210c986881b0f2d072e2e3816481071b44a74402b822a) (ReplayFast.packedGroup 6 0xefc2b48474883f162c04a830d002e1b440248669098e144c20f85eb0a1611dc40084788a172104426930d0fe2142a2f5c36f187517462ec817318b1142e28585bb17ee36bc5f6441f812a1b4402486690b160c3400b84c70a2616b442687f1083e2fb45f786c916a9107e42687f110861d1c2dd8511083d16ee31b85448aef04542e84533822a1b5c3268ace8a030c043fd40958b96173404a44c58dce2f4a25ec71b15b1119e18087ed079f000c19743658ade15ac565433f8a460cfa1adcfd101210b8617282e10c4a062a198c5bb0a0108fe0ca823e85fb19dc59d420f841e523a10bd18b253206548a441a78522119a03ec05b0556005c6f2807d15de557c2a38df9098605262c992b91fad01f66f2802b029207b4aaf870b25fe4de43948a54808f173c2e586f2802f0aac02d807d002e085c0d38047079d069e6fc81a6842f58440d3cae7073a21049868fd715dd03761b28a28808f15b42b78ad2802f01f4155805b008e0c04015851309de005c12a8dd9079a1a4436e81730dee582c3c28842802f0c04015851309de130c0b986f71082210c6ea930d002e03747eb8b6a81bb0c0410b83c3037a3f848a680850799005e0b988432622005c0358bfc808f00ac03e82ab00b6144c0dc856d02e6210c98888410fa2069c0108c3302da01ac5fe841d16d603746ea82f305fa011c5f341b998620dcc63541a7898605cc37b80211086211462f8c3309ba4c443a7963900d62dac5fe8fe101ce29ac09481a726722f9c35a82f3037108ee5b48c5d093e2fea0ffc06b17e9023e0358bec80fb016c155807d0662023c57083b90b261884576408f811e08ec2c9869102e621343f883b9277e189c5b4408f805608ec0ff8173187e2d7442188472c720ecc3a39311101a30e40e681cf0e421c7c09480c50ca21ad40a0855b17b60fdc2008c35011e18f4219433185560d6c25e8ae106622aea25ecdf915ce15a41e7c02115dd0d6e03e83c9005508ee97f802a80fb016c155807d06b61a4411d435b847637e4261423b82e6210c42693110fe2386c5f7806b187d01f602d82ab06b613bc36885930a6600ac262858b00920c04041907f0ca219a433683cf010a15dc25e80670c8608ec1ab943900fa18e433f86a48aef19541c883b90bf914ce55d8aef0aee2b82262c59306de0ee4313847996d60dcc5ad435b8b1e41fc36894ed0ca2016c1558df906b60c041978201072213145fa847917f90e4661c847918810d6e17b835a86df30941b98c4086b70aac2c9839109de061c15587190b26168c1ad91730a621bf4383842322de45d48b886a30bd61b0c439885b1e960dbc1b38c2486b705b41ad8bed06fa30ca20fcc39093e2d721c8cae115b22b9c1dc841e80b7016c15580b714ca087c2e48b650a6614245fb86590722410c628475783ce2daa3aac7550a9229523aad56d09762ff202dc51d00b5176e63585db18b91cce53481e716d1018e0318bfc8e4b2dac5358e7317f919d65348bfb0cea2da202dc05b0556045428985a300821c940fa870b0e1a4de4394c0c50a911c9639186f7008200842368bfc8e471444261471b88da2bb2374c46d25f21ba462e470d95b207b452a4549850e1524035470b95da07b453446f7804231aa373c06b17c91b8e53581ed15dd1b5e0158b408d2315b42b78b688c7f1a4453445fda74a18fc3ea405b80b604422e8c02b15d111e62b4802080b7105423c846b00b5130e2b6856918b9016e2d1804105ee016c8de44799bca52ac85f44158a3a0452204c46d187d0aae5ff80998132058414c8c11081205a4a55814f03aa301c062847900820aac6058c010cc2105223cca572956301c4408be88813102460744159b5e1f0445244098532151c0b44299980607c452b41618132058460884090532165c2b685090b562104421930d1b5e300415583eb16ad102614c82cd181d0a662e8829886c7165cb1d4299981e2fa460885470a26165c5ab8299180d0b4e25c812f0d6e02c42618bc90dc611e20b0c09902c2102460183a70ada17f460481550daa4bf420a8c0106c60b4a2fecc03074e14746058593073a59144218c071f024bfc5ab44098ba2058620486d71806303c52b8b5707920e9460385fd26fe058236bc40901320acc60744098132149c6018be9181215a407d8c1087df15b41f742aba652153c0a781bd07860c0427594f5292505a65ab81e714ad026604c8bfe8293144c015409982d22b6c3d88c110056144c607856d01322d5c97c85970bee302442183eb0a22302c1b98c008133165c2898c0f037a58ec5f48509083a3f840738373181204a40a48c012c3e0f0c18086b5042e0cbc8a68003055653d4193808501920264204416995b61b5c0b4463387d6210a0b4c16918062d5c608871d0c651b662cb93a48daf00ac2c685a31bca4bfc17b91c70e863c04a7645d188da2fa21d7c3af0ba101a627a801280b7040425a90d10846115421d8453088e40b48dd91bf2372016c30c80688b7716ec0d0819b220d14068139063032a405a157c83f02aa0abc28046cd90860e72157c6d927160abc6cb46999082210c98693111b5e1c2c6a3468980d628b233bcdaf164919d6206959e8ccf15a4184464d9c062c3231fc1e90c4d186e1d1931c86630e940f4856f0b2a0cc2309c4f523e117fe37087f887230a1c1c845f1876e))) (q (ReplayFast.packedGroup 6 0x102e5ae8563187110261d083d287eb162c37e86f91ae6135c39343cf8f8a0f1c0bc802c879b2e3c545959f19790de60188379173106ae0d585aa876f156c2fa86ca86bb07a420d409187420242182c28707420d7423f8673060a1fac35a937d284657221d7c3b727810df6ace8cba86f300c4549959d198d0dbe5d98daf17350d8e6d79301083507f62c984f081230d7423e408f8d061cc2012c683004900c6018808f0ad202440fe8df905c32b9c0f68a628123023c2b393290ad215bc2938b62811f00c4048808f1bc902be2c983ee811f00c404881fd29560c0c18680af00b602640e885972aba03140a78df92afa023ca7494930a5e1ad410085430b4a210c9be84dd2a8a0b82181cc3703e22982170cbf50c3630e2047c4ef03a2165c04740af83fa02bc018809103a2165ca55957d0a3a0444047c5a5011e1a64133c1f114a907f604890bf0061029618180a483a331040f88a6a822b045452881e9154904560f381f117650246186809100fa0f1401893670e1a557c0de854707be1c2c37183b10cc601ac4468895261a1ef408a80b71b5e04b428083010dea07361e78886825b296c0f68ade822b01ac44a87bd0cc6557c08a9379018a22241c08de0812304b41868091029e52ac0ea80c5039a02643aa854917e507360228090804b0ec40124091806203640ab812d061a01ac446930d01220264707816194d6566c5b54091825a00c40ab806b111a4c343319367078a55640f98091006205840f38a6b248e296a0b0c7a116d5024618093d11fa202447a98f6308cd055e5aa81e714a904b609694ab2afa31541868c6b0efa0fcc0228098825b00c42d187332a06149c36882490e7a144cb1182710a5e09cc2058543096e00a206cc5970eae57ba018c1570ad215bc2b3830d0062016c2c98161002e036485c94ab0d21036630881cd039e053c16c812d0a4e031410080d91871073e5ae837d16d507362938bf482af073c0e6830d0062058400b8157029e075439486f682af0c34018805b0b2616a4421874702ae05820e7c30d002e00c402d859302c255f42d488430e8e055e0108156839b2ff418680310042058206cc6db2bd2186a018c0170a4e00c205dd63b16d1023e4208843261a4c440479557185231446d78c56811f30c46358daf18c500c605d8017006255f426180af039a036405b85930b56210c42693110fe215141db808f1861073600b8bfb14aa2fb41db93cb027314745fb40bb802e00c4abe80bb008b4d9c02240bb88122fba057c14f037a0c041e3835b29d101160a781d52956503cae6837902ba011429780ae810755f400b403181762ff405d86550062005c04181d08177195405d813916ba0b845b540bb8caa00c405d8017010618dc06c95f30bf902ee32a80bb006104e6a8d80308177005c04180bb184a144c3208c2881770364af9959b0b5202ec4208513261a31046d78c3a81b3147400b40bb8c822982041c71302a6020a018cbc504ce0d8c5fa8bfb0b2a2d541d981b71272005cb2292f91082210c09e881b10561d1c988865d0ca607340e781fd027204bc26486b70a3a12645fb80bb0162036427c87710062118c34084ae86c711b41338a6885c3165c1dd85fc84d3165c1dd85e284cf099c12a8b6884cf19d4ace85ad1082210c98683eb17da491c5fe42478b2e0eec9e0423b8a3a087a108c52f17e107f689295fb16a9054e18093d102a606e60e081fc812f35746d78d98812b09cc13482e0802f025418680170b461e1c0dc808d012e157c2a88ed10e86091c2b041b9830608441868017012a1e1c28481b91bf21bb45708aef017e2b7a0dcc593037108461868017012a1e1c284859303064bfc0dccae114522b7c2f88aba830700ac04a83c9061a005c3c385a30e864bcc015809507920c3400b87870306164c1b781b90c6e18820c1c5090129055e5b58a6b2b262ff204ac09502ae15dc2c9802b15ca2bb40c18ad882af025425e823b06c6520409480951bf2130c0de830d002e099c0ab85950ba2210c42684dd26221fc403581ff17ee2fbc1fa93391cc62fb435a8bd3078e0c042ab8fd1065e08440424157861a005c0ab846d17de17845f6426784760d8c04a8df9098630fc5fd83a30b2a099c9d24363812a12f411d8ee3012a0c3400b83630ada0ebc05b81731082210c986882b262201ac1e6808f1b5e2ff21e6c593078a06f41808dd91fa20f340ff43af8ada0c3400b815708da2ff40e8c1d117d90d8e771830d002e0ebc63185930b5a2104415836318c60f140de83011bb23f4462e83cd812253a42338023079a0a4401686dd28c654f21d7c30d002e055c3918c6b03a230c2133c3bb18d509562368b548477025425e80950d2211dc133823b17ee2d545fd863302e508eeaf98691083e318c5b48c6b02e608ec42182550e8e0eba23bc0950d22099caf98363083e2fdc5f6837317f9107e9c7806a86c706e4631423b88ee0d8c11d4267812a107c2cb826716aa2fec2fb87d688ef1d1c3cf8843113217640358c5c84cf02542888266883f02543928c6a84cf1a44374846d16d1025618680172a3602540158ae515c22b64577856b01f50256289809515c22b648f58aee812b162c04a830d002e1b440248669098e144c20f8df908ee099c5fe866717e9099e2dd87ef102e47ac1338c5e88ef309462084759872) (q (ReplayFast.packedGroup 6 0x150425542e98ade177a0f4c1e91086213417387470fe2158c1ae8d5c85cf0eac4218ea310990b8e1d09538812b180c04a42978b2a12b2139c3ab062103ee0f880fa84cb07b42d6425b8aea4bba11bc00329e908462e7837e840b15cc10241fb83d6398a0d7c1f12b9d0636376800c830700ac1b24179837e0b9a0b1c18f030501f6186807c80b70c3402d4099861a0262015c18f005503ce0f380f282af15a42c440ab8d0602aa021c44710e900a6acb876e804b295cacd8b568003149c0008bf5000200940188beb17fa165c014800917f500a62978028804b00040188beb0ad22d540ab85630e8e210c2d5859717f900060008c5f0086317426180248087010c0b180010e7a55a41e295870ca2317c1f98c0882c7058c0008b63020e566a0b1c00114c5057606887b481ef0c5c18a961e81b303142a48a568177165400440af8cca549a000c52f0001023e0f385e88003147401880010052010caf980af0b46002426393670f76027c3bd402980861cf46fa95850062088c2d184950ba612dc8fe81b10e0a023a000c237000200a406c80bb0b2e1c945e840d9a73a19d2014c73301b20fba000c0432a0614740218237042200a4000815d0e7a497428e85690796063cab491d71da63b3c90191a3076a57cc187872f062e16a48909211108606c4a8e87470e9a03dc2b18b8682bb0004127851d0e7a15a42d185430a6e18d42c984b9011e06c413581af0b4a210c26e81fb0d6a1be4267887f07f205740b184b71d822e720aec5690b4a210c26e85a30e7a07ec35a887f26fa55a41da863507520f2c0c7865102ba06340bc84b683f71cac975858b096d063697091490e5e4a620bcc651075215a424785a51082210c9be84dd09a621fc0ae831506263dd47bb82972175057690e829d0e960a1c0bc408f8c6a55a42a1873d01ee11c404781630805000639e85a30c861c1400084b725d503de13f956103f5023ea708015002201540ae402980861cf40c780310b4617d4132827104e6023c13982710bea1cf42a186350052063407b84b6846f08dc28e825a84cf29640f38b5884b700c405742378ad2010c39e821124ba0aac2f38378831b09c49fb957f031a06ca108c0430e7a12520ebc543188631342bd8c04838f491c618417996e24d9c5c240af983a02bc610408fa3c6410490181c72369010e0218bef0a3a010c61d85930086023c0bc8849187d05e6047841f008656149b880c50252076409ccc3902f214bc61a408f8086023c61b40a18752080c0504043883e010c0478bf303ae04e40188beb0742164c108964517f508460ec958526e22fd409480c502f208420ebc04303ae2fec0188beb0742023c5f9856b1cf611f444b41d7883e010c0478bf303b256149b88bf5025203140bc834883a3165c0eb41798ad60fe40bc88430b4a14f429d82e282f3204426e845080871474021411994c608d453440438a4e010c04795f302320d140f883a32bad04660f8843518ad010e02181d9083d010eaf9803114b2298c021800914d1010e0888a63011e2aa4af9841f031e00c4ac293710252031402185a4813f30841018be4808721343f8884710d2210c26e937d10824c341d184b909a6134435a95c90ca20a84350829f0702010c08c83170e8a36bc611408f83a22fbc0e8809f083e5644b1d8c3f1882149c61c85690b5600844208c03261a023c088941f076a0efc61286ef030205e411b408fab22149c61c85690b56210c420930d18821c3c2c681bd09de12e4afb83c704b60e0c3ee845d187215a43898c410b46168404796170aca1b74328817900921b1c260425b878e1fe436e81790f8a08da0e8c52704b607440188beb17ea2ff4123c3a10ad2091a12dc1d114a908d61f2839c83af0eec19d41d1813e07441d18527260a317a0e8c031013e07440eb83a30ad257642ca800918d5075e2368c2083a3027c018841f0b1a106c28e85690746165408885ab274a210c426838126fa1fc41ea81d12c3e04a418a8fda83a31ad418b84d52b91027e04f826717dd02861af831e813f028404f84e1187d027e050809f14ba1654283845e813f107c9b89585028a039405081d9187200c41118a5d182a168c2ca809f013a08d40e8827f0d0618ec34f877710d9027e9b89585028a039417d900104060ff425a809f208a042c870807708a64132050c41f006207c41d18a5901420bdc52b83b9050e0ba4534856d00d6198c2a4889529aa03143de825b03ae53e479f83172b023d22174c1f10142295c17b803114b2107cac29371044604a40a280c501ca0c1452d82e9096502860f880a114d213860358897102e15b43f344b38b460bec80083690965028620f93712b0a051407281f10062088c52c85a301420ff41019001046a02740e8827f2a221a0c2e140a183e2107c9b89585028a0394018822314b2168c25a95711e1201242708701014113862d182fb08ce400226bcc090ee60aaa264c6870ea5018e0318c10898f176c60744af80d631aa24ccd831af64e74692445f9806117c620447f9846009c155447d902e1f9a231cba50ee62e7a1bec03106f9107e20f8b5d17de567452e441f8a4e42fc231856f0062107c20d4463a17e118a23ccb9904062de223bc56f0ad62d82233c36909c1118e5aa91eb16d5107e2d688430e8e158c5fa80fb18bd106e5f591eb1845) (ReplayFast.packedGroup 6 0x20c046824d002e0c242b5949d163d0236046826501271cf42da408d849a165c0418017082a02dc0468227163d023620a80b7049a020c046809305fa03fc598408d810602342c7824d0b2e008414782652c221cf4b0c925d031a19442d5884326fa2b94228815d15ad0a3e01087df04cb020c570424d81062bba10ac0e705f2053e33882c28107020c255821503b609940a790b90776164c3fc85ab0dc2210c6188edf1851053e126821503b6008400082650b260a2c16981bd029d0996132824d042a0eec147852706890a3e00081db0ff21b841598c1284cb09343898215004200040de878b07f50936a4e821484370a2c0de8787182a053e0a7949300061fb210ccc372bee03fe3c980fe842b12ac0ed8593004200043c38227186d020e000808325fe315a041c1db0b2600842b585ab10864c441068c4101063b5c6354083804200040ed856b0b2616ac1068c41109a1fc4420881b01060f54611836907422f9c152865e841b1e1c000411987422c12046ca29037a008400081db0f0e04641068a6b14ba0eec52c8a69011a15b42ff8a5a82330834293811903b508360009505041a149c000802105f21854535420d8002541452e41db8a1200020e7cad30ac62d1a0d5cd6f036a2eaa0c4c5a303110586015858b02c200943a384dd1c162f1c20984d282e300ac4288bd1178e162c209880482c304d40988bc682ab21440a5c4b3176500a638c8415043e164c2b68d8b067a00a45e341419566294407dc2d90ac50326064841515aa2d0c51f83b9035503262b7856b177d02665d98d750ade565c2ac40938e7a19aa042ca6b15de308c705874710860992031c5ff16b5016e28485931482298c1ce82350c2e210c52c8daf07d6296a012c56f0ad22f1a010c0850a12018c2cb802500422fa4b1d8c0e804300842b6863e804b018c2cb80850a12024c02d8585013203240128be88193165c01083f30ade19445aa9619039d018e042850917fa032404c806318d503262ca816081330214284805b098e024a042c05b012613842c980fb0132076c1558adb10a204dc5ab85ad1802210c422884d26221d3c3f885af18060f0c0a08c0f0ada0eb4b1d872117d219440738fe10252052c0d48bd505e63a3c15e80c907260a3c106808482830aac2d6884d0fe216bcb088c0281f7164c02d809309c203ec6118031002e055416b841d18d61a445b5813d0b56194442188470e8e4c4440686ab224a031435a81410a4a156c5f38c4d07ee00fa07dcc1100b6024c270809915de21445b585ad1086211442687cb26221d3c3f885af188203ec63584af0ada0eb43908bfd0ca2039c7f08129029606a45f382f31d1e0af40648393071a0a3c100820d010a27bc6194085847202141a940fb8b5a211c434877f1082206c4288b6b037a13bc2d187130b42093204cc52700b7138404c85090002016c2cb81db055630245f48adb0ad2176401280fb026a210c60187cb02e204ac607417197d20ea456d873d0c6a37d40b88c0080b70264284800100b6138462f8c2317fa2bbc2b4812b0752023c09a85ad18d62dac421884d0f961fc42d78c410e7a18d46fa8c3302e31ad438840998126138410a8031013205c410c84c3004105c600b859312da317c1ce8841108620ac3a3931109aa31aca558b6b1baa4dec35586b32bda0c0435e80cb018e194c0b88c32842b024c27082150436130c01082ab181e08d4604421b89c2024c10a82190002076c1558adb18122fa409b856901f6300431a8c0284331ecc35a81db0556302416f961f0b8e2d5a10ac5931822317c6118569046a08541b8839118d62dac2558aef04362012049c4d7082a57cc01584e10a0e315c6088aef0a0215ac6f6884d0fe2024c37b821903b22daa049c00101260abc6198be71256584462045078a16008428390b88a1700ac1558adb180e06d40ec8b568a0f0fcc32890d48a0300ac6118c5715de37b4421874703b213e63fa8b6a89af1054af984e1068a16ac4208843109a4c3440d874726221fc426b80990042157462b44d788fe13e42808e0f09ae303a280cc5707fe31aa27cc345042a00ac27c8e0f15b6301c6018001036a54145ab42158e3a085227cc02b18ae304457787f500022daca828c4107421ae2270d5ef14ae29ac7078cf3114913561e48030898f58442d182f70b6a3c0491a804888271ad439e872a842b0e849e041538372054c180949327a20852169cc190cde30820b8c59509720b4c209817109f111f61b5847c885f15b421785aa875f0ebc5ad44bd96d2178c53444b7800228b40958a7689670dac0d744ad987e58ec5f744aba5fe000221ad2ff00550b663a386cc852f2e6c3fa8d46849b161c2d193a90d0e10d4062829708020b6422e824c82cb04840b2447d835e2902238cac70fea2cc2236c001160e566c563445788ae2a7a22fca730b2a58ec5484453800200c456e445180022b62035c843262201ac52a44358d0e4ea414b869d018a117432893270ac9107e0008aed15b228a42a4956d018a4de428743ef800212f21f2c01714610dc60f383710ac50ee62c9859716990e0e34b92f886ff19f425281dc86f3564c2b18cde86cb148c9544347900e2b7a19dd5690e650c7e52a820314a50c5e20c92070bae179218ac35f068d0c4e11e86a7062304c409a8baa861f35341028d48860b))))) (q (q (q (ReplayFast.packedGroup 6 0x2cac062814f000105062c580530b5a2104421930d02aa13741b78daf158a2e7c2b4814082ab0004029930d007a0dba07fc06b0b2e014c07f81db02ba05640aa415d8a12076c029856f0b52210c3a38e0b2c1a158c06b959b1615055602981550c6a196a0aac06b0c6a165c2d488430e8e014c20540ff80d603fc1d0815482b3055c2b483511599055e1dd83a10db105561dd810fa36216b207fc06b0b2e03fc087885101f628e4599959b02322c2a087c05301fe02d403580290c6a043a0a0c4130f0504663ed8020821f13bc2cb870f00a6168c32d8923158e292c5d585a90622201425c8843108a448472586c10d761f743a7853107ea1c1c23081a90846004c88b86df069503fe01485f3000103060298b5c80d70304029802500d6076c2848b6b01fe1d1c42185a92bde024e5778bfd06d608a2035c0c10796014c0a0806b011a055456a408d90a2024a035c053004a164c2d488430e8e0304014802100020a2c33880f701f6156406282b900d60bb41b4808c81ef014c5b540c1881a00a407b80c103b614240838021078a014c07f8bc715aa2e9c5c1813506c20bfc1d485ad10861f2c18e87f708f1041e0298bb3154a567466a40f780a60094b1580290182076c029862d01fe03dc33d40ff8a12076c02980251c160de451f40f780a600841e38a51178e2b540b0853b02ae1fdc5bc40c180a6009438c85930b52210c3a3862d02e2020c56a809381f62d22041c03d000100a60298021082a2edc041821f0b2616a44208843261a1d1c98880291b5e0304000809307420eec0e8876d06d219fc07b8d8d03d2118a07bc0f701f60b9c65240f780a62dcc11a8b768127020c0298bb7082a087c2c985a910861d1c01480c1013e024a060c415043e00ac02981cf046a2b3451c81b5167d024e20a821f0052014c22b81ab01f608d45d8402980a6188c11a80288107014c5db80830b2e16a442687f10126029e1dd84088127020c0298bb70b2e16a44218747012600ac02981db0a1214ca049c053176e020c2cb85a910861d1c420930d005636bc04980a701822b1451981b51651030601083c500020bbc1f040a7852e115a049c053176e020c2cb85a910861d1c01580210126027c690873d05de0bc4a6b80ef0c16033c2ac90af217603dc566409f841a0082049c053176e165c2d488430e8e210440d930d08ae06ac07d84bf1751020e029802b0192076c0418140811b014c5bc80fb194d020e0298bb7005603240ed85930b52210c3a384f918ad014e041816300a602346118597005658ec97f8bea811b0234029808302c6308408c8172811b020c015808d25fe014c041816308350236029808302c6023461080830b2e058c0298c1b0bb2020c0b1805300561634423886901823052046c0530106058c611405381060234029958f092d0236041805306d606bc535406b835e2aca029c09f075a020c095856d00a602342cb802b004216a406d88430ca24c441f3806b016e14440ff406b81260084041802b00a6027c1d6808d01b619441f385970ada16a4422874f00d6163409b83d72c7604a40d4936718dd024e029808d013e020c010802b075a036c32883e70ada165c2d488432622029c291963b0042020c0158053013e02342cb856d0b52210c98883ad01b619441f3806b10821c7c422874f261a1c642c68163031e2fc4045809302d6043c1bf84c501660db40d4831b208d029e041812b03fd027e05380532c220084041802b02c64bfc9b38bfb2b2a2f9404f80e786da465a053c08d0b5a2104423930d10d2029c0e38053011a020c015858d01835864328830a814f01ac2d680a702b2014c0468597010600ac2c681630042060407f8c5d098604d40ab8be52c2e0bc414980e70ca20304a0585f5093903fe31a805281cf21143a78841261a0bc4087823302d643d413c40a7811a020c0c780b7026e029c1a38c2b18621ad42b48252814f01ac029808d010602dc09b8021031e00ac0b185ad10824c3497f80a70b2e0afc31a8c5d098604d440281bb02ae585c36086bb0dbe2f9432b82f1021e08cc11587a7285a44a2053c08d010604dc0298bfb0c6a2fb2035c053011a020c0158021014e0eb406d865107ce165c2b6806b0b51029e05380532c2229a2053c053011a020c0158021014e0eb406d86510cc60f9c25b40a7814e014c0468597010600ac2c6802114c629a452a85d90e7a5864421925d0ca24df43e586a914a5029e21a808280a702342cb80ff0e32020c2d180210056058c1d680db0ca2014c256828b01ce0aec15c82ed014e0d92029c08d0b2e03fc2b685a9108613741d680db0ca2020c095871902c600ac0c780212c76333c284828b01ce3f8415d8137061e014c00183c7039503fe08380ff011a020c28880b7026e309207fc0ff020f041c0ae81738a2202da0aec107187e0466041802b0e2613bc0de85a326e2561486a84870b42136a083cc3f010600ac0c792ff02c6088ca5a8375060e00846e382fb17de3a545ed40ff811a11d4612408d811a020c095818f01fe0fb4284851119be041cb1d40ff810615b438c802b02e64bfc4219311095e2ff2049c08b07060c640d2408d988231ac04180930055020e04683ef25fe020c00b8add011a020c126859715da0ffc572408d804203fc10a824d011a0eec04180172c26151408c83d281ff) (ReplayFast.packedGroup 6 0xc4010878704310096010800b00620a2c00b87870b4600943a18ed11daa1fb201fc0290016005c0ed803100421e1c0298b6916ba00941e483bb08ee018a014c0f700521c640058031002e00843c385a303b6164c3a18ed11daa1e2c5358c410c6e178a014c00b006200a41e48c6a805303dc2b7800b002e076c2c9803100421e1c62b8a6b1882137c2d540258e2605e40a9400b813202340428083012e05dc2cb8093011e15b4012802900a6008473985ab027a2c1465f8843108e19443a393110efe203435986ab224a04a406286b50ab60fdc20083cd011600fc2198c6d0d360bc40898731001603d436e854b1971026604280830132023a04bc085011e020c38c80290132117a049c08f0106000404c8084811f024c046c0291845020e0148c21004a58440418025005202340478597012e566c04f80a703120282053c2691975027e01582691635025e2b7802906122a22047c56f15263514591802b011e0624663408d81060094014800103b6263442088430e8e025c046809f014309a4691409f90364c340ed8593000215bc014818904d212fc68d408d80520094041800103b626344218747012e164c0468a88812f2a4c6a28d250fca062469b4083804a00a40298b972c22014c0148b99171a0eec012810f07462dec0c4802b0a4e2b0a012c085010615b401285970052014c2d488430e8e1acc04b80990002035cacd8cc10bee2c12041c0850ade00942cb8029004216a44208843261a1d1c26e80830056027c05880a70a120dcc05040a78ade00942cb85a910861d1c420930d00520304acd80a719810306539849f151d02c669d80a78b72415a050c7b30fb61ad412d8d12813f021404180a10ade00942cb85a910861d1c04f40a18c96009204fc02b0052014c22b8d230be60df2041c083010a15bc01285970b522104986802907ca566c1348b05163614246d781191631020e042856f004a165c2d48029012e027c0418c20813f000401082ef10824c340ed8daf108620443a3802909d6344454380f31a25025e0128093810a15bc41a8029182902361dd8626810b00a40298b58804b00a402985a31526271c69e8b99004a02146a28e730206331c59185090b26263425c813d01324dec4208843108e19743298d250e861ad435b882b0e8e2034adb86b30196031c09784cd016213dc36e87090c7614bc2168d2c810b00a45498053004a2e6469e8085164600ac2d6808f1086331c26e85090f661ad412d408580a600940148b991a7a2a4c00081db0b26263425c88430e8e137404287b30ce21ad426783f7011a00f4692408d836e178cadb8385018a525c22e9372810b014c0148b9903b6263442188110e8e210454980f31a6d01ae1df85fe805301ac01480530126023404b856f075602142cb85a910861d1c9888e0b0ab258340628129013e026406d9125019e194435a80a12b360edc58440a1a6221d1c7058688813f15bc2cb85a910861d1c7058021147a566c3c38b10810b023404280968133008428482ef0536263204bc093012e02640298254812f01ac04b40998f0e008204bc05316d1024e03580290b461d0c19f406b80525844046806b0b2e014c04980970ade16a442187471c160264134846c813315bc2cb85a910861d1c705884d0fe228b43788a34812f01ac046809300a603041dd847d00a61e4455f4093811a01ac2cb802900a606240158183012616a44218747012e09a423840978056165c02981830b5221343f880a71469024e029802b0306055c563406b80525844014806b012602642b78097020e183c04f8229162605f4666409f8ade28fc0be8a9a813300040ed8593131a210c42687470fe25844029818901320d746ac87e51535024e0358029011a024c08c87750ade28fc0478b12812715bc04b8107012629aa04bc0530a1221440c480c8811b149c014406b80525844029852715aa052c528402980a600840148bc5013e01ac2cb85a91082210c426930d0e8e1fc404683ab02ba382c2ac85631b5e031459580970002036c4d0865104260b0c6a4409f80a600a45e2802100d6165c2d48843109a1d1c3f8808d0756382c2ac960d0ac6031404f81cf01ae036c4d08e770ca2084c58582c30479027e0298029178a01ac2cb85a910861d1c046856307560084000809f01420eec0e8876d05ce0da433f8d8d194902860298029178a01ac2cb85a910861d1c04685631af226842d187430a7e4a62046c02900a62f1403585970b52210c98881f880d700a4035808d03b602842c980fb093210bc6cc408d805201ac046859502b9028603580210002076c17780fb131a0a6c6cc406b80a62f1c5e8812b046a076c56a40298052014c035859701fe05040ed815d01420e8409a9613065504d61b58396814301ac2cb802901fe05040ae8053014215a45cf83bf0b210286029802900d603fc0a081db016a165c0ae85090b1616a4420930d0142053c09a9247173d04d6014806b0b2e16a4422874f10861f2c420930d00a603fc0a0815d0a12162c010813502aa06a439e925d0e562dc43038b6c82ab491c524414f80a61e741888361221d02862cb85a910861f2c0298021158a2b1c55f873d24ba1cac55e86b5014105062cb81410776189c1b180531492091c5cf4141804205042b7885101f626344208843261a1d1c6d785591a92)) (q (ReplayFast.packedGroup 6 0x94342808f0202024c04884f321d5024ea1082f30e0e0a02048c631272e01ec0d9852702cd023e9b382f30152023c080868a811f02749b3802905e650a404780f921cd023e05484b4811b4d04a1487010d2502160008bf880fb00045b3406b8016145c05b4063aa22317a02dc001045d015e1368bec80a71234a7f404580021eda020c0011891009e005851d016d002e005802700821e1c0224041800201040139575045e0004013957514cd0106abe80278a5a000460f80570016009c9b383c503b2016c3dd806307be0104035807d0b1a4de41eb80c50252014c04186632a6d020e0008d5b0ee6198c0a8405380020eb46438ca300a632ba03ec0010e3219e47a2807d04061d7c918835f1aad01f60008c87195e0ef464f406b80020eb46658cdd19ca014e35f857300a5018e000802700160f14ab48c6680b7002c3c3802680af002c013936703b21e1c21e804100ae016c031806b26f2053406f86fd079d01ae00082030ebe314a031c00126ce2f8a02dc0010f0e2fe202bc001004e18d4633404180022abc5378a7904060ea439e8ab50d7e15cc3b98663064a224c44a83870f9a1ef41919243053d00f600080ea804f000401e8026805b10643148316804f0004013822f1569009e0008027001200940488c2e804f000401280090776166c00583c700b6088c02080eb17f2018c7a082332b5e4dc4013802d01ca0a4405e805718a5018e0008bf905f6119c5f14041800229e41dd8063008229ba031d371078e3d04119806301be0394051817b08e5018e0008a790b1e2aac6ee80d300ad016e000800b004a00241dd82f918a6507c20b88a701ea1fc408d873517c5015e05782ea80830bec233400b8a5a0004606800b0082000401f8547295600c400b813f004a042462940539ffa1c7a020c001001600fcaae80c529560764020800918b6314c00083a7059611ea020c0012afa319a01fc001183d00f638c822f14cd002e2968001001630340ec8c5b18d23f1c3b9400b801614b4018c00118cd002e005852d005100ae264928080530004606400b8a5a000400580250b36299c07580911c1e30bc45381d926e256143f88c5b028a0b8c5f1802701c603945fc8e5518a5009e0bd82392b0500960008c68801714b4000800b18ce00860008221002f0004533400b8a5a002661e80018002002c00481ef03e228a2000c00b00120f2c2d19661001600240f88001008229940ec8a6b07964bfc1818aa903f9002600580250012070c01087a503c62bbc1cf8016804b0004010c0090386002c2d1966100421e1c0b44021801600240f3856f0bce29aa00bc009002e002c0e1955e802f002400b800b0002070c2d196610e660b3413340178002005c3c380090016070c85f40178012005c0e1800b0e6605a400581e714d600040208a650386009c45087d32a0618d41798a5b2ab21b8418a4017801600240f38a7f001600240e1811503ce00040208a650b260ba2004c009002e557c00540178012005c012802126ce002c9878029005607b497f937914aa00c4062815b14b100a60059367261e00f401492ff26f205fc228403d8f0e114a014c00b0a1e19842b6942b01762254170881509421b4a012c009002e002c012802b03da4bfc9bc80d914a90096005807d0e322b6c20f804125fe0ee42878aef021221841d68a30804300246f2800a8013005c004802100021e1c005816916d6000438c8041043e15b40a440218012083400b800125fe1c64020821f0ada008462b8149180d00860ec802118be12ec60440218ada1c640008041043e164c2d28841261a02ec23f955d018a210c40892ff0cc2050c29781d68013005c00585a300120e6c52540098e320004020821f0b2615b40ec8009187202ec2d2821b10824c34afb400980024bfc0048c41001630dc08482988013002c00081d9151a1c64020821f0b2615b45528a9f00121694544884126524c342a78e0f1b5e015c53f4017804a008400b80290e66002a014c00b03da2bb400081d925fe01046c480b7187e08340a48c0e802f002c01280210052005c396800b007a05a41e2833a807b00040208b65007a17e40a44017805200940108017007e014c018800b2b0a04a49b880c50b1e07b456e84510c6a58649b38adf0ca254dc56b4053807e1cf480d403f8b1e002c0f68adb06b20fca014c0250016168c1cd800b1bca56140949371018a00040ec92ff027230da012c0211482002c01280290e16165c255820d24a6177c54140299546009601280170052299420a80410062088c31a803f14b21cf49b39571063e0ff201fc031001656140949371018a165c52c8a57145204b452a802706c20bfc1d487b9113e19443e583212b9100a600b802925fe00c431a800b14b228a409b812c805300ac5144025801637942cb800103b24bfc0208aa9153a13c405b402198d62dac5358c41001607b45778017aa0a0002005c03f0052002c018801700a6018c010852704d2016a010c00b0062005c0108787004a00fc2b6802903b601ac6124063801600c400b80210f0e014c012803f0ada076c2c98b5d14820e9c1d7403f807e00a40058031002e00843c3805303b6164c0128063079230c461f83bf0979018e0058017004a15bc01481db0b26018c1dd85e30016005c01280630052076c05f8a5a80c700a4005801703b6) (q (ReplayFast.packedGroup 6 0x2340fa40d18206093c01f802506be3f043428f928183005c0468787020203040a78338811b005c046808f00661e1c01480250a3a17247eb88a310d200a4068863d06910346342869e819300a48b68024818303e401440bf826203348868eef213102ee0cb901281630c4c1888b8c814f420434d9082814b187c97440a3a5124a3c213905a8143093c271409f826603ca04ec66306821c8204cc64f0935020e22193c680db139408e404f96722c6c35f8b328093456c81c8193223101161128c5080731534a0c40218b021842001c02100520bbc0778017009202140368039027e00c400180f50cc639cc05e81d90016013c10f889510d24c1c28d80f0800701b401c8031027e000c101919706be0bbc04e80451ce601f2022c14303b202640228082813b051c33c919e808b0314068937903aa04e407b8119025e04a406a403980da00e40a1800b047500e601c82ef008a0bbc0bc40998016163410f83d7028a060427f403980da000c04c809f02e638ec0f98039014202749aa812c81430ec405088950f7a028c0958135019a0a841c0954681474d5401240a187621c843f985730175027e06f80e30ed6038433180392bda4cac072409980da00f400181430e064d92036c06d05de000c0c7941b0062009404281bd0cc6026401c935502050266042818f283600fc022836d0ebe48c404b9379091e0ff2036c2ef000604fc01f804501cd013e075844f01e50126077808e80730f14180835b065d00ce01e801680070bbc01c804f0f76000ca9287e100663bac2528445040201243318149018203ecaca80d304e61afc163813b04c6452a024c03d00921cf406c4049aa4a1f84019803d1dd61294222867d0e7a03ac0a381372b2a0334083813b2122422c1318ff6806703243328663014e01240634003809e0bbc01c867d2a4a129477581530006111401987e100da031c0248167014d00ce12b82d5059240e48e8826323fd000ea9280051dd6129422280030192050412b81b32c120b3c019406d8e321eec77584452a4a0804036825702d202a2036d525000a1eec77584a50cfa000c16a9609059e0b240198e7303660382027c2ef00721f84a92804f01b6055c3318049013d013e01c80a305de3bac25284452a4a000c12b9609059e00140a980330366028201cc20105de0f140b081710072036c04f86630762001402780b11bf2046c2b98721112a1ef414f829d018a0a1419381d4809f05c401c809f05de036c0b080030402198c00283b12bda223444a930d0f7a0a7414286eb027a491c04c403982e20584001820105de04fc01c80c52c62013c74385cb00da506c04795e501d205dc0dc80c1026e391433183b104ae0a7cb1287bd0a4a22547af80ba80db080404280c5006237e41d88663053e1ef444a87210ae6045201cc17102c20bbc1e2806d007206f40ea9379064e0a1404280311116025a01cc13f00720804a0d8177018204dc33183b10ebe001416480bf05ba097499381a70c1a13a405d85730e4222543de81cd014a12d2036c2ef04020f14168806d064e07540bcc07d02ef05a404281738cc600c20b8c16104e9059e235866501a2074a0b0c2ef049236e43b481d505de1f2400886090ca2000c100933102ce05a40b080a882d30214a8c803082cf0bbc304865126621f240088003014605860f982a3078a0fa40ad818b05d61bac72240ef85e200a40b082f114ae03bc8cd8b57019a295c34a84c92146077c2968ada81df0bc40b4955b000e0bcc077848f02ce22f2077c17301de08b40b84173892605c652b86950992145429685290e0a2b6c602824501164f1c839416982ba0bc46074167ab9a058e003954b0d9e14b4a5a416185e60bc45f4415d85e20bcc5f487410cc61c6417982f1020205748cd816121f219e424790f082c31a543a886830762198c86792f1180e123c974415d94ae14b40ae8b1701ba1d620aec40716ad056e2e58f8882b31eac0ac84a3203105660d090ff21f9055e27d955b002d01b69b5806d00ee00441e2936707b60bbc0ab9567011d055e48d94af1489055629a91d282a709640a99039033e404a0a9c1a1034644620a8d2ff2cb90006000942e829f00047c6400d80020032078c00101e105360008332829700044e041498002223a0a3c0011e8904fe000813e82870004575414180022c3a09ec001153104e60008d90826f00045e6413580022e8a097c0011aad04b60008d62825700046b2411b80022aba08cc0011b0d04560008c5a822700045a2410f8002356a083c0011b29040e0008c2e81ff000459b40fb8002330a07bc0011a6503d60008b2081e7000469c40eb8002350a072c0011659038e0008b5081c3000456840df80022d3a06dc00114f103660008ce281a7000466e40cf80022bf2065c00118fd03260008c74818f000465640c180022e0205fc001177502f60008b94817700045e140b18002293a057c001194502a60008b74814f000464f40a3800229ba050c0011475027e0008ab4813b00046cd409980022ada04bc00118a5024e5358b6b03ca3102048c5990e722284451875b0eba0c1427b408f80022f8a046c2f3271a54fca10936707160e34047820b279a576c9ad832d056e02340a387010a724bb4070868c811f4d9c04782f30d2a0004606800123821a14634408fa6ce54fc17980270052) (ReplayFast.packedGroup 6 0x2bbc1dd8737114e1fc492540cf81ce47c205ec00d25fe202200cc73b00024974a81869501de040406e868721f50006006801900021cec1568494803300340008019055a0bea000c0190206003400b80f5019e00f439e80ff05f60da4a8f838902a20004a1240198206006400b80f5019e00f439e80e30df603fa00ccad7001a1cec6b98103055a087400c926b04be094493d92510c561c52054c09b0a3e52b2030d35f2959002e00580b680974ac4964811b20e900de14082831be24f6401b9031206e04648194037806e477408d91e6806f047409591d88033012c2979333244e012c1fe8455208a111c910843b2446018405480370c3200640744037806e17b4711800d0ece11ac099401980960ff422a9045232a0434085819d032e42ac00c90e08153012c1fe8455208a4ccc9138263243d012e1fe81450a5a053c91081470916123415e90ab0912051499992270096488c08e9045036251c490f912303ba48a419a80fb063202f2025c147029e488424484810ec63b6c54b804b0af22152025cedb029e48840a3848109121d8c54b8df12666012c13e904d091a448c855919503ba0714054404b9db6053c9108147090212243b18a971be24ccc02580730209053e0a2851d2666489c09590450232020c9114147a666489c0a39045029e488408c9223028a1474041414f828a051c822852710ad051e0a29333244e047409592232442051c0a4c51d0481051e2938145a666489c0a39045023a488c0a781472666052413e904d244e41141fe812b2442051424690ab02a6065c8ca4153a32a04345154145a666489c0a39045025648840069529028905269999227028e411408e8148829f11048b14147a666051a0a4d4772445051e91380b304f601c4a3b80ad2446012c08c922081f7487c8919229066a0c6407d80cd002d04ce9c18132828b064c8914141802252b200cd1230032458a09ec53502aa40ec0cd915c827741cc96d811d258904d628f852929c104be3d395e5089503e60b680f918010456072806398be04540558c390e82018c531812f24ba302434a8101286104be0558c3900c604543a083e301de0bcc1e0868517ea04bc62e83b10cc6030a097c0ab1872018c08a874107c603bc1798bf5050e040c09785150c6a306c5b18c5918560ea40db8faa825f556c3a0919b02c6123c1f182f32b9902ae09a8651022a02ac39d9587025d02ae62e8c5f074e02ac9824135aa92317a055ca6303ca07ac5b1802715cd018e0558c3900c62b9c013812f96c604d462f406397c2298c0558c3900c607ea055cbe1022a14a40979567076a02ac62f4135874a4c141e5813480c71fa49868062827318bcaf34135826a298a09bc119255d04d60f28c388267108c9f040078862001a098c433000d04be31e8006825710ac003411d8852001a08dc427000d0466212800682270c04afe40b1816208f2076c18f01d901b60d6806c820f17741084103aa96023207bc5c9270a087a079c51f0b6e16c497a40f18a2a0a240c3408b8116001a048c51501e22bbc1df80b70dc214a40038683081e0242078c741087a2b7a076c1bd01b3504406c8a5c8147028c00340eb800e19148f140e9806e17b421595b481cf103c00340db83be04fc01f40b1831e02c204dc45b03ee001a046c08d002e04fc0b7854703e9023600b813f2afa598404680db013503961fc8006813b026c04280e5020602742a38030813b37e408a83b10ae6027401240e581ca51e427540e5802e13aca9f80e18006021406dce090049026e0018041a80e00a2010d4790005001e0738543000e010406d809b16be2b8c0108c4b1b9e54ea010c0410b0200843088c168043001c04d8b5f0ac658446224007800e305c020802101b62b8c0038c17008203943cc882501362d7c62583b301d2147c07080eb17e103860208c4509721d0406d809b16be03b45ee80f114be02cc04480e107860c04a74834f172208da078d395008103b6179820b07b903ae04d85fb16bd0386277943501c103a604d8b5f0d6a1b5407440e581ca087a003c0db15c601043cc8825000e312c0728c47040a54ea003c0e50f32209402080db01362d7c00396110d6a2b8c62380e984b63112072c5150081036e2968040818b1cfcab8846e813701040738543018a0a243a092ff094e309c28a80b7189a1b8400980470a3e52b404d803929ee1be46fa815b07d21bca04dc0e7051203143a085150a86313461380b70dc2004c97f919b2ae2123c93f80db28d2026a06dc543240a2fc43318c4a818b0104062874101cd031606d80e5233603140748d691ada10fc6b540e981d6466c07283c50a8603a48e340eb87be039a074c54301d2313434285431f4503a667e8cfb02ba198417a82b12411039e06d8c3481cb1b14ad793712b0a37d4ac380db2a9614b43829555065217142a180ed015a50148ce83e30506323206dcc4d0776036c5af9541074a0eec2a183d281b7036c97f80e717e1036e07283bb0a86036a073c54323d5039602080e50a5a0032072c0e507760e842a1836b2b1e0f42072d54b182d0386613818706ce407200dc4190bae17549d1801b003a11a206fc7ab02b2066411f409fa2264324254911a8003000407080f50276044a000c001013e02f206dcc4b040e310a06cc1e114810356286840481a704fc00b408d810a)))) (q (q (ReplayFast.packedGroup 6 0x4f6400283350f4e4c8a002c097002e021c220808901221f6404c80410e060234004800500222bbc94b813325ba013c1bb83a5019a4c12021c00d0023004402140098012021a04cc08708821f6402440098f4e002204bc017010e02240138091a7b2044c154408f81e64502044c02900ce061a043d3fb0882026a032d021230e04ac8bf405d81da3aa2024d2e12596047483b4043a0b6036c81a4011802244cc0d19114802306740d091cc800b010c002801102a2005c043806b2b4e01442aa80890e0e010e008800520e24b6408e92c28023001403f8085005202ec07b400f806201fc054952900aa13942468481008603c42e7800f02420244260400f80aa4e1cae5400580ba0014007801120f20214053802924790046220812b23fe0044085810d21e6534c8614011825605140338a28801f0174002813b25b10016008800f00ca0124002808f25b101260248065801e4ad402ec0292c1d00460078011256a583ca8b805c80230a5406180112742172c04c840280bb0244087800c80931804b0793a700220264a56400f801e419c014812c801f046c0078049052a001404780bf09ca451c0c984412311012600780050a0a0124047814e809354a4024400f800a049c0478097025a13bc04c85030a0a4f64007918907fa5814a3b805d0bde098492d834300ca1eb43d793ad289e0824a508175061a451c08b8438825b005c05fd3a3025a106204bc091012e02fc9d1812d8b960502093c00d012e0522047c07f0152120404780f109fa047e9d18419003a46ba08dd2ab010a4aea087d18123be065c8334109871e0f7c07640f9a57e4b5c08d908481e70474807408f811e02a426c80f081c3038496792a7025641b2070c0e10232047483440f180621592070d07b02364ada06dc19f201d0346068914481b34b7409b92c681ab4b2496f8119256103468a081192279033606c88088127024c07392d481271a0c04940cb80d607049a44009826a0022064c0f30011031e3e78008818b519400440c381aa0022060c289001100e601c8008817f14ac00440b7a3360022057d395001102ae2d98008815316c400440998a1a002204bc5210011024628b8008811f15f4004408d8e760022044c5bf001102162de800880ff16dc004407d8b060022035c57f0011019e296800880b70024318857f024e0264033404d8d062bba020c741001100fe958907502564b7a01ec529001100c601880088067159426d8164806314a403a40298a2a0022005c00b0135009e7f28008804b1c5c0044021a2fe460c08c9186802f147c004400b8e0e02f2004c0170016050c00480c100810026004803d07961d0c04683cb004e00fc1d093050049002e0c7800b00fa07d406d813f0042021405f80cd01c207240044021831e002c0fa807d01b600cc010873d006210dc3ca930d0f0e0322010c00b00fa036c02d800902960dac3a48231012e547c055400b804a00cc005873d011a009c004949d007d002e0198743008200cc3a181c3004a1e1c0618028800702240018021012201fc0358fe52336002c05482890099015e0479034809b03bc179821f030e013402b8741204d015e0b68c3300ae1e3a026c18705e2087c02696330d2a13243a090fb01f24642054c091001602cc3a080f1013b409c820819920c5023e0cc905a811314a4001406b8a2a000a010c06b0007055c01983d9000601fc01092ff012e022401281090061022604e82bf00fe00c404780250cc202dc068400b8152031400581430116022403f821f018e027405740c7818e13ac08740c78152055a057c0cb018e148c057410f815203140058143023e05340c3812d00fe04fc0a1808b043e00fc0c3814d0286454c1b08523021d04b60d180e122dd047e05480c50016050c045808900fe087c291811f013a032c06380af8f1202ba08fc0810152031400581430116191c357852300fe087c01f80310f12018a087c03f025a1e2408740c58152147428c808b028502a6054806b012102a6294808a80ff040ca8195050e7a00cc035937102c6561c247863507be0f1417a95850b1e1cac08f84e7018a167c2a986692b5e18142e2852900fe4e8ca5b80a882c71cf4019806b08210106070804082c3068c0cf819920da450c401918482bb5214a5b4027802e0e6c013816e82b749c408c926c81f74a4407d928c82b32a8412140ff9be203fa069d5110d064d6204ec027013a034c0468017012e00c40ac808d006250541ed8025078a0424a194159802e505400181090049027606980172956505497f809c82af0bcc0704155a57a4b5408d9082817b02f495941538f4e4e220a8d2ab07e24b0a0a7d18923ea065c8384147a512416c0959292828b46340cb91fe827704ac83841338d3604ea082d04123c6046c8f840bb81ce4b4a024c049017606740c89022817702ec88140ff88422bec26540fb8236418a07ad1cb239204648e740e9a5264a2408c928e81c74f5c3844041810a0094704804081870f04aa3803100fa1984331809725fe021205bc3c10d0a385c061869d0b360dec1d68865016e00fc3e186ef1e324f1206ed1e523b604648f940bda0ee046c9654019803202f40a1809115de1a0c9208aba8033050c00c8aec817b050c56c874115de167405e901b0d2a0374080868321f502f6006861d017a2bbc5708aed0d06) (q (ReplayFast.packedGroup 6 0x1ac002803d0002092c312868f08ca12749b08695103e00a4b0786ff0c76000c0888031010a019c00b855f024a1304064957b003a2a8406f8aef01f21b840698b24800300a4033803d0002583c3838005017a511c93c4001800a00f4000809b0882019400a803d00520014000806700ca026c6f88147240e00fc1ab94088003019c014803d000a020c0748009004200048b3800a800300a404180030052044401e80e7007a002400280210002093c03780e90052019c965926f0e0602b401a827101b200bc19b82c107f900260068073000e00f400280e900e2019c0048aef02d6000c57095490ca2031401c86fd06ae502406a400d80ce00f45508009000e0014001803d0052019c00b80c7274603a401c80dd0e060364a5b80b3015a03449fa820f063202c422480d68013001401e8029010603a40cc80dc800f001401e802900ce0034003801f001e002403f8019010600560a3819b00ad002600380290106002405480850062007c007800700ce0034001803d0052005c00d805d0212066c6df4009800e00f40149207002a007c007803d0052001c6f88067001a001400b8009028e066c1ab8045022a419200fc03d0882001a00cc03d0052001c99282db00ce005c03e807f290a010a007c029001e00f4b078006802b00b4003400f800e019c0068005007a00a400b800900ca0214054807f0062003c00d40118192048435880e2801f04247374009800e00a4041400780120094003800f0e0e462a003c00f007a00140128707017a003c033800d000e1c1c0128009007a005c0ae8216800f003c38386ff0e0a00940048067001a0014001803d0052005c6fa811100c6001c072804518aa0d5c05e878908b253a460c4007801e1c1c012801700ce003401480030222018c3828df50dfe0024002803d000e011462a85730021001e00286ff0052000c08880150252005c03184b90c7600f42b884d1104e203400380810261005600a84f5250e065489d4015a516065489f4011897218ec1ab801109a2209c406800708b2009a003c0a30096066c27a8006802304a4013400f804a001401e80dd007a001401280e90012019c0068199004100260128067007a00a40a98008801703440cf80dc801300f4005800580320044001803d0052019c00b8005010a014c007811103aa0334004801f002a1bfc01bc0130067184c8b0401f801a215c06f4015800a00c403f80a9010a006401480170902159400f801509821ac43568708803f00140188019015201fc2408565002e019c014803d0012003c02981d5000603340888085295a4c8c2e78d730e12130436e801d015a037c5778aed2ade2b82004c03100fe02a43d394ad080a173c240801e800b001401b80ab001202da011caef0dc228ca004c03d002e002499180670052006403a8059295a173c020802300fa12140198026808301f49c384c1092100de00b803d000a0024a5685cd0b965384ad3868f01490026028805503a900160338003019a00a4088803d00ea0064008801727b2010438386fd01561c0c023806d0f4e061c0009389000a0cd4a568405089a09fc01b80d70b9e0bdc091834d024a0a9c0658009213d011e009915709ea4792020c067000603340148111002200f406740198032019c6da81bd007a005c9ec8003005203340c38395065a39bc7268e9b051a3aa201dc1bd0222033473780691d6900660df81bd071e0e5401e801727b2000c014806700321e9c9d581852b4e212c03d827f06a600ec37e8ed08033019c0de838f072a000c1aa86fd019a3b42008c029002e00f405f4003807a00a400b8011017e0104001804f009200f400c806480830044016c029007a583a00cc0110006013c02480670052006401e8017005a040c27685c5274500b602080030092019c0148019007a087c01687ff011641da016c03d00520044020801701fe00b2008c0410006012401e80bd0082000c027806700320044a2a8330802300f400b80410006013c02480670052006427680552a3a52b438480c1008d000e05780c1007a019c059804f009200a400c801704ee000c02d80110106018202dc07d00ed000e01e8067016609c413b80c1009e012402080290032005c081821f00b601f405b800302b2588c15a87ff00e6008202dc029007a019c0598277002e0574041804f0092019c00c803d002e4f6c9f4805a80c302d402dc0d101d2065401040498092013e020802900ce10f40c34049808251a402d86f9005200f490386ff00820f8c03f80670032005c03080b304e209ac0779623087a0044027804900ef009c2e2815880b70104033801900c210f402d40618d2a132409e405b807a12c402083e3006201fc054806700520064059827704d6020c07787090022013c02481bd004e02dc24193d70191012601e8067002e0574024404f8d2a040402780f5032a453c16290ca809f1a540cf8191099245ea024c029007a019c2e0801901061a5404f84c9226e06648824011808200a400b93e928e2173c2e586f30e11002603b80fc800300a40004005811e4512000c017000a021c000805100c1000600b8067010e022404887d9001200440004009810e1f6404480170122001403380c102724f640248703066a010c0ea936126be004402d8aef01422bcc5158abd15ee169c372400580ce005c04380890122) (ReplayFast.packedGroup 4 0x21400283bb01c21cdc05988a310d21a7c0ad82ed019a2b64ab8957715d9002e0018029022200f4073801700ce00a401e8003000e00040078009010a0014005800d002b00f40008085002e019c0148003000e003c0b09290801b019c026400b801a002a007c0a900d64e8c20c80cd003a175c0de93870982120c078400da59a04ac952400ba5aa020c841400980161bfc0048029007a001c000960f00060444042800500ce0034009810502a600ca006c0cd25fe0bdc015400b801200a401e8067001619240838187002a003c0064015a88e09bc05c82e480171bfc0048029007a0004b078085000a019c00a800b020a511c059815f0069002e0008007005200f4001960f0012002c042806b003100360048029007a0004b078085000a019c006401982224e1c0494015800200a401e80030dfe583c004800b0222021401b80b70125003e014803d0002583c0428005013a03ec0d1810480171bfc0048029007a001c000960f00620214002800300ce005c241800b0abe049426080c9003a2a8406f800d95de1a0c0aa400b806202a403580f101960e3c0df839900764d0c9c98184801300a401e80070002583c37f8031015201ac002800300ce189440f824b0d2a4d843478465093a002407880cb071e06f401d9343012a4a7c0974009800e))) (q (ReplayFast.packedGroup 2 0x4640958eb5010636fa007c00b0012001c00080a9010a01ac002803d0052005c078811f01d500360138007000206f40068483016d003600080a9000e01ac07880090062021401480170021002e0018029022200f4073801500ce000c57080070002002c0338aef0d2a00a42ce867f002e00f4001800f0012) (q (ReplayFast.packedGroup 1 0x3ac0008007005200f40028009001600440078483001a000c088808500ce005c6f8808308824e8c03c9207290a0d5c00980df00be008a008cebd1d5e) (ReplayFast.packedGroup 0 0x3d000a000404280090016)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok37297 : (runProg 6 (evenMask 217) (s37297,get4 s37297 0) p37297).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H4_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.H1 := by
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
  have Z5 := (m.upC 0 0 [1, 8] (by decide))
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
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
  have Z141 := (m.sepC 3 (by decide))
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z147 := (m.upC 3 0 [2, 7, 19] (by decide))
  have Z148 := (m.upC 3 0 [2, 7, 35] (by decide))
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
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z249 := (m.upC 5 0 [4, 7, 13] (by decide))
  have Z251 := (m.upC 5 0 [4, 7, 37] (by decide))
  have Z258 := (m.upC 5 0 [7, 1, 13] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z273 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z283 := (m.upC 5 1 [4, 21, 37] (by decide))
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
  have Z307 := (m.upC 6 0 [7, 2, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z351 := (m.lowC 6 1 [7, 2, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z355 := (m.upC 7 0 [6, 5, 15] (by decide))
  have Z358 := (m.upC 7 0 [6, 3, 15] (by decide))
  have Z364 := (m.upC 7 0 [5, 3, 15] (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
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
  have Z482 := (m.lowC 9 0 [8, 11, 13, 25, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z485 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z496 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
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
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z532 := (m.upC 10 0 [2, 26, 42] (by decide))
  have Z533 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z536 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z537 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z546 := (m.upC 10 1 [11, 2, 26] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z561 := (m.lowC 10 1 [11, 8, 14, 26, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z563 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z566 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z568 := (m.upC 11 0 [10, 9, 27] (by decide))
  have Z570 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z571 := (m.upC 11 0 [10, 15, 27] (by decide))
  have Z573 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z576 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z577 := (m.upC 11 0 [9, 15, 27] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z582 := (m.upC 11 0 [15, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z637 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z638 := (m.upC 12 0 [4, 28, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z682 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z688 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z696 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z788 := (m.upC 15 0 [13, 11, 7] (by decide))
  have Z789 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z790 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z791 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z792 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z793 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z794 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z795 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z797 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z840 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z846 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z849 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z872 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z875 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z876 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z925 := (m.upC 17 1 [19, 1, 49] (by decide))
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
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z972 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z982 := (m.upC 18 1 [26, 2, 50] (by decide))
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
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1021 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1022 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1025 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1027 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1028 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1034 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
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
  have Z1101 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1116 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1117 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1118 := (m.lowC 21 0 [20, 23, 17, 5, 53] (by decide))
  have Z1119 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1121 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1122 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1124 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1127 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1128 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1133 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1134 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1137 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1142 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1143 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1145 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1146 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1160 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1165 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1170 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1171 := (m.lowC 22 0 [23, 20, 18, 6, 54] (by decide))
  have Z1172 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1173 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1175 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1177 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1179 := (m.upC 22 1 [23, 18, 30] (by decide))
  have Z1180 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1181 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1182 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1184 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1194 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1197 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1200 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1228 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1229 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1232 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1238 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1250 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1251 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1252 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1253 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1281 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1286 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1287 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1292 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1309 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1311 := (m.upC 25 0 [24, 27, 57] (by decide))
  have Z1315 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1321 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1322 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1323 := (m.upC 25 0 [27, 9, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1328 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1332 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1333 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1343 := (m.upC 25 1 [24, 9, 57] (by decide))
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
  have Z1375 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1381 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1382 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1400 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1403 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1406 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1407 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1408 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1409 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1410 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1411 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1412 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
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
  have Z1435 := (m.lowC 27 0 [26, 25, 31, 19, 59] (by decide))
  have Z1437 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1438 := (m.lowC 27 0 [26, 31, 19, 11, 59] (by decide))
  have Z1439 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1466 := (m.pinC 28 0 (by decide))
  have Z1467 := (m.pinC 28 1 (by decide))
  have Z1468 := (m.upC 28 0 [29, 30] (by decide))
  have Z1470 := (m.upC 28 0 [29, 20] (by decide))
  have Z1471 := (m.upC 28 0 [29, 12] (by decide))
  have Z1472 := (m.upC 28 0 [29, 60] (by decide))
  have Z1474 := (m.upC 28 0 [30, 20] (by decide))
  have Z1475 := (m.upC 28 0 [30, 12] (by decide))
  have Z1476 := (m.upC 28 0 [30, 60] (by decide))
  have Z1477 := (m.upC 28 0 [24, 20] (by decide))
  have Z1483 := (m.lowC 28 0 [29, 30, 24, 20, 12, 60] (by decide))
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
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1555 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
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
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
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
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1783 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1784 := (m.upC 34 0 [38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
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
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1886 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1930 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1934 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1941 := (m.upC 37 0 [33, 45, 53] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1947 := (m.lowC 37 0 [36, 39, 33, 53, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1989 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1994 := (m.upC 38 0 [34, 46, 54] (by decide))
  have Z1995 := (m.upC 38 0 [34, 46, 6] (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2144 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2146 := (m.upC 41 0 [40, 57, 9] (by decide))
  have Z2154 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2158 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2160 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2173 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2175 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2176 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2178 := (m.upC 41 1 [43, 57, 9] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2182 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2203 := (m.upC 42 0 [40, 34, 58] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2211 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2277 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2278 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2281 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2282 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2283 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2284 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2285 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2286 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2287 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2288 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2297 := (m.upC 44 0 [45, 46] (by decide))
  have Z2298 := (m.upC 44 0 [45, 40] (by decide))
  have Z2299 := (m.upC 44 0 [45, 36] (by decide))
  have Z2300 := (m.upC 44 0 [45, 60] (by decide))
  have Z2302 := (m.upC 44 0 [46, 40] (by decide))
  have Z2303 := (m.upC 44 0 [46, 36] (by decide))
  have Z2305 := (m.upC 44 0 [46, 12] (by decide))
  have Z2306 := (m.upC 44 0 [40, 36] (by decide))
  have Z2308 := (m.upC 44 0 [40, 12] (by decide))
  have Z2310 := (m.upC 44 0 [36, 12] (by decide))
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
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2393 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2396 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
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
  have Z2469 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2473 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2478 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50] (by decide))
  have Z2492 := (m.upC 48 0 [49, 56] (by decide))
  have Z2493 := (m.upC 48 0 [49, 32] (by decide))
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
  have Z2574 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2575 := (m.sepC 50 (by decide))
  have Z2576 := (m.upC 50 0 [51, 48, 54] (by decide))
  have Z2577 := (m.upC 50 0 [51, 48, 58] (by decide))
  have Z2578 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2579 := (m.upC 50 0 [51, 48, 18] (by decide))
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
  have Z2647 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2652 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2662 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2663 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2669 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2674 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2677 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2719 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2736 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2737 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2738 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2742 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2743 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2745 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2746 := (m.upC 53 0 [55, 49, 37] (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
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
  have Z2793 := (m.upC 54 0 [55, 50, 38] (by decide))
  have Z2795 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2796 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2797 := (m.upC 54 0 [55, 38, 22] (by decide))
  have Z2803 := (m.upC 54 0 [52, 38, 22] (by decide))
  have Z2804 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2807 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2834 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2835 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2836 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2837 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2838 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2839 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2841 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2864 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2865 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2866 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2895 := (m.upC 56 0 [57, 58, 48] (by decide))
  have Z2902 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2907 := (m.upC 56 0 [58, 48, 40] (by decide))
  have Z2916 := (m.lowC 56 0 [57, 58, 60, 40, 24] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2927 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2933 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2952 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2956 := (m.upC 57 0 [56, 41, 25] (by decide))
  have Z2963 := (m.upC 57 0 [61, 49, 41] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2966 := (m.upC 57 0 [49, 41, 25] (by decide))
  have Z2968 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2973 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2983 := (m.upC 57 1 [59, 61, 49] (by decide))
  have Z2984 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z2985 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z2987 := (m.upC 57 1 [59, 49, 25] (by decide))
  have Z2988 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z2990 := (m.upC 57 1 [61, 49, 25] (by decide))
  have Z2991 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z2997 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3016 := (m.upC 58 0 [62, 50, 42] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3019 := (m.upC 58 0 [50, 42, 26] (by decide))
  have Z3021 := (m.lowC 58 0 [59, 56, 62, 50, 26] (by decide))
  have Z3023 := (m.lowC 58 0 [59, 56, 50, 42, 26] (by decide))
  have Z3028 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3029 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3034 := (m.upC 58 1 [59, 50, 26] (by decide))
  have Z3035 := (m.upC 58 1 [59, 42, 26] (by decide))
  have Z3045 := (m.upC 58 1 [50, 42, 26] (by decide))
  have Z3051 := (m.lowC 58 1 [56, 62, 50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3079 := (m.upC 59 1 [58, 57, 63] (by decide))
  have Z3080 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3081 := (m.upC 59 1 [58, 57, 43] (by decide))
  have Z3083 := (m.upC 59 1 [58, 63, 51] (by decide))
  have Z3084 := (m.upC 59 1 [58, 63, 43] (by decide))
  have Z3086 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3089 := (m.upC 59 1 [57, 63, 51] (by decide))
  have Z3090 := (m.upC 59 1 [57, 63, 43] (by decide))
  have Z3092 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3095 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3124 := (m.upC 60 0 [56, 44, 28] (by decide))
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
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3309 := (m.upC 63 1 [59, 47, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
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
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3376 := (m.bitC 5 3 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3410 := (m.bitC 8 5 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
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
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3679 := (m.bitC 37 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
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
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3771 := (m.bitC 48 3 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3797 := (m.bitC 51 3 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3843 := (m.bitC 57 1 (by decide))
  have Z3845 := (m.bitC 57 2 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3850 := (m.bitC 58 0 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3855 := (m.bitC 58 3 (by decide))
  have Z3856 := (m.bitC 58 4 (by decide))
  have Z3857 := (m.bitC 58 5 (by decide))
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
  have Z3946 := (m.poolC true [41] [16, 32] 0 1 (by decide))
  have Z3974 := (m.poolC true [7, 11] [16] 1 0 (by decide))
  have Z3975 := (m.poolC true [7, 11] [32] 0 0 (by decide))
  have Z3976 := (m.poolC true [7, 11] [32] 0 1 (by decide))
  have Z3980 := (m.poolC true [7, 13] [32] 0 1 (by decide))
  have Z3982 := (m.poolC true [7, 14] [16] 1 0 (by decide))
  have Z3983 := (m.poolC true [7, 14] [32] 0 0 (by decide))
  have Z3984 := (m.poolC true [7, 14] [32] 0 1 (by decide))
  have Z3986 := (m.poolC true [7, 19] [16] 1 0 (by decide))
  have Z3992 := (m.poolC true [7, 21] [32] 0 1 (by decide))
  have Z3994 := (m.poolC true [7, 22] [16] 1 0 (by decide))
  have Z3996 := (m.poolC true [7, 22] [32] 0 1 (by decide))
  have Z3998 := (m.poolC true [7, 25] [16] 1 0 (by decide))
  have Z4000 := (m.poolC true [7, 25] [32] 0 1 (by decide))
  have Z4002 := (m.poolC true [7, 26] [16] 1 0 (by decide))
  have Z4006 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4007 := (m.poolC true [7, 31] [32] 0 0 (by decide))
  have Z4010 := (m.poolC true [7, 35] [16] 1 0 (by decide))
  have Z4012 := (m.poolC true [7, 35] [32] 0 1 (by decide))
  have Z4016 := (m.poolC true [7, 37] [32] 0 1 (by decide))
  have Z4022 := (m.poolC true [7, 41] [16] 1 0 (by decide))
  have Z4024 := (m.poolC true [7, 41] [32] 0 1 (by decide))
  have Z4027 := (m.poolC true [7, 42] [32] 0 0 (by decide))
  have Z4031 := (m.poolC true [7, 47] [32] 0 0 (by decide))
  have Z4032 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4044 := (m.poolC true [7, 61] [32] 0 1 (by decide))
  have Z4050 := (m.poolC true [11, 13] [16] 1 0 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4054 := (m.poolC true [11, 14] [16] 1 0 (by decide))
  have Z4055 := (m.poolC true [11, 14] [32] 0 0 (by decide))
  have Z4056 := (m.poolC true [11, 14] [32] 0 1 (by decide))
  have Z4058 := (m.poolC true [11, 19] [16] 1 0 (by decide))
  have Z4060 := (m.poolC true [11, 19] [32] 0 1 (by decide))
  have Z4062 := (m.poolC true [11, 21] [16] 1 0 (by decide))
  have Z4064 := (m.poolC true [11, 21] [32] 0 1 (by decide))
  have Z4066 := (m.poolC true [11, 22] [16] 1 0 (by decide))
  have Z4070 := (m.poolC true [11, 25] [16] 1 0 (by decide))
  have Z4072 := (m.poolC true [11, 25] [32] 0 1 (by decide))
  have Z4078 := (m.poolC true [11, 31] [16] 1 0 (by decide))
  have Z4079 := (m.poolC true [11, 31] [32] 0 0 (by decide))
  have Z4080 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4082 := (m.poolC true [11, 35] [16] 1 0 (by decide))
  have Z4086 := (m.poolC true [11, 37] [16] 1 0 (by decide))
  have Z4088 := (m.poolC true [11, 37] [32] 0 1 (by decide))
  have Z4094 := (m.poolC true [11, 41] [16] 1 0 (by decide))
  have Z4096 := (m.poolC true [11, 41] [32] 0 1 (by decide))
  have Z4099 := (m.poolC true [11, 42] [32] 0 0 (by decide))
  have Z4104 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4113 := (m.poolC true [11, 61] [16] 0 0 (by decide))
  have Z4114 := (m.poolC true [11, 61] [16] 1 0 (by decide))
  have Z4116 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4122 := (m.poolC true [13, 14] [16] 1 0 (by decide))
  have Z4123 := (m.poolC true [13, 14] [32] 0 0 (by decide))
  have Z4124 := (m.poolC true [13, 14] [32] 0 1 (by decide))
  have Z4126 := (m.poolC true [13, 19] [16] 1 0 (by decide))
  have Z4130 := (m.poolC true [13, 21] [16] 1 0 (by decide))
  have Z4132 := (m.poolC true [13, 21] [32] 0 1 (by decide))
  have Z4134 := (m.poolC true [13, 22] [16] 1 0 (by decide))
  have Z4138 := (m.poolC true [13, 25] [16] 1 0 (by decide))
  have Z4142 := (m.poolC true [13, 26] [16] 1 0 (by decide))
  have Z4143 := (m.poolC true [13, 26] [32] 0 0 (by decide))
  have Z4145 := (m.poolC true [13, 31] [16] 0 0 (by decide))
  have Z4146 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4147 := (m.poolC true [13, 31] [32] 0 0 (by decide))
  have Z4150 := (m.poolC true [13, 35] [16] 1 0 (by decide))
  have Z4156 := (m.poolC true [13, 37] [32] 0 1 (by decide))
  have Z4162 := (m.poolC true [13, 41] [16] 1 0 (by decide))
  have Z4170 := (m.poolC true [13, 47] [16] 1 0 (by decide))
  have Z4182 := (m.poolC true [13, 61] [16] 1 0 (by decide))
  have Z4184 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4190 := (m.poolC true [14, 19] [16] 1 0 (by decide))
  have Z4191 := (m.poolC true [14, 19] [32] 0 0 (by decide))
  have Z4193 := (m.poolC true [14, 21] [16] 0 0 (by decide))
  have Z4194 := (m.poolC true [14, 21] [16] 1 0 (by decide))
  have Z4196 := (m.poolC true [14, 21] [32] 0 1 (by decide))
  have Z4198 := (m.poolC true [14, 22] [16] 1 0 (by decide))
  have Z4200 := (m.poolC true [14, 22] [32] 0 1 (by decide))
  have Z4202 := (m.poolC true [14, 25] [16] 1 0 (by decide))
  have Z4203 := (m.poolC true [14, 25] [32] 0 0 (by decide))
  have Z4206 := (m.poolC true [14, 26] [16] 1 0 (by decide))
  have Z4207 := (m.poolC true [14, 26] [32] 0 0 (by decide))
  have Z4210 := (m.poolC true [14, 31] [16] 1 0 (by decide))
  have Z4211 := (m.poolC true [14, 31] [32] 0 0 (by decide))
  have Z4212 := (m.poolC true [14, 31] [32] 0 1 (by decide))
  have Z4215 := (m.poolC true [14, 35] [32] 0 0 (by decide))
  have Z4216 := (m.poolC true [14, 35] [32] 0 1 (by decide))
  have Z4218 := (m.poolC true [14, 37] [16] 1 0 (by decide))
  have Z4219 := (m.poolC true [14, 37] [32] 0 0 (by decide))
  have Z4220 := (m.poolC true [14, 37] [32] 0 1 (by decide))
  have Z4226 := (m.poolC true [14, 41] [16] 1 0 (by decide))
  have Z4227 := (m.poolC true [14, 41] [32] 0 0 (by decide))
  have Z4231 := (m.poolC true [14, 42] [32] 0 0 (by decide))
  have Z4234 := (m.poolC true [14, 47] [16] 1 0 (by decide))
  have Z4235 := (m.poolC true [14, 47] [32] 0 0 (by decide))
  have Z4236 := (m.poolC true [14, 47] [32] 0 1 (by decide))
  have Z4246 := (m.poolC true [14, 61] [16] 1 0 (by decide))
  have Z4247 := (m.poolC true [14, 61] [32] 0 0 (by decide))
  have Z4248 := (m.poolC true [14, 61] [32] 0 1 (by decide))
  have Z4249 := (m.poolC true [14, 62] [16] 0 0 (by decide))
  have Z4250 := (m.poolC true [14, 62] [16] 1 0 (by decide))
  have Z4251 := (m.poolC true [14, 62] [32] 0 0 (by decide))
  have Z4252 := (m.poolC true [14, 62] [32] 0 1 (by decide))
  have Z4253 := (m.poolC true [19, 21] [16] 0 0 (by decide))
  have Z4254 := (m.poolC true [19, 21] [16] 1 0 (by decide))
  have Z4258 := (m.poolC true [19, 22] [16] 1 0 (by decide))
  have Z4266 := (m.poolC true [19, 26] [16] 1 0 (by decide))
  have Z4270 := (m.poolC true [19, 31] [16] 1 0 (by decide))
  have Z4276 := (m.poolC true [19, 35] [32] 0 1 (by decide))
  have Z4277 := (m.poolC true [19, 37] [16] 0 0 (by decide))
  have Z4278 := (m.poolC true [19, 37] [16] 1 0 (by decide))
  have Z4280 := (m.poolC true [19, 37] [32] 0 1 (by decide))
  have Z4288 := (m.poolC true [19, 41] [32] 0 1 (by decide))
  have Z4310 := (m.poolC true [19, 62] [16] 1 0 (by decide))
  have Z4312 := (m.poolC true [19, 62] [32] 0 1 (by decide))
  have Z4314 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4320 := (m.poolC true [21, 25] [32] 0 1 (by decide))
  have Z4322 := (m.poolC true [21, 26] [16] 1 0 (by decide))
  have Z4326 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4332 := (m.poolC true [21, 35] [32] 0 1 (by decide))
  have Z4334 := (m.poolC true [21, 37] [16] 1 0 (by decide))
  have Z4336 := (m.poolC true [21, 37] [32] 0 1 (by decide))
  have Z4342 := (m.poolC true [21, 41] [16] 1 0 (by decide))
  have Z4344 := (m.poolC true [21, 41] [32] 0 1 (by decide))
  have Z4350 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4352 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4364 := (m.poolC true [21, 61] [32] 0 1 (by decide))
  have Z4366 := (m.poolC true [21, 62] [16] 1 0 (by decide))
  have Z4368 := (m.poolC true [21, 62] [32] 0 1 (by decide))
  have Z4370 := (m.poolC true [22, 25] [16] 1 0 (by decide))
  have Z4374 := (m.poolC true [22, 26] [16] 1 0 (by decide))
  have Z4378 := (m.poolC true [22, 31] [16] 1 0 (by decide))
  have Z4396 := (m.poolC true [22, 41] [32] 0 1 (by decide))
  have Z4402 := (m.poolC true [22, 47] [16] 1 0 (by decide))
  have Z4404 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4418 := (m.poolC true [22, 62] [16] 1 0 (by decide))
  have Z4422 := (m.poolC true [25, 26] [16] 1 0 (by decide))
  have Z4426 := (m.poolC true [25, 31] [16] 1 0 (by decide))
  have Z4430 := (m.poolC true [25, 35] [16] 1 0 (by decide))
  have Z4442 := (m.poolC true [25, 41] [16] 1 0 (by decide))
  have Z4444 := (m.poolC true [25, 41] [32] 0 1 (by decide))
  have Z4450 := (m.poolC true [25, 47] [16] 1 0 (by decide))
  have Z4451 := (m.poolC true [25, 47] [32] 0 0 (by decide))
  have Z4452 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4465 := (m.poolC true [25, 62] [16] 0 0 (by decide))
  have Z4470 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4476 := (m.poolC true [26, 35] [32] 0 1 (by decide))
  have Z4488 := (m.poolC true [26, 41] [32] 0 1 (by decide))
  have Z4492 := (m.poolC true [26, 42] [32] 0 1 (by decide))
  have Z4494 := (m.poolC true [26, 47] [16] 1 0 (by decide))
  have Z4495 := (m.poolC true [26, 47] [32] 0 0 (by decide))
  have Z4496 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4506 := (m.poolC true [26, 61] [16] 1 0 (by decide))
  have Z4507 := (m.poolC true [26, 61] [32] 0 0 (by decide))
  have Z4510 := (m.poolC true [26, 62] [16] 1 0 (by decide))
  have Z4515 := (m.poolC true [31, 35] [32] 0 0 (by decide))
  have Z4518 := (m.poolC true [31, 37] [16] 1 0 (by decide))
  have Z4526 := (m.poolC true [31, 41] [16] 1 0 (by decide))
  have Z4527 := (m.poolC true [31, 41] [32] 0 0 (by decide))
  have Z4528 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4529 := (m.poolC true [31, 42] [16] 0 0 (by decide))
  have Z4531 := (m.poolC true [31, 42] [32] 0 0 (by decide))
  have Z4534 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4535 := (m.poolC true [31, 47] [32] 0 0 (by decide))
  have Z4536 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4546 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4550 := (m.poolC true [31, 62] [16] 1 0 (by decide))
  have Z4551 := (m.poolC true [31, 62] [32] 0 0 (by decide))
  have Z4556 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4562 := (m.poolC true [35, 41] [16] 1 0 (by decide))
  have Z4568 := (m.poolC true [35, 42] [32] 0 1 (by decide))
  have Z4582 := (m.poolC true [35, 61] [16] 1 0 (by decide))
  have Z4588 := (m.poolC true [35, 62] [32] 0 1 (by decide))
  have Z4594 := (m.poolC true [37, 41] [16] 1 0 (by decide))
  have Z4595 := (m.poolC true [37, 41] [32] 0 0 (by decide))
  have Z4596 := (m.poolC true [37, 41] [32] 0 1 (by decide))
  have Z4602 := (m.poolC true [37, 47] [16] 1 0 (by decide))
  have Z4603 := (m.poolC true [37, 47] [32] 0 0 (by decide))
  have Z4604 := (m.poolC true [37, 47] [32] 0 1 (by decide))
  have Z4616 := (m.poolC true [37, 61] [32] 0 1 (by decide))
  have Z4651 := (m.poolC true [41, 42] [32] 0 0 (by decide))
  have Z4655 := (m.poolC true [41, 47] [32] 0 0 (by decide))
  have Z4656 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4666 := (m.poolC true [41, 61] [16] 1 0 (by decide))
  have Z4668 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4670 := (m.poolC true [41, 62] [16] 1 0 (by decide))
  have Z4671 := (m.poolC true [41, 62] [32] 0 0 (by decide))
  have Z4676 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4687 := (m.poolC true [42, 61] [32] 0 0 (by decide))
  have Z4706 := (m.poolC true [47, 62] [16] 1 0 (by decide))
  have Z4707 := (m.poolC true [47, 62] [32] 0 0 (by decide))
  have Z4708 := (m.poolC true [47, 62] [32] 0 1 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [7, 11, 14] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [7, 11, 19] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [7, 11, 22] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [7, 11, 25] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [7, 11, 26] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [7, 11, 37] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [7, 11, 41] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [7, 11, 47] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 61] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [7, 11, 62] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [7, 13, 26] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 62] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 14, 19] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 14, 21] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [7, 14, 22] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [7, 14, 25] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [7, 14, 26] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 31] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 14, 35] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 14, 37] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 14, 41] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [7, 14, 42] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 14, 47] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 14, 61] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 14, 62] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 21, 37] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 21, 41] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 21, 62] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [7, 22, 37] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [7, 22, 61] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [7, 22, 62] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [7, 25, 26] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [7, 25, 35] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [7, 25, 37] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 25, 41] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [7, 25, 62] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [7, 26, 35] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [7, 26, 47] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 26, 62] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [7, 31, 37] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 62] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [7, 37, 41] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [7, 37, 47] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 37, 61] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [7, 41, 47] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 41, 62] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [7, 47, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 61, 62] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 14] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [11, 13, 22] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [11, 13, 61] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [11, 14, 19] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [11, 14, 21] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [11, 14, 22] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 14, 25] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [11, 14, 26] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 14, 31] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [11, 14, 35] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [11, 14, 37] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [11, 14, 41] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [11, 14, 42] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 14, 47] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 14, 61] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [11, 14, 62] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [11, 19, 22] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [11, 19, 42] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [11, 19, 61] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [11, 19, 62] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [11, 21, 22] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [11, 21, 61] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [11, 22, 37] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [11, 22, 62] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [11, 25, 62] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [11, 37, 42] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [11, 37, 62] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [11, 41, 61] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [11, 42, 62] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [11, 47, 61] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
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
  have Z5071 := (m.poolC true [13, 14, 61] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 19, 62] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [13, 22, 26] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [13, 22, 35] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 22, 62] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 26, 61] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [14, 19, 21] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [14, 19, 22] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [14, 19, 25] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [14, 19, 26] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [14, 19, 31] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [14, 19, 35] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [14, 19, 37] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [14, 19, 41] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 47] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [14, 19, 61] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [14, 19, 62] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [14, 21, 22] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [14, 21, 25] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [14, 21, 26] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 31] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [14, 21, 35] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [14, 21, 41] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [14, 21, 42] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [14, 21, 61] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [14, 22, 25] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [14, 22, 26] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [14, 22, 31] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [14, 22, 35] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [14, 22, 37] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [14, 22, 41] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [14, 22, 42] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 47] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [14, 22, 61] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [14, 22, 62] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [14, 25, 26] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [14, 25, 31] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [14, 25, 35] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [14, 25, 37] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [14, 25, 41] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [14, 25, 42] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 47] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [14, 25, 61] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [14, 25, 62] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 26, 31] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [14, 26, 35] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [14, 26, 37] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [14, 26, 41] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [14, 26, 42] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 47] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [14, 26, 61] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [14, 26, 62] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [14, 31, 35] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [14, 31, 37] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [14, 31, 41] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [14, 31, 42] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [14, 31, 61] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [14, 31, 62] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [14, 35, 37] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [14, 35, 41] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [14, 35, 42] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [14, 35, 47] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [14, 35, 61] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [14, 35, 62] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [14, 37, 41] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [14, 37, 42] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [14, 37, 47] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [14, 37, 61] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [14, 37, 62] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [14, 41, 42] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [14, 41, 47] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [14, 41, 61] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [14, 41, 62] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 42, 47] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [14, 42, 61] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [14, 42, 62] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [14, 47, 61] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [14, 47, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [19, 26, 42] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [19, 26, 61] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [19, 37, 61] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [19, 41, 61] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [19, 41, 62] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [19, 42, 61] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [19, 61, 62] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [21, 22, 62] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [22, 25, 35] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [22, 25, 62] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [22, 26, 35] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [22, 26, 37] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [22, 26, 62] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [22, 31, 42] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [22, 35, 37] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [22, 35, 61] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [22, 35, 62] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [22, 41, 62] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [22, 42, 62] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [25, 35, 61] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [25, 41, 61] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [26, 35, 61] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [26, 41, 61] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [26, 42, 61] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [31, 42, 62] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [31, 61, 62] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [35, 37, 61] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [37, 42, 62] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5874 := (m.poolC false [3] [12, 60] 0 1 (by decide))
  have Z5879 := (m.poolC false [5] [12, 60] 1 0 (by decide))
  have Z5886 := (m.poolC false [9] [12, 60] 0 1 (by decide))
  have Z5890 := (m.poolC false [10] [12, 60] 0 1 (by decide))
  have Z5902 := (m.poolC false [18] [12, 60] 0 1 (by decide))
  have Z5907 := (m.poolC false [23] [12, 60] 1 0 (by decide))
  have Z5922 := (m.poolC false [39] [12, 60] 0 1 (by decide))
  have Z5942 := (m.poolC false [57] [12, 60] 0 1 (by decide))
  have Z5946 := (m.poolC false [58] [12, 60] 0 1 (by decide))
  have Z5947 := (m.poolC false [58] [12, 60] 1 0 (by decide))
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
  have Z5976 := (m.poolC false [3, 17] [60] 0 1 (by decide))
  have Z5978 := (m.poolC false [3, 18] [12] 1 0 (by decide))
  have Z5980 := (m.poolC false [3, 18] [60] 0 1 (by decide))
  have Z5982 := (m.poolC false [3, 23] [12] 1 0 (by decide))
  have Z5984 := (m.poolC false [3, 23] [60] 0 1 (by decide))
  have Z5986 := (m.poolC false [3, 27] [12] 1 0 (by decide))
  have Z5988 := (m.poolC false [3, 27] [60] 0 1 (by decide))
  have Z5992 := (m.poolC false [3, 33] [60] 0 1 (by decide))
  have Z5994 := (m.poolC false [3, 34] [12] 1 0 (by decide))
  have Z5996 := (m.poolC false [3, 34] [60] 0 1 (by decide))
  have Z5998 := (m.poolC false [3, 39] [12] 1 0 (by decide))
  have Z6000 := (m.poolC false [3, 39] [60] 0 1 (by decide))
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
  have Z6032 := (m.poolC false [5, 6] [60] 0 1 (by decide))
  have Z6034 := (m.poolC false [5, 9] [12] 1 0 (by decide))
  have Z6036 := (m.poolC false [5, 9] [60] 0 1 (by decide))
  have Z6038 := (m.poolC false [5, 10] [12] 1 0 (by decide))
  have Z6042 := (m.poolC false [5, 15] [12] 1 0 (by decide))
  have Z6046 := (m.poolC false [5, 17] [12] 1 0 (by decide))
  have Z6050 := (m.poolC false [5, 18] [12] 1 0 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6054 := (m.poolC false [5, 23] [12] 1 0 (by decide))
  have Z6055 := (m.poolC false [5, 23] [60] 0 0 (by decide))
  have Z6056 := (m.poolC false [5, 23] [60] 0 1 (by decide))
  have Z6058 := (m.poolC false [5, 27] [12] 1 0 (by decide))
  have Z6062 := (m.poolC false [5, 33] [12] 1 0 (by decide))
  have Z6064 := (m.poolC false [5, 33] [60] 0 1 (by decide))
  have Z6066 := (m.poolC false [5, 34] [12] 1 0 (by decide))
  have Z6068 := (m.poolC false [5, 34] [60] 0 1 (by decide))
  have Z6070 := (m.poolC false [5, 39] [12] 1 0 (by decide))
  have Z6072 := (m.poolC false [5, 39] [60] 0 1 (by decide))
  have Z6078 := (m.poolC false [5, 51] [12] 1 0 (by decide))
  have Z6080 := (m.poolC false [5, 51] [60] 0 1 (by decide))
  have Z6081 := (m.poolC false [5, 53] [12] 0 0 (by decide))
  have Z6082 := (m.poolC false [5, 53] [12] 1 0 (by decide))
  have Z6084 := (m.poolC false [5, 53] [60] 0 1 (by decide))
  have Z6094 := (m.poolC false [5, 58] [12] 1 0 (by decide))
  have Z6096 := (m.poolC false [5, 58] [60] 0 1 (by decide))
  have Z6100 := (m.poolC false [5, 63] [60] 0 1 (by decide))
  have Z6104 := (m.poolC false [6, 9] [60] 0 1 (by decide))
  have Z6112 := (m.poolC false [6, 15] [60] 0 1 (by decide))
  have Z6114 := (m.poolC false [6, 17] [12] 1 0 (by decide))
  have Z6120 := (m.poolC false [6, 18] [60] 0 1 (by decide))
  have Z6122 := (m.poolC false [6, 23] [12] 1 0 (by decide))
  have Z6124 := (m.poolC false [6, 23] [60] 0 1 (by decide))
  have Z6126 := (m.poolC false [6, 27] [12] 1 0 (by decide))
  have Z6132 := (m.poolC false [6, 33] [60] 0 1 (by decide))
  have Z6136 := (m.poolC false [6, 34] [60] 0 1 (by decide))
  have Z6140 := (m.poolC false [6, 39] [60] 0 1 (by decide))
  have Z6146 := (m.poolC false [6, 51] [12] 1 0 (by decide))
  have Z6148 := (m.poolC false [6, 51] [60] 0 1 (by decide))
  have Z6150 := (m.poolC false [6, 53] [12] 1 0 (by decide))
  have Z6152 := (m.poolC false [6, 53] [60] 0 1 (by decide))
  have Z6154 := (m.poolC false [6, 54] [12] 1 0 (by decide))
  have Z6156 := (m.poolC false [6, 54] [60] 0 1 (by decide))
  have Z6168 := (m.poolC false [6, 63] [60] 0 1 (by decide))
  have Z6172 := (m.poolC false [9, 10] [60] 0 1 (by decide))
  have Z6173 := (m.poolC false [9, 15] [12] 0 0 (by decide))
  have Z6174 := (m.poolC false [9, 15] [12] 1 0 (by decide))
  have Z6176 := (m.poolC false [9, 15] [60] 0 1 (by decide))
  have Z6180 := (m.poolC false [9, 17] [60] 0 1 (by decide))
  have Z6184 := (m.poolC false [9, 18] [60] 0 1 (by decide))
  have Z6186 := (m.poolC false [9, 23] [12] 1 0 (by decide))
  have Z6190 := (m.poolC false [9, 27] [12] 1 0 (by decide))
  have Z6192 := (m.poolC false [9, 27] [60] 0 1 (by decide))
  have Z6196 := (m.poolC false [9, 33] [60] 0 1 (by decide))
  have Z6200 := (m.poolC false [9, 34] [60] 0 1 (by decide))
  have Z6204 := (m.poolC false [9, 39] [60] 0 1 (by decide))
  have Z6212 := (m.poolC false [9, 51] [60] 0 1 (by decide))
  have Z6214 := (m.poolC false [9, 53] [12] 1 0 (by decide))
  have Z6216 := (m.poolC false [9, 53] [60] 0 1 (by decide))
  have Z6220 := (m.poolC false [9, 54] [60] 0 1 (by decide))
  have Z6224 := (m.poolC false [9, 57] [60] 0 1 (by decide))
  have Z6228 := (m.poolC false [9, 58] [60] 0 1 (by decide))
  have Z6232 := (m.poolC false [9, 63] [60] 0 1 (by decide))
  have Z6234 := (m.poolC false [10, 15] [12] 1 0 (by decide))
  have Z6236 := (m.poolC false [10, 15] [60] 0 1 (by decide))
  have Z6242 := (m.poolC false [10, 18] [12] 1 0 (by decide))
  have Z6244 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6246 := (m.poolC false [10, 23] [12] 1 0 (by decide))
  have Z6248 := (m.poolC false [10, 23] [60] 0 1 (by decide))
  have Z6250 := (m.poolC false [10, 27] [12] 1 0 (by decide))
  have Z6252 := (m.poolC false [10, 27] [60] 0 1 (by decide))
  have Z6256 := (m.poolC false [10, 33] [60] 0 1 (by decide))
  have Z6258 := (m.poolC false [10, 34] [12] 1 0 (by decide))
  have Z6260 := (m.poolC false [10, 34] [60] 0 1 (by decide))
  have Z6264 := (m.poolC false [10, 39] [60] 0 1 (by decide))
  have Z6270 := (m.poolC false [10, 51] [12] 1 0 (by decide))
  have Z6272 := (m.poolC false [10, 51] [60] 0 1 (by decide))
  have Z6274 := (m.poolC false [10, 53] [12] 1 0 (by decide))
  have Z6276 := (m.poolC false [10, 53] [60] 0 1 (by decide))
  have Z6278 := (m.poolC false [10, 54] [12] 1 0 (by decide))
  have Z6280 := (m.poolC false [10, 54] [60] 0 1 (by decide))
  have Z6284 := (m.poolC false [10, 57] [60] 0 1 (by decide))
  have Z6286 := (m.poolC false [10, 58] [12] 1 0 (by decide))
  have Z6288 := (m.poolC false [10, 58] [60] 0 1 (by decide))
  have Z6292 := (m.poolC false [10, 63] [60] 0 1 (by decide))
  have Z6294 := (m.poolC false [15, 17] [12] 1 0 (by decide))
  have Z6296 := (m.poolC false [15, 17] [60] 0 1 (by decide))
  have Z6298 := (m.poolC false [15, 18] [12] 1 0 (by decide))
  have Z6300 := (m.poolC false [15, 18] [60] 0 1 (by decide))
  have Z6302 := (m.poolC false [15, 23] [12] 1 0 (by decide))
  have Z6304 := (m.poolC false [15, 23] [60] 0 1 (by decide))
  have Z6305 := (m.poolC false [15, 27] [12] 0 0 (by decide))
  have Z6306 := (m.poolC false [15, 27] [12] 1 0 (by decide))
  have Z6308 := (m.poolC false [15, 27] [60] 0 1 (by decide))
  have Z6309 := (m.poolC false [15, 33] [12] 0 0 (by decide))
  have Z6310 := (m.poolC false [15, 33] [12] 1 0 (by decide))
  have Z6312 := (m.poolC false [15, 33] [60] 0 1 (by decide))
  have Z6313 := (m.poolC false [15, 34] [12] 0 0 (by decide))
  have Z6314 := (m.poolC false [15, 34] [12] 1 0 (by decide))
  have Z6316 := (m.poolC false [15, 34] [60] 0 1 (by decide))
  have Z6318 := (m.poolC false [15, 39] [12] 1 0 (by decide))
  have Z6320 := (m.poolC false [15, 39] [60] 0 1 (by decide))
  have Z6326 := (m.poolC false [15, 51] [12] 1 0 (by decide))
  have Z6328 := (m.poolC false [15, 51] [60] 0 1 (by decide))
  have Z6330 := (m.poolC false [15, 53] [12] 1 0 (by decide))
  have Z6332 := (m.poolC false [15, 53] [60] 0 1 (by decide))
  have Z6336 := (m.poolC false [15, 54] [60] 0 1 (by decide))
  have Z6338 := (m.poolC false [15, 57] [12] 1 0 (by decide))
  have Z6340 := (m.poolC false [15, 57] [60] 0 1 (by decide))
  have Z6342 := (m.poolC false [15, 58] [12] 1 0 (by decide))
  have Z6344 := (m.poolC false [15, 58] [60] 0 1 (by decide))
  have Z6345 := (m.poolC false [15, 63] [12] 0 0 (by decide))
  have Z6346 := (m.poolC false [15, 63] [12] 1 0 (by decide))
  have Z6347 := (m.poolC false [15, 63] [60] 0 0 (by decide))
  have Z6348 := (m.poolC false [15, 63] [60] 0 1 (by decide))
  have Z6350 := (m.poolC false [17, 18] [12] 1 0 (by decide))
  have Z6352 := (m.poolC false [17, 18] [60] 0 1 (by decide))
  have Z6354 := (m.poolC false [17, 23] [12] 1 0 (by decide))
  have Z6356 := (m.poolC false [17, 23] [60] 0 1 (by decide))
  have Z6358 := (m.poolC false [17, 27] [12] 1 0 (by decide))
  have Z6360 := (m.poolC false [17, 27] [60] 0 1 (by decide))
  have Z6362 := (m.poolC false [17, 33] [12] 1 0 (by decide))
  have Z6364 := (m.poolC false [17, 33] [60] 0 1 (by decide))
  have Z6366 := (m.poolC false [17, 34] [12] 1 0 (by decide))
  have Z6368 := (m.poolC false [17, 34] [60] 0 1 (by decide))
  have Z6369 := (m.poolC false [17, 39] [12] 0 0 (by decide))
  have Z6370 := (m.poolC false [17, 39] [12] 1 0 (by decide))
  have Z6371 := (m.poolC false [17, 39] [60] 0 0 (by decide))
  have Z6372 := (m.poolC false [17, 39] [60] 0 1 (by decide))
  have Z6378 := (m.poolC false [17, 51] [12] 1 0 (by decide))
  have Z6382 := (m.poolC false [17, 53] [12] 1 0 (by decide))
  have Z6384 := (m.poolC false [17, 53] [60] 0 1 (by decide))
  have Z6386 := (m.poolC false [17, 54] [12] 1 0 (by decide))
  have Z6388 := (m.poolC false [17, 54] [60] 0 1 (by decide))
  have Z6392 := (m.poolC false [17, 57] [60] 0 1 (by decide))
  have Z6396 := (m.poolC false [17, 58] [60] 0 1 (by decide))
  have Z6398 := (m.poolC false [17, 63] [12] 1 0 (by decide))
  have Z6400 := (m.poolC false [17, 63] [60] 0 1 (by decide))
  have Z6402 := (m.poolC false [18, 23] [12] 1 0 (by decide))
  have Z6404 := (m.poolC false [18, 23] [60] 0 1 (by decide))
  have Z6406 := (m.poolC false [18, 27] [12] 1 0 (by decide))
  have Z6408 := (m.poolC false [18, 27] [60] 0 1 (by decide))
  have Z6412 := (m.poolC false [18, 33] [60] 0 1 (by decide))
  have Z6414 := (m.poolC false [18, 34] [12] 1 0 (by decide))
  have Z6416 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6420 := (m.poolC false [18, 39] [60] 0 1 (by decide))
  have Z6426 := (m.poolC false [18, 51] [12] 1 0 (by decide))
  have Z6428 := (m.poolC false [18, 51] [60] 0 1 (by decide))
  have Z6430 := (m.poolC false [18, 53] [12] 1 0 (by decide))
  have Z6432 := (m.poolC false [18, 53] [60] 0 1 (by decide))
  have Z6434 := (m.poolC false [18, 54] [12] 1 0 (by decide))
  have Z6436 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6440 := (m.poolC false [18, 57] [60] 0 1 (by decide))
  have Z6442 := (m.poolC false [18, 58] [12] 1 0 (by decide))
  have Z6444 := (m.poolC false [18, 58] [60] 0 1 (by decide))
  have Z6446 := (m.poolC false [18, 63] [12] 1 0 (by decide))
  have Z6448 := (m.poolC false [18, 63] [60] 0 1 (by decide))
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
  have Z6473 := (m.poolC false [23, 53] [12] 0 0 (by decide))
  have Z6474 := (m.poolC false [23, 53] [12] 1 0 (by decide))
  have Z6476 := (m.poolC false [23, 53] [60] 0 1 (by decide))
  have Z6478 := (m.poolC false [23, 54] [12] 1 0 (by decide))
  have Z6480 := (m.poolC false [23, 54] [60] 0 1 (by decide))
  have Z6481 := (m.poolC false [23, 57] [12] 0 0 (by decide))
  have Z6482 := (m.poolC false [23, 57] [12] 1 0 (by decide))
  have Z6484 := (m.poolC false [23, 57] [60] 0 1 (by decide))
  have Z6486 := (m.poolC false [23, 58] [12] 1 0 (by decide))
  have Z6488 := (m.poolC false [23, 58] [60] 0 1 (by decide))
  have Z6490 := (m.poolC false [23, 63] [12] 1 0 (by decide))
  have Z6492 := (m.poolC false [23, 63] [60] 0 1 (by decide))
  have Z6494 := (m.poolC false [27, 33] [12] 1 0 (by decide))
  have Z6496 := (m.poolC false [27, 33] [60] 0 1 (by decide))
  have Z6498 := (m.poolC false [27, 34] [12] 1 0 (by decide))
  have Z6500 := (m.poolC false [27, 34] [60] 0 1 (by decide))
  have Z6502 := (m.poolC false [27, 39] [12] 1 0 (by decide))
  have Z6504 := (m.poolC false [27, 39] [60] 0 1 (by decide))
  have Z6510 := (m.poolC false [27, 51] [12] 1 0 (by decide))
  have Z6512 := (m.poolC false [27, 51] [60] 0 1 (by decide))
  have Z6514 := (m.poolC false [27, 53] [12] 1 0 (by decide))
  have Z6516 := (m.poolC false [27, 53] [60] 0 1 (by decide))
  have Z6518 := (m.poolC false [27, 54] [12] 1 0 (by decide))
  have Z6520 := (m.poolC false [27, 54] [60] 0 1 (by decide))
  have Z6524 := (m.poolC false [27, 57] [60] 0 1 (by decide))
  have Z6526 := (m.poolC false [27, 58] [12] 1 0 (by decide))
  have Z6528 := (m.poolC false [27, 58] [60] 0 1 (by decide))
  have Z6529 := (m.poolC false [27, 63] [12] 0 0 (by decide))
  have Z6531 := (m.poolC false [27, 63] [60] 0 0 (by decide))
  have Z6532 := (m.poolC false [27, 63] [60] 0 1 (by decide))
  have Z6533 := (m.poolC false [33, 34] [12] 0 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [60] 0 1 (by decide))
  have Z6537 := (m.poolC false [33, 39] [12] 0 0 (by decide))
  have Z6538 := (m.poolC false [33, 39] [12] 1 0 (by decide))
  have Z6540 := (m.poolC false [33, 39] [60] 0 1 (by decide))
  have Z6546 := (m.poolC false [33, 51] [12] 1 0 (by decide))
  have Z6548 := (m.poolC false [33, 51] [60] 0 1 (by decide))
  have Z6550 := (m.poolC false [33, 53] [12] 1 0 (by decide))
  have Z6552 := (m.poolC false [33, 53] [60] 0 1 (by decide))
  have Z6554 := (m.poolC false [33, 54] [12] 1 0 (by decide))
  have Z6556 := (m.poolC false [33, 54] [60] 0 1 (by decide))
  have Z6560 := (m.poolC false [33, 57] [60] 0 1 (by decide))
  have Z6562 := (m.poolC false [33, 58] [12] 1 0 (by decide))
  have Z6564 := (m.poolC false [33, 58] [60] 0 1 (by decide))
  have Z6568 := (m.poolC false [33, 63] [60] 0 1 (by decide))
  have Z6569 := (m.poolC false [34, 39] [12] 0 0 (by decide))
  have Z6570 := (m.poolC false [34, 39] [12] 1 0 (by decide))
  have Z6572 := (m.poolC false [34, 39] [60] 0 1 (by decide))
  have Z6578 := (m.poolC false [34, 51] [12] 1 0 (by decide))
  have Z6580 := (m.poolC false [34, 51] [60] 0 1 (by decide))
  have Z6582 := (m.poolC false [34, 53] [12] 1 0 (by decide))
  have Z6584 := (m.poolC false [34, 53] [60] 0 1 (by decide))
  have Z6588 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6592 := (m.poolC false [34, 57] [60] 0 1 (by decide))
  have Z6594 := (m.poolC false [34, 58] [12] 1 0 (by decide))
  have Z6596 := (m.poolC false [34, 58] [60] 0 1 (by decide))
  have Z6600 := (m.poolC false [34, 63] [60] 0 1 (by decide))
  have Z6606 := (m.poolC false [39, 51] [12] 1 0 (by decide))
  have Z6608 := (m.poolC false [39, 51] [60] 0 1 (by decide))
  have Z6610 := (m.poolC false [39, 53] [12] 1 0 (by decide))
  have Z6612 := (m.poolC false [39, 53] [60] 0 1 (by decide))
  have Z6614 := (m.poolC false [39, 54] [12] 1 0 (by decide))
  have Z6616 := (m.poolC false [39, 54] [60] 0 1 (by decide))
  have Z6618 := (m.poolC false [39, 57] [12] 1 0 (by decide))
  have Z6620 := (m.poolC false [39, 57] [60] 0 1 (by decide))
  have Z6622 := (m.poolC false [39, 58] [12] 1 0 (by decide))
  have Z6624 := (m.poolC false [39, 58] [60] 0 1 (by decide))
  have Z6628 := (m.poolC false [39, 63] [60] 0 1 (by decide))
  have Z6654 := (m.poolC false [51, 53] [12] 1 0 (by decide))
  have Z6656 := (m.poolC false [51, 53] [60] 0 1 (by decide))
  have Z6658 := (m.poolC false [51, 54] [12] 1 0 (by decide))
  have Z6660 := (m.poolC false [51, 54] [60] 0 1 (by decide))
  have Z6664 := (m.poolC false [51, 57] [60] 0 1 (by decide))
  have Z6666 := (m.poolC false [51, 58] [12] 1 0 (by decide))
  have Z6668 := (m.poolC false [51, 58] [60] 0 1 (by decide))
  have Z6672 := (m.poolC false [51, 63] [60] 0 1 (by decide))
  have Z6674 := (m.poolC false [53, 54] [12] 1 0 (by decide))
  have Z6676 := (m.poolC false [53, 54] [60] 0 1 (by decide))
  have Z6678 := (m.poolC false [53, 57] [12] 1 0 (by decide))
  have Z6680 := (m.poolC false [53, 57] [60] 0 1 (by decide))
  have Z6681 := (m.poolC false [53, 58] [12] 0 0 (by decide))
  have Z6682 := (m.poolC false [53, 58] [12] 1 0 (by decide))
  have Z6683 := (m.poolC false [53, 58] [60] 0 0 (by decide))
  have Z6684 := (m.poolC false [53, 58] [60] 0 1 (by decide))
  have Z6688 := (m.poolC false [53, 63] [60] 0 1 (by decide))
  have Z6692 := (m.poolC false [54, 57] [60] 0 1 (by decide))
  have Z6694 := (m.poolC false [54, 58] [12] 1 0 (by decide))
  have Z6696 := (m.poolC false [54, 58] [60] 0 1 (by decide))
  have Z6700 := (m.poolC false [54, 63] [60] 0 1 (by decide))
  have Z6704 := (m.poolC false [57, 58] [60] 0 1 (by decide))
  have Z6708 := (m.poolC false [57, 63] [60] 0 1 (by decide))
  have Z6712 := (m.poolC false [58, 63] [60] 0 1 (by decide))
  have Z6714 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 6, 15] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 6, 23] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 6, 53] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 6, 63] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 9, 57] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 9, 63] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 10, 53] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 10, 54] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 10, 63] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 53] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 54] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 15, 57] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 58] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 15, 63] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 23, 54] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 27, 54] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 27, 63] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 63] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 63] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 39, 58] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 39, 63] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 51, 63] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 53, 57] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 53, 58] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 53, 63] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 54, 63] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 58, 63] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 6, 53] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 15, 18] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 15, 54] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 15, 57] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 15, 58] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 15, 63] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 17, 63] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 23, 63] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 27, 54] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 27, 63] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 39, 54] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 53, 58] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 53, 63] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [6, 9, 15] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [6, 10, 15] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [6, 15, 17] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [6, 15, 18] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [6, 15, 27] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [6, 15, 34] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [6, 15, 51] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [6, 15, 54] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [6, 15, 58] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [6, 15, 63] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [6, 17, 23] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [6, 17, 39] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [6, 23, 27] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [6, 23, 51] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [6, 23, 54] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [6, 27, 63] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [6, 39, 54] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [6, 39, 63] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [6, 51, 53] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [6, 51, 63] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [6, 53, 58] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [6, 53, 63] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [6, 54, 63] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [9, 10, 53] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [9, 10, 54] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [9, 10, 63] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [9, 15, 53] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [9, 15, 54] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [9, 15, 57] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [9, 15, 58] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [9, 15, 63] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [9, 18, 23] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [9, 18, 57] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [9, 23, 63] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [9, 27, 53] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [9, 27, 54] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [9, 27, 63] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [9, 33, 58] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [9, 34, 63] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [9, 39, 53] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [9, 39, 63] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [9, 51, 57] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [9, 53, 58] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [10, 15, 18] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [10, 15, 23] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [10, 15, 33] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [10, 15, 53] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [10, 15, 54] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [10, 15, 58] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [10, 15, 63] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [10, 17, 27] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [10, 17, 39] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [10, 17, 58] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [10, 18, 23] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [10, 23, 27] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [10, 23, 51] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [10, 23, 57] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [10, 23, 58] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [10, 23, 63] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [10, 27, 54] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [10, 27, 63] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [10, 33, 53] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [10, 34, 63] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [10, 39, 51] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [10, 39, 53] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [10, 39, 63] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [10, 51, 53] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [10, 53, 58] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [10, 54, 63] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [15, 17, 34] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [15, 17, 53] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [15, 17, 58] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [15, 17, 63] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 33] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [15, 18, 34] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [15, 18, 54] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 18, 58] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [15, 18, 63] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [15, 23, 33] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [15, 23, 54] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [15, 23, 57] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [15, 23, 58] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [15, 23, 63] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 27, 53] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 27, 54] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 27, 58] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [15, 27, 63] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 33, 53] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 33, 58] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 33, 63] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [15, 34, 53] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 34, 54] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [15, 34, 57] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 34, 58] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [15, 34, 63] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 39, 53] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [15, 39, 54] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [15, 39, 57] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 39, 58] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [15, 39, 63] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 51, 53] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [15, 51, 58] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [15, 51, 63] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [15, 53, 54] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 53, 58] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [15, 53, 63] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 54, 58] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [15, 54, 63] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [15, 57, 58] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [15, 57, 63] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [15, 58, 63] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 63] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [17, 23, 57] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 27, 58] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 39, 54] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [17, 39, 57] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 39, 58] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [17, 39, 63] [] 0 0 (by decide))
  have Z7558 := (m.poolC false [17, 53, 57] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 53, 58] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [18, 23, 57] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 23, 58] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 23, 63] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [18, 27, 53] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 27, 63] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [18, 39, 53] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [18, 39, 63] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [18, 51, 53] [] 0 0 (by decide))
  have Z7624 := (m.poolC false [18, 53, 57] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 53, 58] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [18, 54, 63] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 27, 58] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [23, 27, 63] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [23, 33, 63] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [23, 34, 63] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [23, 39, 53] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [23, 39, 54] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [23, 39, 63] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [23, 51, 63] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [23, 53, 54] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [23, 53, 58] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [23, 54, 63] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [23, 57, 63] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [23, 58, 63] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [27, 33, 58] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [27, 33, 63] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [27, 34, 63] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [27, 39, 53] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [27, 39, 54] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [27, 39, 63] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [27, 53, 54] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [27, 53, 58] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [27, 54, 63] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [33, 34, 54] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 63] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [33, 39, 54] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [33, 39, 57] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 39, 58] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 51, 63] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 53, 58] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [33, 53, 63] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [33, 54, 63] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [33, 58, 63] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [34, 39, 53] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [34, 39, 54] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [34, 39, 57] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [34, 39, 58] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 39, 63] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [34, 51, 54] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [34, 51, 63] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [34, 53, 58] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [34, 53, 63] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [34, 54, 63] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [34, 58, 63] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [39, 51, 54] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [39, 51, 57] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [39, 51, 58] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [39, 51, 63] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [39, 53, 57] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [39, 53, 58] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [39, 53, 63] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [39, 54, 63] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [39, 57, 63] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [51, 53, 58] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [53, 54, 58] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [53, 54, 63] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [53, 57, 58] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [53, 58, 63] [] 0 0 (by decide))
  intro h15 h24 h39 h40 h56 h64 h72 h79 h80 h92 h94 h103 h108 h120 h124 h127
  have u15 := negOk (f:=f) (i:=15) (fun eq => h15 ((cell (p:=z) (x:=14) (s:=0) (by decide) (by decide)).mp eq))
  have u24 := negOk (f:=f) (i:=24) (fun eq => h24 ((cell (p:=z) (x:=23) (s:=0) (by decide) (by decide)).mp eq))
  have u39 := posOk (f:=f) (i:=39) ((cell (p:=z) (x:=38) (s:=0) (by decide) (by decide)).mpr h39)
  have u40 := negOk (f:=f) (i:=40) (fun eq => h40 ((cell (p:=z) (x:=39) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := posOk (f:=f) (i:=56) ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mpr h56)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u72 := negOk (f:=f) (i:=72) (fun eq => h72 ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mp eq))
  have u79 := negOk (f:=f) (i:=79) (fun eq => h79 ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mp eq))
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u92 := negOk (f:=f) (i:=92) (fun eq => h92 ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mp eq))
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := posOk (f:=f) (i:=108) ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mpr h108)
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := posOk (f:=f) (i:=124) ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mpr h124)
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u29 := Z1466
  have u93 := Z1467
  have u44 := (R u108 Z2242 108)
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have u60 := (R u124 Z3052 124)
  have good : Claims4 f s37297 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3642,(R Z6747 u64 64),(R u1 Z3 1)⟩,⟨Z883,Z4594,(R Z7477 u80 80),Z883⟩,⟨Z1749,(R (R Z5223 u15 15) u79 79),Z1749,Z1749⟩,⟨(R u113 Z2551 113),Z6052,(R u113 Z2551 113),(R u113 Z2551 113)⟩⟩,⟨⟨Z141,Z3855,(R Z6877 u64 64),Z141⟩,⟨(R Z1040 u92 92),(R Z4817 u72 72),(R (R Z7684 u24 24) u64 64),(R Z1040 u92 92)⟩,⟨Z1951,Z5353,Z1951,Z1951⟩,⟨(R u56 (R u39 Z2793 39) 56),Z6258,(R u56 (R u39 Z2793 39) 56),(R u56 (R u39 Z2793 39) 56)⟩⟩,⟨⟨(R (R (R Z350 u72 72) u79 79) u103 103),Z4094,(R Z7180 u40 40),(R (R (R Z350 u72 72) u79 79) u103 103)⟩,⟨(R u93 Z1281 93),(R Z4951 u127 127),(R u93 Z1281 93),(R u93 Z1281 93)⟩,⟨(R u108 Z2220 108),Z5554,(R u108 Z2220 108),(R u108 Z2220 108)⟩,⟨(R u124 Z3089 124),(R Z6398 u64 64),(R u124 Z3089 124),(R u124 Z3089 124)⟩⟩,⟨⟨Z558,Z4277,Z7357,Z558⟩,⟨(R u29 Z1474 29),Z5097,(R u29 Z1474 29),(R u29 Z1474 29)⟩,⟨(R u109 Z2358 109),(R Z5746 u127 127),(R u109 Z2358 109),(R u109 Z2358 109)⟩,⟨Z3399,(R Z6538 u40 40),Z3399,Z3399⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3707,(R Z6771 u40 40),(R u65 Z27 65)⟩,⟨Z933,(R Z4706 u127 127),(R Z7502 u24 24),Z933⟩,⟨(R Z1817 u103 103),(R (R Z5245 u15 15) u79 79),(R Z1817 u103 103),(R Z1817 u103 103)⟩,⟨(R u49 Z2590 49),Z6094,(R u49 Z2590 49),(R u49 Z2590 49)⟩⟩,⟨⟨Z177,Z3883,(R Z6940 u80 80),Z177⟩,⟨(R Z1119 u24 24),(R Z4854 u72 72),(R (R Z7729 u64 64) u92 92),(R Z1119 u24 24)⟩,⟨(R u39 Z1989 39),Z5388,(R u39 Z1989 39),(R u39 Z1989 39)⟩,⟨(R (R u56 (R (R Z2866 u24 24) u40 40) 56) u64 64),(R Z6300 u80 80),(R (R u56 (R (R Z2866 u24 24) u40 40) 56) u64 64),(R (R u56 (R (R Z2866 u24 24) u40 40) 56) u64 64)⟩⟩,⟨⟨(R u65 Z441 65),Z4143,(R (R Z7201 u64 64) u80 80),(R u65 Z441 65)⟩,⟨Z1330,Z4986,Z1330,Z1330⟩,⟨(R u108 Z2281 108),Z5603,(R u108 Z2281 108),(R u108 Z2281 108)⟩,⟨(R Z3182 u64 64),Z6440,(R Z3182 u64 64),(R Z3182 u64 64)⟩⟩,⟨⟨Z579,Z4352,(R Z7409 u80 80),Z579⟩,⟨(R u29 Z1501 29),Z5132,(R u29 Z1501 29),(R u29 Z1501 29)⟩,⟨(R (R (R Z2433 u79 79) u103 103) u127 127),Z5886,(R (R (R Z2433 u79 79) u103 103) u127 127),(R (R (R Z2433 u79 79) u103 103) u127 127)⟩,⟨Z3488,Z6580,Z3488,Z3488⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3758,(R (R Z6792 u64 64) u80 80),(R u1 Z44 1)⟩,⟨Z980,(R (R (R Z4751 u15 15) u72 72) u79 79),(R Z7544 u40 40),Z980⟩,⟨(R u108 Z1852 108),(R (R (R Z5267 u15 15) u79 79) u127 127),(R u108 Z1852 108),(R u108 Z1852 108)⟩,⟨(R u124 Z2662 124),Z6152,(R u124 Z2662 124),(R u124 Z2662 124)⟩⟩,⟨⟨(R u65 Z233 65),(R Z3998 u72 72),(R (R Z7015 u40 40) u64 64),(R u65 Z233 65)⟩,⟨Z1160,Z4907,(R Z7770 u40 40),Z1160⟩,⟨Z2133,Z5436,Z2133,Z2133⟩,⟨Z2966,(R Z6330 u80 80),Z2966,Z2966⟩⟩,⟨⟨Z483,(R (R Z4200 u15 15) u79 79),(R Z7257 u40 40),Z483⟩,⟨Z1375,Z5023,Z1375,Z1375⟩,⟨(R u45 Z2306 45),(R Z5642 u127 127),(R u45 Z2306 45),(R u45 Z2306 45)⟩,⟨(R u124 Z3309 124),(R Z6474 u24 24),(R u124 Z3309 124),(R u124 Z3309 124)⟩⟩,⟨⟨(R u109 (R u93 Z664 93) 109),Z4450,(R (R Z7430 u24 24) u80 80),(R u109 (R u93 Z664 93) 109)⟩,⟨(R u29 Z1568 29),Z5172,(R u29 Z1568 29),(R u29 Z1568 29)⟩,⟨(R u49 Z2490 49),(R Z5972 u80 80),(R u49 Z2490 49),(R u49 Z2490 49)⟩,⟨Z3534,(R Z6622 u40 40),Z3534,Z3534⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3800,(R Z6835 u92 92),(R u1 Z92 1)⟩,⟨Z1005,(R (R (R Z4775 u15 15) u72 72) u79 79),Z7624,Z1005⟩,⟨(R u45 (R u39 Z1885 39) 45),(R (R Z5298 u15 15) u79 79),(R u45 (R u39 Z1885 39) 45),(R u45 (R u39 Z1885 39) 45)⟩,⟨(R u56 Z2748 56),Z6212,(R u56 Z2748 56),(R u56 Z2748 56)⟩⟩,⟨⟨Z283,(R (R Z4054 u15 15) u79 79),(R Z7083 u24 24),Z283⟩,⟨Z1195,(R (R Z4926 u15 15) u79 79),(R (R Z7807 u40 40) u64 64),Z1195⟩,⟨(R u108 Z2175 108),(R Z5498 u127 127),(R u108 Z2175 108),(R u108 Z2175 108)⟩,⟨Z3018,(R Z6360 u92 92),Z3018,Z3018⟩⟩,⟨⟨Z507,(R (R Z4234 u15 15) u79 79),(R (R Z7306 u64 64) u80 80),Z507⟩,⟨Z1416,(R (R Z5064 u15 15) u79 79),Z1416,Z1416⟩,⟨(R u109 Z2325 109),(R Z5697 u127 127),(R u109 Z2325 109),(R u109 Z2325 109)⟩,⟨Z3339,(R (R Z6504 u40 40) u92 92),Z3339,Z3339⟩⟩,⟨⟨Z789,Z4526,(R Z7451 u80 80),Z789⟩,⟨(R (R Z1656 u80 80) u94 94),(R (R Z5201 u15 15) u79 79),(R (R Z1656 u80 80) u94 94),(R (R Z1656 u80 80) u94 94)⟩,⟨(R u113 Z2517 113),Z6010,(R u113 Z2517 113),(R u113 Z2517 113)⟩,⟨Z3594,Z6682,Z3594,Z3594⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),Z3651,(R Z6753 u92 92),(R u1 Z11 1)⟩,⟨Z907,Z4603,(R (R Z7482 u64 64) u80 80),Z907⟩,⟨Z1762,(R (R Z5228 u15 15) u79 79),Z1762,Z1762⟩,⟨(R u113 Z2555 113),(R Z6058 u92 92),(R u113 Z2555 113),(R u113 Z2555 113)⟩⟩,⟨⟨Z158,Z3866,(R Z6902 u80 80),Z158⟩,⟨Z1065,(R Z4827 u72 72),(R (R Z7689 u40 40) u92 92),Z1065⟩,⟨Z1961,Z5361,Z1961,Z1961⟩,⟨(R u39 Z2803 39),Z6272,(R u39 Z2803 39),(R u39 Z2803 39)⟩⟩,⟨⟨Z355,Z4113,(R Z7188 u80 80),Z355⟩,⟨(R u93 Z1293 93),Z4957,(R u93 Z1293 93),(R u93 Z1293 93)⟩,⟨Z2235,Z5579,Z2235,Z2235⟩,⟨(R u124 (R Z3100 u92 92) 124),(R Z6406 u92 92),(R u124 (R Z3100 u92 92) 124),(R u124 (R Z3100 u92 92) 124)⟩⟩,⟨⟨Z562,(R Z4310 u127 127),(R Z7372 u40 40),Z562⟩,⟨(R u29 Z1483 29),Z5110,(R u29 Z1483 29),(R u29 Z1483 29)⟩,⟨(R u109 Z2362 109),Z5800,(R u109 Z2362 109),(R u109 Z2362 109)⟩,⟨Z3420,Z6550,Z3420,Z3420⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3715,(R Z6779 u80 80),(R u65 Z31 65)⟩,⟨Z957,(R (R (R Z4734 u15 15) u72 72) u79 79),(R Z7509 u24 24),Z957⟩,⟨Z1828,(R (R Z5249 u15 15) u79 79),Z1828,Z1828⟩,⟨(R u113 Z2604 113),(R Z6112 u80 80),(R u113 Z2604 113),(R u113 Z2604 113)⟩⟩,⟨⟨Z187,Z3946,(R (R Z6945 u64 64) u80 80),Z187⟩,⟨Z1127,(R Z4869 u72 72),(R Z7742 u40 40),Z1127⟩,⟨(R u39 Z1996 39),Z5403,(R u39 Z1996 39),(R u39 Z1996 39)⟩,⟨Z2916,(R (R Z6306 u80 80) u92 92),Z2916,Z2916⟩⟩,⟨⟨Z459,Z4150,(R Z7215 u24 24),Z459⟩,⟨Z1343,Z4993,Z1343,Z1343⟩,⟨(R u124 (R u108 Z2285 108) 124),Z5612,(R u124 (R u108 Z2285 108) 124),(R u124 (R u108 Z2285 108) 124)⟩,⟨(R Z3206 u94 94),(R Z6448 u64 64),(R Z3206 u94 94),(R Z3206 u94 94)⟩⟩,⟨⟨(R Z591 u44 44),Z4370,(R Z7413 u80 80),(R Z591 u44 44)⟩,⟨(R u29 Z1505 29),Z5139,(R u29 Z1505 29),(R u29 Z1505 29)⟩,⟨(R (R Z2458 u44 44) u64 64),(R Z5922 u40 40),(R (R Z2458 u44 44) u64 64),(R (R Z2458 u44 44) u64 64)⟩,⟨Z3496,Z6592,Z3496,Z3496⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3762,(R Z6798 u40 40),(R u65 Z64 65)⟩,⟨Z985,(R Z4756 u72 72),(R (R Z7567 u24 24) u92 92),Z985⟩,⟨Z1856,(R (R Z5272 u15 15) u79 79),Z1856,Z1856⟩,⟨(R Z2677 u120 120),Z6172,(R Z2677 u120 120),(R Z2677 u120 120)⟩⟩,⟨⟨Z251,(R Z4007 u72 72),(R Z7038 u80 80),Z251⟩,⟨(R Z1171 u24 24),Z4911,(R Z7774 u40 40),(R Z1171 u24 24)⟩,⟨Z2146,Z5443,Z2146,Z2146⟩,⟨(R u124 Z2976 124),(R Z6340 u80 80),(R u124 Z2976 124),(R u124 Z2976 124)⟩⟩,⟨⟨Z491,(R (R Z4207 u15 15) u79 79),(R (R Z7271 u40 40) u64 64),Z491⟩,⟨Z1383,(R Z5041 u127 127),Z1383,Z1383⟩,⟨(R u109 Z2313 109),Z5656,(R u109 Z2313 109),(R u109 Z2313 109)⟩,⟨Z3319,(R Z6481 u24 24),Z3319,Z3319⟩⟩,⟨⟨Z692,Z4470,(R (R Z7434 u80 80) u92 92),Z692⟩,⟨(R (R Z1604 u79 79) u127 127),Z5178,(R (R Z1604 u79 79) u127 127),(R (R Z1604 u79 79) u127 127)⟩,⟨(R u49 Z2505 49),Z5980,(R u49 Z2505 49),(R u49 Z2505 49)⟩,⟨Z3543,Z6656,Z3543,Z3543⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3829,(R Z6847 u64 64),(R u1 Z103 1)⟩,⟨Z1019,(R (R (R Z4782 u15 15) u72 72) u79 79),(R (R Z7641 u24 24) u92 92),Z1019⟩,⟨(R Z1920 u103 103),(R (R (R Z5306 u15 15) u79 79) u127 127),(R Z1920 u103 103),(R Z1920 u103 103)⟩,⟨Z2768,Z6224,Z2768,Z2768⟩⟩,⟨⟨(R Z294 u72 72),Z4060,(R Z7112 u24 24),(R Z294 u72 72)⟩,⟨Z1199,(R (R Z4931 u15 15) u79 79),(R (R Z7814 u40 40) u64 64),Z1199⟩,⟨Z2180,Z5511,Z2180,Z2180⟩,⟨(R u124 Z3028 124),Z6368,(R u124 Z3028 124),(R u124 Z3028 124)⟩⟩,⟨⟨Z511,(R (R Z4247 u15 15) u79 79),Z7318,Z511⟩,⟨Z1424,(R (R Z5071 u15 15) u79 79),Z1424,Z1424⟩,⟨(R u45 Z2330 45),Z5708,(R u45 Z2330 45),(R u45 Z2330 45)⟩,⟨Z3353,(R Z6516 u92 92),Z3353,Z3353⟩⟩,⟨⟨Z793,Z4531,(R Z7456 u80 80),Z793⟩,⟨(R u49 (R u1 Z1675 1) 49),(R (R Z5208 u15 15) u79 79),(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u49 Z2523 49),Z6020,(R u49 Z2523 49),(R u49 Z2523 49)⟩,⟨Z3614,Z6692,Z3614,Z3614⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3672,Z6758,(R u65 Z19 65)⟩,⟨Z924,Z4655,(R (R Z7487 u64 64) u80 80),Z924⟩,⟨(R u39 Z1782 39),(R (R (R Z5234 u15 15) u79 79) u127 127),(R u39 Z1782 39),(R u39 Z1782 39)⟩,⟨Z2574,Z6068,Z2574,Z2574⟩⟩,⟨⟨Z162,Z3875,Z6911,Z162⟩,⟨(R u93 Z1082 93),(R Z4836 u72 72),(R (R Z7704 u64 64) u92 92),(R u93 Z1082 93)⟩,⟨Z1968,Z5373,Z1968,Z1968⟩,⟨(R (R Z2835 u120 120) u127 127),Z6280,(R (R Z2835 u120 120) u127 127),(R (R Z2835 u120 120) u127 127)⟩⟩,⟨⟨(R (R Z377 u24 24) u40 40),(R (R Z4123 u15 15) u79 79),(R Z7192 u80 80),(R (R Z377 u24 24) u40 40)⟩,⟨Z1311,Z4964,Z1311,Z1311⟩,⟨(R u124 (R u108 Z2271 108) 124),Z5589,(R u124 (R u108 Z2271 108) 124),(R u124 (R u108 Z2271 108) 124)⟩,⟨(R u45 (R u29 Z3124 29) 45),Z6416,(R u45 (R u29 Z3124 29) 45),(R u45 (R u29 Z3124 29) 45)⟩⟩,⟨⟨Z566,Z4322,(R Z7394 u64 64),Z566⟩,⟨(R u93 Z1492 93),Z5120,(R u93 Z1492 93),(R u93 Z1492 93)⟩,⟨Z2382,Z5809,Z2382,Z2382⟩,⟨Z3430,Z6560,Z3430,Z3430⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3721,(R Z6783 u80 80),(R u1 Z36 1)⟩,⟨Z962,(R Z4738 u72 72),(R Z7517 u92 92),Z962⟩,⟨(R Z1842 u44 44),(R (R Z5256 u15 15) u79 79),(R Z1842 u44 44),(R Z1842 u44 44)⟩,⟨(R u113 Z2614 113),(R Z6124 u24 24),(R u113 Z2614 113),(R u113 Z2614 113)⟩⟩,⟨⟨Z191,(R Z3980 u72 72),(R Z6960 u92 92),Z191⟩,⟨Z1137,(R Z4887 u72 72),(R Z7746 u40 40),Z1137⟩,⟨(R (R (R Z2079 u72 72) u103 103) u120 120),(R Z5417 u127 127),(R (R (R Z2079 u72 72) u103 103) u120 120),(R (R (R Z2079 u72 72) u103 103) u120 120)⟩,⟨(R u113 Z2933 113),(R Z6312 u80 80),(R u113 Z2933 113),(R u113 Z2933 113)⟩⟩,⟨⟨Z471,Z4182,(R Z7239 u92 92),Z471⟩,⟨(R (R Z1356 u92 92) u94 94),Z5003,(R (R Z1356 u92 92) u94 94),(R (R Z1356 u92 92) u94 94)⟩,⟨(R u108 Z2290 108),Z5619,(R u108 Z2290 108),(R u108 Z2290 108)⟩,⟨(R Z3232 u64 64),(R Z6456 u24 24),(R Z3232 u64 64),(R Z3232 u64 64)⟩⟩,⟨⟨(R u108 Z606 108),Z4402,(R Z7419 u80 80),(R u108 Z606 108)⟩,⟨(R u29 Z1509 29),Z5146,(R u29 Z1509 29),(R u29 Z1509 29)⟩,⟨(R u108 Z2466 108),Z5954,(R u108 Z2466 108),(R u108 Z2466 108)⟩,⟨Z3505,(R Z6606 u40 40),Z3505,Z3505⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3767,Z6809,(R u65 Z68 65)⟩,⟨Z991,(R (R Z4767 u72 72) u127 127),(R (R Z7577 u24 24) u64 64),Z991⟩,⟨Z1860,(R (R Z5279 u15 15) u79 79),Z1860,Z1860⟩,⟨Z2734,Z6180,Z2734,Z2734⟩⟩,⟨⟨Z263,(R Z4022 u72 72),(R (R Z7070 u24 24) u80 80),Z263⟩,⟨Z1177,Z4916,Z7789,Z1177⟩,⟨(R Z2158 u44 44),Z5458,(R Z2158 u44 44),(R Z2158 u44 44)⟩,⟨(R u124 Z2985 124),(R (R Z6346 u64 64) u80 80),(R u124 Z2985 124),(R u124 Z2985 124)⟩⟩,⟨⟨Z498,(R (R Z4215 u15 15) u79 79),(R (R Z7295 u24 24) u80 80),Z498⟩,⟨(R Z1407 u92 92),(R Z5050 u127 127),(R Z1407 u92 92),(R Z1407 u92 92)⟩,⟨(R u109 Z2317 109),Z5670,(R u109 Z2317 109),(R u109 Z2317 109)⟩,⟨Z3325,(R Z6488 u24 24),Z3325,Z3325⟩⟩,⟨⟨Z696,Z4494,(R (R Z7439 u80 80) u92 92),Z696⟩,⟨(R Z1629 u64 64),(R Z5192 u127 127),(R Z1629 u64 64),(R Z1629 u64 64)⟩,⟨(R u113 Z2509 113),(R Z5988 u92 92),(R u113 Z2509 113),(R u113 Z2509 113)⟩,⟨Z3572,Z6666,Z3572,Z3572⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3842,(R Z6858 u40 40),(R u65 Z117 65)⟩,⟨Z1027,(R Z4799 u72 72),(R (R Z7659 u24 24) u64 64),Z1027⟩,⟨Z1934,Z5317,Z1934,Z1934⟩,⟨Z2780,(R Z6236 u80 80),Z2780,Z2780⟩⟩,⟨⟨Z298,Z4070,(R (R Z7151 u40 40) u64 64),Z298⟩,⟨Z1232,Z4938,(R Z7845 u64 64),Z1232⟩,⟨Z2203,Z5523,Z2203,Z2203⟩,⟨Z3045,(R Z6372 u40 40),Z3045,Z3045⟩⟩,⟨⟨Z532,(R (R (R Z4251 u15 15) u79 79) u127 127),(R Z7337 u24 24),Z532⟩,⟨(R Z1435 u60 60),Z5076,(R Z1435 u60 60),(R Z1435 u60 60)⟩,⟨(R u45 Z2334 45),Z5719,(R u45 Z2334 45),(R u45 Z2334 45)⟩,⟨Z3372,(R Z6526 u92 92),Z3372,Z3372⟩⟩,⟨⟨Z797,Z4546,(R (R Z7460 u64 64) u80 80),Z797⟩,⟨(R u113 (R u65 Z1701 65) 113),(R (R Z5212 u15 15) u79 79),(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u49 Z2527 49),Z6030,(R u49 Z2527 49),(R u49 Z2527 49)⟩,⟨Z3619,Z6704,Z3619,Z3619⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3679,(R Z6764 u80 80),(R u65 Z23 65)⟩,⟨Z929,(R Z4670 u127 127),(R Z7493 u40 40),Z929⟩,⟨(R Z1812 u103 103),(R (R Z5238 u15 15) u79 79),(R Z1812 u103 103),(R Z1812 u103 103)⟩,⟨(R u49 Z2578 49),Z6080,(R u49 Z2578 49),(R u49 Z2578 49)⟩⟩,⟨⟨Z166,Z3879,(R (R Z6934 u24 24) u80 80),Z166⟩,⟨Z1114,(R Z4844 u72 72),(R (R (R Z7711 u40 40) u64 64) u92 92),Z1114⟩,⟨Z1973,Z5380,Z1973,Z1973⟩,⟨(R (R Z2839 u103 103) u127 127),(R Z6292 u64 64),(R (R Z2839 u103 103) u127 127),(R (R Z2839 u103 103) u127 127)⟩⟩,⟨⟨(R u1 Z408 1),Z4132,(R Z7197 u80 80),(R u1 Z408 1)⟩,⟨Z1323,Z4979,Z1323,Z1323⟩,⟨(R u124 (R u108 Z2276 108) 124),Z5598,(R u124 (R u108 Z2276 108) 124),(R u124 (R u108 Z2276 108) 124)⟩,⟨Z3158,Z6430,Z3158,Z3158⟩⟩,⟨⟨Z571,Z4336,(R Z7402 u80 80),Z571⟩,⟨(R u93 Z1496 93),(R Z5126 u127 127),(R u93 Z1496 93),(R u93 Z1496 93)⟩,⟨(R u45 (R u39 Z2393 39) 45),(R Z5852 u127 127),(R u45 (R u39 Z2393 39) 45),(R u45 (R u39 Z2393 39) 45)⟩,⟨Z3454,(R Z6569 u40 40),Z3454,Z3454⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3737,(R Z6788 u80 80),(R u1 Z40 1)⟩,⟨Z970,(R Z4744 u72 72),(R Z7540 u40 40),Z970⟩,⟨Z1848,(R (R Z5261 u15 15) u79 79),Z1848,Z1848⟩,⟨Z2626,(R Z6140 u40 40),Z2626,Z2626⟩⟩,⟨⟨(R u1 Z195 1),(R Z3986 u72 72),(R Z6988 u92 92),(R u1 Z195 1)⟩,⟨(R Z1145 u94 94),(R (R Z4903 u72 72) u127 127),Z7761,(R Z1145 u94 94)⟩,⟨(R u45 Z2084 45),Z5431,(R u45 Z2084 45),(R u45 Z2084 45)⟩,⟨Z2953,(R (R Z6318 u40 40) u80 80),Z2953,Z2953⟩⟩,⟨⟨Z477,(R (R Z4193 u15 15) u79 79),(R (R Z7247 u64 64) u92 92),Z477⟩,⟨Z1362,Z5010,Z1362,Z1362⟩,⟨(R u45 Z2300 45),Z5633,(R u45 Z2300 45),(R u45 Z2300 45)⟩,⟨Z3237,(R (R Z6464 u24 24) u40 40),Z3237,Z3237⟩⟩,⟨⟨(R u45 (R u29 Z637 29) 45),Z4426,(R (R Z7424 u24 24) u80 80),(R u45 (R u29 Z637 29) 45)⟩,⟨(R u29 Z1555 29),Z5159,(R u29 Z1555 29),(R u29 Z1555 29)⟩,⟨(R u108 Z2473 108),Z5962,(R u108 Z2473 108),(R u108 Z2473 108)⟩,⟨Z3528,(R Z6614 u40 40),Z3528,Z3528⟩⟩⟩,⟨⟨⟨Z88,Z3793,(R Z6825 u24 24),Z88⟩,⟨Z998,(R (R (R Z4771 u15 15) u72 72) u79 79),(R Z7597 u40 40),Z998⟩,⟨(R u108 Z1864 108),(R (R Z5292 u15 15) u79 79),(R u108 Z1864 108),(R u108 Z1864 108)⟩,⟨Z2742,(R Z6192 u92 92),Z2742,Z2742⟩⟩,⟨⟨Z270,(R Z4032 u72 72),(R Z7076 u80 80),Z270⟩,⟨Z1182,(R (R Z4922 u15 15) u79 79),(R Z7803 u40 40),Z1182⟩,⟨(R u108 Z2164 108),Z5475,(R u108 Z2164 108),(R u108 Z2164 108)⟩,⟨Z2991,Z6352,Z2991,Z2991⟩⟩,⟨⟨Z503,(R (R Z4220 u15 15) u79 79),(R Z7301 u80 80),Z503⟩,⟨(R Z1411 u92 92),(R (R Z5060 u15 15) u79 79),(R Z1411 u92 92),(R Z1411 u92 92)⟩,⟨(R u109 Z2321 109),(R Z5679 u127 127),(R u109 Z2321 109),(R u109 Z2321 109)⟩,⟨Z3331,(R Z6496 u92 92),Z3331,Z3331⟩⟩,⟨⟨(R (R Z720 u80 80) u94 94),Z4507,(R Z7444 u80 80),(R (R Z720 u80 80) u94 94)⟩,⟨Z1641,(R (R Z5196 u15 15) u79 79),Z1641,Z1641⟩,⟨(R u113 Z2513 113),(R Z5998 u40 40),(R u113 Z2513 113),(R u113 Z2513 113)⟩,⟨Z3585,Z6676,Z3585,Z3585⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3848,Z6869,(R u65 Z127 65)⟩,⟨(R Z1036 u92 92),(R Z4808 u72 72),(R (R (R Z7666 u24 24) u40 40) u64 64),(R Z1036 u92 92)⟩,⟨(R Z1946 u40 40),Z5340,(R Z1946 u40 40),(R Z1946 u40 40)⟩,⟨(R Z2784 u120 120),(R Z6248 u24 24),(R Z2784 u120 120),(R Z2784 u120 120)⟩⟩,⟨⟨(R u39 Z310 39),Z4080,(R Z7166 u64 64),(R u39 Z310 39)⟩,⟨(R (R Z1252 u72 72) u120 120),Z4942,(R (R Z1252 u72 72) u120 120),(R (R Z1252 u72 72) u120 120)⟩,⟨(R Z2211 u44 44),Z5537,(R Z2211 u44 44),(R Z2211 u44 44)⟩,⟨(R u124 (R u108 Z3081 108) 124),Z6386,(R u124 (R u108 Z3081 108) 124),(R u124 (R u108 Z3081 108) 124)⟩⟩,⟨⟨Z541,Z4258,(R (R Z7345 u40 40) u92 92),Z541⟩,⟨(R u29 Z1468 29),(R Z5087 u127 127),(R u29 Z1468 29),(R u29 Z1468 29)⟩,⟨(R u45 Z2338 45),Z5736,(R u45 Z2338 45),(R u45 Z2338 45)⟩,⟨Z3392,(R (R Z6532 u64 64) u92 92),Z3392,Z3392⟩⟩,⟨⟨(R u113 (R u65 Z866 65) 113),Z4562,(R (R Z7465 u40 40) u80 80),(R u113 (R u65 Z866 65) 113)⟩,⟨Z1723,(R (R Z5217 u15 15) u79 79),Z1723,Z1723⟩,⟨(R u49 Z2531 49),Z6038,(R u49 Z2531 49),(R u49 Z2531 49)⟩,⟨Z3635,Z6726,Z3635,Z3635⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3644,Z6748,(R u1 Z5 1)⟩,⟨Z894,Z4595,(R (R Z7478 u64 64) u80 80),Z894⟩,⟨Z1759,(R (R Z5224 u15 15) u79 79),Z1759,Z1759⟩,⟨(R u113 Z2552 113),(R Z6054 u24 24),(R u113 Z2552 113),(R u113 Z2552 113)⟩⟩,⟨⟨Z146,Z3856,(R Z6880 u64 64),Z146⟩,⟨(R Z1041 u92 92),(R Z4824 u72 72),(R (R Z7686 u24 24) u64 64),(R Z1041 u92 92)⟩,⟨Z1954,Z5356,Z1954,Z1954⟩,⟨(R u56 (R u39 Z2795 39) 56),Z6260,(R u56 (R u39 Z2795 39) 56),(R u56 (R u39 Z2795 39) 56)⟩⟩,⟨⟨(R (R (R Z351 u72 72) u79 79) u103 103),Z4096,Z7183,(R (R (R Z351 u72 72) u79 79) u103 103)⟩,⟨(R u93 Z1286 93),Z4952,(R u93 Z1286 93),(R u93 Z1286 93)⟩,⟨(R u108 Z2223 108),Z5567,(R u108 Z2223 108),(R u108 Z2223 108)⟩,⟨(R u124 (R u108 Z3090 108) 124),(R Z6400 u64 64),(R u124 (R u108 Z3090 108) 124),(R u124 (R u108 Z3090 108) 124)⟩⟩,⟨⟨(R Z559 u79 79),Z4278,(R Z7362 u40 40),(R Z559 u79 79)⟩,⟨(R u29 Z1475 29),(R Z5101 u127 127),(R u29 Z1475 29),(R u29 Z1475 29)⟩,⟨(R u109 Z2359 109),(R Z5752 u127 127),(R u109 Z2359 109),(R u109 Z2359 109)⟩,⟨Z3410,(R Z6540 u40 40),Z3410,Z3410⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3708,Z6774,(R u65 Z28 65)⟩,⟨Z934,(R Z4707 u127 127),(R Z7503 u24 24),Z934⟩,⟨Z1818,(R (R (R Z5246 u15 15) u79 79) u127 127),Z1818,Z1818⟩,⟨(R u49 Z2591 49),Z6096,(R u49 Z2591 49),(R u49 Z2591 49)⟩⟩,⟨⟨Z181,Z3884,(R Z6942 u80 80),Z181⟩,⟨(R Z1121 u24 24),(R Z4857 u72 72),(R Z7733 u40 40),(R Z1121 u24 24)⟩,⟨(R u39 Z1990 39),Z5398,(R u39 Z1990 39),(R u39 Z1990 39)⟩,⟨(R u49 Z2895 49),(R (R Z6302 u24 24) u80 80),(R u49 Z2895 49),(R u49 Z2895 49)⟩⟩,⟨⟨(R u65 Z446 65),Z4145,(R Z7203 u24 24),(R u65 Z446 65)⟩,⟨Z1332,(R Z4990 u127 127),Z1332,Z1332⟩,⟨(R u124 (R u108 Z2282 108) 124),Z5606,(R u124 (R u108 Z2282 108) 124),(R u124 (R u108 Z2282 108) 124)⟩,⟨Z3183,Z6442,Z3183,Z3183⟩⟩,⟨⟨Z582,Z4364,(R (R Z7410 u64 64) u80 80),Z582⟩,⟨(R u29 Z1502 29),Z5133,(R u29 Z1502 29),(R u29 Z1502 29)⟩,⟨Z2435,Z5890,Z2435,Z2435⟩,⟨Z3489,Z6582,Z3489,Z3489⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3759,Z6793,(R u1 Z45 1)⟩,⟨Z982,(R Z4752 u72 72),(R (R Z7545 u40 40) u64 64),Z982⟩,⟨(R u108 Z1853 108),(R (R Z5268 u15 15) u79 79),(R u108 Z1853 108),(R u108 Z1853 108)⟩,⟨(R u124 Z2663 124),Z6154,(R u124 Z2663 124),(R u124 Z2663 124)⟩⟩,⟨⟨Z244,(R Z4000 u72 72),Z7022,Z244⟩,⟨Z1165,Z4908,(R Z7771 u40 40),Z1165⟩,⟨Z2136,Z5438,Z2136,Z2136⟩,⟨(R Z2968 u60 60),(R Z6332 u80 80),(R Z2968 u60 60),(R Z2968 u60 60)⟩⟩,⟨⟨Z485,(R (R Z4202 u15 15) u79 79),(R Z7264 u64 64),Z485⟩,⟨Z1380,(R Z5028 u127 127),Z1380,Z1380⟩,⟨(R u45 Z2308 45),Z5645,(R u45 Z2308 45),(R u45 Z2308 45)⟩,⟨(R (R Z3314 u120 120) u127 127),(R Z6476 u24 24),(R (R Z3314 u120 120) u127 127),(R (R Z3314 u120 120) u127 127)⟩⟩,⟨⟨Z671,Z4451,(R (R Z7431 u24 24) u80 80),Z671⟩,⟨(R u93 Z1580 93),Z5173,(R u93 Z1580 93),(R u93 Z1580 93)⟩,⟨(R u49 Z2492 49),Z5974,(R u49 Z2492 49),(R u49 Z2492 49)⟩,⟨Z3536,(R Z6624 u40 40),Z3536,Z3536⟩⟩⟩,⟨⟨⟨(R u1 Z99 1),Z3823,(R (R Z6838 u64 64) u92 92),(R u1 Z99 1)⟩,⟨Z1009,(R (R (R Z4777 u15 15) u72 72) u79 79),Z7625,Z1009⟩,⟨(R u45 (R u39 Z1886 39) 45),(R (R Z5301 u15 15) u79 79),(R u45 (R u39 Z1886 39) 45),(R u45 (R u39 Z1886 39) 45)⟩,⟨(R u56 Z2749 56),Z6214,(R u56 Z2749 56),(R u56 Z2749 56)⟩⟩,⟨⟨Z290,(R (R Z4055 u15 15) u79 79),(R Z7087 u40 40),Z290⟩,⟨Z1196,(R (R Z4927 u15 15) u79 79),(R Z7809 u40 40),Z1196⟩,⟨(R u108 Z2176 108),Z5501,(R u108 Z2176 108),(R u108 Z2176 108)⟩,⟨Z3019,Z6362,Z3019,Z3019⟩⟩,⟨⟨Z508,(R (R Z4235 u15 15) u79 79),(R Z7308 u24 24),Z508⟩,⟨Z1418,(R (R Z5066 u15 15) u79 79),Z1418,Z1418⟩,⟨(R u109 Z2326 109),Z5700,(R u109 Z2326 109),(R u109 Z2326 109)⟩,⟨Z3341,(R Z6510 u92 92),Z3341,Z3341⟩⟩,⟨⟨Z790,Z4527,(R (R Z7452 u64 64) u80 80),Z790⟩,⟨(R (R (R Z1658 u80 80) u92 92) u94 94),(R (R Z5203 u15 15) u79 79),(R (R (R Z1658 u80 80) u92 92) u94 94),(R (R (R Z1658 u80 80) u92 92) u94 94)⟩,⟨(R u113 Z2519 113),Z6012,(R u113 Z2519 113),(R u113 Z2519 113)⟩,⟨Z3595,Z6683,Z3595,Z3595⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z3654,Z6754,(R u1 Z14 1)⟩,⟨Z920,Z4604,(R Z7484 u80 80),Z920⟩,⟨Z1763,(R (R Z5229 u15 15) u79 79),Z1763,Z1763⟩,⟨(R u113 Z2556 113),Z6062,(R u113 Z2556 113),(R u113 Z2556 113)⟩⟩,⟨⟨Z159,Z3868,(R Z6906 u92 92),Z159⟩,⟨(R u93 Z1070 93),(R Z4828 u72 72),(R Z7695 u92 92),(R u93 Z1070 93)⟩,⟨Z1962,(R Z5362 u127 127),Z1962,Z1962⟩,⟨(R u39 Z2804 39),Z6274,(R u39 Z2804 39),(R u39 Z2804 39)⟩⟩,⟨⟨Z358,Z4114,(R Z7189 u80 80),Z358⟩,⟨Z1304,Z4959,Z1304,Z1304⟩,⟨Z2241,(R Z5580 u127 127),Z2241,Z2241⟩,⟨Z3105,(R Z6408 u92 92),Z3105,Z3105⟩⟩,⟨⟨(R Z563 u79 79),(R Z4312 u127 127),(R (R Z7376 u40 40) u64 64),(R Z563 u79 79)⟩,⟨(R u93 Z1489 93),(R Z5114 u127 127),(R u93 Z1489 93),(R u93 Z1489 93)⟩,⟨(R u109 Z2363 109),(R Z5801 u127 127),(R u109 Z2363 109),(R u109 Z2363 109)⟩,⟨Z3422,Z6552,Z3422,Z3422⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3716,(R Z6780 u80 80),(R u65 Z32 65)⟩,⟨Z958,(R Z4735 u72 72),(R (R Z7511 u24 24) u64 64),Z958⟩,⟨Z1834,(R (R Z5251 u15 15) u79 79),Z1834,Z1834⟩,⟨(R u113 Z2605 113),Z6114,(R u113 Z2605 113),(R u113 Z2605 113)⟩⟩,⟨⟨(R Z188 u72 72),(R Z3974 u72 72),(R Z6947 u24 24),(R Z188 u72 72)⟩,⟨Z1128,(R Z4871 u72 72),(R Z7743 u40 40),Z1128⟩,⟨(R (R u39 Z1998 39) u40 40),Z5406,(R (R u39 Z1998 39) u40 40),(R (R u39 Z1998 39) u40 40)⟩,⟨(R u113 Z2921 113),(R (R Z6308 u80 80) u92 92),(R u113 Z2921 113),(R u113 Z2921 113)⟩⟩,⟨⟨Z460,Z4156,Z7224,Z460⟩,⟨Z1353,Z4995,Z1353,Z1353⟩,⟨(R u108 Z2286 108),Z5615,(R u108 Z2286 108),(R u108 Z2286 108)⟩,⟨(R Z3207 u94 94),(R (R Z6450 u24 24) u92 92),(R Z3207 u94 94),(R Z3207 u94 94)⟩⟩,⟨⟨Z593,Z4374,(R Z7414 u80 80),Z593⟩,⟨(R u29 Z1506 29),Z5141,(R u29 Z1506 29),(R u29 Z1506 29)⟩,⟨(R (R Z2459 u40 40) u64 64),Z5942,(R (R Z2459 u40 40) u64 64),(R (R Z2459 u40 40) u64 64)⟩,⟨Z3498,Z6594,Z3498,Z3498⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3763,Z6800,(R u65 Z65 65)⟩,⟨Z986,(R Z4757 u72 72),(R Z7572 u24 24),Z986⟩,⟨Z1857,(R (R Z5275 u15 15) u79 79),Z1857,Z1857⟩,⟨(R u49 Z2682 49),(R Z6173 u80 80),(R u49 Z2682 49),(R u49 Z2682 49)⟩⟩,⟨⟨Z258,(R Z4010 u72 72),(R Z7053 u80 80),Z258⟩,⟨(R Z1172 u24 24),Z4912,(R (R Z7775 u40 40) u64 64),(R Z1172 u24 24)⟩,⟨Z2154,Z5449,Z2154,Z2154⟩,⟨Z2979,(R Z6342 u80 80),Z2979,Z2979⟩⟩,⟨⟨Z492,(R (R Z4210 u15 15) u79 79),Z7280,Z492⟩,⟨Z1400,Z5042,Z1400,Z1400⟩,⟨(R u109 Z2314 109),Z5658,(R u109 Z2314 109),(R u109 Z2314 109)⟩,⟨Z3320,(R Z6482 u24 24),Z3320,Z3320⟩⟩,⟨⟨Z693,Z4476,(R (R Z7435 u80 80) u92 92),Z693⟩,⟨Z1606,(R Z5182 u127 127),Z1606,Z1606⟩,⟨(R u113 Z2506 113),(R Z5982 u24 24),(R u113 Z2506 113),(R u113 Z2506 113)⟩,⟨Z3564,Z6658,Z3564,Z3564⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3830,(R Z6848 u40 40),(R u1 Z104 1)⟩,⟨Z1021,(R (R (R (R Z4783 u15 15) u72 72) u79 79) u127 127),(R (R (R Z7642 u24 24) u64 64) u92 92),Z1021⟩,⟨Z1924,(R (R (R Z5312 u15 15) u79 79) u127 127),Z1924,Z1924⟩,⟨Z2769,Z6228,Z2769,Z2769⟩⟩,⟨⟨(R Z295 u72 72),Z4062,(R Z7114 u24 24),(R Z295 u72 72)⟩,⟨Z1200,(R (R Z4932 u15 15) u79 79),(R (R Z7816 u40 40) u64 64),Z1200⟩,⟨Z2182,Z5516,Z2182,Z2182⟩,⟨(R u124 Z3029 124),(R Z6369 u40 40),(R u124 Z3029 124),(R u124 Z3029 124)⟩⟩,⟨⟨Z512,(R (R Z4248 u15 15) u79 79),(R Z7320 u24 24),Z512⟩,⟨Z1425,(R (R (R Z5072 u15 15) u79 79) u127 127),Z1425,Z1425⟩,⟨(R u45 Z2331 45),Z5715,(R u45 Z2331 45),(R u45 Z2331 45)⟩,⟨Z3355,(R Z6518 u92 92),Z3355,Z3355⟩⟩,⟨⟨Z794,Z4534,(R Z7457 u80 80),Z794⟩,⟨(R u49 (R u1 Z1678 1) 49),(R (R Z5209 u15 15) u79 79),(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u49 Z2524 49),Z6024,(R u49 Z2524 49),(R u49 Z2524 49)⟩,⟨Z3615,Z6694,Z3615,Z3615⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3674,Z6759,(R u65 Z20 65)⟩,⟨Z925,Z4656,(R (R Z7488 u64 64) u80 80),Z925⟩,⟨(R u39 Z1783 39),(R (R Z5235 u15 15) u79 79),(R u39 Z1783 39),(R u39 Z1783 39)⟩,⟨Z2575,(R Z6070 u40 40),Z2575,Z2575⟩⟩,⟨⟨Z163,Z3876,Z6913,Z163⟩,⟨(R u93 Z1083 93),(R (R Z4837 u72 72) u127 127),(R (R Z7706 u40 40) u92 92),(R u93 Z1083 93)⟩,⟨Z1969,Z5375,Z1969,Z1969⟩,⟨(R (R Z2836 u103 103) u120 120),Z6284,(R (R Z2836 u103 103) u120 120),(R (R Z2836 u103 103) u120 120)⟩⟩,⟨⟨(R (R Z378 u24 24) u40 40),(R (R Z4124 u15 15) u79 79),(R Z7193 u80 80),(R (R Z378 u24 24) u40 40)⟩,⟨Z1315,(R Z4965 u127 127),Z1315,Z1315⟩,⟨(R u108 Z2273 108),Z5591,(R u108 Z2273 108),(R u108 Z2273 108)⟩,⟨(R u109 (R u93 Z3141 93) 109),(R Z6420 u40 40),(R u109 (R u93 Z3141 93) 109),(R u109 (R u93 Z3141 93) 109)⟩⟩,⟨⟨Z567,Z4326,(R Z7398 u80 80),Z567⟩,⟨(R u93 Z1493 93),Z5121,(R u93 Z1493 93),(R u93 Z1493 93)⟩,⟨(R u45 Z2383 45),(R Z5810 u127 127),(R u45 Z2383 45),(R u45 Z2383 45)⟩,⟨Z3434,Z6562,Z3434,Z3434⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3722,(R Z6784 u80 80),(R u1 Z37 1)⟩,⟨Z967,(R Z4739 u72 72),(R Z7520 u92 92),Z967⟩,⟨(R (R Z1844 u40 40) u44 44),(R (R (R Z5257 u15 15) u79 79) u127 127),(R (R Z1844 u40 40) u44 44),(R (R Z1844 u40 40) u44 44)⟩,⟨(R u113 Z2615 113),(R Z6126 u92 92),(R u113 Z2615 113),(R u113 Z2615 113)⟩⟩,⟨⟨(R Z192 u72 72),(R (R (R Z3982 u15 15) u72 72) u79 79),(R (R Z6971 u24 24) u92 92),(R Z192 u72 72)⟩,⟨Z1140,(R (R Z4888 u72 72) u127 127),(R (R Z7747 u40 40) u64 64),Z1140⟩,⟨(R (R (R Z2080 u72 72) u103 103) u120 120),Z5426,(R (R (R Z2080 u72 72) u103 103) u120 120),(R (R (R Z2080 u72 72) u103 103) u120 120)⟩,⟨Z2942,(R Z6313 u80 80),Z2942,Z2942⟩⟩,⟨⟨Z472,Z4184,(R (R Z7240 u40 40) u92 92),Z472⟩,⟨(R Z1358 u94 94),Z5005,(R Z1358 u94 94),(R Z1358 u94 94)⟩,⟨(R u45 Z2297 45),Z5620,(R u45 Z2297 45),(R u45 Z2297 45)⟩,⟨(R Z3233 u64 64),(R Z6458 u24 24),(R Z3233 u64 64),(R Z3233 u64 64)⟩⟩,⟨⟨(R (R Z612 u80 80) u92 92),Z4404,(R Z7421 u80 80),(R (R Z612 u80 80) u92 92)⟩,⟨(R u29 Z1510 29),(R Z5147 u127 127),(R u29 Z1510 29),(R u29 Z1510 29)⟩,⟨(R u108 Z2467 108),Z5956,(R u108 Z2467 108),(R u108 Z2467 108)⟩,⟨Z3506,(R Z6608 u40 40),Z3506,Z3506⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3771,Z6812,(R u65 Z69 65)⟩,⟨Z992,(R (R (R Z4768 u15 15) u72 72) u79 79),(R Z7582 u92 92),Z992⟩,⟨(R u108 Z1861 108),(R (R Z5280 u15 15) u79 79),(R u108 Z1861 108),(R u108 Z1861 108)⟩,⟨(R u56 Z2736 56),Z6184,(R u56 Z2736 56),(R u56 Z2736 56)⟩⟩,⟨⟨Z267,(R Z4024 u72 72),(R (R Z7071 u80 80) u92 92),Z267⟩,⟨Z1179,Z4919,(R Z7790 u64 64),Z1179⟩,⟨(R Z2159 u44 44),Z5459,(R Z2159 u44 44),(R Z2159 u44 44)⟩,⟨(R u124 Z2987 124),(R (R Z6347 u64 64) u80 80),(R u124 Z2987 124),(R u124 Z2987 124)⟩⟩,⟨⟨Z499,(R (R Z4216 u15 15) u79 79),(R (R Z7296 u80 80) u92 92),Z499⟩,⟨(R Z1408 u92 92),(R (R Z5057 u15 15) u79 79),(R Z1408 u92 92),(R Z1408 u92 92)⟩,⟨(R u109 Z2318 109),(R Z5671 u127 127),(R u109 Z2318 109),(R u109 Z2318 109)⟩,⟨Z3326,(R (R Z6490 u24 24) u64 64),Z3326,Z3326⟩⟩,⟨⟨Z715,Z4495,(R (R Z7440 u80 80) u92 92),Z715⟩,⟨(R (R Z1630 u24 24) u64 64),(R (R Z5193 u15 15) u79 79),(R (R Z1630 u24 24) u64 64),(R (R Z1630 u24 24) u64 64)⟩,⟨(R u113 Z2510 113),Z5992,(R u113 Z2510 113),(R u113 Z2510 113)⟩,⟨Z3575,Z6668,Z3575,Z3575⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3843,(R Z6859 u40 40),(R u65 Z118 65)⟩,⟨Z1028,(R Z4800 u72 72),(R (R Z7661 u24 24) u40 40),Z1028⟩,⟨Z1941,Z5318,Z1941,Z1941⟩,⟨(R Z2781 u120 120),Z6242,(R Z2781 u120 120),(R Z2781 u120 120)⟩⟩,⟨⟨(R Z299 u72 72),Z4072,Z7158,(R Z299 u72 72)⟩,⟨Z1238,Z4939,Z7846,Z1238⟩,⟨Z2204,Z5527,Z2204,Z2204⟩,⟨(R Z3051 u127 127),Z6378,(R Z3051 u127 127),(R Z3051 u127 127)⟩⟩,⟨⟨(R Z533 u15 15),(R (R (R Z4252 u15 15) u79 79) u127 127),(R Z7340 u24 24),(R Z533 u15 15)⟩,⟨(R Z1437 u60 60),Z5081,(R Z1437 u60 60),(R Z1437 u60 60)⟩,⟨(R u45 Z2335 45),Z5720,(R u45 Z2335 45),(R u45 Z2335 45)⟩,⟨Z3373,(R Z6528 u92 92),Z3373,Z3373⟩⟩,⟨⟨(R u49 (R u1 Z840 1) 49),(R Z4550 u127 127),(R (R Z7462 u40 40) u80 80),(R u49 (R u1 Z840 1) 49)⟩,⟨(R u113 (R u65 Z1704 65) 113),(R (R Z5213 u15 15) u79 79),(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u49 Z2528 49),Z6032,(R u49 Z2528 49),(R u49 Z2528 49)⟩,⟨Z3620,(R Z6708 u64 64),Z3620,Z3620⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3680,Z6766,(R u65 Z24 65)⟩,⟨Z930,(R Z4671 u127 127),Z7495,Z930⟩,⟨(R Z1813 u103 103),(R (R Z5240 u15 15) u79 79),(R Z1813 u103 103),(R Z1813 u103 103)⟩,⟨(R u49 Z2579 49),Z6081,(R u49 Z2579 49),(R u49 Z2579 49)⟩⟩,⟨⟨Z167,Z3880,(R (R Z6935 u80 80) u92 92),Z167⟩,⟨(R Z1116 u24 24),(R (R Z4848 u72 72) u127 127),(R Z7718 u92 92),(R Z1116 u24 24)⟩,⟨Z1974,(R Z5381 u127 127),Z1974,Z1974⟩,⟨(R u56 Z2841 56),(R Z6294 u80 80),(R u56 Z2841 56),(R u56 Z2841 56)⟩⟩,⟨⟨Z429,Z4134,(R Z7198 u80 80),Z429⟩,⟨Z1327,Z4980,Z1327,Z1327⟩,⟨(R u108 Z2277 108),Z5599,(R u108 Z2277 108),(R u108 Z2277 108)⟩,⟨(R Z3179 u64 64),Z6432,(R Z3179 u64 64),(R Z3179 u64 64)⟩⟩,⟨⟨Z573,Z4342,(R (R Z7403 u40 40) u80 80),Z573⟩,⟨(R u93 Z1497 93),Z5127,(R u93 Z1497 93),(R u93 Z1497 93)⟩,⟨(R u45 Z2394 45),(R Z5868 u127 127),(R u45 Z2394 45),(R u45 Z2394 45)⟩,⟨Z3455,(R Z6570 u40 40),Z3455,Z3455⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3738,(R Z6789 u80 80),(R u1 Z41 1)⟩,⟨Z971,(R Z4746 u72 72),(R Z7541 u40 40),Z971⟩,⟨(R u108 Z1849 108),(R (R Z5262 u15 15) u79 79),(R u108 Z1849 108),(R u108 Z1849 108)⟩,⟨Z2628,Z6146,Z2628,Z2628⟩⟩,⟨⟨(R u1 Z201 1),(R Z3992 u72 72),(R (R Z6991 u64 64) u92 92),(R u1 Z201 1)⟩,⟨(R Z1146 u94 94),(R (R Z4904 u15 15) u79 79),(R Z7762 u64 64),(R Z1146 u94 94)⟩,⟨(R u45 Z2095 45),Z5432,(R u45 Z2095 45),(R u45 Z2095 45)⟩,⟨Z2956,(R (R Z6320 u40 40) u80 80),Z2956,Z2956⟩⟩,⟨⟨Z478,(R (R Z4194 u15 15) u79 79),Z7248,Z478⟩,⟨Z1368,(R Z5011 u127 127),Z1368,Z1368⟩,⟨(R u45 Z2302 45),Z5636,(R u45 Z2302 45),(R u45 Z2302 45)⟩,⟨(R u124 Z3302 124),(R Z6470 u24 24),(R u124 Z3302 124),(R u124 Z3302 124)⟩⟩,⟨⟨(R u45 (R u29 Z638 29) 45),Z4430,(R (R Z7425 u24 24) u80 80),(R u45 (R u29 Z638 29) 45)⟩,⟨(R u29 Z1557 29),Z5160,(R u29 Z1557 29),(R u29 Z1557 29)⟩,⟨Z2475,Z5964,Z2475,Z2475⟩,⟨Z3530,(R Z6616 u40 40),Z3530,Z3530⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3794,(R (R Z6831 u40 40) u92 92),(R u1 Z89 1)⟩,⟨Z999,(R (R (R Z4772 u15 15) u72 72) u79 79),(R Z7607 u40 40),Z999⟩,⟨Z1867,(R (R Z5293 u15 15) u79 79),Z1867,Z1867⟩,⟨Z2743,Z6196,Z2743,Z2743⟩⟩,⟨⟨Z273,(R Z4044 u72 72),(R Z7078 u80 80),Z273⟩,⟨Z1184,(R (R Z4923 u15 15) u79 79),(R Z7804 u40 40),Z1184⟩,⟨(R u108 Z2166 108),Z5476,(R u108 Z2166 108),(R u108 Z2166 108)⟩,⟨Z2997,(R Z6354 u24 24),Z2997,Z2997⟩⟩,⟨⟨Z504,(R (R Z4226 u15 15) u79 79),(R Z7302 u80 80),Z504⟩,⟨Z1412,(R (R Z5061 u15 15) u79 79),Z1412,Z1412⟩,⟨(R u109 Z2322 109),Z5688,(R u109 Z2322 109),(R u109 Z2322 109)⟩,⟨Z3333,(R Z6498 u92 92),Z3333,Z3333⟩⟩,⟨⟨(R (R Z721 u80 80) u94 94),(R Z4510 u127 127),(R (R Z7445 u40 40) u80 80),(R (R Z721 u80 80) u94 94)⟩,⟨(R (R (R Z1653 u80 80) u92 92) u94 94),(R (R Z5197 u15 15) u79 79),(R (R (R Z1653 u80 80) u92 92) u94 94),(R (R (R Z1653 u80 80) u92 92) u94 94)⟩,⟨(R u113 Z2514 113),(R Z6000 u40 40),(R u113 Z2514 113),(R u113 Z2514 113)⟩,⟨Z3589,Z6678,Z3589,Z3589⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3849,(R Z6873 u64 64),(R u65 Z128 65)⟩,⟨(R Z1037 u92 92),(R Z4811 u72 72),(R (R Z7677 u24 24) u64 64),(R Z1037 u92 92)⟩,⟨(R Z1947 u40 40),Z5342,(R Z1947 u40 40),(R Z1947 u40 40)⟩,⟨Z2785,(R Z6250 u92 92),Z2785,Z2785⟩⟩,⟨⟨(R (R Z347 u72 72) u79 79),Z4082,(R Z7169 u64 64),(R (R Z347 u72 72) u79 79)⟩,⟨(R (R Z1253 u72 72) u120 120),Z4946,(R (R Z1253 u72 72) u120 120),(R (R Z1253 u72 72) u120 120)⟩,⟨(R Z2212 u44 44),Z5542,(R Z2212 u44 44),(R Z2212 u44 44)⟩,⟨(R u124 Z3083 124),Z6388,(R u124 Z3083 124),(R u124 Z3083 124)⟩⟩,⟨⟨Z546,Z4266,(R Z7349 u92 92),Z546⟩,⟨(R u29 Z1470 29),Z5089,(R u29 Z1470 29),(R u29 Z1470 29)⟩,⟨(R u45 Z2339 45),(R Z5737 u127 127),(R u45 Z2339 45),(R u45 Z2339 45)⟩,⟨Z3393,Z6533,Z3393,Z3393⟩⟩,⟨⟨(R u113 (R u65 Z872 65) 113),Z4568,(R (R Z7466 u40 40) u80 80),(R u113 (R u65 Z872 65) 113)⟩,⟨Z1735,(R (R Z5220 u15 15) u79 79),Z1735,Z1735⟩,⟨(R u49 Z2532 49),(R Z6042 u80 80),(R u49 Z2532 49),(R u49 Z2532 49)⟩,⟨Z3637,(R Z6733 u80 80),Z3637,Z3637⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z3647,(R Z6749 u80 80),(R u1 Z8 1)⟩,⟨Z904,Z4596,(R Z7479 u80 80),Z904⟩,⟨Z1760,(R (R Z5225 u15 15) u79 79),Z1760,Z1760⟩,⟨(R u113 Z2553 113),(R Z6055 u24 24),(R u113 Z2553 113),(R u113 Z2553 113)⟩⟩,⟨⟨Z147,Z3857,(R Z6883 u64 64),Z147⟩,⟨Z1042,(R (R Z4825 u72 72) u127 127),(R (R Z7687 u24 24) u64 64),Z1042⟩,⟨Z1957,Z5357,Z1957,Z1957⟩,⟨(R u56 Z2796 56),(R Z6264 u40 40),(R u56 Z2796 56),(R u56 Z2796 56)⟩⟩,⟨⟨(R (R Z352 u79 79) u103 103),Z4099,Z7184,(R (R Z352 u79 79) u103 103)⟩,⟨(R u93 Z1287 93),Z4953,(R u93 Z1287 93),(R u93 Z1287 93)⟩,⟨(R u108 Z2224 108),(R Z5571 u127 127),(R u108 Z2224 108),(R u108 Z2224 108)⟩,⟨(R u124 (R u108 Z3092 108) 124),(R Z6402 u24 24),(R u124 (R u108 Z3092 108) 124),(R u124 (R u108 Z3092 108) 124)⟩⟩,⟨⟨(R Z560 u79 79),Z4280,(R Z7369 u64 64),(R Z560 u79 79)⟩,⟨(R u29 Z1476 29),Z5103,(R u29 Z1476 29),(R u29 Z1476 29)⟩,⟨(R u109 Z2360 109),Z5759,(R u109 Z2360 109),(R u109 Z2360 109)⟩,⟨Z3417,Z6546,Z3417,Z3417⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3710,Z6775,(R u65 Z29 65)⟩,⟨Z936,(R Z4708 u127 127),(R (R Z7504 u24 24) u40 40),Z936⟩,⟨Z1821,(R (R Z5247 u15 15) u79 79),Z1821,Z1821⟩,⟨(R u113 Z2602 113),(R Z6100 u64 64),(R u113 Z2602 113),(R u113 Z2602 113)⟩⟩,⟨⟨Z182,Z3885,(R Z6943 u80 80),Z182⟩,⟨Z1122,(R (R Z4858 u72 72) u127 127),Z7737,Z1122⟩,⟨(R u39 Z1994 39),Z5401,(R u39 Z1994 39),(R u39 Z1994 39)⟩,⟨(R u49 Z2902 49),(R (R Z6304 u24 24) u80 80),(R u49 Z2902 49),(R u49 Z2902 49)⟩⟩,⟨⟨(R u65 Z447 65),Z4146,(R Z7207 u40 40),(R u65 Z447 65)⟩,⟨Z1333,Z4991,Z1333,Z1333⟩,⟨(R u108 Z2283 108),(R Z5607 u127 127),(R u108 Z2283 108),(R u108 Z2283 108)⟩,⟨Z3195,Z6444,Z3195,Z3195⟩⟩,⟨⟨(R Z587 u44 44),(R Z4366 u127 127),(R (R Z7411 u24 24) u80 80),(R Z587 u44 44)⟩,⟨(R u29 Z1503 29),Z5136,(R u29 Z1503 29),(R u29 Z1503 29)⟩,⟨(R (R (R Z2456 u40 40) u44 44) u64 64),Z5902,(R (R (R Z2456 u40 40) u44 44) u64 64),(R (R (R Z2456 u40 40) u44 44) u64 64)⟩,⟨Z3493,Z6584,Z3493,Z3493⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3760,(R Z6794 u24 24),(R u65 Z62 65)⟩,⟨Z983,(R Z4754 u72 72),Z7558,Z983⟩,⟨Z1854,(R (R Z5270 u15 15) u79 79),Z1854,Z1854⟩,⟨(R u124 Z2669 124),Z6156,(R u124 Z2669 124),(R u124 Z2669 124)⟩⟩,⟨⟨Z247,(R Z4002 u72 72),Z7029,Z247⟩,⟨Z1167,Z4909,(R Z7772 u40 40),Z1167⟩,⟨Z2144,Z5441,Z2144,Z2144⟩,⟨(R Z2970 u60 60),(R Z6336 u80 80),(R Z2970 u60 60),(R Z2970 u60 60)⟩⟩,⟨⟨Z486,(R (R Z4203 u15 15) u79 79),(R Z7266 u40 40),Z486⟩,⟨Z1381,Z5037,Z1381,Z1381⟩,⟨(R u45 Z2310 45),(R Z5652 u127 127),(R u45 Z2310 45),(R u45 Z2310 45)⟩,⟨Z3317,(R Z6478 u24 24),Z3317,Z3317⟩⟩,⟨⟨Z682,Z4452,(R (R Z7432 u24 24) u80 80),Z682⟩,⟨(R u93 Z1581 93),Z5176,(R u93 Z1581 93),(R u93 Z1581 93)⟩,⟨(R u49 Z2493 49),Z5976,(R u49 Z2493 49),(R u49 Z2493 49)⟩,⟨Z3538,(R (R Z6628 u40 40) u64 64),Z3538,Z3538⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3826,(R Z6840 u40 40),(R u1 Z100 1)⟩,⟨Z1016,(R (R (R Z4778 u15 15) u72 72) u79 79),(R Z7629 u64 64),Z1016⟩,⟨(R u109 Z1905 109),(R (R (R Z5302 u15 15) u79 79) u127 127),(R u109 Z1905 109),(R u109 Z1905 109)⟩,⟨(R u56 Z2750 56),Z6216,(R u56 Z2750 56),(R u56 Z2750 56)⟩⟩,⟨⟨Z291,(R (R Z4056 u15 15) u79 79),(R (R Z7107 u24 24) u92 92),Z291⟩,⟨Z1197,(R (R Z4928 u15 15) u79 79),(R Z7810 u40 40),Z1197⟩,⟨(R u108 Z2177 108),(R Z5502 u127 127),(R u108 Z2177 108),(R u108 Z2177 108)⟩,⟨(R Z3021 u60 60),Z6364,(R Z3021 u60 60),(R Z3021 u60 60)⟩⟩,⟨⟨Z509,(R (R Z4236 u15 15) u79 79),(R Z7309 u92 92),Z509⟩,⟨Z1419,(R (R Z5067 u15 15) u79 79),Z1419,Z1419⟩,⟨(R u109 Z2328 109),(R Z5701 u127 127),(R u109 Z2328 109),(R u109 Z2328 109)⟩,⟨Z3351,(R Z6512 u92 92),Z3351,Z3351⟩⟩,⟨⟨Z791,Z4528,(R (R Z7453 u40 40) u80 80),Z791⟩,⟨Z1659,(R (R Z5206 u15 15) u79 79),Z1659,Z1659⟩,⟨(R u113 Z2521 113),Z6014,(R u113 Z2521 113),(R u113 Z2521 113)⟩,⟨Z3596,Z6684,Z3596,Z3596⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3656,Z6755,(R u1 Z16 1)⟩,⟨Z922,Z4616,(R (R Z7485 u64 64) u80 80),Z922⟩,⟨Z1765,(R (R Z5230 u15 15) u79 79),Z1765,Z1765⟩,⟨(R u113 Z2557 113),Z6064,(R u113 Z2557 113),(R u113 Z2557 113)⟩⟩,⟨⟨Z160,Z3873,Z6907,Z160⟩,⟨(R u93 Z1076 93),(R Z4829 u72 72),(R (R Z7696 u64 64) u92 92),(R u93 Z1076 93)⟩,⟨Z1963,Z5363,Z1963,Z1963⟩,⟨(R u39 Z2807 39),Z6276,(R u39 Z2807 39),(R u39 Z2807 39)⟩⟩,⟨⟨Z364,Z4116,(R (R Z7190 u24 24) u80 80),Z364⟩,⟨Z1307,Z4960,Z1307,Z1307⟩,⟨(R u108 Z2269 108),(R Z5586 u127 127),(R u108 Z2269 108),(R u108 Z2269 108)⟩,⟨(R u45 (R u29 Z3115 29) 45),Z6412,(R u45 (R u29 Z3115 29) 45),(R u45 (R u29 Z3115 29) 45)⟩⟩,⟨⟨(R Z564 u79 79),Z4314,Z7383,(R Z564 u79 79)⟩,⟨(R u93 Z1490 93),Z5116,(R u93 Z1490 93),(R u93 Z1490 93)⟩,⟨(R u109 Z2364 109),Z5802,(R u109 Z2364 109),(R u109 Z2364 109)⟩,⟨Z3424,Z6554,Z3424,Z3424⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3718,(R (R Z6781 u24 24) u80 80),(R u65 Z34 65)⟩,⟨Z959,(R Z4736 u72 72),(R (R Z7514 u40 40) u92 92),Z959⟩,⟨(R (R Z1839 u40 40) u44 44),(R (R Z5252 u15 15) u79 79),(R (R Z1839 u40 40) u44 44),(R (R Z1839 u40 40) u44 44)⟩,⟨(R u113 Z2612 113),Z6120,(R u113 Z2612 113),(R u113 Z2612 113)⟩⟩,⟨⟨(R Z189 u72 72),(R Z3975 u72 72),(R Z6951 u40 40),(R Z189 u72 72)⟩,⟨Z1133,(R Z4874 u72 72),(R Z7744 u40 40),Z1133⟩,⟨(R (R u39 Z2001 39) u40 40),Z5410,(R (R u39 Z2001 39) u40 40),(R (R u39 Z2001 39) u40 40)⟩,⟨(R u113 Z2927 113),(R Z6309 u80 80),(R u113 Z2927 113),(R u113 Z2927 113)⟩⟩,⟨⟨Z465,Z4162,(R (R Z7237 u24 24) u64 64),Z465⟩,⟨(R (R Z1354 u92 92) u94 94),Z4997,(R (R Z1354 u92 92) u94 94),(R (R Z1354 u92 92) u94 94)⟩,⟨(R u124 (R u108 Z2287 108) 124),(R Z5616 u127 127),(R u124 (R u108 Z2287 108) 124),(R u124 (R u108 Z2287 108) 124)⟩,⟨(R Z3208 u94 94),(R (R Z6452 u24 24) u92 92),(R Z3208 u94 94),(R Z3208 u94 94)⟩⟩,⟨⟨(R u108 Z595 108),Z4378,(R (R Z7415 u40 40) u80 80),(R u108 Z595 108)⟩,⟨(R u29 Z1507 29),Z5142,(R u29 Z1507 29),(R u29 Z1507 29)⟩,⟨(R (R (R Z2460 u40 40) u44 44) u64 64),Z5946,(R (R (R Z2460 u40 40) u44 44) u64 64),(R (R (R Z2460 u40 40) u44 44) u64 64)⟩,⟨Z3500,Z6596,Z3500,Z3500⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3764,(R Z6806 u24 24),(R u65 Z66 65)⟩,⟨Z988,(R Z4761 u72 72),(R Z7575 u24 24),Z988⟩,⟨(R u108 Z1858 108),(R (R (R Z5276 u15 15) u79 79) u127 127),(R u108 Z1858 108),(R u108 Z1858 108)⟩,⟨(R u113 Z2708 113),(R Z6174 u80 80),(R u113 Z2708 113),(R u113 Z2708 113)⟩⟩,⟨⟨Z261,(R Z4012 u72 72),(R Z7068 u80 80),Z261⟩,⟨(R Z1173 u24 24),Z4914,Z7783,(R Z1173 u24 24)⟩,⟨Z2156,(R Z5453 u127 127),Z2156,Z2156⟩,⟨(R u124 Z2983 124),(R Z6344 u80 80),(R u124 Z2983 124),(R u124 Z2983 124)⟩⟩,⟨⟨Z496,(R (R Z4211 u15 15) u79 79),Z7285,Z496⟩,⟨Z1403,(R Z5046 u127 127),Z1403,Z1403⟩,⟨(R u109 Z2315 109),Z5661,(R u109 Z2315 109),(R u109 Z2315 109)⟩,⟨Z3323,(R Z6484 u24 24),Z3323,Z3323⟩⟩,⟨⟨Z694,Z4488,(R (R (R Z7436 u40 40) u80 80) u92 92),Z694⟩,⟨(R Z1627 u24 24),Z5185,(R Z1627 u24 24),(R Z1627 u24 24)⟩,⟨(R u113 Z2507 113),(R Z5984 u24 24),(R u113 Z2507 113),(R u113 Z2507 113)⟩,⟨Z3566,Z6660,Z3566,Z3566⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3831,(R Z6855 u64 64),(R u65 Z115 65)⟩,⟨Z1022,(R Z4789 u72 72),(R (R Z7651 u24 24) u64 64),Z1022⟩,⟨Z1930,Z5314,Z1930,Z1930⟩,⟨Z2777,(R Z6232 u64 64),Z2777,Z2777⟩⟩,⟨⟨(R Z296 u72 72),Z4064,(R (R Z7127 u64 64) u92 92),(R Z296 u72 72)⟩,⟨Z1228,(R (R Z4935 u15 15) u79 79),Z7835,Z1228⟩,⟨Z2187,(R Z5520 u127 127),Z2187,Z2187⟩,⟨(R u124 Z3034 124),(R Z6370 u40 40),(R u124 Z3034 124),(R u124 Z3034 124)⟩⟩,⟨⟨Z522,(R (R (R Z4249 u15 15) u79 79) u127 127),Z7323,Z522⟩,⟨Z1427,Z5073,Z1427,Z1427⟩,⟨(R u45 Z2332 45),(R Z5716 u127 127),(R u45 Z2332 45),(R u45 Z2332 45)⟩,⟨Z3357,(R Z6520 u92 92),Z3357,Z3357⟩⟩,⟨⟨Z795,Z4535,(R Z7458 u80 80),Z795⟩,⟨(R u49 (R u1 Z1679 1) 49),(R (R Z5210 u15 15) u79 79),(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u49 Z2525 49),(R Z6026 u64 64),(R u49 Z2525 49),(R u49 Z2525 49)⟩,⟨Z3617,Z6696,Z3617,Z3617⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3675,Z6761,(R u65 Z21 65)⟩,⟨Z926,Z4666,(R Z7489 u24 24),Z926⟩,⟨(R u39 Z1784 39),(R (R Z5236 u15 15) u79 79),(R u39 Z1784 39),(R u39 Z1784 39)⟩,⟨(R u49 Z2576 49),(R Z6072 u40 40),(R u49 Z2576 49),(R u49 Z2576 49)⟩⟩,⟨⟨Z164,Z3877,(R Z6932 u80 80),Z164⟩,⟨Z1095,(R Z4838 u72 72),(R (R Z7707 u40 40) u92 92),Z1095⟩,⟨Z1971,Z5376,Z1971,Z1971⟩,⟨(R (R (R Z2837 u103 103) u120 120) u127 127),Z6286,(R (R (R Z2837 u103 103) u120 120) u127 127),(R (R (R Z2837 u103 103) u120 120) u127 127)⟩⟩,⟨⟨(R (R Z379 u24 24) u40 40),Z4126,(R (R Z7194 u40 40) u80 80),(R (R Z379 u24 24) u40 40)⟩,⟨Z1321,Z4970,Z1321,Z1321⟩,⟨(R u124 (R u108 Z2274 108) 124),Z5592,(R u124 (R u108 Z2274 108) 124),(R u124 (R u108 Z2274 108) 124)⟩,⟨(R u109 (R u93 Z3150 93) 109),Z6426,(R u109 (R u93 Z3150 93) 109),(R u109 (R u93 Z3150 93) 109)⟩⟩,⟨⟨Z568,Z4332,(R (R Z7399 u24 24) u80 80),Z568⟩,⟨(R u93 Z1494 93),Z5122,(R u93 Z1494 93),(R u93 Z1494 93)⟩,⟨(R u45 (R u39 Z2384 39) 45),Z5845,(R u45 (R u39 Z2384 39) 45),(R u45 (R u39 Z2384 39) 45)⟩,⟨Z3451,Z6564,Z3451,Z3451⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3733,(R (R Z6785 u40 40) u80 80),(R u1 Z38 1)⟩,⟨Z968,(R Z4740 u72 72),(R Z7523 u40 40),Z968⟩,⟨Z1845,(R (R Z5258 u15 15) u79 79),Z1845,Z1845⟩,⟨(R u113 Z2616 113),Z6132,(R u113 Z2616 113),(R u113 Z2616 113)⟩⟩,⟨⟨(R Z193 u72 72),(R (R (R Z3983 u15 15) u72 72) u79 79),(R (R Z6974 u24 24) u40 40),(R Z193 u72 72)⟩,⟨(R Z1142 u94 94),(R Z4896 u72 72),Z7754,(R Z1142 u94 94)⟩,⟨(R (R (R Z2081 u72 72) u103 103) u120 120),Z5429,(R (R (R Z2081 u72 72) u103 103) u120 120),(R (R (R Z2081 u72 72) u103 103) u120 120)⟩,⟨Z2946,(R Z6314 u80 80),Z2946,Z2946⟩⟩,⟨⟨Z475,(R (R Z4190 u15 15) u79 79),(R Z7243 u92 92),Z475⟩,⟨(R (R Z1359 u92 92) u94 94),Z5006,(R (R Z1359 u92 92) u94 94),(R (R Z1359 u92 92) u94 94)⟩,⟨(R u45 Z2298 45),Z5623,(R u45 Z2298 45),(R u45 Z2298 45)⟩,⟨(R Z3234 u64 64),(R Z6460 u24 24),(R Z3234 u64 64),(R Z3234 u64 64)⟩⟩,⟨⟨Z618,(R Z4418 u127 127),(R (R Z7422 u64 64) u80 80),Z618⟩,⟨Z1553,Z5150,Z1553,Z1553⟩,⟨Z2469,Z5958,Z2469,Z2469⟩,⟨Z3517,(R Z6610 u40 40),Z3517,Z3517⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3773,Z6813,(R u65 Z70 65)⟩,⟨Z993,(R (R (R Z4769 u15 15) u72 72) u79 79),(R Z7583 u92 92),Z993⟩,⟨(R u108 Z1862 108),(R (R Z5283 u15 15) u79 79),(R u108 Z1862 108),(R u108 Z1862 108)⟩,⟨(R u56 Z2737 56),(R Z6186 u24 24),(R u56 Z2737 56),(R u56 Z2737 56)⟩⟩,⟨⟨Z268,(R Z4027 u72 72),(R Z7073 u80 80),Z268⟩,⟨Z1180,(R Z4920 u127 127),(R Z7793 u64 64),Z1180⟩,⟨(R Z2160 u44 44),(R Z5463 u127 127),(R Z2160 u44 44),(R Z2160 u44 44)⟩,⟨(R u124 Z2988 124),(R (R Z6348 u64 64) u80 80),(R u124 Z2988 124),(R u124 Z2988 124)⟩⟩,⟨⟨Z501,(R (R Z4218 u15 15) u79 79),(R Z7297 u80 80),Z501⟩,⟨(R Z1409 u92 92),(R (R Z5058 u15 15) u79 79),(R Z1409 u92 92),(R Z1409 u92 92)⟩,⟨(R u109 Z2319 109),Z5673,(R u109 Z2319 109),(R u109 Z2319 109)⟩,⟨Z3327,(R (R Z6492 u24 24) u64 64),Z3327,Z3327⟩⟩,⟨⟨(R (R Z718 u80 80) u94 94),Z4496,(R (R Z7442 u80 80) u92 92),(R (R Z718 u80 80) u94 94)⟩,⟨(R (R Z1631 u24 24) u64 64),(R (R Z5194 u15 15) u79 79),(R (R Z1631 u24 24) u64 64),(R (R Z1631 u24 24) u64 64)⟩,⟨(R u113 Z2511 113),Z5994,(R u113 Z2511 113),(R u113 Z2511 113)⟩,⟨Z3581,(R Z6672 u64 64),Z3581,Z3581⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3845,(R Z6861 u40 40),(R u65 Z125 65)⟩,⟨Z1031,(R Z4804 u72 72),(R (R Z7662 u24 24) u40 40),Z1031⟩,⟨Z1943,Z5322,Z1943,Z1943⟩,⟨(R Z2782 u120 120),Z6244,(R Z2782 u120 120),(R Z2782 u120 120)⟩⟩,⟨⟨Z300,Z4078,(R Z7162 u64 64),Z300⟩,⟨(R (R Z1250 u72 72) u120 120),Z4940,(R Z7848 u64 64),(R (R Z1250 u72 72) u120 120)⟩,⟨Z2209,(R Z5531 u127 127),Z2209,Z2209⟩,⟨(R u124 Z3079 124),Z6382,(R u124 Z3079 124),(R u124 Z3079 124)⟩⟩,⟨⟨Z536,Z4253,(R Z7341 u24 24),Z536⟩,⟨(R Z1438 u60 60),Z5083,(R Z1438 u60 60),(R Z1438 u60 60)⟩,⟨(R u45 Z2336 45),(R Z5724 u127 127),(R u45 Z2336 45),(R u45 Z2336 45)⟩,⟨Z3375,(R (R Z6529 u64 64) u92 92),Z3375,Z3375⟩⟩,⟨⟨(R u49 (R u1 Z846 1) 49),(R Z4551 u127 127),(R (R Z7463 u40 40) u80 80),(R u49 (R u1 Z846 1) 49)⟩,⟨(R u113 (R u65 Z1705 65) 113),(R (R Z5215 u15 15) u79 79),(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u49 Z2529 49),Z6034,(R u49 Z2529 49),(R u49 Z2529 49)⟩,⟨Z3632,(R Z6712 u64 64),Z3632,Z3632⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3684,(R Z6768 u92 92),(R u65 Z25 65)⟩,⟨Z931,Z4676,(R Z7500 u64 64),Z931⟩,⟨(R Z1814 u103 103),(R (R Z5241 u15 15) u79 79),(R Z1814 u103 103),(R Z1814 u103 103)⟩,⟨(R u49 Z2588 49),Z6082,(R u49 Z2588 49),(R u49 Z2588 49)⟩⟩,⟨⟨Z175,Z3881,(R Z6937 u80 80),Z175⟩,⟨(R Z1117 u24 24),(R Z4850 u72 72),(R Z7723 u92 92),(R Z1117 u24 24)⟩,⟨Z1975,Z5383,Z1975,Z1975⟩,⟨(R (R u56 (R (R Z2864 u24 24) u40 40) 56) u64 64),(R Z6296 u80 80),(R (R u56 (R (R Z2864 u24 24) u40 40) 56) u64 64),(R (R u56 (R (R Z2864 u24 24) u40 40) 56) u64 64)⟩⟩,⟨⟨(R u65 Z434 65),Z4138,(R Z7199 u80 80),(R u65 Z434 65)⟩,⟨Z1328,Z4981,Z1328,Z1328⟩,⟨(R u124 (R u108 Z2278 108) 124),Z5601,(R u124 (R u108 Z2278 108) 124),(R u124 (R u108 Z2278 108) 124)⟩,⟨(R Z3180 u64 64),Z6434,(R Z3180 u64 64),(R Z3180 u64 64)⟩⟩,⟨⟨Z576,Z4344,(R Z7405 u80 80),Z576⟩,⟨(R u93 Z1498 93),Z5129,(R u93 Z1498 93),(R u93 Z1498 93)⟩,⟨(R u45 (R u39 Z2396 39) 45),Z5874,(R u45 (R u39 Z2396 39) 45),(R u45 (R u39 Z2396 39) 45)⟩,⟨Z3456,(R Z6572 u40 40),Z3456,Z3456⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3741,(R Z6790 u80 80),(R u1 Z42 1)⟩,⟨Z972,(R Z4749 u72 72),(R Z7542 u40 40),Z972⟩,⟨Z1850,(R (R Z5263 u15 15) u79 79),Z1850,Z1850⟩,⟨(R u56 Z2647 56),Z6148,(R u56 Z2647 56),(R u56 Z2647 56)⟩⟩,⟨⟨(R u65 Z221 65),(R Z3994 u72 72),(R Z7011 u40 40),(R u65 Z221 65)⟩,⟨(R Z1147 u94 94),Z4905,(R Z7765 u64 64),(R Z1147 u94 94)⟩,⟨(R u109 Z2115 109),Z5433,(R u109 Z2115 109),(R u109 Z2115 109)⟩,⟨Z2963,(R Z6326 u80 80),Z2963,Z2963⟩⟩,⟨⟨Z480,(R (R Z4196 u15 15) u79 79),(R Z7249 u40 40),Z480⟩,⟨Z1369,Z5014,Z1369,Z1369⟩,⟨(R u45 Z2303 45),(R Z5637 u127 127),(R u45 Z2303 45),(R u45 Z2303 45)⟩,⟨(R u124 Z3303 124),(R Z6472 u24 24),(R u124 Z3303 124),(R u124 Z3303 124)⟩⟩,⟨⟨(R u109 (R u93 Z654 93) 109),Z4442,(R (R (R Z7426 u24 24) u40 40) u80 80),(R u109 (R u93 Z654 93) 109)⟩,⟨(R u29 Z1564 29),Z5163,(R u29 Z1564 29),(R u29 Z1564 29)⟩,⟨(R u108 Z2478 108),Z5968,(R u108 Z2478 108),(R u108 Z2478 108)⟩,⟨Z3531,(R Z6618 u40 40),Z3531,Z3531⟩⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3797,(R Z6833 u92 92),(R u1 Z90 1)⟩,⟨Z1003,(R (R (R Z4773 u15 15) u72 72) u79 79),(R (R Z7611 u40 40) u64 64),Z1003⟩,⟨Z1871,(R (R Z5296 u15 15) u79 79),Z1871,Z1871⟩,⟨(R u56 Z2745 56),Z6200,(R u56 Z2745 56),(R u56 Z2745 56)⟩⟩,⟨⟨Z281,Z4050,(R Z7080 u80 80),Z281⟩,⟨Z1193,(R (R Z4924 u15 15) u79 79),(R Z7805 u40 40),Z1193⟩,⟨Z2171,Z5489,Z2171,Z2171⟩,⟨Z2999,(R Z6356 u24 24),Z2999,Z2999⟩⟩,⟨⟨Z505,(R (R Z4227 u15 15) u79 79),(R Z7303 u80 80),Z505⟩,⟨Z1414,(R (R Z5062 u15 15) u79 79),Z1414,Z1414⟩,⟨(R u109 Z2323 109),Z5691,(R u109 Z2323 109),(R u109 Z2323 109)⟩,⟨Z3335,(R Z6500 u92 92),Z3335,Z3335⟩⟩,⟨⟨(R Z722 u94 94),Z4515,(R Z7447 u80 80),(R Z722 u94 94)⟩,⟨(R (R Z1654 u92 92) u94 94),(R (R Z5198 u15 15) u79 79),(R (R Z1654 u92 92) u94 94),(R (R Z1654 u92 92) u94 94)⟩,⟨(R u113 Z2515 113),Z6006,(R u113 Z2515 113),(R u113 Z2515 113)⟩,⟨Z3591,Z6680,Z3591,Z3591⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3850,Z6875,(R u65 Z129 65)⟩,⟨Z1038,(R (R Z4812 u72 72) u127 127),(R Z7678 u24 24),Z1038⟩,⟨(R Z1948 u40 40),Z5345,(R Z1948 u40 40),(R Z1948 u40 40)⟩,⟨(R Z2786 u120 120),(R Z6252 u92 92),(R Z2786 u120 120),(R Z2786 u120 120)⟩⟩,⟨⟨(R (R (R Z348 u72 72) u79 79) u103 103),Z4086,(R Z7173 u80 80),(R (R (R Z348 u72 72) u79 79) u103 103)⟩,⟨Z1254,Z4947,Z1254,Z1254⟩,⟨(R u108 Z2217 108),Z5549,(R u108 Z2217 108),(R u108 Z2217 108)⟩,⟨(R u124 (R u108 Z3084 108) 124),Z6392,(R u124 (R u108 Z3084 108) 124),(R u124 (R u108 Z3084 108) 124)⟩⟩,⟨⟨Z548,Z4270,(R (R Z7352 u64 64) u92 92),Z548⟩,⟨(R u29 Z1471 29),Z5092,(R u29 Z1471 29),(R u29 Z1471 29)⟩,⟨(R u109 Z2356 109),Z5738,(R u109 Z2356 109),(R u109 Z2356 109)⟩,⟨Z3394,Z6536,Z3394,Z3394⟩⟩,⟨⟨(R u113 (R u65 Z875 65) 113),Z4582,(R (R (R Z7467 u40 40) u64 64) u80 80),(R u113 (R u65 Z875 65) 113)⟩,⟨Z1736,(R (R (R Z5221 u15 15) u79 79) u127 127),Z1736,Z1736⟩,⟨(R u113 Z2549 113),Z6046,(R u113 Z2549 113),(R u113 Z2549 113)⟩,⟨Z3639,(R Z6736 u24 24),Z3639,Z3639⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z10 1),Z3649,Z6750,(R u1 Z10 1)⟩,⟨Z906,Z4602,(R Z7481 u80 80),Z906⟩,⟨Z1761,(R (R Z5226 u15 15) u79 79),Z1761,Z1761⟩,⟨(R u113 Z2554 113),(R Z6056 u24 24),(R u113 Z2554 113),(R u113 Z2554 113)⟩⟩,⟨⟨Z148,Z3861,Z6896,Z148⟩,⟨(R u29 Z1044 29),(R Z4826 u72 72),(R Z7688 u92 92),(R u29 Z1044 29)⟩,⟨Z1960,Z5358,Z1960,Z1960⟩,⟨(R u56 (R u39 Z2797 39) 56),Z6270,(R u56 (R u39 Z2797 39) 56),(R u56 (R u39 Z2797 39) 56)⟩⟩,⟨⟨Z354,Z4104,(R Z7187 u64 64),Z354⟩,⟨(R u93 Z1292 93),Z4955,(R u93 Z1292 93),(R u93 Z1292 93)⟩,⟨(R u108 Z2225 108),(R Z5576 u127 127),(R u108 Z2225 108),(R u108 Z2225 108)⟩,⟨(R u124 (R u108 Z3095 108) 124),(R Z6404 u24 24),(R u124 (R u108 Z3095 108) 124),(R u124 (R u108 Z3095 108) 124)⟩⟩,⟨⟨(R Z561 u79 79),Z4288,(R Z7371 u40 40),(R Z561 u79 79)⟩,⟨(R u29 Z1477 29),Z5105,(R u29 Z1477 29),(R u29 Z1477 29)⟩,⟨(R u109 Z2361 109),Z5797,(R u109 Z2361 109),(R u109 Z2361 109)⟩,⟨Z3418,Z6548,Z3418,Z3418⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3712,(R Z6778 u64 64),(R u65 Z30 65)⟩,⟨Z941,(R Z4733 u72 72),(R Z7506 u24 24),Z941⟩,⟨Z1822,(R (R Z5248 u15 15) u79 79),Z1822,Z1822⟩,⟨(R u113 Z2603 113),Z6104,(R u113 Z2603 113),(R u113 Z2603 113)⟩⟩,⟨⟨Z183,Z3886,(R Z6944 u80 80),Z183⟩,⟨Z1124,(R Z4863 u72 72),(R Z7740 u64 64),Z1124⟩,⟨(R u39 Z1995 39),(R Z5402 u127 127),(R u39 Z1995 39),(R u39 Z1995 39)⟩,⟨(R u49 Z2907 49),(R (R Z6305 u80 80) u92 92),(R u49 Z2907 49),(R u49 Z2907 49)⟩⟩,⟨⟨Z455,Z4147,Z7212,Z455⟩,⟨Z1341,Z4992,Z1341,Z1341⟩,⟨(R u124 (R u108 Z2284 108) 124),Z5610,(R u124 (R u108 Z2284 108) 124),(R u124 (R u108 Z2284 108) 124)⟩,⟨Z3205,(R Z6446 u64 64),Z3205,Z3205⟩⟩,⟨⟨(R Z590 u44 44),(R Z4368 u127 127),(R (R Z7412 u80 80) u92 92),(R Z590 u44 44)⟩,⟨(R u29 Z1504 29),(R Z5137 u127 127),(R u29 Z1504 29),(R u29 Z1504 29)⟩,⟨(R (R Z2457 u40 40) u44 44),(R Z5907 u24 24),(R (R Z2457 u40 40) u44 44),(R (R Z2457 u40 40) u44 44)⟩,⟨Z3495,Z6588,Z3495,Z3495⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3761,(R Z6795 u92 92),(R u65 Z63 65)⟩,⟨Z984,(R Z4755 u72 72),Z7559,Z984⟩,⟨(R u108 Z1855 108),(R (R Z5271 u15 15) u79 79),(R u108 Z1855 108),(R u108 Z1855 108)⟩,⟨(R u124 Z2674 124),(R Z6168 u64 64),(R u124 Z2674 124),(R u124 Z2674 124)⟩⟩,⟨⟨Z249,(R Z4006 u72 72),(R Z7030 u64 64),Z249⟩,⟨(R Z1170 u24 24),Z4910,(R Z7773 u40 40),(R Z1170 u24 24)⟩,⟨Z2145,(R Z5442 u127 127),Z2145,Z2145⟩,⟨(R u124 Z2973 124),(R Z6338 u80 80),(R u124 Z2973 124),(R u124 Z2973 124)⟩⟩,⟨⟨Z488,(R (R Z4206 u15 15) u79 79),(R Z7267 u40 40),Z488⟩,⟨Z1382,Z5040,Z1382,Z1382⟩,⟨(R u45 Z2312 45),Z5654,(R u45 Z2312 45),(R u45 Z2312 45)⟩,⟨Z3318,(R Z6480 u24 24),Z3318,Z3318⟩⟩,⟨⟨Z688,(R Z4465 u127 127),(R (R (R Z7433 u24 24) u64 64) u80 80),Z688⟩,⟨(R u93 Z1590 93),(R Z5177 u127 127),(R u93 Z1590 93),(R u93 Z1590 93)⟩,⟨(R u49 Z2496 49),Z5978,(R u49 Z2496 49),(R u49 Z2496 49)⟩,⟨Z3540,Z6654,Z3540,Z3540⟩⟩⟩,⟨⟨⟨(R u1 Z102 1),Z3827,Z6843,(R u1 Z102 1)⟩,⟨Z1018,(R (R (R Z4779 u15 15) u72 72) u79 79),(R (R Z7637 u24 24) u92 92),Z1018⟩,⟨(R u109 Z1906 109),(R (R Z5305 u15 15) u79 79),(R u109 Z1906 109),(R u109 Z1906 109)⟩,⟨Z2754,Z6220,Z2754,Z2754⟩⟩,⟨⟨Z293,Z4058,(R (R Z7110 u24 24) u40 40),Z293⟩,⟨Z1198,(R (R Z4930 u15 15) u79 79),(R (R Z7811 u40 40) u64 64),Z1198⟩,⟨(R u108 Z2178 108),(R Z5508 u127 127),(R u108 Z2178 108),(R u108 Z2178 108)⟩,⟨(R Z3023 u60 60),Z6366,(R Z3023 u60 60),(R Z3023 u60 60)⟩⟩,⟨⟨Z510,(R (R Z4246 u15 15) u79 79),(R Z7312 u40 40),Z510⟩,⟨Z1421,(R (R Z5068 u15 15) u79 79),Z1421,Z1421⟩,⟨Z2329,(R Z5707 u127 127),Z2329,Z2329⟩,⟨Z3352,(R Z6514 u92 92),Z3352,Z3352⟩⟩,⟨⟨Z792,Z4529,(R Z7455 u80 80),Z792⟩,⟨(R u49 (R u1 Z1669 1) 49),(R (R (R Z5207 u15 15) u79 79) u127 127),(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨Z2522,Z6016,Z2522,Z2522⟩,⟨Z3613,(R Z6688 u64 64),Z3613,Z3613⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3671,(R Z6756 u40 40),(R u1 Z18 1)⟩,⟨Z923,Z4651,(R Z7486 u80 80),Z923⟩,⟨(R u39 Z1770 39),(R (R Z5233 u15 15) u79 79),(R u39 Z1770 39),(R u39 Z1770 39)⟩,⟨(R u113 Z2558 113),Z6066,(R u113 Z2558 113),(R u113 Z2558 113)⟩⟩,⟨⟨Z161,Z3874,Z6908,Z161⟩,⟨(R u93 Z1077 93),(R Z4831 u72 72),(R (R Z7697 u40 40) u92 92),(R u93 Z1077 93)⟩,⟨Z1966,Z5368,Z1966,Z1966⟩,⟨(R (R (R Z2834 u103 103) u120 120) u127 127),Z6278,(R (R (R Z2834 u103 103) u120 120) u127 127),(R (R (R Z2834 u103 103) u120 120) u127 127)⟩⟩,⟨⟨(R Z374 u24 24),(R (R Z4122 u15 15) u79 79),(R (R Z7191 u80 80) u92 92),(R Z374 u24 24)⟩,⟨Z1309,Z4961,Z1309,Z1309⟩,⟨(R u108 Z2270 108),Z5588,(R u108 Z2270 108),(R u108 Z2270 108)⟩,⟨(R u45 (R u29 Z3121 29) 45),Z6414,(R u45 (R u29 Z3121 29) 45),(R u45 (R u29 Z3121 29) 45)⟩⟩,⟨⟨Z565,Z4320,Z7390,Z565⟩,⟨(R u93 Z1491 93),Z5117,(R u93 Z1491 93),(R u93 Z1491 93)⟩,⟨(R u109 Z2365 109),(R Z5806 u127 127),(R u109 Z2365 109),(R u109 Z2365 109)⟩,⟨Z3427,Z6556,Z3427,Z3427⟩⟩⟩,⟨⟨⟨Z35,Z3719,(R (R Z6782 u80 80) u92 92),Z35⟩,⟨Z960,(R Z4737 u72 72),(R Z7516 u92 92),Z960⟩,⟨(R (R Z1840 u40 40) u44 44),(R (R Z5253 u15 15) u79 79),(R (R Z1840 u40 40) u44 44),(R (R Z1840 u40 40) u44 44)⟩,⟨(R u113 Z2613 113),(R Z6122 u24 24),(R u113 Z2613 113),(R u113 Z2613 113)⟩⟩,⟨⟨(R Z190 u72 72),(R Z3976 u72 72),(R Z6958 u64 64),(R Z190 u72 72)⟩,⟨Z1134,(R Z4884 u72 72),(R Z7745 u40 40),Z1134⟩,⟨(R (R u39 Z2002 39) u40 40),(R Z5411 u127 127),(R (R u39 Z2002 39) u40 40),(R (R u39 Z2002 39) u40 40)⟩,⟨(R u113 Z2928 113),(R Z6310 u80 80),(R u113 Z2928 113),(R u113 Z2928 113)⟩⟩,⟨⟨Z466,Z4170,(R Z7238 u92 92),Z466⟩,⟨(R (R Z1355 u92 92) u94 94),(R Z5001 u127 127),(R (R Z1355 u92 92) u94 94),(R (R Z1355 u92 92) u94 94)⟩,⟨(R u124 (R u108 Z2288 108) 124),Z5618,(R u124 (R u108 Z2288 108) 124),(R u124 (R u108 Z2288 108) 124)⟩,⟨(R Z3209 u94 94),(R Z6454 u24 24),(R Z3209 u94 94),(R Z3209 u94 94)⟩⟩,⟨⟨(R u108 Z600 108),Z4396,(R Z7417 u80 80),(R u108 Z600 108)⟩,⟨(R u29 Z1508 29),Z5143,(R u29 Z1508 29),(R u29 Z1508 29)⟩,⟨(R (R (R Z2461 u40 40) u44 44) u64 64),Z5947,(R (R (R Z2461 u40 40) u44 44) u64 64),(R (R (R Z2461 u40 40) u44 44) u64 64)⟩,⟨Z3503,(R Z6600 u64 64),Z3503,Z3503⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3765,(R Z6807 u92 92),(R u65 Z67 65)⟩,⟨Z989,(R Z4763 u72 72),(R Z7576 u24 24),Z989⟩,⟨(R u108 Z1859 108),(R (R Z5278 u15 15) u79 79),(R u108 Z1859 108),(R u108 Z1859 108)⟩,⟨(R u113 Z2719 113),(R Z6176 u80 80),(R u113 Z2719 113),(R u113 Z2719 113)⟩⟩,⟨⟨Z262,(R Z4016 u72 72),(R Z7069 u80 80),Z262⟩,⟨Z1175,Z4915,(R Z7786 u64 64),Z1175⟩,⟨(R Z2157 u44 44),Z5457,(R Z2157 u44 44),(R Z2157 u44 44)⟩,⟨(R u124 Z2984 124),(R (R Z6345 u64 64) u80 80),(R u124 Z2984 124),(R u124 Z2984 124)⟩⟩,⟨⟨Z497,(R (R Z4212 u15 15) u79 79),(R Z7294 u80 80),Z497⟩,⟨Z1406,Z5049,Z1406,Z1406⟩,⟨(R u109 Z2316 109),Z5666,(R u109 Z2316 109),(R u109 Z2316 109)⟩,⟨Z3324,(R Z6486 u24 24),Z3324,Z3324⟩⟩,⟨⟨Z695,Z4492,(R (R Z7438 u80 80) u92 92),Z695⟩,⟨(R (R Z1628 u24 24) u64 64),(R Z5186 u127 127),(R (R Z1628 u24 24) u64 64),(R (R Z1628 u24 24) u64 64)⟩,⟨(R u113 Z2508 113),(R Z5986 u92 92),(R u113 Z2508 113),(R u113 Z2508 113)⟩,⟨Z3570,Z6664,Z3570,Z3570⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3837,(R Z6857 u40 40),(R u65 Z116 65)⟩,⟨Z1025,(R Z4794 u72 72),(R (R Z7652 u24 24) u40 40),Z1025⟩,⟨Z1931,Z5315,Z1931,Z1931⟩,⟨Z2778,(R Z6234 u80 80),Z2778,Z2778⟩⟩,⟨⟨(R Z297 u72 72),Z4066,(R Z7148 u40 40),(R Z297 u72 72)⟩,⟨Z1229,(R (R (R Z4936 u15 15) u79 79) u127 127),Z7844,Z1229⟩,⟨Z2189,Z5522,Z2189,Z2189⟩,⟨(R u124 Z3035 124),(R Z6371 u40 40),(R u124 Z3035 124),(R u124 Z3035 124)⟩⟩,⟨⟨Z528,(R (R (R Z4250 u15 15) u79 79) u127 127),(R (R Z7332 u24 24) u92 92),Z528⟩,⟨Z1430,Z5075,Z1430,Z1430⟩,⟨(R u45 Z2333 45),Z5718,(R u45 Z2333 45),(R u45 Z2333 45)⟩,⟨Z3359,(R Z6524 u92 92),Z3359,Z3359⟩⟩,⟨⟨Z796,Z4536,(R Z7459 u80 80),Z796⟩,⟨(R u113 (R u65 Z1695 65) 113),(R (R Z5211 u15 15) u79 79),(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u49 Z2526 49),(R Z6028 u64 64),(R u49 Z2526 49),(R u49 Z2526 49)⟩,⟨Z3618,(R Z6700 u64 64),Z3618,Z3618⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3677,(R Z6763 u64 64),(R u65 Z22 65)⟩,⟨Z927,Z4668,(R Z7490 u92 92),Z927⟩,⟨Z1789,(R (R Z5237 u15 15) u79 79),Z1789,Z1789⟩,⟨(R u49 Z2577 49),Z6078,(R u49 Z2577 49),(R u49 Z2577 49)⟩⟩,⟨⟨Z165,Z3878,(R Z6933 u80 80),Z165⟩,⟨Z1101,(R Z4839 u72 72),(R (R Z7708 u40 40) u92 92),Z1101⟩,⟨Z1972,Z5377,Z1972,Z1972⟩,⟨(R (R (R Z2838 u103 103) u120 120) u127 127),Z6288,(R (R (R Z2838 u103 103) u120 120) u127 127),(R (R (R Z2838 u103 103) u120 120) u127 127)⟩⟩,⟨⟨Z406,Z4130,(R Z7196 u80 80),Z406⟩,⟨Z1322,(R Z4978 u127 127),Z1322,Z1322⟩,⟨(R u108 Z2275 108),(R Z5597 u127 127),(R u108 Z2275 108),(R u108 Z2275 108)⟩,⟨(R u109 (R u93 Z3151 93) 109),Z6428,(R u109 (R u93 Z3151 93) 109),(R u109 (R u93 Z3151 93) 109)⟩⟩,⟨⟨Z570,Z4334,(R (R Z7400 u80 80) u92 92),Z570⟩,⟨(R u93 Z1495 93),Z5125,(R u93 Z1495 93),(R u93 Z1495 93)⟩,⟨(R u45 Z2385 45),(R Z5846 u127 127),(R u45 Z2385 45),(R u45 Z2385 45)⟩,⟨Z3452,(R Z6568 u64 64),Z3452,Z3452⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3735,(R Z6787 u80 80),(R u1 Z39 1)⟩,⟨Z969,(R Z4742 u72 72),(R Z7531 u40 40),Z969⟩,⟨(R u108 Z1846 108),(R (R Z5259 u15 15) u79 79),(R u108 Z1846 108),(R u108 Z1846 108)⟩,⟨(R u113 Z2617 113),Z6136,(R u113 Z2617 113),(R u113 Z2617 113)⟩⟩,⟨⟨Z194,(R (R (R Z3984 u15 15) u72 72) u79 79),(R (R Z6981 u24 24) u64 64),Z194⟩,⟨(R Z1143 u94 94),(R (R Z4897 u72 72) u127 127),(R Z7758 u64 64),(R Z1143 u94 94)⟩,⟨(R (R Z2082 u72 72) u120 120),(R Z5430 u127 127),(R (R Z2082 u72 72) u120 120),(R (R Z2082 u72 72) u120 120)⟩,⟨Z2952,(R Z6316 u80 80),Z2952,Z2952⟩⟩,⟨⟨Z476,(R (R Z4191 u15 15) u79 79),(R Z7244 u92 92),Z476⟩,⟨Z1360,Z5007,Z1360,Z1360⟩,⟨(R u45 Z2299 45),(R Z5624 u127 127),(R u45 Z2299 45),(R u45 Z2299 45)⟩,⟨(R Z3235 u64 64),(R (R Z6462 u24 24) u40 40),(R Z3235 u64 64),(R Z3235 u64 64)⟩⟩,⟨⟨(R u45 (R u29 Z628 29) 45),Z4422,(R (R (R Z7423 u24 24) u80 80) u92 92),(R u45 (R u29 Z628 29) 45)⟩,⟨(R u29 Z1554 29),Z5158,(R u29 Z1554 29),(R u29 Z1554 29)⟩,⟨(R u108 Z2472 108),Z5960,(R u108 Z2472 108),(R u108 Z2472 108)⟩,⟨Z3527,(R Z6612 u40 40),Z3527,Z3527⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3774,(R Z6823 u24 24),(R u65 Z71 65)⟩,⟨Z997,(R (R (R Z4770 u15 15) u72 72) u79 79),(R (R Z7587 u64 64) u92 92),Z997⟩,⟨Z1863,(R (R (R Z5284 u15 15) u79 79) u127 127),Z1863,Z1863⟩,⟨(R u56 Z2738 56),(R Z6190 u92 92),(R u56 Z2738 56),(R u56 Z2738 56)⟩⟩,⟨⟨Z269,(R Z4031 u72 72),(R (R Z7074 u40 40) u80 80),Z269⟩,⟨Z1181,(R (R Z4921 u15 15) u79 79),(R Z7796 u64 64),Z1181⟩,⟨(R Z2162 u44 44),Z5464,(R Z2162 u44 44),(R Z2162 u44 44)⟩,⟨Z2990,Z6350,Z2990,Z2990⟩⟩,⟨⟨Z502,(R (R Z4219 u15 15) u79 79),(R (R Z7299 u40 40) u80 80),Z502⟩,⟨(R Z1410 u92 92),(R (R Z5059 u15 15) u79 79),(R Z1410 u92 92),(R Z1410 u92 92)⟩,⟨(R u109 Z2320 109),Z5675,(R u109 Z2320 109),(R u109 Z2320 109)⟩,⟨Z3328,(R Z6494 u92 92),Z3328,Z3328⟩⟩,⟨⟨(R Z719 u80 80),Z4506,(R (R (R Z7443 u64 64) u80 80) u92 92),(R Z719 u80 80)⟩,⟨(R (R Z1632 u24 24) u64 64),(R (R Z5195 u15 15) u79 79),(R (R Z1632 u24 24) u64 64),(R (R Z1632 u24 24) u64 64)⟩,⟨(R u113 Z2512 113),Z5996,(R u113 Z2512 113),(R u113 Z2512 113)⟩,⟨Z3582,Z6674,Z3582,Z3582⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3847,(R (R Z6862 u40 40) u64 64),(R u65 Z126 65)⟩,⟨Z1034,(R Z4806 u72 72),(R (R Z7663 u24 24) u40 40),Z1034⟩,⟨(R Z1945 u40 40),Z5330,(R Z1945 u40 40),(R Z1945 u40 40)⟩,⟨(R Z2783 u120 120),(R Z6246 u24 24),(R Z2783 u120 120),(R Z2783 u120 120)⟩⟩,⟨⟨(R u39 Z307 39),Z4079,Z7165,(R u39 Z307 39)⟩,⟨(R (R Z1251 u72 72) u120 120),Z4941,(R (R Z1251 u72 72) u120 120),(R (R Z1251 u72 72) u120 120)⟩,⟨(R Z2210 u44 44),Z5536,(R Z2210 u44 44),(R Z2210 u44 44)⟩,⟨(R u124 Z3080 124),Z6384,(R u124 Z3080 124),(R u124 Z3080 124)⟩⟩,⟨⟨(R Z537 u15 15),Z4254,(R (R Z7342 u24 24) u64 64),(R Z537 u15 15)⟩,⟨(R Z1439 u60 60),Z5086,(R Z1439 u60 60),(R Z1439 u60 60)⟩,⟨(R u45 Z2337 45),Z5732,(R u45 Z2337 45),(R u45 Z2337 45)⟩,⟨Z3376,(R (R Z6531 u64 64) u92 92),Z3376,Z3376⟩⟩,⟨⟨(R u49 (R u1 Z849 1) 49),Z4556,(R (R Z7464 u40 40) u80 80),(R u49 (R u1 Z849 1) 49)⟩,⟨Z1712,(R (R Z5216 u15 15) u79 79),Z1712,Z1712⟩,⟨(R u49 Z2530 49),Z6036,(R u49 Z2530 49),(R u49 Z2530 49)⟩,⟨Z3633,Z6714,Z3633,Z3633⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3688,Z6770,(R u65 Z26 65)⟩,⟨Z932,Z4687,(R (R Z7501 u24 24) u92 92),Z932⟩,⟨Z1815,(R (R Z5242 u15 15) u79 79),Z1815,Z1815⟩,⟨(R u49 Z2589 49),Z6084,(R u49 Z2589 49),(R u49 Z2589 49)⟩⟩,⟨⟨Z176,Z3882,(R (R Z6938 u40 40) u80 80),Z176⟩,⟨(R Z1118 u24 24),(R Z4852 u72 72),(R Z7725 u92 92),(R Z1118 u24 24)⟩,⟨Z1976,Z5385,Z1976,Z1976⟩,⟨(R (R u56 (R (R Z2865 u24 24) u40 40) 56) u64 64),(R Z6298 u80 80),(R (R u56 (R (R Z2865 u24 24) u40 40) 56) u64 64),(R (R u56 (R (R Z2865 u24 24) u40 40) 56) u64 64)⟩⟩,⟨⟨(R u65 Z440 65),Z4142,(R Z7200 u80 80),(R u65 Z440 65)⟩,⟨Z1329,Z4982,Z1329,Z1329⟩,⟨(R u124 (R u108 Z2280 108) 124),Z5602,(R u124 (R u108 Z2280 108) 124),(R u124 (R u108 Z2280 108) 124)⟩,⟨(R Z3181 u64 64),Z6436,(R Z3181 u64 64),(R Z3181 u64 64)⟩⟩,⟨⟨Z577,Z4350,(R Z7406 u80 80),Z577⟩,⟨(R (R u93 Z1499 93) u94 94),Z5131,(R (R u93 Z1499 93) u94 94),(R (R u93 Z1499 93) u94 94)⟩,⟨(R u109 Z2409 109),Z5879,(R u109 Z2409 109),(R u109 Z2409 109)⟩,⟨Z3458,Z6578,Z3458,Z3458⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3756,(R Z6791 u80 80),(R u1 Z43 1)⟩,⟨Z979,(R (R Z4750 u72 72) u127 127),(R Z7543 u40 40),Z979⟩,⟨Z1851,(R (R Z5266 u15 15) u79 79),Z1851,Z1851⟩,⟨(R Z2652 u60 60),Z6150,(R Z2652 u60 60),(R Z2652 u60 60)⟩⟩,⟨⟨(R u65 Z227 65),(R Z3996 u72 72),(R Z7012 u40 40),(R u65 Z227 65)⟩,⟨Z1148,Z4906,(R Z7768 u64 64),Z1148⟩,⟨(R u109 Z2121 109),Z5434,(R u109 Z2121 109),(R u109 Z2121 109)⟩,⟨Z2965,(R Z6328 u80 80),Z2965,Z2965⟩⟩,⟨⟨Z482,(R (R Z4198 u15 15) u79 79),Z7255,Z482⟩,⟨Z1370,Z5022,Z1370,Z1370⟩,⟨(R u45 Z2305 45),Z5638,(R u45 Z2305 45),(R u45 Z2305 45)⟩,⟨Z3306,(R Z6473 u24 24),Z3306,Z3306⟩⟩,⟨⟨(R u109 (R u93 Z663 93) 109),Z4444,(R (R Z7428 u24 24) u80 80),(R u109 (R u93 Z663 93) 109)⟩,⟨(R u29 Z1566 29),(R Z5164 u127 127),(R u29 Z1566 29),(R u29 Z1566 29)⟩,⟨(R Z2485 u80 80),(R Z5970 u80 80),(R Z2485 u80 80),(R Z2485 u80 80)⟩,⟨Z3533,(R Z6620 u40 40),Z3533,Z3533⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3799,(R Z6834 u92 92),(R u1 Z91 1)⟩,⟨Z1004,(R (R (R Z4774 u15 15) u72 72) u79 79),Z7618,Z1004⟩,⟨(R u45 (R u39 Z1873 39) 45),(R (R (R Z5297 u15 15) u79 79) u127 127),(R u45 (R u39 Z1873 39) 45),(R u45 (R u39 Z1873 39) 45)⟩,⟨(R u56 Z2746 56),(R Z6204 u40 40),(R u56 Z2746 56),(R u56 Z2746 56)⟩⟩,⟨⟨Z282,Z4052,(R (R Z7081 u64 64) u80 80),Z282⟩,⟨Z1194,(R (R Z4925 u15 15) u79 79),(R Z7806 u40 40),Z1194⟩,⟨(R u108 Z2173 108),(R Z5493 u127 127),(R u108 Z2173 108),(R u108 Z2173 108)⟩,⟨Z3016,(R Z6358 u92 92),Z3016,Z3016⟩⟩,⟨⟨Z506,(R (R Z4231 u15 15) u79 79),(R Z7305 u80 80),Z506⟩,⟨Z1415,(R (R Z5063 u15 15) u79 79),Z1415,Z1415⟩,⟨(R u109 Z2324 109),Z5696,(R u109 Z2324 109),(R u109 Z2324 109)⟩,⟨Z3337,(R (R Z6502 u40 40) u92 92),Z3337,Z3337⟩⟩,⟨⟨Z788,Z4518,(R Z7448 u80 80),Z788⟩,⟨(R (R (R Z1655 u80 80) u92 92) u94 94),(R (R Z5199 u15 15) u79 79),(R (R (R Z1655 u80 80) u92 92) u94 94),(R (R (R Z1655 u80 80) u92 92) u94 94)⟩,⟨(R u113 Z2516 113),Z6008,(R u113 Z2516 113),(R u113 Z2516 113)⟩,⟨Z3593,Z6681,Z3593,Z3593⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3854,Z6876,(R u65 Z130 65)⟩,⟨(R Z1039 u92 92),(R Z4815 u72 72),(R Z7680 u24 24),(R Z1039 u92 92)⟩,⟨(R Z1950 u40 40),Z5347,(R Z1950 u40 40),(R Z1950 u40 40)⟩,⟨Z2787,Z6256,Z2787,Z2787⟩⟩,⟨⟨(R (R Z349 u72 72) u103 103),Z4088,(R Z7177 u92 92),(R (R Z349 u72 72) u103 103)⟩,⟨(R u29 Z1255 29),Z4950,(R u29 Z1255 29),(R u29 Z1255 29)⟩,⟨(R u108 Z2219 108),(R Z5550 u127 127),(R u108 Z2219 108),(R u108 Z2219 108)⟩,⟨(R u124 (R u108 Z3086 108) 124),Z6396,(R u124 (R u108 Z3086 108) 124),(R u124 (R u108 Z3086 108) 124)⟩⟩,⟨⟨Z554,Z4276,(R Z7354 u40 40),Z554⟩,⟨(R u29 Z1472 29),Z5096,(R u29 Z1472 29),(R u29 Z1472 29)⟩,⟨(R u109 Z2357 109),(R Z5742 u127 127),(R u109 Z2357 109),(R u109 Z2357 109)⟩,⟨Z3395,(R Z6537 u40 40),Z3395,Z3395⟩⟩,⟨⟨(R u113 (R u65 Z876 65) 113),(R Z4588 u127 127),(R Z7474 u80 80),(R u113 (R u65 Z876 65) 113)⟩,⟨Z1737,(R (R Z5222 u15 15) u79 79),Z1737,Z1737⟩,⟨(R u113 Z2550 113),Z6050,(R u113 Z2550 113),(R u113 Z2550 113)⟩,⟨Z3641,Z6743,Z3641,Z3641⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p37297 ok37297)
