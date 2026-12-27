import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H4_R1_H2_R1_H1_R1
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
private def s33672 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3375457) (lf 8707745998485074772004) (lf 57349)) (node (lf 1400995) (lf 1008900880973791248) (lf 1400995) (lf 1400995)) (node (lf 12819292335) (lf 7896017206044386557996) (lf 12819292335) (lf 12819292335)) (node (lf 15906676933) (lf 630578719991365640) (lf 15906676933) (lf 15906676933))) (node (node (lf 13745036271621) (lf 774708756306296856) (lf 1062958370958999622) (lf 13745036271621)) (node (lf 11611234443) (lf 94568200896536) (lf 11611234443) (lf 11611234443)) (node (lf 57730333745221) (lf 8265006135112823734324) (lf 57730333745221) (lf 57730333745221)) (node (lf 1958119) (lf 78074720927756) (lf 1958119) (lf 1958119))) (node (node (lf 44531361882121) (lf 92369916100648) (lf 44531361882121) (lf 44531361882121)) (node (lf 16308953267) (lf 783712102170083356) (lf 16308953267) (lf 16308953267)) (node (lf 119311441748119) (lf 1130493675550572552) (lf 119311441748119) (lf 119311441748119)) (node (lf 1711436585126035516) (lf 82473304375316) (lf 1711436585126035516) (lf 1711436585126035516))) (node (node (lf 7896026202252887867526) (lf 123156241842252) (lf 7896026202252887867526) (lf 7896026202252887867526)) (node (lf 101716973658265) (lf 7379562407478526738462) (lf 101716973658265) (lf 101716973658265)) (node (lf 16980353181) (lf 16846323828) (lf 16980353181) (lf 16980353181)) (node (lf 3178789) (lf 13154844740) (lf 3178789) (lf 3178789)))) (node (node (node (lf 1597579) (lf 3178861) (lf 8560262118987189125158) (lf 1597579)) (node (lf 8412526037914533249156) (lf 12214255632) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 17248559289) (lf 8265042159511796252716) (lf 17248559289) (lf 17248559289)) (node (lf 15638257863) (lf 108860778528776) (lf 15638257863) (lf 15638257863))) (node (node (lf 756688309476966532) (lf 774708756574732316) (lf 140753058463824) (lf 756688309476966532)) (node (lf 15906218155) (lf 7084369463003828371480) (lf 15906218155) (lf 15906218155)) (node (lf 128106595131529) (lf 864791189114060854) (lf 128106595131529) (lf 128106595131529)) (node (lf 7986896947) (lf 130851279847436) (lf 7986896947) (lf 7986896947))) (node (node (lf 29139004497941) (lf 963864889196724268) (lf 29139004497941) (lf 29139004497941)) (node (lf 134702859493557) (lf 8264961085922410414108) (lf 134702859493557) (lf 134702859493557)) (node (lf 1777753) (lf 1130484879725854732) (lf 1777753) (lf 1777753)) (node (lf 1720439936224313406) (lf 8560027921910960783380) (lf 1720439936224313406) (lf 1720439936224313406))) (node (node (lf 101715094462601) (lf 702645106632753168) (lf 101715094462601) (lf 101715094462601)) (node (lf 11584834534455200006170) (lf 123155906297886) (lf 11584834534455200006170) (lf 11584834534455200006170)) (node (lf 53332690018385) (lf 1130511269750145062) (lf 53332690018385) (lf 53332690018385)) (node (lf 3408175) (lf 135253084520516) (lf 3408175) (lf 3408175)))) (node (node (node (lf 11074084997) (lf 3375485) (lf 135252279214160) (lf 11074084997)) (node (lf 8486322021408760414342) (lf 14362001424) (lf 8486322021408760414342) (lf 8486322021408760414342)) (node (lf 125357748953282) (lf 7084369475098456277038) (lf 125357748953282) (lf 125357748953282)) (node (lf 15638241481) (lf 882806691161735176) (lf 15638241481) (lf 15638241481))) (node (node (lf 24740152582155) (lf 1134992876326379548) (lf 24740152582155) (lf 24740152582155)) (node (lf 11142328850567594819598) (lf 963853888912982040) (lf 11142328850567594819598) (lf 11142328850567594819598)) (node (lf 100344237589254090412032012) (lf 109964048269376) (lf 100344237589254090412032012) (lf 100344237589254090412032012)) (node (lf 138554908754148) (lf 1098979473544347660) (lf 138554908754148) (lf 138554908754148))) (node (node (lf 810733705035423890) (lf 13087719478) (lf 810733705035423890) (lf 810733705035423890)) (node (lf 65425170161703) (lf 138548935098396) (lf 65425170161703) (lf 65425170161703)) (node (lf 123159866687640) (lf 1130533258372415502) (lf 123159866687640) (lf 123159866687640)) (node (lf 3178761) (lf 17181098006) (lf 3178761) (lf 3178761))) (node (node (lf 1302683) (lf 819740897712504848) (lf 1302683) (lf 1302683)) (node (lf 4362575917) (lf 9297969753449839362088) (lf 4362575917) (lf 4362575917)) (node (lf 106994141370981130044981282) (lf 138001863278660) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 3408193) (lf 2097232) (lf 3408193) (lf 3408193)))) (node (node (node (lf 4764852231) (lf 86865915133968) (lf 8560181070686570725444) (lf 4764852231)) (node (lf 101716168335497) (lf 7084261376612771282968) (lf 101716168335497) (lf 101716168335497)) (node (lf 14430036103) (lf 11677564974) (lf 14430036103) (lf 14430036103)) (node (lf 13429788191944845590572) (lf 8707754990291166740488) (lf 13429788191944845590572) (lf 13429788191944845590572))) (node (node (lf 17043571204107) (lf 13087522846) (lf 17043571204107) (lf 17043571204107)) (node (lf 12953444521) (lf 9297870667660967264284) (lf 12953444521) (lf 12953444521)) (node (lf 53331750395921) (lf 14362001484) (lf 53331750395921) (lf 53331750395921)) (node (lf 135805928128694) (lf 90169483231246) (lf 135805928128694) (lf 135805928128694))) (node (node (lf 87421443301511) (lf 1135012670153392192) (lf 87421443301511) (lf 87421443301511)) (node (lf 105015642742935) (lf 7084333437505344225310) (lf 105015642742935) (lf 105015642742935)) (node (lf 1827019) (lf 13153894427) (lf 1827019) (lf 1827019)) (node (lf 3277079) (lf 127554355527716) (lf 3277079) (lf 3277079))) (node (node (lf 10551816850382935736334) (lf 1134993975837704208) (lf 10551816850382935736334) (lf 10551816850382935736334)) (node (lf 16980091053) (lf 1008898681950797864) (lf 16980091053) (lf 16980091053)) (node (lf 1876069) (lf 17181925456) (lf 1876069) (lf 1876069)) (node (lf 3342663) (lf 135256305746036) (lf 3342663) (lf 3342663))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3490145) (lf 9076689887159191650340) (lf 77978150488493595035746308)) (node (lf 24741763391493) (lf 900815587817930768) (lf 24741763391493) (lf 24741763391493)) (node (lf 1581121) (lf 7379517379178834346028) (lf 1581121) (lf 1581121)) (node (lf 15369543845) (lf 828740405888663560) (lf 15369543845) (lf 15369543845))) (node (node (lf 40134926082057) (lf 819744752580083736) (lf 8707908146763358076998) (lf 40134926082057)) (node (lf 15771984011) (lf 7084333434206809341976) (lf 15771984011) (lf 15771984011)) (node (lf 48933703852041) (lf 8265042163909842763828) (lf 48933703852041) (lf 48933703852041)) (node (lf 17248936173) (lf 6051198665889813790732) (lf 17248936173) (lf 17248936173))) (node (node (lf 1225023080250834952) (lf 1008898686447255592) (lf 1225023080250834952) (lf 1225023080250834952)) (node (lf 64324987412517) (lf 9297942725255005323292) (lf 64324987412517) (lf 64324987412517)) (node (lf 135804250415255) (lf 1130511267736879112) (lf 135804250415255) (lf 135804250415255)) (node (lf 141304224719037) (lf 107762072190996) (lf 141304224719037) (lf 141304224719037))) (node (node (lf 13745439023113) (lf 138551552344140) (lf 13745439023113) (lf 13745439023113)) (node (lf 864792845495992472) (lf 8265006123018195828766) (lf 864792845495992472) (lf 864792845495992472)) (node (lf 794719) (lf 2097179) (lf 794719) (lf 794719)) (node (lf 3326245) (lf 15570763880) (lf 3326245) (lf 3326245)))) (node (node (node (lf 872488965) (lf 3162479) (lf 891820490707484740) (lf 872488965)) (node (lf 25841275035655) (lf 105558217064464) (lf 25841275035655) (lf 25841275035655)) (node (lf 614467) (lf 1008900880974053420) (lf 614467) (lf 614467)) (node (lf 16040911015) (lf 129751499767816) (lf 16040911015) (lf 16040911015))) (node (node (lf 900812294652502150) (lf 900827138327379996) (lf 1153051262549065832) (lf 900812294652502150)) (node (lf 15906218149) (lf 8264961083723387158552) (lf 15906218149) (lf 15906218149)) (node (lf 1044945627757707400) (lf 900819986133090358) (lf 1044945627757707400) (lf 1044945627757707400)) (node (lf 16577880275) (lf 6125057699778824273932) (lf 16577880275) (lf 16577880275))) (node (node (lf 10182836929063844724740) (lf 95668450983982) (lf 10182836929063844724740) (lf 10182836929063844724740)) (node (lf 134702859460757) (lf 7896071240443822080028) (lf 134702859460757) (lf 134702859460757)) (node (lf 48934106505241) (lf 1130494775330652172) (lf 48934106505241) (lf 48934106505241)) (node (lf 17248821441) (lf 140747421122580) (lf 17248821441) (lf 17248821441))) (node (node (lf 119307280490633) (lf 810731499300257808) (lf 119307280490633) (lf 119307280490633)) (node (lf 1548443) (lf 9298167906335885885470) (lf 1548443) (lf 1548443)) (node (lf 1585320401457315920) (lf 1130534359494672422) (lf 1585320401457315920) (lf 1585320401457315920)) (node (lf 3391797) (lf 127556637229126) (lf 3391797) (lf 3391797)))) (node (node (node (lf 13221601413) (lf 3473789) (lf 1098997068683182168) (lf 13221601413)) (node (lf 57727112241189) (lf 5829873772398985314328) (lf 57727112241189) (lf 57727112241189)) (node (lf 125357547602052) (lf 8264961095818015064110) (lf 125357547602052) (lf 125357547602052)) (node (lf 7449976939) (lf 1044936277747367944) (lf 7449976939) (lf 7449976939))) (node (node (lf 42333143965709) (lf 783715955963707422) (lf 42333143965709) (lf 42333143965709)) (node (lf 11745419407) (lf 123155503644696) (lf 11745419407) (lf 11745419407)) (node (lf 16040681671) (lf 1008911876090331200) (lf 16040681671) (lf 16040681671)) (node (lf 1135041812513980596) (lf 972854491232206860) (lf 1135041812513980596) (lf 1135041812513980596))) (node (node (lf 1237015) (lf 1135007172595253302) (lf 1237015) (lf 1237015)) (node (lf 11437512780695877238806) (lf 7084306415907579953182) (lf 11437512780695877238806) (lf 11437512780695877238806)) (node (lf 778333) (lf 137998642053140) (lf 778333) (lf 778333)) (node (lf 3162383) (lf 882787995705966614) (lf 3162383) (lf 3162383))) (node (node (lf 10478020865789331144716) (lf 10469212176) (lf 10478020865789331144716) (lf 10478020865789331144716)) (node (lf 4094074909) (lf 7896026211044618059816) (lf 4094074909) (lf 4094074909)) (node (lf 1876163) (lf 1130534361507938372) (lf 1876163) (lf 1876163)) (node (lf 3522881) (lf 134154915053656) (lf 3522881) (lf 3522881)))) (node (node (node (lf 9597689991) (lf 107214061027344) (lf 1044942872669454404) (lf 9597689991)) (node (lf 15637749925) (lf 8264852997332330070040) (lf 15637749925) (lf 15637749925)) (node (lf 48933166964805) (lf 117659421818926) (lf 48933166964805) (lf 48933166964805)) (node (lf 16980484331) (lf 1044909887320621064) (lf 16980484331) (lf 16980484331))) (node (node (lf 9961376916589078724614) (lf 1008895937332641822) (lf 9961376916589078724614) (lf 9961376916589078724614)) (node (lf 1417385) (lf 756690504405811228) (lf 1417385) (lf 1417385)) (node (lf 16309215443) (lf 1135024762163740748) (lf 16309215443) (lf 16309215443)) (node (lf 7986913369) (lf 108861181181966) (lf 7986913369) (lf 7986913369))) (node (node (lf 118207768879239) (lf 13422362691) (lf 118207768879239) (lf 118207768879239)) (node (lf 9076653869361651925142) (lf 8264925058224903012382) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 2056395) (lf 13288824902) (lf 2056395) (lf 2056395)) (node (lf 3375389) (lf 135250937036836) (lf 3375389) (lf 3375389))) (node (node (lf 105014031999119) (lf 900812289282998288) (lf 105014031999119) (lf 105014031999119)) (node (lf 4362592303) (lf 8265105207707556298792) (lf 4362592303) (lf 4362592303)) (node (lf 7047258149) (lf 140754334449752) (lf 7047258149) (lf 7047258149)) (node (lf 3178833) (lf 7231871364596804927524) (lf 3178833) (lf 3178833))))) (node (node (node (node (lf 1335429) (lf 3195235) (lf 1153055656032239652) (lf 1335429)) (node (lf 99517413531813) (lf 1135002771930857488) (lf 99517413531813) (lf 99517413531813)) (node (lf 175926223028284) (lf 8264961094718503436332) (lf 175926223028284) (lf 175926223028284)) (node (lf 7047274535) (lf 6124994647185017716744) (lf 7047274535) (lf 7047274535))) (node (node (lf 79791760605869320014209030) (lf 10201096216) (lf 9076897071433748742214) (lf 79791760605869320014209030)) (node (lf 59926403915789) (lf 7895990173451506008088) (lf 59926403915789) (lf 59926403915789)) (node (lf 119310502125765) (lf 1008905279020564532) (lf 119310502125765) (lf 119310502125765)) (node (lf 2105583) (lf 91268860657676) (lf 2105583) (lf 2105583))) (node (node (lf 10134659219) (lf 810742501865848876) (lf 10134659219) (lf 10134659219)) (node (lf 11363716799950764785684) (lf 98966515908636) (lf 11363716799950764785684) (lf 11363716799950764785684)) (node (lf 122609976533143) (lf 1130531058946473992) (lf 122609976533143) (lf 122609976533143)) (node (lf 9445872513900345000124) (lf 127553281785876) (lf 9445872513900345000124) (lf 9445872513900345000124))) (node (node (lf 1261021641035644936) (lf 15033720928) (lf 1261021641035644936) (lf 1261021641035644936)) (node (lf 516157) (lf 7896107270340352737310) (lf 516157) (lf 516157)) (node (lf 778271) (lf 101166076878884) (lf 778271) (lf 778271)) (node (lf 3326247) (lf 16510287990) (lf 3326247) (lf 3326247)))) (node (node (node (lf 1409392645) (lf 3342703) (lf 1098986073566904388) (lf 1409392645)) (node (lf 88859811120682653817520134) (lf 109956263641104) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 1663171) (lf 8265105209906579554348) (lf 1663171) (lf 1663171)) (node (lf 9076870068535266164902) (lf 17180983304) (lf 9076870068535266164902) (lf 9076870068535266164902))) (node (node (lf 9597722763) (lf 10940022812) (lf 9597722763) (lf 9597722763)) (node (lf 8707709974640019669132) (lf 105563317338136) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 7181279307) (lf 963870381587398710) (lf 7181279307) (lf 7181279307)) (node (lf 8389566579) (lf 8560027917512914272268) (lf 8389566579) (lf 8389566579))) (node (node (lf 99516071190675) (lf 900818886352863267) (lf 99516071190675) (lf 99516071190675)) (node (lf 9002857885867424759956) (lf 109961632350236) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 6510288921) (lf 1130531059214909452) (lf 6510288921) (lf 6510288921)) (node (lf 3195139) (lf 1153056754470141972) (lf 3195139) (lf 3195139))) (node (node (lf 972861642219094152) (lf 10200743952) (lf 972861642219094152) (lf 972861642219094152)) (node (lf 2056383) (lf 95668786282536) (lf 2056383) (lf 2056383)) (node (lf 1153045214564942040) (lf 138001864130628) (lf 1153045214564942040) (lf 1153045214564942040)) (node (lf 3424567) (lf 135253218738246) (lf 3424567) (lf 3424567)))) (node (node (node (lf 7231862348606289805445) (lf 3383707) (lf 140753059119208) (lf 7231862348606289805445)) (node (lf 1333122667058085924) (lf 7379400274593406222360) (lf 1333122667058085924) (lf 1333122667058085924)) (node (lf 12027736542807803314182) (lf 7896071250339426730030) (lf 12027736542807803314182) (lf 12027736542807803314182)) (node (lf 9224444023324234301610) (lf 7969876220142187741192) (lf 9224444023324234301610) (lf 9224444023324234301610))) (node (node (lf 95118293049477) (lf 900806791725080606) (lf 95118293049477) (lf 95118293049477)) (node (lf 96218744414351) (lf 9298167903037351002136) (lf 96218744414351) (lf 96218744414351)) (node (lf 130856783528134) (lf 138551351017536) (lf 130856783528134) (lf 130856783528134)) (node (lf 974935) (lf 140746884251660) (lf 974935) (lf 974935))) (node (node (lf 47830836387863) (lf 105564055633984) (lf 47830836387863) (lf 47830836387863)) (node (lf 101717107957911) (lf 9297915704756752678942) (lf 101717107957911) (lf 101717107957911)) (node (lf 778267) (lf 11006148635) (lf 778267) (lf 778267)) (node (lf 3440913) (lf 1153049058022850582) (lf 3440913) (lf 3440913))) (node (node (lf 103914386137229) (lf 774706000279355408) (lf 103914386137229) (lf 103914386137229)) (node (lf 8389107741) (lf 8265006128515753967656) (lf 8389107741) (lf 8389107741)) (node (lf 1892547) (lf 138001997496390) (lf 1892547) (lf 1892547)) (node (lf 3227973) (lf 135255500439656) (lf 3227973) (lf 3227973)))) (node (node (node (lf 10134610055) (lf 1335312) (lf 8560262135479863541828) (lf 10134610055)) (node (lf 12416524425) (lf 92369177608216) (lf 12416524425) (lf 12416524425)) (node (lf 57729796874311) (lf 9298122879135705120814) (lf 57729796874311) (lf 57729796874311)) (node (lf 16980484269) (lf 8560262102494514708488) (lf 16980484269) (lf 16980484269))) (node (node (lf 96217938911367) (lf 774711505823563816) (lf 96217938911367) (lf 96217938911367)) (node (lf 1466419) (lf 6715389547731715719196) (lf 1466419) (lf 1466419)) (node (lf 65426915254343) (lf 138553498501216) (lf 65426915254343) (lf 65426915254343)) (node (lf 206716105818200) (lf 129751902421006) (lf 206716105818200) (lf 206716105818200))) (node (node (lf 118209782145171) (lf 1135017070347386952) (lf 118209782145171) (lf 118209782145171)) (node (lf 106115288719541) (lf 8264952079822667284510) (lf 106115288719541) (lf 106115288719541)) (node (lf 6510321741) (lf 14496235547) (lf 6510321741) (lf 6510321741)) (node (lf 3490077) (lf 11140726822) (lf 3490077) (lf 3490077))) (node (node (lf 999903581552459918) (lf 1134999473395925008) (lf 999903581552459918) (lf 999903581552459918)) (node (lf 4228309023) (lf 95669054717996) (lf 4228309023) (lf 4228309023)) (node (lf 7852564549) (lf 1130534364192292972) (lf 7852564549) (lf 7852564549)) (node (lf 3424599) (lf 1153012775078117412) (lf 3424599) (lf 3424599))))) (node (node (node (node (lf 1335431) (lf 3211625) (lf 140749837746214) (lf 1335431)) (node (lf 125906229436549) (lf 1135006070465789968) (lf 125906229436549) (lf 125906229436549)) (node (lf 17248559295) (lf 8265006130714777223212) (lf 17248559295) (lf 17248559295)) (node (lf 7986798663) (lf 90169080578056) (lf 7986798663) (lf 7986798663))) (node (node (lf 92919001325701) (lf 1134996726496591896) (lf 140751984590928) (lf 92919001325701)) (node (lf 90673421238057828838834188) (lf 810731500911099928) (lf 90673421238057828838834188) (lf 90673421238057828838834188)) (node (lf 119310502125705) (lf 138550545711156) (lf 119310502125705) (lf 119310502125705)) (node (lf 2105577) (lf 9395896332) (lf 2105577) (lf 2105577))) (node (node (lf 14161207443) (lf 107213927055404) (lf 14161207443) (lf 14161207443)) (node (lf 99517816152213) (lf 7084369465202851627036) (lf 99517816152213) (lf 99517816152213)) (node (lf 9076798002144061571222) (lf 1130538755527983112) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 210014640652382) (lf 135249863294996) (lf 210014640652382) (lf 210014640652382))) (node (node (lf 1261056275853246472) (lf 16912449603) (lf 1261056275853246472) (lf 1261056275853246472)) (node (lf 516147) (lf 963857187447865374) (lf 516147) (lf 516147)) (node (lf 1827031) (lf 1130533259848810532) (lf 1827031) (lf 1827031)) (node (lf 3440941) (lf 118760409858116) (lf 3440941) (lf 3440941)))) (node (node (node (lf 4630683653) (lf 3449251) (lf 140750777417798) (lf 4630683653)) (node (lf 127005875364007) (lf 1135017065582231568) (lf 127005875364007) (lf 127005875364007)) (node (lf 97926681079912863791333380) (lf 810743595539005486) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 7047028777) (lf 828753600028393480) (lf 7047028777) (lf 7047028777))) (node (node (lf 13624270987) (lf 963877533110681628) (lf 13624270987) (lf 13624270987)) (node (lf 61026049777679) (lf 109961363914776) (lf 61026049777679) (lf 61026049777679)) (node (lf 44535388872717) (lf 138550679928886) (lf 44535388872717) (lf 44535388872717)) (node (lf 7852564533) (lf 7969741114352389636108) (lf 7852564533) (lf 7852564533))) (node (node (lf 99516071190661) (lf 963869287243235380) (lf 99516071190661) (lf 99516071190661)) (node (lf 1499191) (lf 963856087936237596) (lf 1499191) (lf 1499191)) (node (lf 123709622509721) (lf 16845488142) (lf 123709622509721) (lf 123709622509721)) (node (lf 3350935) (lf 10066984982) (lf 3350935) (lf 3350935))) (node (node (lf 972878684850651272) (lf 756690501989793808) (lf 972878684850651272) (lf 972878684850651272)) (node (lf 2056347) (lf 810740297004122152) (lf 2056347) (lf 2056347)) (node (lf 140752589668568) (lf 138004548485228) (lf 140752589668568) (lf 140752589668568)) (node (lf 3473723) (lf 15838576720) (lf 3473723) (lf 3473723)))) (node (node (node (lf 2617319431) (lf 3506559) (lf 140753864425588) (lf 2617319431)) (node (lf 101716168335525) (lf 8264843990133075312664) (lf 101716168335525) (lf 101716168335525)) (node (lf 15503794375) (lf 109962840309806) (lf 15503794375) (lf 15503794375)) (node (lf 68726792429645) (lf 1153029265873731592) (lf 68726792429645) (lf 68726792429645))) (node (node (lf 94568470126730) (lf 107212987531294) (lf 94568470126730) (lf 94568470126730)) (node (lf 8781505959233624260750) (lf 711654508132024348) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 130856783495310) (lf 1008916274136842312) (lf 130856783495310) (lf 130856783495310)) (node (lf 7986667575) (lf 1153051256375050252) (lf 7986667575) (lf 7986667575))) (node (node (lf 84023517546404981246148614) (lf 13087801408) (lf 84023517546404981246148614) (lf 84023517546404981246148614)) (node (lf 135802505339063) (lf 94568603549726) (lf 135802505339063) (lf 135802505339063)) (node (lf 1810635) (lf 16845684774) (lf 1810635) (lf 1810635)) (node (lf 3195157) (lf 107763145932836) (lf 3195157) (lf 3195157))) (node (node (lf 990895282651873428) (lf 864777994168942608) (lf 990895282651873428) (lf 990895282651873428)) (node (lf 12685058221) (lf 7896107275837910876200) (lf 12685058221) (lf 12685058221)) (node (lf 1925283) (lf 138004279394384) (lf 1925283) (lf 1925283)) (node (lf 3211591) (lf 17181802604) (lf 3211591) (lf 3211591)))) (node (node (node (lf 13355901063) (lf 138546787147792) (lf 9076843027138708570180) (lf 13355901063)) (node (lf 8560118005452542083208) (lf 6641602569237720039448) (lf 8560118005452542083208) (lf 8560118005452542083208)) (node (lf 57729259986953) (lf 9297978767246163886132) (lf 57729259986953) (lf 57729259986953)) (node (lf 7449960495) (lf 8707908112678497615880) (lf 7449960495) (lf 7449960495))) (node (node (lf 783713206178758790) (lf 819747502097350696) (lf 783713206178758790) (lf 783713206178758790)) (node (lf 12282405043) (lf 7895981168451274506268) (lf 12282405043) (lf 12282405043)) (node (lf 103367511432038939215151174) (lf 1130481580922486792) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 2056435) (lf 9076536752677232869390) (lf 2056435) (lf 2056435))) (node (node (lf 118209782145159) (lf 1597516) (lf 118209782145159) (lf 118209782145159)) (node (lf 106115288719513) (lf 819741998700740638) (lf 106115288719513) (lf 106115288719513)) (node (lf 6241755165) (lf 15838961772) (lf 6241755165) (lf 6241755165)) (node (lf 3440927) (lf 130853024677926) (lf 3440927) (lf 3440927))) (node (node (lf 352291) (lf 864785690750451728) (lf 352291) (lf 352291)) (node (lf 516127) (lf 7084360466799689891884) (lf 516127) (lf 516127)) (node (lf 16443580645) (lf 76974940848136) (lf 16443580645) (lf 16443580645)) (node (lf 3391835) (lf 1098979475154960420) (lf 3391835) (lf 3391835)))))) (node (node (node (node (node (lf 90117) (lf 3408225) (lf 7969885242734605287460) (lf 90117)) (node (lf 1466531) (lf 1135001672419213328) (lf 1466531) (lf 1466531)) (node (lf 12819292319) (lf 8264952087519248678956) (lf 12819292319) (lf 12819292319)) (node (lf 15906676901) (lf 7969624018563054534664) (lf 15906676901) (lf 15906676901))) (node (node (lf 22541666230281) (lf 783709901133471768) (lf 1107994367903793222) (lf 22541666230281)) (node (lf 15772000427) (lf 7895981166252251250712) (lf 15772000427) (lf 15772000427)) (node (lf 48933166948361) (lf 9298023803242437673012) (lf 48933166948361) (lf 48933166948361)) (node (lf 1958063) (lf 828740406157099020) (lf 1958063) (lf 1958063))) (node (node (lf 1224988445433233416) (lf 107213658619944) (lf 1224988445433233416) (lf 1224988445433233416)) (node (lf 8929043885775664726162) (lf 95667980976156) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 122610110881991) (lf 1130494775062216712) (lf 122610110881991) (lf 122610110881991)) (node (lf 14020088509751603462204) (lf 90169885884436) (lf 14020088509751603462204) (lf 14020088509751603462204))) (node (node (lf 7896026205551489900678) (lf 123151745384515) (lf 7896026205551489900678) (lf 7896026205551489900678)) (node (lf 106115288604825) (lf 864777994974527518) (lf 106115288604825) (lf 106115288604825)) (node (lf 138553499295900) (lf 16509747227) (lf 138553499295900) (lf 138553499295900)) (node (lf 3195173) (lf 13289062470) (lf 3195173) (lf 3195173)))) (node (node (node (lf 1335443) (lf 3195245) (lf 1153049059096592422) (lf 1335443)) (node (lf 8412526040113556504708) (lf 1008906378532012048) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 1153027620231151800) (lf 9298059827641410191404) (lf 1153027620231151800) (lf 1153027620231151800)) (node (lf 15638257831) (lf 9127460872) (lf 15638257831) (lf 15638257831))) (node (node (lf 900803497552822404) (lf 878296495806578716) (lf 8707908156658962727000) (lf 900803497552822404)) (node (lf 130303739125901) (lf 819738700165857304) (lf 130303739125901) (lf 130303739125901)) (node (lf 128107668906121) (lf 105565330604086) (lf 128107668906121) (lf 128107668906121)) (node (lf 16577896691) (lf 134149814779916) (lf 16577896691) (lf 16577896691))) (node (node (lf 29139004465157) (lf 1008900885470511148) (lf 29139004465157) (lf 29139004465157)) (node (lf 101716973625493) (lf 9297978754052024352796) (lf 101716973625493) (lf 101716973625493)) (node (lf 6510288983) (lf 9395462156) (lf 6510288983) (lf 6510288983)) (node (lf 17249050849) (lf 882806691967041556) (lf 17249050849) (lf 17249050849))) (node (node (lf 119307280507017) (lf 711652306021711888) (lf 119307280507017) (lf 119307280507017)) (node (lf 1564861) (lf 138549069316126) (lf 1564861) (lf 1564861)) (node (lf 12986944728738600517712) (lf 1130522264866586662) (lf 12986944728738600517712) (lf 12986944728738600517712)) (node (lf 3457327) (lf 17181474884) (lf 3457327) (lf 3457327)))) (node (node (node (lf 13221568645) (lf 3391869) (lf 17181376592) (lf 13221568645)) (node (lf 8486322024707295297670) (lf 15033171984) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 109964384813188) (lf 819750794793762862) (lf 109964384813188) (lf 109964384813188)) (node (lf 15638012073) (lf 891813890416492552) (lf 15638012073) (lf 15638012073))) (node (node (lf 24740957888523) (lf 1135014318951071772) (lf 24740957888523) (lf 24740957888523)) (node (lf 11745452199) (lf 1008889885857775640) (lf 11745452199) (lf 11745452199)) (node (lf 100344827885064449117683724) (lf 8265042170506912530496) (lf 100344827885064449117683724) (lf 100344827885064449117683724)) (node (lf 1135041812513980596) (lf 140749837533196) (lf 1135041812513980596) (lf 1135041812513980596))) (node (node (lf 810731505810817156) (lf 963870381587324982) (lf 810731505810817156) (lf 810731505810817156)) (node (lf 65424633159703) (lf 8265105201110486532124) (lf 65424633159703) (lf 65424633159703)) (node (lf 119311374549144) (lf 140754333843470) (lf 119311374549144) (lf 119311374549144)) (node (lf 3211529) (lf 7305658333195195957270) (lf 3211529) (lf 3211529))) (node (node (lf 1269907) (lf 864776894657298448) (lf 1269907) (lf 1269907)) (node (lf 4362575901) (lf 7084369471799921393704) (lf 4362575901) (lf 4362575901)) (node (lf 1892581) (lf 1130522266879852612) (lf 1892581) (lf 1892581)) (node (lf 3440961) (lf 127557845188696) (lf 3440961) (lf 3440961)))) (node (node (node (lf 2617434119) (lf 107212987154448) (lf 8707755023276515573828) (lf 2617434119)) (node (lf 128105521160359) (lf 711652309108768792) (lf 128105521160359) (lf 128105521160359)) (node (lf 8486466154191170060422) (lf 963865983540887598) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 13429720636300764741676) (lf 9076689871766028861448) (lf 13429720636300764741676) (lf 13429720636300764741676))) (node (node (lf 25839664226311) (lf 963859941058854942) (lf 25839664226311) (lf 25839664226311)) (node (lf 1433769) (lf 6346436651858344083484) (lf 1433769) (lf 1433769)) (node (lf 53331750363153) (lf 15033172044) (lf 53331750363153) (lf 53331750363153)) (node (lf 1112522164304265398) (lf 91268994875406) (lf 1112522164304265398) (lf 1112522164304265398))) (node (node (lf 100615985504407) (lf 109956263641155) (lf 100615985504407) (lf 100615985504407)) (node (lf 135801968320663) (lf 783713201681711134) (lf 135801968320663) (lf 135801968320663)) (node (lf 2056415) (lf 13154607172) (lf 2056415) (lf 2056415)) (node (lf 3424537) (lf 129753378816036) (lf 3424537) (lf 3424537))) (node (node (lf 10551960965571011592206) (lf 774711497837576208) (lf 10551960965571011592206) (lf 10551960965571011592206)) (node (lf 16980091037) (lf 1134999473396219944) (lf 16980091037) (lf 16980091037)) (node (lf 7315726437) (lf 1130533263338471512) (lf 7315726437) (lf 7315726437)) (node (lf 3408201) (lf 17181868148) (lf 3408201) (lf 3408201))))) (node (node (node (node (lf 1106053) (lf 3514795) (lf 1153030367264423972) (lf 1106053)) (node (lf 88255274378863047984037892) (lf 95662612267024) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 175926223028284) (lf 819749695282135084) (lf 175926223028284) (lf 175926223028284)) (node (lf 1892455) (lf 81372987424776) (lf 1892455) (lf 1892455))) (node (node (lf 79791760533807327459983364) (lf 819738699561877528) (lf 9003056051943247773766) (lf 79791760533807327459983364)) (node (lf 8633859947400709554314) (lf 7379481339386699038744) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 57729796874249) (lf 9298059832039456702516) (lf 57729796874249) (lf 57729796874249)) (node (lf 1958125) (lf 7969660049559096819724) (lf 1958125) (lf 1958125))) (node (node (lf 1204243) (lf 1134999476013858856) (lf 1204243) (lf 1204243)) (node (lf 64324987297813) (lf 6715425576528734748700) (lf 64324987297813) (lf 64324987297813)) (node (lf 135804116164807) (lf 1130512367248523272) (lf 135804116164807) (lf 135804116164807)) (node (lf 139104664527069) (lf 108861583835156) (lf 139104664527069) (lf 139104664527069))) (node (node (lf 48929945346069) (lf 14362632278) (lf 48929945346069) (lf 48929945346069)) (node (lf 833265998702641304) (lf 9298023791147809767454) (lf 833265998702641304) (lf 833265998702641304)) (node (lf 6510338079) (lf 2097307) (lf 6510338079) (lf 6510338079)) (node (lf 3162407) (lf 15839199340) (lf 3162407) (lf 3162407)))) (node (node (node (lf 1409359877) (lf 3211631) (lf 107764488208452) (lf 1409359877)) (node (lf 30239321546759) (lf 12885426192) (lf 30239321546759) (lf 30239321546759)) (node (lf 680003) (lf 1135001672419475500) (lf 680003) (lf 680003)) (node (lf 16577781959) (lf 130851011411976) (lf 16577781959) (lf 16577781959))) (node (node (lf 900812294652502148) (lf 89620667269148) (lf 9076897090125446414440) (lf 900812294652502148)) (node (lf 12684992653) (lf 9297978751853001097240) (lf 12684992653) (lf 12684992653)) (node (lf 8560262138234951729288) (lf 109963377180726) (lf 8560262138234951729288) (lf 8560262138234951729288)) (node (lf 16577880243) (lf 7231862344203410636812) (lf 16577880243) (lf 16577880243))) (node (node (lf 10182836931262867980292) (lf 107214061273134) (lf 10182836931262867980292) (lf 10182836931262867980292)) (node (lf 134702322458773) (lf 8265006121918684200988) (lf 134702322458773) (lf 134702322458773)) (node (lf 5973401625) (lf 138001058463756) (lf 5973401625) (lf 5973401625)) (node (lf 141304157438144) (lf 8707908119275567382548) (lf 141304157438144) (lf 141304157438144))) (node (node (lf 119309428007061) (lf 864774695634010128) (lf 119309428007061) (lf 119309428007061)) (node (lf 2056381) (lf 6641602578033813061672) (lf 2056381) (lf 2056381)) (node (lf 1585320401323098192) (lf 1130537658029604902) (lf 1585320401323098192) (lf 1585320401323098192)) (node (lf 3424565) (lf 129755660517446) (lf 3424565) (lf 3424565)))) (node (node (node (lf 11074183301) (lf 3506557) (lf 1108004267937939544) (lf 11074183301)) (node (lf 57727112241161) (lf 6346382606463792283672) (lf 57727112241161) (lf 57727112241161)) (node (lf 1630279) (lf 7379562416274619760686) (lf 1630279) (lf 1630279)) (node (lf 7449960491) (lf 140749837500424) (lf 7449960491) (lf 7449960491))) (node (node (lf 42334217707533) (lf 810734798842003486) (lf 42334217707533) (lf 42334217707533)) (node (lf 16040452263) (lf 138548666662936) (lf 16040452263) (lf 16040452263)) (node (lf 13624729743) (lf 1135012667535753280) (lf 13624729743) (lf 13624729743)) (node (lf 138554908639412) (lf 1044912086343876620) (lf 138554908639412) (lf 138554908639412))) (node (node (lf 17044108140563) (lf 900825483422752832) (lf 17044108140563) (lf 17044108140563)) (node (lf 11437512784544503480342) (lf 756691603917439006) (lf 11437512784544503480342) (lf 11437512784544503480342)) (node (lf 761939) (lf 1130533258775068692) (lf 761939) (lf 761939)) (node (lf 3244303) (lf 891795194960723990) (lf 3244303) (lf 3244303))) (node (node (lf 10478164998020038606868) (lf 1008892084880637968) (lf 10478164998020038606868) (lf 10478164998020038606868)) (node (lf 8389107765) (lf 8264961092519480180776) (lf 8389107765) (lf 8389107765)) (node (lf 1876131) (lf 1130537660042870852) (lf 1876131) (lf 1876131)) (node (lf 3547567) (lf 135254426697816) (lf 3547567) (lf 3547567)))) (node (node (node (lf 10134560903) (lf 109964249595920) (lf 1062957271447371844) (lf 10134560903)) (node (lf 101716168319113) (lf 9297870665461944008728) (lf 101716168319113) (lf 101716168319113)) (node (lf 57729259987013) (lf 123156980039726) (lf 57729259987013) (lf 57729259987013)) (node (lf 15906726061) (lf 1062924286098538504) (lf 15906726061) (lf 15906726061))) (node (node (lf 96217938911371) (lf 1008913529518686238) (lf 96217938911371) (lf 96217938911371)) (node (lf 1581229) (lf 92369446043676) (lf 1581229) (lf 1581229)) (node (lf 14430134419) (lf 1135030259721961548) (lf 14430134419) (lf 14430134419)) (node (lf 7986815065) (lf 9530114062) (lf 7986815065) (lf 7986815065))) (node (node (lf 118209782161559) (lf 13423370312) (lf 118209782161559) (lf 118209782161559)) (node (lf 9076626847213796245654) (lf 7084360459103108497438) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 1663131) (lf 16845946950) (lf 1663131) (lf 1663131)) (node (lf 3391773) (lf 17181212708) (lf 3391773) (lf 3391773))) (node (node (lf 855771350710796430) (lf 92364077334544) (lf 855771350710796430) (lf 855771350710796430)) (node (lf 4362592287) (lf 9298167911833444024360) (lf 4362592287) (lf 4362592287)) (node (lf 7852630117) (lf 1130533264412213352) (lf 7852630117) (lf 7852630117)) (node (lf 3211601) (lf 7305658340891777351716) (lf 3211601) (lf 3211601))))) (node (node (node (node (lf 1597573) (lf 3228003) (lf 101166210482214) (lf 1597573)) (node (lf 99517145063557) (lf 98961147199504) (lf 99517145063557) (lf 99517145063557)) (node (lf 21475369022) (lf 864785691555921964) (lf 21475369022) (lf 21475369022)) (node (lf 7986864231) (lf 7231799291609604079624) (lf 7986864231) (lf 7986864231))) (node (node (lf 79791760605869320014209028) (lf 13087473688) (lf 1153055658313941062) (lf 79791760605869320014209028)) (node (lf 11068316684945203691532) (lf 8264925054926368129048) (lf 11068316684945203691532) (lf 11068316684945203691532)) (node (lf 128106595147973) (lf 1135006070465986612) (lf 128106595147973) (lf 128106595147973)) (node (lf 17248919785) (lf 12349177868) (lf 17248919785) (lf 17248919785))) (node (node (lf 12013707411) (lf 819749701120606252) (lf 12013707411) (lf 12013707411)) (node (lf 101716973740197) (lf 7896017197248293535772) (lf 101716973740197) (lf 101716973740197)) (node (lf 135804116066455) (lf 1130533257969762312) (lf 135804116066455) (lf 135804116066455)) (node (lf 9445872513899808129212) (lf 129752305074196) (lf 9445872513899808129212) (lf 9445872513899808129212))) (node (node (lf 10330573011789929414664) (lf 15033172035) (lf 10330573011789929414664) (lf 10330573011789929414664)) (node (lf 499763) (lf 8265042151815214858270) (lf 499763) (lf 499763)) (node (lf 15101321431) (lf 891802896575283236) (lf 15101321431) (lf 15101321431)) (node (lf 3457321) (lf 2097336) (lf 3457321) (lf 3457321)))) (node (node (node (lf 2483134469) (lf 3482023) (lf 140750643200068) (lf 2483134469)) (node (lf 88859811120685952352403462) (lf 13422362640) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 1728707) (lf 9298167914032467279916) (lf 1728707) (lf 1728707)) (node (lf 1908841) (lf 828752500516749320) (lf 1908841) (lf 1908841))) (node (node (lf 11476770955) (lf 10469531676) (lf 11476770955) (lf 11476770955)) (node (lf 1433647) (lf 8265006119719660945432) (lf 1433647) (lf 1433647)) (node (lf 1925323) (lf 1008906378532192310) (lf 1925323) (lf 1925323)) (node (lf 7852679221) (lf 8707601870102859120652) (lf 7852679221) (lf 7852679221))) (node (node (lf 99516339626131) (lf 98966985867316) (lf 99516339626131) (lf 99516339626131)) (node (lf 9002839869819446395028) (lf 8265042150715703230492) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 5973286937) (lf 1130533258238197772) (lf 5973286937) (lf 5973286937)) (node (lf 3219847) (lf 90170020102166) (lf 3219847) (lf 3219847))) (node (node (lf 972878684850667668) (lf 1008889885857349648) (lf 972878684850667668) (lf 972878684850667668)) (node (lf 1466539) (lf 8264925063722461151272) (lf 1466539) (lf 1466539)) (node (lf 123709958095064) (lf 16845832272) (lf 123709958095064) (lf 123709958095064)) (node (lf 3359035) (lf 17181491270) (lf 3359035) (lf 3359035)))) (node (node (node (lf 1105927) (lf 3408255) (lf 1099008063799459948) (lf 1105927)) (node (lf 1333122667058085896) (lf 702645109854011416) (lf 1333122667058085896) (lf 1333122667058085896)) (node (lf 98531217821732469624815622) (lf 8265006131814288850990) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 1941613) (lf 8560172030501967134728) (lf 1941613) (lf 1941613))) (node (node (lf 774704907278172292) (lf 900827138461597726) (lf 774704907278172292) (lf 774704907278172292)) (node (lf 131403384971431) (lf 6198817663272125448220) (lf 131403384971431) (lf 131403384971431)) (node (lf 122059348295822) (lf 8265105220901695832128) (lf 122059348295822) (lf 122059348295822)) (node (lf 974903) (lf 8707836057283482812428) (lf 974903) (lf 974903))) (node (node (lf 47832447000599) (lf 107215269232704) (lf 47832447000599) (lf 47832447000599)) (node (lf 135802102669491) (lf 6641602572536254922782) (lf 135802102669491) (lf 135802102669491)) (node (lf 12765570287955020955674) (lf 11007123492) (lf 12765570287955020955674) (lf 12765570287955020955674)) (node (lf 3457297) (lf 1153055655092715542) (lf 3457297) (lf 3457297))) (node (node (lf 121506572181645) (lf 783713199668314128) (lf 121506572181645) (lf 121506572181645)) (node (lf 12953559221) (lf 9298023796645367906344) (lf 12953559221) (lf 12953559221)) (node (lf 1892515) (lf 1130533262130511942) (lf 1892515) (lf 1892515)) (node (lf 3293509) (lf 17181769832) (lf 3293509) (lf 3293509)))) (node (node (node (lf 11208351879) (lf 548880) (lf 8707836088069808390212) (lf 11208351879)) (node (lf 15637881001) (lf 8264898033328603856920) (lf 15637881001) (lf 15637881001)) (node (lf 44535120453641) (lf 9298167915131978907694) (lf 44535120453641) (lf 44535120453641)) (node (lf 139104127590573) (lf 8707836055084459556872) (lf 139104127590573) (lf 139104127590573))) (node (node (lf 10671480967) (lf 878296496611885096) (lf 10671480967) (lf 10671480967)) (node (lf 3691421747) (lf 7084324429206577840156) (lf 3691421747) (lf 3691421747)) (node (lf 48934106488855) (lf 9298167937122211463254) (lf 48934106488855) (lf 48934106488855)) (node (lf 206716105719896) (lf 130851414065166) (lf 206716105719896) (lf 206716105719896))) (node (node (lf 100615985488007) (lf 622627) (lf 100615985488007) (lf 100615985488007)) (node (lf 101717107974313) (lf 9297969747952281223198) (lf 101717107974313) (lf 101717107974313)) (node (lf 8389402717) (lf 14496784472) (lf 8389402717) (lf 8389402717)) (node (lf 3522845) (lf 118758396592166) (lf 3522845) (lf 3522845))) (node (node (lf 8191210140077751713934) (lf 783720896249823248) (lf 8191210140077751713934) (lf 8191210140077751713934)) (node (lf 516151) (lf 7895990184446622285868) (lf 516151) (lf 516151)) (node (lf 7852564517) (lf 1130537662727225452) (lf 7852564517) (lf 7852564517)) (node (lf 3490135) (lf 891813892295540772) (lf 3490135) (lf 3490135))))) (node (node (node (node (lf 1597575) (lf 3228009) (lf 882796791798988838) (lf 1597575)) (node (lf 6641602578041397330052) (lf 864791188308672528) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 12953559225) (lf 9298023798844391161900) (lf 12953559225) (lf 12953559225)) (node (lf 7986798631) (lf 91268592222216) (lf 7986798631) (lf 7986798631))) (node (node (lf 110511187370117) (lf 734173611149213724) (lf 1062977062656868432) (lf 110511187370117)) (node (lf 11068532865973856010252) (lf 98966247473176) (lf 11068532865973856010252) (lf 11068532865973856010252)) (node (lf 128106595147913) (lf 8265105214304626065460) (lf 128106595147913) (lf 128106595147913)) (node (lf 140753462198504) (lf 118756651761676) (lf 140753462198504) (lf 140753462198504))) (node (node (lf 7748434236364146507923) (lf 11544059948) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 134702322573461) (lf 819740899189112860) (lf 134702322573461) (lf 134702322573461)) (node (lf 9076770979996205891734) (lf 140754333794312) (lf 9076770979996205891734) (lf 9076770979996205891734)) (node (lf 210014640652350) (lf 17181081620) (lf 210014640652350) (lf 210014640652350))) (node (node (lf 84122774184073) (lf 16913031292) (lf 84122774184073) (lf 84122774184073)) (node (lf 516139) (lf 1008893184392658974) (lf 516139) (lf 516139)) (node (lf 14967038111) (lf 1130534359360454692) (lf 14967038111) (lf 14967038111)) (node (lf 3457325) (lf 127556503011396) (lf 3457325) (lf 3457325)))) (node (node (node (lf 4630814725) (lf 3539321) (lf 118759604551760) (lf 4630814725)) (node (lf 6715398561535624495238) (lf 622608) (lf 6715398561535624495238) (lf 6715398561535624495238)) (node (lf 11953940559313576148996) (lf 98967723868206) (lf 11953940559313576148996) (lf 11953940559313576148996)) (node (lf 13282128667113555558440) (lf 7305658325498614562824) (lf 13282128667113555558440) (lf 13282128667113555558440))) (node (node (lf 7453250302387237781643) (lf 1008895937198424092) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 11142112669538808283150) (lf 7896107267041817853976) (lf 11142112669538808283150) (lf 11142112669538808283150)) (node (lf 59928820162573) (lf 8265105215404137693238) (lf 59928820162573) (lf 59928820162573)) (node (lf 68727329300533) (lf 8707610877302113878028) (lf 68727329300533) (lf 68727329300533))) (node (node (lf 99516339626117) (lf 1008905283517022260) (lf 99516339626117) (lf 99516339626117)) (node (lf 30239992635415) (lf 1008892084881031196) (lf 30239992635415) (lf 30239992635415)) (node (lf 119311441666201) (lf 138001058480142) (lf 119311441666201) (lf 119311441666201)) (node (lf 3449251) (lf 118757322850326) (lf 3449251) (lf 3449251))) (node (node (lf 237595) (lf 774704900767711248) (lf 237595) (lf 237595)) (node (lf 9224227824150015983770) (lf 98967321215016) (lf 9224227824150015983770) (lf 9224227824150015983770)) (node (lf 140752589652184) (lf 138005085356148) (lf 140752589652184) (lf 140752589652184)) (node (lf 3506491) (lf 15972810832) (lf 3506491) (lf 3506491)))) (node (node (node (lf 4764803079) (lf 3539327) (lf 140753998643318) (lf 4764803079)) (node (lf 12416524455) (lf 9297861658262689251352) (lf 12416524455) (lf 12416524455)) (node (lf 13490512007) (lf 7896107279136445759534) (lf 13490512007) (lf 13490512007)) (node (lf 59930162339885) (lf 891787498379329544) (lf 59930162339885) (lf 59930162339885))) (node (node (lf 774704907278172292) (lf 10603487262) (lf 774704907278172292) (lf 774704907278172292)) (node (lf 11745468585) (lf 86871887822876) (lf 11745468585) (lf 11745468585)) (node (lf 1071978770662473870) (lf 1135017065582264392) (lf 1071978770662473870) (lf 1071978770662473870)) (node (lf 135805189939383) (lf 1153055654421626892) (lf 135805189939383) (lf 135805189939383))) (node (node (lf 87421443301523) (lf 963875879145463872) (lf 87421443301523) (lf 87421443301523)) (node (lf 101717107859607) (lf 7895981169550786134046) (lf 101717107859607) (lf 101717107859607)) (node (lf 2056413) (lf 1507355) (lf 2056413) (lf 2056413)) (node (lf 3277077) (lf 108862657576996) (lf 3277077) (lf 3277077))) (node (node (lf 990895282651873420) (lf 900806791724777488) (lf 990895282651873420) (lf 990895282651873420)) (node (lf 12685058205) (lf 8265042157312772997160) (lf 12685058205) (lf 12685058205)) (node (lf 1990851) (lf 138004547862608) (lf 1990851) (lf 1990851)) (node (lf 3227975) (lf 134156391448686) (lf 3227975) (lf 3227975)))) (node (node (node (lf 13356032135) (lf 138551552344080) (lf 1153049061109858372) (lf 13356032135)) (node (lf 1400875) (lf 6715389545532692463640) (lf 1400875) (lf 1400875)) (node (lf 48933703852101) (lf 864790089602433076) (lf 48933703852101) (lf 48933703852101)) (node (lf 7449927727) (lf 9003056017858387312648) (lf 7449927727) (lf 7449927727))) (node (node (lf 9346855575561) (lf 864783498371137576) (lf 9346855575561) (lf 9346855575561)) (node (lf 12148170899) (lf 8264916049926136627228) (lf 12148170899) (lf 12148170899)) (node (lf 103366625961301253300994070) (lf 1130485978969063432) (lf 103366625961301253300994070) (lf 103366625961301253300994070)) (node (lf 2056427) (lf 9002758783581515202574) (lf 2056427) (lf 2056427))) (node (node (lf 6715326495144419672198) (lf 117653516156963) (lf 6715326495144419672198) (lf 6715326495144419672198)) (node (lf 101717107875993) (lf 100066161770526) (lf 101717107875993) (lf 101717107875993)) (node (lf 8389369885) (lf 16846258284) (lf 8389369885) (lf 8389369885)) (node (lf 3473695) (lf 134151559610406) (lf 3473695) (lf 3473695))) (node (node (lf 417827) (lf 900814488306286608) (lf 417827) (lf 417827)) (node (lf 12953575607) (lf 7379508371979579588652) (lf 12953575607) (lf 12953575607)) (node (lf 15638241477) (lf 6051162634893771505672) (lf 15638241477) (lf 15638241477)) (node (lf 3440987) (lf 7305793448880598712356) (lf 3440987) (lf 3440987)))))) (node (node (node (node (node (lf 155653) (lf 3440993) (lf 8560181053094384680996) (lf 155653)) (node (lf 1351717) (lf 810743593928343568) (lf 1351717) (lf 1351717)) (node (lf 12819226783) (lf 9297969755648862617644) (lf 12819226783) (lf 12819226783)) (node (lf 16443547845) (lf 8707493781512778776584) (lf 16443547845) (lf 16443547845))) (node (node (lf 40133852274697) (lf 783709902542848024) (lf 140750776565830) (lf 40133852274697)) (node (lf 11745452171) (lf 8264916047727113371672) (lf 11745452171) (lf 11745452171)) (node (lf 57729259970569) (lf 900818886621462580) (lf 57729259970569) (lf 57729259970569)) (node (lf 16040943791) (lf 639588118269378572) (lf 16040943791) (lf 16040943791))) (node (node (lf 1225023080250851340) (lf 11274838056) (lf 1225023080250851340) (lf 1225023080250851340)) (node (lf 1482805) (lf 7895990175650529263644) (lf 1482805) (lf 1482805)) (node (lf 135804250415303) (lf 101165472743432) (lf 135804250415303) (lf 135804250415303)) (node (lf 141304224719085) (lf 91269397528596) (lf 141304224719085) (lf 141304224719085))) (node (node (lf 7896026205551422750854) (lf 138549404860492) (lf 7896026205551422750854) (lf 7896026205551422750854)) (node (lf 7084382990303170461848) (lf 105563719991326) (lf 7084382990303170461848) (lf 7084382990303170461848)) (node (lf 1826911) (lf 16510050422) (lf 1826911) (lf 1826911)) (node (lf 3227941) (lf 1507408) (lf 3227941) (lf 3227941)))) (node (node (node (lf 7158066364012550996100) (lf 3244397) (lf 1153055656166457382) (lf 7158066364012550996100)) (node (lf 1368103) (lf 1135007169977434128) (lf 1368103) (lf 1368103)) (node (lf 565315) (lf 11543347244) (lf 565315) (lf 565315)) (node (lf 16577847527) (lf 118756383326216) (lf 16577847527) (lf 16577847527))) (node (node (lf 900812293645844612) (lf 783715955829489692) (lf 1153049062452035672) (lf 900812293645844612)) (node (lf 12684992677) (lf 100065759117336) (lf 12684992677) (lf 12684992677)) (node (lf 1044953874296258756) (lf 8265006136212335362102) (lf 1044953874296258756) (lf 1044953874296258756)) (node (lf 16443662547) (lf 135249326424076) (lf 16443662547) (lf 16443662547))) (node (node (lf 83417800140907063963435012) (lf 819750800632234030) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (node (lf 134702591025317) (lf 864776895462899740) (lf 134702591025317) (lf 134702591025317)) (node (lf 53332287348761) (lf 10403020812) (lf 53332287348761) (lf 53332287348761)) (node (lf 17249050817) (lf 891813891221798932) (lf 17249050817) (lf 17249050817))) (node (node (lf 119309428007063) (lf 774702701744422928) (lf 119309428007063) (lf 119309428007063)) (node (lf 1548467) (lf 8265105202209998159902) (lf 1548467) (lf 1548467)) (node (lf 1585320401457348696) (lf 1130531060959739942) (lf 1585320401457348696) (lf 1585320401457348696)) (node (lf 3506479) (lf 13288210502) (lf 3506479) (lf 3506479)))) (node (node (node (lf 10000375941) (lf 3416479) (lf 1044953873154637912) (lf 10000375941)) (node (lf 1384489) (lf 16912449552) (lf 1384489) (lf 1384489)) (node (lf 1026930679425286276) (lf 100067235512366) (lf 1026930679425286276) (lf 1026930679425286276)) (node (lf 1049465172316979368) (lf 101164197216264) (lf 1049465172316979368) (lf 1049465172316979368))) (node (node (lf 15944059559941) (lf 756694358199435294) (lf 15944059559941) (lf 15944059559941)) (node (lf 11745452175) (lf 1134990677303197720) (lf 11745452175) (lf 11745452175)) (node (lf 100344827939109294114947084) (lf 12885524544) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 138554908754100) (lf 7969876222341210996748) (lf 138554908754100) (lf 138554908754100))) (node (node (lf 810733704834072708) (lf 1008906378532012067) (lf 810733704834072708) (lf 810733704834072708)) (node (lf 11437512784544503578662) (lf 9298167905236374257692) (lf 11437512784544503578662) (lf 11437512784544503578662)) (node (lf 1008925627905540248) (lf 9932333076) (lf 1008925627905540248) (lf 1008925627905540248)) (node (lf 3293449) (lf 972878684648833046) (lf 3293449) (lf 3293449))) (node (node (lf 1269899) (lf 900805692213133328) (lf 1269899) (lf 1269899)) (node (lf 8389140541) (lf 7379517376979811090472) (lf 8389140541) (lf 8389140541)) (node (lf 1925349) (lf 1130531062973005892) (lf 1925349) (lf 1925349)) (node (lf 3473729) (lf 129756868477016) (lf 3473729) (lf 3473729)))) (node (node (node (lf 4764917767) (lf 107213658325008) (lf 9076689904751377694788) (lf 4764917767)) (node (lf 12416524453) (lf 86871619387416) (lf 12416524453) (lf 12416524453)) (node (lf 1646665) (lf 1008901980485681198) (lf 1646665) (lf 1646665)) (node (lf 13429788191944845393964) (lf 1153030365385375752) (lf 13429788191944845393964) (lf 13429788191944845393964))) (node (node (lf 25840603766799) (lf 963857187447791646) (lf 25840603766799) (lf 25840603766799)) (node (lf 1581231) (lf 6641584557038233780252) (lf 1581231) (lf 1581231)) (node (lf 1513262256791060552) (lf 16912449612) (lf 1513262256791060552) (lf 1513262256791060552)) (node (lf 135805122822326) (lf 12349194254) (lf 135805122822326) (lf 135805122822326))) (node (node (lf 118208171548823) (lf 109964249628744) (lf 118208171548823) (lf 118208171548823)) (node (lf 7010591510958326464662) (lf 95668115193886) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 1826971) (lf 16845930564) (lf 1826971) (lf 1826971)) (node (lf 3473689) (lf 130852890460196) (lf 3473689) (lf 3473689))) (node (node (lf 10551960982613777399830) (lf 819747494782369808) (lf 10551960982613777399830) (lf 10551960982613777399830)) (node (lf 1564735) (lf 123156577386536) (lf 1564735) (lf 1564735)) (node (lf 7852597349) (lf 1130537661385048152) (lf 7852597349) (lf 7852597349)) (node (lf 3391821) (lf 17181884534) (lf 3391821) (lf 3391821))))) (node (node (node (node (lf 1138821) (lf 3539297) (lf 8560262117887677497380) (lf 1138821)) (node (lf 88255274414891845003001860) (lf 11677319184) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 175926223028284) (lf 100067101294636) (lf 175926223028284) (lf 175926223028284)) (node (lf 7449944167) (lf 828743704423596040) (lf 7449944167) (lf 7449944167))) (node (node (lf 79791760605864921497911300) (lf 900803493190197272) (lf 9076843028238220197958) (lf 79791760605864921497911300)) (node (lf 1417261) (lf 783709903146827800) (lf 1417261) (lf 1417261)) (node (lf 57730333745161) (lf 12080218164) (lf 57730333745161) (lf 57730333745161)) (node (lf 17248936169) (lf 82472767504396) (lf 17248936169) (lf 17248936169))) (node (node (lf 1543675923) (lf 1135014319756378152) (lf 1543675923) (lf 1543675923)) (node (lf 11363464594523139899412) (lf 7379508363183486566428) (lf 11363464594523139899412) (lf 11363464594523139899412)) (node (lf 118211661586583) (lf 137997836746760) (lf 118211661586583) (lf 118211661586583)) (node (lf 9445872513900345131228) (lf 9932767252) (lf 9445872513900345131228) (lf 9445872513900345131228))) (node (node (lf 48929945346057) (lf 14362001475) (lf 48929945346057) (lf 48929945346057)) (node (lf 864792845495894168) (lf 900806791993557022) (lf 864792845495894168) (lf 864792845495894168)) (node (lf 778327) (lf 2097403) (lf 778327) (lf 778327)) (node (lf 3211559) (lf 15973417070) (lf 3211559) (lf 3211559)))) (node (node (node (lf 2483101701) (lf 3244399) (lf 972885284000301124) (lf 2483101701)) (node (lf 88859811120685952419553314) (lf 1008911876090232848) (lf 88859811120685952419553314) (lf 88859811120685952419553314)) (node (lf 1614019) (lf 123156845821996) (lf 1614019) (lf 1614019)) (node (lf 16577781927) (lf 134149546344456) (lf 16577781927) (lf 16577781927))) (node (node (lf 1138699) (lf 85767007789084) (lf 1153055660595642472) (lf 1138699)) (node (lf 15906218125) (lf 7379562404179991855128) (lf 15906218125) (lf 15906218125)) (node (lf 1044953874296258696) (lf 8265042165009354391606) (lf 1044953874296258696) (lf 1044953874296258696)) (node (lf 9224480056519836713138) (lf 7305649320498383061004) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 10182836931263069331460) (lf 1008901984982138926) (lf 10182836931263069331460) (lf 10182836931263069331460)) (node (lf 6936804533563976614036) (lf 9298023790048298139676) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 6510288969) (lf 1130511268005314572) (lf 6510288969) (lf 6510288969)) (node (lf 3162371) (lf 1153049057888632852) (lf 3162371) (lf 3162371))) (node (node (lf 119309428007049) (lf 900803493189845008) (lf 119309428007049) (lf 119309428007049)) (node (lf 1564851) (lf 774711499985092648) (lf 1564851) (lf 1564851)) (node (lf 141302345490649) (lf 1130538757541249062) (lf 141302345490649) (lf 141302345490649)) (node (lf 3359031) (lf 130855172161606) (lf 3359031) (lf 3359031)))) (node (node (node (lf 13221666949) (lf 3539325) (lf 1099005864776204392) (lf 13221666949)) (node (lf 57727112224777) (lf 6420169582758764707864) (lf 57727112224777) (lf 57727112224777)) (node (lf 12027736550504451858498) (lf 864786791067549742) (lf 12027736550504451858498) (lf 12027736550504451858498)) (node (lf 16040960235) (lf 7305793433487435923464) (lf 16040960235) (lf 16040960235))) (node (node (lf 42334217805837) (lf 819744752982736926) (lf 42334217805837) (lf 42334217805837)) (node (lf 12819226767) (lf 8265105198911463276568) (lf 12819226767) (lf 12819226767)) (node (lf 14966907023) (lf 117660629778496) (lf 14966907023) (lf 14966907023)) (node (lf 2023543) (lf 1062926485121794060) (lf 2023543) (lf 2023543))) (node (node (lf 47830433718291) (lf 900827140743299136) (lf 47830433718291) (lf 47830433718291)) (node (lf 93696104730988573316399126) (lf 92369580261406) (lf 93696104730988573316399126) (lf 93696104730988573316399126)) (node (lf 761931) (lf 10403102742) (lf 761931) (lf 761931)) (node (lf 3375377) (lf 140747555340310) (lf 3375377) (lf 3375377))) (node (node (lf 10478164998020038606860) (lf 1134992876326060048) (lf 10478164998020038606860) (lf 10478164998020038606860)) (node (lf 4094009373) (lf 864783492532666408) (lf 4094009373) (lf 4094009373)) (node (lf 1925351) (lf 1130538759554515012) (lf 1925351) (lf 1925351)) (node (lf 3178821) (lf 17181638744) (lf 3178821) (lf 3178821)))) (node (node (node (lf 11208302727) (lf 10939367440) (lf 1107993268392165444) (lf 11208302727)) (node (lf 128105521160357) (lf 7084306412609045069848) (lf 128105521160357) (lf 128105521160357)) (node (lf 40136939708425) (lf 138550143057966) (lf 40136939708425) (lf 40136939708425)) (node (lf 16980484325) (lf 1107960283043332104) (lf 16980484325) (lf 16980484325))) (node (node (lf 10671480971) (lf 1134996726899245086) (lf 10671480971) (lf 10671480971)) (node (lf 1581225) (lf 8264898035527627112476) (lf 1581225) (lf 1581225)) (node (lf 1089988771729391762) (lf 123159664394326) (lf 1089988771729391762) (lf 1089988771729391762)) (node (lf 7852597337) (lf 118756785979406) (lf 7852597337) (lf 7852597337))) (node (node (lf 100615985488019) (lf 963880284506996808) (lf 100615985488019) (lf 100615985488019)) (node (lf 9076653869361651826838) (lf 7379508364282998194206) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 9224371956932425629850) (lf 1269840) (lf 9224371956932425629850) (lf 9224371956932425629850)) (node (lf 3440925) (lf 12349390886) (lf 3440925) (lf 3440925))) (node (node (lf 999886538786652302) (lf 11274616848) (lf 999886538786652302) (lf 999886538786652302)) (node (lf 532543) (lf 7084333445201925619756) (lf 532543) (lf 532543)) (node (lf 7315693637) (lf 1130537662458789992) (lf 7315693637) (lf 7315693637)) (node (lf 3244369) (lf 7969741127546529169444) (lf 3244369) (lf 3244369))))) (node (node (node (node (lf 1138823) (lf 3309923) (lf 972878685722574886) (lf 1138823)) (node (lf 99517413499013) (lf 12080021520) (lf 99517413499013) (lf 99517413499013)) (node (lf 21475369020) (lf 105564659515436) (lf 21475369020) (lf 21475369020)) (node (lf 7449927751) (lf 7305586267904576503816) (lf 7449927751) (lf 7449927751))) (node (node (lf 92919001325703) (lf 963853888912646168) (lf 1044953867785797712) (lf 92919001325703)) (node (lf 11068532865973856059428) (lf 9297942723055982067736) (lf 11068532865973856059428) (lf 11068532865973856059428)) (node (lf 110514274869385) (lf 117659824472116) (lf 110514274869385) (lf 110514274869385)) (node (lf 1941737) (lf 107761535320076) (lf 1941737) (lf 1941737))) (node (node (lf 14161191059) (lf 864785697394393132) (lf 14161191059) (lf 14161191059)) (node (lf 101716973740181) (lf 8264952078723155656732) (lf 101716973740181) (lf 101716973740181)) (node (lf 9076798002144061571270) (lf 1130534357481406472) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 9335178535360133824700) (lf 130851816718356) (lf 9335178535360133824700) (lf 9335178535360133824700))) (node (node (lf 1261056275853262868) (lf 15033983072) (lf 1261056275853262868) (lf 1261056275853262868)) (node (lf 499755) (lf 9298059819944828796958) (lf 499755) (lf 499755)) (node (lf 1843423) (lf 1130512369127571492) (lf 1843423) (lf 1843423)) (node (lf 3375405) (lf 108864805060676) (lf 3375405) (lf 3375405)))) (node (node (node (lf 4630618117) (lf 3252619) (lf 108863999836230) (lf 4630618117)) (node (lf 100617059377319) (lf 963880277192015888) (lf 100617059377319) (lf 100617059377319)) (node (lf 1613893) (lf 7084360467899201519662) (lf 1613893) (lf 1613893)) (node (lf 7047274537) (lf 7969732104954111623176) (lf 7047274537) (lf 7047274537))) (node (node (lf 13624254603) (lf 13087506460) (lf 13624254603) (lf 13624254603)) (node (lf 61026049810471) (lf 9298023787849274884120) (lf 61026049810471) (lf 61026049810471)) (node (lf 1663115) (lf 1135007169977614390) (lf 1663115) (lf 1663115)) (node (lf 68727329415221) (lf 7231871351402665394188) (lf 68727329415221) (lf 68727329415221))) (node (node (lf 86321931657349) (lf 12080930868) (lf 86321931657349) (lf 86321931657349)) (node (lf 9002857884217955877012) (lf 9298059818845317169180) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 12691792317210438467608) (lf 1130538755796418572) (lf 12691792317210438467608) (lf 12691792317210438467608)) (node (lf 3260675) (lf 12349259798) (lf 3260675) (lf 3260675))) (node (node (lf 7969822186296669536392) (lf 1134990677302771728) (lf 7969822186296669536392) (lf 7969822186296669536392)) (node (lf 2056371) (lf 7084360464600666636328) (lf 2056371) (lf 2056371)) (node (lf 1153045214564942040) (lf 127555698122856) (lf 1153045214564942040) (lf 1153045214564942040)) (node (lf 3391803) (lf 14496235600) (lf 3391803) (lf 3391803)))) (node (node (node (lf 1006706695) (lf 3441023) (lf 1099009163311087726) (lf 1006706695)) (node (lf 1333122667058069512) (lf 85772107743256) (lf 1333122667058069512) (lf 1333122667058069512)) (node (lf 12027736550504384708614) (lf 9298023799943902789678) (lf 12027736550504384708614) (lf 12027736550504384708614)) (node (lf 68726792478797) (lf 8707745983091911983112) (lf 68726792478797) (lf 68726792478797))) (node (node (lf 85771370446980) (lf 89620801486878) (lf 85771370446980) (lf 85771370446980)) (node (lf 131404458746023) (lf 6346391615862070296604) (lf 131404458746023) (lf 131404458746023)) (node (lf 130855441318030) (lf 9298167925027583557696) (lf 130855441318030) (lf 130855441318030)) (node (lf 7986667575) (lf 1153040261258608652) (lf 7986667575) (lf 7986667575))) (node (node (lf 47832447049751) (lf 12886237248) (lf 47832447049751) (lf 47832447049751)) (node (lf 105015777091751) (lf 7084324430306089467934) (lf 105015777091751) (lf 105015777091751)) (node (lf 1827037) (lf 16845668388) (lf 1827037) (lf 1827037)) (node (lf 3490065) (lf 91270471270436) (lf 3490065) (lf 3490065))) (node (node (lf 846763051944411276) (lf 810734797835190288) (lf 846763051944411276) (lf 846763051944411276)) (node (lf 12953559197) (lf 900812289551695912) (lf 12953559197) (lf 12953559197)) (node (lf 1990891) (lf 1130534361642156102) (lf 1990891) (lf 1990891)) (node (lf 3342661) (lf 134156257230956) (lf 3342661) (lf 3342661)))) (node (node (node (lf 13355835527) (lf 1597456) (lf 1153040265016705092) (lf 13355835527)) (node (lf 15637749897) (lf 9297915701458217795608) (lf 15637749897) (lf 15637749897)) (node (lf 57730333745223) (lf 100067638165556) (lf 57730333745223) (lf 57730333745223)) (node (lf 1135037413930598572) (lf 9076770936559321677832) (lf 1135037413930598572) (lf 1135037413930598572))) (node (node (lf 11745222791) (lf 783718705078321192) (lf 11745222791) (lf 11745222791)) (node (lf 3691405331) (lf 774704902915325980) (lf 3691405331) (lf 3691405331)) (node (lf 65426915254295) (lf 137997836312584) (lf 65426915254295) (lf 65426915254295)) (node (lf 206715971502168) (lf 135249460641806) (lf 206715971502168) (lf 206715971502168))) (node (node (lf 118208171532423) (lf 1335372) (lf 118208171532423) (lf 118208171532423)) (node (lf 101717107974297) (lf 7084369466302363254814) (lf 101717107974297) (lf 101717107974297)) (node (lf 6510321693) (lf 15570526312) (lf 6510321693) (lf 6510321693)) (node (lf 3359007) (lf 127554489745446) (lf 3359007) (lf 3359007))) (node (node (lf 303139) (lf 810742494416699408) (lf 303139) (lf 303139)) (node (lf 4228243487) (lf 8264925065921484406828) (lf 4228243487) (lf 4228243487)) (node (lf 6778560549) (lf 1130538762775740532) (lf 6778560549) (lf 6778560549)) (node (lf 3211609) (lf 972878685588357156) (lf 3211609) (lf 3211609))))) (node (node (node (node (lf 1204363) (lf 3309929) (lf 8707745999584586399782) (lf 1204363)) (node (lf 8412526040113757855906) (lf 900819985864507408) (lf 8412526040113757855906) (lf 8412526040113757855906)) (node (lf 141300197728441) (lf 900814488574951468) (lf 141300197728441) (lf 141300197728441)) (node (lf 6912794663) (lf 12349145096) (lf 6912794663) (lf 6912794663))) (node (node (lf 110512261111941) (lf 756694358065217564) (lf 1099005860212703312) (lf 110512261111941)) (node (lf 11611234469) (lf 8264952076524132401176) (lf 11611234469) (lf 11611234469)) (node (lf 128107668906181) (lf 9298167918430513791028) (lf 128107668906181) (lf 128107668906181)) (node (lf 1990771) (lf 127552744914956) (lf 1990771) (lf 1990771))) (node (node (lf 1220629) (lf 11543273516) (lf 1220629) (lf 1220629)) (node (lf 103916265447589) (lf 100066027552796) (lf 103916265447589) (lf 103916265447589)) (node (lf 9076798002144061472918) (lf 1130481581190922252) (lf 9076798002144061472918) (lf 9076798002144061472918)) (node (lf 210014640521278) (lf 7231862348601457147924) (lf 210014640521278) (lf 210014640521278))) (node (node (lf 101715094462613) (lf 1135024764781297750) (lf 101715094462613) (lf 101715094462613)) (node (lf 516123) (lf 1134993975838081054) (lf 516123) (lf 516123)) (node (lf 1826975) (lf 1130538757407031332) (lf 1826975) (lf 1826975)) (node (lf 3506477) (lf 129755526299716) (lf 3506477) (lf 3506477)))) (node (node (node (lf 9463472261) (lf 3187075) (lf 127555697705040) (lf 9463472261)) (node (lf 8486322024707362447522) (lf 123151745384464) (lf 8486322024707362447522) (lf 8486322024707362447522)) (node (lf 11953940561512599404548) (lf 7896017207143898185774) (lf 11953940561512599404548) (lf 11953940561512599404548)) (node (lf 15638257865) (lf 7969741112153366380552) (lf 15638257865) (lf 15638257865))) (node (node (lf 1155085) (lf 1008892084880957468) (lf 1155085) (lf 1155085)) (node (lf 11142328850567594852390) (lf 9298059816646293913624) (lf 11142328850567594852390) (lf 11142328850567594852390)) (node (lf 59929625468997) (lf 9298167919530025418806) (lf 59929625468997) (lf 59929625468997)) (node (lf 139104664576181) (lf 101164465651724) (lf 139104664576181) (lf 139104664576181))) (node (node (lf 6641530511650192507012) (lf 100066497495094) (lf 6641530511650192507012) (lf 6641530511650192507012)) (node (lf 65424633258023) (lf 117658213859356) (lf 65424633258023) (lf 65424633258023)) (node (lf 123709622395033) (lf 1130511268139532302) (lf 123709622395033) (lf 123709622395033)) (node (lf 3514795) (lf 129752439291926) (lf 3514795) (lf 3514795))) (node (node (lf 253979) (lf 783712100156669968) (lf 253979) (lf 253979)) (node (lf 1548349) (lf 7896017203845363302440) (lf 1548349) (lf 1548349)) (node (lf 843877) (lf 17181925560) (lf 843877) (lf 843877)) (node (lf 3350935) (lf 16375513168) (lf 3350935) (lf 3350935)))) (node (node (node (lf 1543626759) (lf 107212584452112) (lf 891820483728162884) (lf 1543626759)) (node (lf 11342766217) (lf 6346391613663047041048) (lf 11342766217) (lf 11342766217)) (node (lf 118210990497927) (lf 8265042160611307880494) (lf 118210990497927) (lf 118210990497927)) (node (lf 68726792233005) (lf 7969885227341442498568) (lf 68726792233005) (lf 68726792233005))) (node (node (lf 94568470126724) (lf 10940039198) (lf 94568470126724) (lf 94568470126724)) (node (lf 12953444525) (lf 7895918118056491204636) (lf 12953444525) (lf 12953444525)) (node (lf 53331750395977) (lf 123158724870216) (lf 53331750395977) (lf 53331750395977)) (node (lf 135805928259798) (lf 82472901722126) (lf 135805928259798) (lf 135805928259798))) (node (node (lf 100615582834835) (lf 1008911880586788928) (lf 100615582834835) (lf 100615582834835)) (node (lf 135802102669479) (lf 8264916051025648255006) (lf 135802102669479) (lf 135802102669479)) (node (lf 1810587) (lf 1507483) (lf 1810587) (lf 1810587)) (node (lf 3162391) (lf 11006509092) (lf 3162391) (lf 3162391))) (node (node (lf 8117414155484147122316) (lf 86866519113744) (lf 8117414155484147122316) (lf 8117414155484147122316)) (node (lf 16980091061) (lf 11274911784) (lf 16980091061) (lf 16980091061)) (node (lf 1990819) (lf 138005084799056) (lf 1990819) (lf 1990819)) (node (lf 3260743) (lf 135255903092846) (lf 3260743) (lf 3260743)))) (node (node (node (lf 1122313) (lf 711652308504789016) (lf 972886377069412422) (lf 1122313)) (node (lf 3154485291) (lf 7084324427007554584600) (lf 3154485291) (lf 3154485291)) (node (lf 57729796874309) (lf 105565196386356) (lf 57729796874309) (lf 57729796874309)) (node (lf 1648378493627318318) (lf 9076842994153359736840) (lf 1648378493627318318) (lf 1648378493627318318))) (node (node (lf 44531361898509) (lf 900812295390167080) (lf 44531361898509) (lf 44531361898509)) (node (lf 16308936883) (lf 9297933718055750565916) (lf 16308936883) (lf 16308936883)) (node (lf 103367511432038389123694614) (lf 10402988040) (lf 103367511432038389123694614) (lf 103367511432038389123694614)) (node (lf 2072701) (lf 101164599869454) (lf 2072701) (lf 2072701))) (node (node (lf 7895918115861830975622) (lf 117658683621452) (lf 7895918115861830975622) (lf 7895918115861830975622)) (node (lf 106115288703145) (lf 7896026205547059920926) (lf 106115288703145) (lf 106115288703145)) (node (lf 16980386013) (lf 15973179502) (lf 16980386013) (lf 16980386013)) (node (lf 3490079) (lf 135251071254566) (lf 3490079) (lf 3490079))) (node (node (lf 1351843) (lf 94563100622864) (lf 1351843) (lf 1351843)) (node (lf 12953575599) (lf 810742496027377708) (lf 12953575599) (lf 12953575599)) (node (lf 15638241445) (lf 828739306377019400) (lf 15638241445) (lf 15638241445)) (node (lf 3539291) (lf 7969876235535350530084) (lf 3539291) (lf 3539291)))))) (node (node (node (node (node (lf 548871) (lf 3473761) (lf 9002902910864219226148) (lf 548871)) (node (lf 29140078370853) (lf 864786790262095888) (lf 29140078370853) (lf 29140078370853)) (node (lf 864796144030826654) (lf 7084369473998944649260) (lf 864796144030826654) (lf 864796144030826654)) (node (lf 16443547813) (lf 78074452492296) (lf 16443547813) (lf 16443547813))) (node (node (lf 40134926016521) (lf 810737553325326360) (lf 8560262136579375169606) (lf 40134926016521)) (node (lf 15772016811) (lf 9297933715856727310360) (lf 15772016811) (lf 15772016811)) (node (lf 57730333810761) (lf 109963242962996) (lf 57730333810761) (lf 57730333810761)) (node (lf 16040960233) (lf 81373255860236) (lf 16040960233) (lf 16040960233))) (node (node (lf 1225023080250851336) (lf 13087604776) (lf 1225023080250851336) (lf 1225023080250851336)) (node (lf 29140480991253) (lf 8264925057125391384604) (lf 29140480991253) (lf 29140480991253)) (node (lf 119311441649815) (lf 138001058430984) (lf 119311441649815) (lf 119311441649815)) (node (lf 141304224719069) (lf 12349243412) (lf 141304224719069) (lf 141304224719069))) (node (node (lf 1253401) (lf 138546787221571) (lf 1253401) (lf 1253401)) (node (lf 864792845495992488) (lf 7896071241543333707806) (lf 864792845495992488) (lf 864792845495992488)) (node (lf 6510338135) (lf 16846340214) (lf 6510338135) (lf 6510338135)) (node (lf 3309861) (lf 14497022040) (lf 3309861) (lf 3309861)))) (node (node (node (lf 1089541) (lf 3309933) (lf 1153056755678101542) (lf 1089541)) (node (lf 30239724216359) (lf 900825483422728208) (lf 30239724216359) (lf 30239724216359)) (node (lf 581699) (lf 963864884029259820) (lf 581699) (lf 581699)) (node (lf 16040911047) (lf 127552476479496) (lf 16040911047) (lf 16040911047))) (node (node (lf 7379454317793297612932) (lf 819744752848519196) (lf 1153055659521900632) (lf 7379454317793297612932)) (node (lf 11611185293) (lf 7896026202248525037592) (lf 11611185293) (lf 11611185293)) (node (lf 972888033719779464) (lf 9298023804341949300790) (lf 972888033719779464) (lf 972888033719779464)) (node (lf 16443662515) (lf 17181016076) (lf 16443662515) (lf 16443662515))) (node (node (lf 10182836931263069331474) (lf 95662612267043) (lf 10182836931263069331474) (lf 10182836931263069331474)) (node (lf 134702591025301) (lf 105563585773596) (lf 134702591025301) (lf 134702591025301)) (node (lf 5973401673) (lf 16845471756) (lf 5973401673) (lf 5973401673)) (node (lf 141304224555201) (lf 1098979474081218580) (lf 141304224555201) (lf 141304224555201))) (node (node (lf 101715094446217) (lf 783709901133381648) (lf 101715094446217) (lf 101715094446217)) (node (lf 1548459) (lf 9298122870339612098590) (lf 1548459) (lf 1548459)) (node (lf 1585320401457348688) (lf 1130533259983028262) (lf 1585320401457348688) (lf 1585320401457348688)) (node (lf 3375413) (lf 118760544075846) (lf 3375413) (lf 3375413)))) (node (node (node (lf 11074117765) (lf 3441021) (lf 1071975470918910040) (lf 11074117765)) (node (lf 22542605918217) (lf 1135030259721961488) (lf 22542605918217) (lf 22542605918217)) (node (lf 1026930679425286276) (lf 7896026214343152943150) (lf 1026930679425286276) (lf 1026930679425286276)) (node (lf 1925227) (lf 972878683709308936) (lf 1925227) (lf 1925227))) (node (node (lf 24740957921293) (lf 774708756708950046) (lf 24740957921293) (lf 24740957921293)) (node (lf 12819226791) (lf 117657945423896) (lf 12819226791) (lf 12819226791)) (node (lf 100344827939109294114897932) (lf 963875879145537600) (lf 100344827939109294114897932) (lf 100344827939109294114897932)) (node (lf 134706416615604) (lf 8560172032700990390284) (lf 134706416615604) (lf 134706416615604))) (node (node (lf 810733705035423876) (lf 1008906383028650038) (lf 810733705035423876) (lf 810733705035423876)) (node (lf 11437512784544503578646) (lf 6346436652957855711262) (lf 11437512784544503578646) (lf 11437512784544503578646)) (node (lf 123159866572952) (lf 10403086356) (lf 123159866572952) (lf 123159866572952)) (node (lf 3326217) (lf 7305793441184017317910) (lf 3326217) (lf 3326217))) (node (node (lf 1286173) (lf 85767007469584) (lf 1286173) (lf 1286173)) (node (lf 4094074925) (lf 819747496258879528) (lf 4094074925) (lf 4094074925)) (node (lf 1990885) (lf 1130533261996294212) (lf 1990885) (lf 1990885)) (node (lf 3506497) (lf 130856380121176) (lf 3506497) (lf 3506497)))) (node (node (node (lf 4765048839) (lf 107213926793232) (lf 972885277557784644) (lf 4765048839)) (node (lf 11342749833) (lf 7895918115857467949080) (lf 11342749833) (lf 11342749833)) (node (lf 44535120453701) (lf 1135002771931103278) (lf 44535120453701) (lf 44535120453701)) (node (lf 13429788191944442740780) (lf 972852292208951304) (lf 13429788191944442740780) (lf 13429788191944442740780))) (node (node (lf 25840603750411) (lf 963877533244899358) (lf 25840603750411) (lf 25840603750411)) (node (lf 12953428137) (lf 7379454319987958022172) (lf 12953428137) (lf 12953428137)) (node (lf 1513254010118275088) (lf 1008923970718318668) (lf 1513254010118275088) (lf 1513254010118275088)) (node (lf 7986913385) (lf 107761669537806) (lf 7986913385) (lf 7986913385))) (node (node (lf 100615582834823) (lf 13423108168) (lf 100615582834823) (lf 100615582834823)) (node (lf 9076653869361651925158) (lf 7895990176750040891422) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 1728715) (lf 13288128539) (lf 1728715) (lf 1728715)) (node (lf 3490073) (lf 134151425392676) (lf 3490073) (lf 3490073))) (node (node (lf 10551960982613777399822) (lf 864783491727163408) (lf 10551960982613777399822) (lf 10551960982613777399822)) (node (lf 4362592311) (lf 138549740404776) (lf 4362592311) (lf 4362592311)) (node (lf 7047258181) (lf 1130538760896692312) (lf 7047258181) (lf 7047258181)) (node (lf 3457357) (lf 828753601907441700) (lf 3457357) (lf 3457357))))) (node (node (node (node (lf 1204357) (lf 3162467) (lf 1153049058962374692) (lf 1204357)) (node (lf 88255274414894044026257412) (lf 1008901980485435408) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (node (lf 175926223028284) (lf 7896026213243641315372) (lf 175926223028284) (lf 175926223028284)) (node (lf 7047274567) (lf 82472499068936) (lf 7047274567) (lf 7047274567))) (node (node (lf 79791760605869319544422404) (lf 10939990040) (lf 1153049061244076102) (lf 79791760605869319544422404)) (node (lf 24741897609229) (lf 95667712540696) (lf 24741897609229) (lf 24741897609229)) (node (lf 99135164195684672269221896) (lf 963869282075770932) (lf 99135164195684672269221896) (lf 99135164195684672269221896)) (node (lf 1958121) (lf 90169349013516) (lf 1958121) (lf 1958121))) (node (node (lf 3422740499) (lf 783720904101576748) (lf 3422740499) (lf 3422740499)) (node (lf 11363716799950764785700) (lf 810733699934355484) (lf 11363716799950764785700) (lf 11363716799950764785700)) (node (lf 135804653068487) (lf 1130522262853320712) (lf 135804653068487) (lf 135804653068487)) (node (lf 9445872513900345131196) (lf 118757188632596) (lf 9445872513900345131196) (lf 9445872513900345131196))) (node (node (lf 48929945329673) (lf 14362894422) (lf 48929945329673) (lf 48929945329673)) (node (lf 864792845361676440) (lf 109961766567966) (lf 864792845361676440) (lf 864792845361676440)) (node (lf 6376054815) (lf 1130494776941264932) (lf 6376054815) (lf 6376054815)) (node (lf 3309863) (lf 16376070260) (lf 3309863) (lf 3309863)))) (node (node (node (lf 4630585349) (lf 3285391) (lf 1044942878038360132) (lf 4630585349)) (node (lf 88859811084653856798556166) (lf 1135012667535654928) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 1630403) (lf 138550008840236) (lf 1630403) (lf 1630403)) (node (lf 15503777959) (lf 135249057988616) (lf 15503777959) (lf 15503777959))) (node (node (lf 1006739467) (lf 107212853313564) (lf 1006739467) (lf 1006739467)) (node (lf 130303739076749) (lf 864774696439644184) (lf 130303739076749) (lf 130303739076749)) (node (lf 1044953874296242312) (lf 12214435894) (lf 1044953874296242312) (lf 1044953874296242312)) (node (lf 2007157) (lf 7969732107153134878732) (lf 2007157) (lf 2007157))) (node (node (lf 86321931657363) (lf 819754099167117364) (lf 86321931657363) (lf 86321931657363)) (node (lf 9002857885867424759972) (lf 900805692481929244) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 53332287234073) (lf 1130512367516958732) (lf 53332287234073) (lf 53332287234073)) (node (lf 3187075) (lf 1153055654958497812) (lf 3187075) (lf 3187075))) (node (node (lf 828746454143238280) (lf 83567984181264) (lf 828746454143238280) (lf 828746454143238280)) (node (lf 1564843) (lf 8264916056523206393896) (lf 1564843) (lf 1564843)) (node (lf 141302345474265) (lf 140754334040102) (lf 141302345474265) (lf 141302345474265)) (node (lf 3408183) (lf 134153707094086) (lf 3408183) (lf 3408183)))) (node (node (node (lf 13221798021) (lf 3359103) (lf 1108013064030961768) (lf 13221798021)) (node (lf 1333088032240467976) (lf 7084252369413516525592) (lf 1333088032240467976) (lf 1333088032240467976)) (node (lf 12027664485213765386246) (lf 105564793733166) (lf 12027664485213765386246) (lf 12027664485213765386246)) (node (lf 15906726059) (lf 882780299124572168) (lf 15906726059) (lf 15906726059))) (node (node (lf 95118293049483) (lf 900809546275553310) (lf 95118293049483) (lf 95118293049483)) (node (lf 16040452239) (lf 9298122867041077215256) (lf 16040452239) (lf 16040452239)) (node (lf 16040648847) (lf 123158187999296) (lf 16040648847) (lf 16040648847)) (node (lf 974951) (lf 1098955282677628940) (lf 974951) (lf 974951))) (node (node (lf 30238650343447) (lf 105558217064483) (lf 30238650343447) (lf 30238650343447)) (node (lf 101717107957927) (lf 8264898036627138740254) (lf 101717107957927) (lf 101717107957927)) (node (lf 778315) (lf 16845553686) (lf 778315) (lf 778315)) (node (lf 3408145) (lf 8707908120375079010326) (lf 3408145) (lf 3408145))) (node (node (lf 85837127663780156267462668) (lf 756691601501437968) (lf 85837127663780156267462668) (lf 85837127663780156267462668)) (node (lf 8389107757) (lf 105564391079976) (lf 8389107757) (lf 8389107757)) (node (lf 1990887) (lf 140754334285892) (lf 1990887) (lf 1990887)) (node (lf 3195205) (lf 134155988795496) (lf 3195205) (lf 3195205)))) (node (node (node (lf 13355786375) (lf 13086851088) (lf 140750642348100) (lf 13355786375)) (node (lf 128104447385737) (lf 7379454317788934766616) (lf 128104447385737) (lf 128104447385737)) (node (lf 48933703852103) (lf 8265105211006091182126) (lf 48933703852103) (lf 48933703852103)) (node (lf 15906676909) (lf 140746615816200) (lf 15906676909) (lf 15906676909))) (node (node (lf 11745222795) (lf 1134993975838007326) (lf 11745222795) (lf 11745222795)) (node (lf 105564794618024) (lf 6420241642551826022428) (lf 105564794618024) (lf 105564794618024)) (node (lf 1761367) (lf 138552827412566) (lf 1761367) (lf 1761367)) (node (lf 206716105818216) (lf 127552879132686) (lf 206716105818216) (lf 206716105818216))) (node (node (lf 118208171532435) (lf 1135017068199903304) (lf 118208171532435) (lf 118208171532435)) (node (lf 9076653868811560468630) (lf 98966650126366) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 1810525) (lf 2056272) (lf 1810525) (lf 1810525)) (node (lf 3473693) (lf 108862791794726) (lf 3473693) (lf 3473693))) (node (node (lf 999903581552459926) (lf 1008898681950502928) (lf 999903581552459926) (lf 999903581552459926)) (node (lf 4228309039) (lf 783720898263105580) (lf 4228309039) (lf 4228309039)) (node (lf 7315693605) (lf 1130538761970434152) (lf 7315693605) (lf 7315693605)) (node (lf 3293521) (lf 8560036937906308562980) (lf 3293521) (lf 3293521))))) (node (node (node (node (lf 1204359) (lf 3178857) (lf 1044936279760633894) (lf 1204359)) (node (lf 125906229502117) (lf 1008905279020367888) (lf 125906229502117) (lf 125906229502117)) (node (lf 12953575609) (lf 7896071249239915102252) (lf 12953575609) (lf 12953575609)) (node (lf 7449927719) (lf 675614716265152520) (lf 7449927719) (lf 7449927719))) (node (node (lf 110511187370119) (lf 963853888912908312) (lf 1062968266563715152) (lf 110511187370119)) (node (lf 11068532865973856059404) (lf 7084360455804573614104) (lf 11068532865973856059404) (lf 11068532865973856059404)) (node (lf 128107668906183) (lf 123157382692916) (lf 128107668906183) (lf 128107668906183)) (node (lf 2105581) (lf 108861046964236) (lf 2105581) (lf 2105581))) (node (node (lf 12013723795) (lf 94568939356204) (lf 12013723795) (lf 12013723795)) (node (lf 134702591025331) (lf 9297969746852769595420) (lf 134702591025331) (lf 134702591025331)) (node (lf 8191327264458147414166) (lf 1130537656016338952) (lf 8191327264458147414166) (lf 8191327264458147414166)) (node (lf 7986864191) (lf 134150351650836) (lf 7986864191) (lf 7986864191))) (node (node (lf 1261056275853262856) (lf 16912769148) (lf 1261056275853262856) (lf 1261056275853262856)) (node (lf 499739) (lf 10603823134) (lf 499739) (lf 499739)) (node (lf 15101321375) (lf 1130531060825522212) (lf 15101321375) (lf 15101321375)) (node (lf 3391789) (lf 13153992772) (lf 3391789) (lf 3391789)))) (node (node (node (lf 2483200005) (lf 3424633) (lf 972886383511928902) (lf 2483200005)) (node (lf 100617059360903) (lf 1008916274136809488) (lf 100617059360903) (lf 100617059360903)) (node (lf 11953940561512800755778) (lf 7379508373079091216430) (lf 11953940561512800755778) (lf 11953940561512800755778)) (node (lf 7047258153) (lf 1153011673687425032) (lf 7047258153) (lf 7047258153))) (node (node (lf 11476787339) (lf 963856087935901724) (lf 11476787339) (lf 11476787339)) (node (lf 61026049810447) (lf 900803493458673688) (lf 61026049810447) (lf 61026049810447)) (node (lf 59928820162629) (lf 123157516910646) (lf 59928820162629) (lf 59928820162629)) (node (lf 8389566517) (lf 747674509326467084) (lf 8389566517) (lf 8389566517))) (node (node (lf 99516339658901) (lf 12080144436) (lf 99516339658901) (lf 99516339658901)) (node (lf 9002857885867424645268) (lf 10469605404) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 123709622509769) (lf 10403037198) (lf 123709622509769) (lf 123709622509769)) (node (lf 3326211) (lf 108861718052886) (lf 3326211) (lf 3326211))) (node (node (lf 972878684850667656) (lf 711654505045000208) (lf 972878684850667656) (lf 972878684850667656)) (node (lf 2056363) (lf 7379508369780556333096) (lf 2056363) (lf 2056363)) (node (lf 140752589668572) (lf 138004280049768) (lf 140752589668572) (lf 140752589668572)) (node (lf 3440955) (lf 15570108496) (lf 3440955) (lf 3440955)))) (node (node (node (lf 1543577607) (lf 3473791) (lf 1108019661100728436) (lf 1543577607)) (node (lf 11342766245) (lf 7895909108658213191704) (lf 11342766245) (lf 11342766245)) (node (lf 14430052551) (lf 900815588086579246) (lf 14430052551) (lf 14430052551)) (node (lf 68726792478765) (lf 9076680864566774104072) (lf 68726792478765) (lf 68726792478765))) (node (node (lf 94567463469188) (lf 86866519416862) (lf 94567463469188) (lf 94567463469188)) (node (lf 131403384938639) (lf 7084261378811794538524) (lf 131403384938639) (lf 131403384938639)) (node (lf 130856783528078) (lf 13422395464) (lf 130856783528078) (lf 130856783528078)) (node (lf 7986896951) (lf 8707908114877520871436) (lf 7986896951) (lf 7986896951))) (node (node (lf 84023517438318590189256710) (lf 12885450816) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (node (lf 105015777091735) (lf 774706002426953758) (lf 105015777091735) (lf 105015777091735)) (node (lf 1810643) (lf 11141341222) (lf 1810643) (lf 1810643)) (node (lf 3522833) (lf 12349374500) (lf 3522833) (lf 3522833))) (node (node (lf 990878240020267148) (lf 819741997224149008) (lf 990878240020267148) (lf 990878240020267148)) (node (lf 16980123837) (lf 109962437656616) (lf 16980123837) (lf 16980123837)) (node (lf 1925315) (lf 138003205521488) (lf 1925315) (lf 1925315)) (node (lf 3162439) (lf 135255768875116) (lf 3162439) (lf 3162439)))) (node (node (node (lf 11208417415) (lf 117660831105040) (lf 8707908145663846449220) (lf 11208417415)) (node (lf 128105521160329) (lf 6420241640352802766872) (lf 128105521160329) (lf 128105521160329)) (node (lf 48933166964745) (lf 8264961099116549947444) (lf 48933166964745) (lf 48933166964745)) (node (lf 1957999) (lf 1153040260990173192) (lf 1957999) (lf 1957999))) (node (node (lf 11745353871) (lf 810740302842593320) (lf 11745353871) (lf 11745353871)) (node (lf 7717969971) (lf 94568469331996) (lf 7717969971) (lf 7717969971)) (node (lf 65426780905495) (lf 1130480481410842632) (lf 65426780905495) (lf 65426780905495)) (node (lf 2072827) (lf 17181032462) (lf 2072827) (lf 2072827))) (node (node (lf 118209782210711) (lf 622659) (lf 118209782210711) (lf 118209782210711)) (node (lf 106115288719529) (lf 7379517371482252951582) (lf 106115288719529) (lf 106115288719529)) (node (lf 8389369933) (lf 16846225512) (lf 8389369933) (lf 8389369933)) (node (lf 3408159) (lf 129753513033766) (lf 3408159) (lf 3408159))) (node (node (lf 319523) (lf 819749693805658128) (lf 319523) (lf 319523)) (node (lf 516143) (lf 9297942734051098345516) (lf 516143) (lf 516143)) (node (lf 15906709733) (lf 140754334679156) (lf 15906709733) (lf 15906709733)) (node (lf 3359067) (lf 1044936279626416164) (lf 3359067) (lf 3359067))))) (node (node (node (node (lf 1335435) (lf 3342697) (lf 140748629082150) (lf 1335435)) (node (lf 8412490009117514285188) (lf 100060658843664) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 17248559293) (lf 109962706092076) (lf 17248559293) (lf 17248559293)) (node (lf 16577798375) (lf 107761266884616) (lf 16577798375) (lf 16577798375))) (node (node (lf 110512261243017) (lf 878294296783290396) (lf 1108013059601662032) (lf 110512261243017)) (node (lf 11611234445) (lf 9297969744653746339864) (lf 11611234445) (lf 11611234445)) (node (lf 119310502109321) (lf 7379562420672666271798) (lf 119310502109321) (lf 119310502109321)) (node (lf 7986913395) (lf 129751768203276) (lf 7986913395) (lf 7986913395))) (node (node (lf 15944596496403) (lf 963864884028997667) (lf 15944596496403) (lf 15944596496403)) (node (lf 103916265447573) (lf 7896026204447548293148) (lf 103916265447573) (lf 103916265447573)) (node (lf 9076798001593970114710) (lf 666609712476880908) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 210014103650366) (lf 7969732111551181389844) (lf 210014103650366) (lf 210014103650366))) (node (node (lf 119307280507029) (lf 1135030262339436640) (lf 119307280507029) (lf 119307280507029)) (node (lf 417835) (lf 117658348077086) (lf 417835) (lf 417835)) (node (lf 1843297) (lf 138001058676774) (lf 1843297) (lf 1843297)) (node (lf 3359023) (lf 134153572876356) (lf 3359023) (lf 3359023)))) (node (node (node (lf 10000343173) (lf 3219847) (lf 134152767570000) (lf 10000343173)) (node (lf 8486285992611741450374) (lf 138546787221520) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 125907571875973) (lf 8264952088618760306734) (lf 125907571875973) (lf 125907571875973)) (node (lf 15638257833) (lf 1153012773199069192) (lf 15638257833) (lf 15638257833))) (node (node (lf 15944059559947) (lf 1008913529384468508) (lf 15944059559947) (lf 15944059559947)) (node (lf 11142328850567594852366) (lf 10201169944) (lf 11142328850567594852366) (lf 11142328850567594852366)) (node (lf 59928551661581) (lf 900825483691229248) (lf 59928551661581) (lf 59928551661581)) (node (lf 139104664461493) (lf 972878683977744396) (lf 139104664461493) (lf 139104664461493))) (node (node (lf 702645114753925252) (lf 12214362166) (lf 702645114753925252) (lf 702645114753925252)) (node (lf 65424633258007) (lf 123155772080156) (lf 65424633258007) (lf 65424633258007)) (node (lf 123159866687688) (lf 1130531059349127182) (lf 123159866687688) (lf 123159866687688)) (node (lf 3547567) (lf 135249997512726) (lf 3547567) (lf 3547567))) (node (node (lf 1286299) (lf 810733698323546128) (lf 1286299) (lf 1286299)) (node (lf 4362575925) (lf 8264952085320225423400) (lf 4362575925) (lf 4362575925)) (node (lf 876645) (lf 1130512371275055172) (lf 876645) (lf 876645)) (node (lf 3375425) (lf 16509747280) (lf 3375425) (lf 3375425)))) (node (node (node (lf 2617368583) (lf 107212852920336) (lf 7969885260326791331908) (lf 2617368583)) (node (lf 15637749927) (lf 6420178589958019465240) (lf 15637749927) (lf 15637749927)) (node (lf 15503909063) (lf 9298059828740921819182) (lf 15503909063) (lf 15503909063)) (node (lf 13429788191944845590604) (lf 8560181037701221892104) (lf 13429788191944845590604) (lf 13429788191944845590604))) (node (node (lf 1171471) (lf 10603749406) (lf 1171471) (lf 1171471)) (node (lf 1433773) (lf 8264852999531353325596) (lf 1433773) (lf 1433773)) (node (lf 44535388905489) (lf 138551887888456) (lf 44535388905489) (lf 44535388905489)) (node (lf 135805928259766) (lf 9076473702282449567758) (lf 135805928259766) (lf 135805928259766))) (node (node (lf 118207768879251) (lf 1008913531800387648) (lf 118207768879251) (lf 118207768879251)) (node (lf 135802102669463) (lf 9297933719155262193694) (lf 135802102669463) (lf 135802102669463)) (node (lf 1827027) (lf 2056376) (lf 1827027) (lf 1827027)) (node (lf 3211543) (lf 118758262374436) (lf 3211543) (lf 3211543))) (node (node (lf 1302559) (lf 10603446288) (lf 1302559) (lf 1302559)) (node (lf 12684992669) (lf 963862685006004264) (lf 12684992669) (lf 12684992669)) (node (lf 8929278100447367282850) (lf 138005219033168) (lf 8929278100447367282850) (lf 8929278100447367282850)) (node (lf 3293511) (lf 17181818990) (lf 3293511) (lf 3293511)))) (node (node (node (lf 13745036271623) (lf 756694357796782104) (lf 1044943972181082182) (lf 13745036271623)) (node (lf 11745468587) (lf 774702703892070424) (lf 11745468587) (lf 11745468587)) (node (lf 44535120437257) (lf 7896071253637961613364) (lf 44535120437257) (lf 44535120437257)) (node (lf 1958123) (lf 1153049057083326472) (lf 1958123) (lf 1958123))) (node (node (lf 44531361898505) (lf 900812289283219496) (lf 44531361898505) (lf 44531361898505)) (node (lf 12282388627) (lf 7084333436405832597532) (lf 12282388627) (lf 12282388627)) (node (lf 119311441748167) (lf 16845438984) (lf 119311441748167) (lf 119311441748167)) (node (lf 1711436585662906428) (lf 1107986672933322766) (lf 1711436585662906428) (lf 1711436585662906428))) (node (node (lf 7896026205551489900690) (lf 117660831105100) (lf 7896026205551489900690) (lf 7896026205551489900690)) (node (lf 106115288703129) (lf 8264961087021922041886) (lf 106115288703129) (lf 106115288703129)) (node (lf 15101304989) (lf 16846274670) (lf 15101304989) (lf 15101304989)) (node (lf 3522847) (lf 17181229094) (lf 3522847) (lf 3522847))) (node (node (lf 1368227) (lf 11543085072) (lf 1368227) (lf 1368227)) (node (lf 12953575583) (lf 98967589650476) (lf 12953575583) (lf 12953575583)) (node (lf 16443613413) (lf 7231754255613330292744) (lf 16443613413) (lf 16443613413)) (node (lf 3318163) (lf 8560172045895129923620) (lf 3318163) (lf 3318163)))))))
set_option maxRecDepth 524288 in
private def p33672 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x480635383baa3ff20fc40885c0a3fb07fc12051fb8c42124c8fcc5fb0c8947de19386c681271f648bf40918122000404951f586ba09028f9c425005e10ea89ac19d226947b621691ec8a2314442b651f1850e0eea8f6c04d23d947be0fb861d0461098e3118262a3db127422351eb8596097a8f4c1ad04e202a2155c2ab053e0eea8f3d11f0fb14796005801723c70c9c0a1478f8ffe1e3a397c72f0f99478615680d6a3bf456c40b51dd8baa1b028b0c4250be210ea28ec42f092a458228dc51b0abe14728edc6a30c0a177a8ecc54708ae15028ebc60522c5434621690d0905f0d0c41751d5903a023c3a2c7ff0e89474e0d1806b014d0db6315806f08c50dae1b583ad06d9474601e9194a39f17e4322482f83ee20ba3a5c8350e9547362838462a397002c0be51c98bba173c1648073047d20be308806304611d864178760a38f09dc19bc4a301510cce19b83a5066547160de858907f21c7485f81e4a387166422b8514a23b01ec88e51c18b2a16da8dfcc0519060f3c5fc4c05878a0efc1e08c04a37b00f4050801501ad060e783818f1f0d05fe0c1801702fd46ee70e8f89049a3d5a8dccfe31ed60c2c78d51b79c1638b41858e18a36b07f4023821aa3670fac2c5914a8d973e1c783818b1e691b1636585c70d8946c62bb80cb228e197414b91af90921e6e419879aa35b1adc66851ab89b2134405c80f8a35309f415f51a78c12088a1d4c0b101a507c61d483a30b2e07c28d2c0ed0049468e1ac83530775090e2018405048546862008364a33f1774012519d822205f2865d0cb057d466e0658b3a903f1ef440f503fa07e40f2105c1f500660a44105503fa0761bb481f51998222050a8cbc0b101f1465605880d68dcb1bdc39546e18dc2173c372519383fe464631682428b7715542dd518f8b2a16cc2ddc55909a11126216844883df16740f745b98b7615542dc518d8afe454a8c5c347231321543d8c8390f61461e2168605089144a6202912883b706fc0ed51858b2e16ca8c1c0b101a945a6100828100491f5e02d91688e5f1cbc3eb8450a30300642ef517f8c3a11462138450888310b42205057a0ae1bb4825517d884e019c229517b85f20eea8bcc1a3228945de3749044a2eb013409f51738f161d02280c1190a0213b28b8c59509a545be130862900da08fa8b6ca150d6e29128b5c78b102d1fbe3ff87eea2d3109c228808d22cf1f5c41e8740a2cb122c2388d0aa2c710b424f91618086111a354c5df0df21aa42b6515f8d4e1b028aec3e9081920de42386f10e771cec41b4439884a10e2226c4270899456e41e87d6a2b307d410551578d82454637c9150a2ab10942f3847d0871454e2ca85b2a2a31a942b6514f84fe02dc07c40dd82ca166c0f940d981b2003406e514d89c20412869c40321a5452e2a685a4a29306f41f8814f03c944e61f491388e331b4438c5147879e197438047138b4e153620884c79012202c3e344c3838207ba135c4c30a9a131a0a3c6f70e221c4c35185ff0bbd05060a0800f028d02ae0fe80410c0e0c941358220815302ac00580a8a28b01ac0544733809a110a398c0090e661cc28a1c5a722831c7c89fc84f10011d8e41c87629e7317ec220426383fe0d6c13182409dd3015c02c805b00aa014c79c8ee91e6e3dbc16481ff1f06096c1ad823aa27b17a41054f398202015c79c810100b2014c7b8862f1f0a07fc12d835b0481097e0ff862304be08fa168c0b705a203e289dc301077544e61e28410a26f01340a15041a07640f43759040a26b04440c051338dd63bba3acc83f0eb120a641e8828a257182402784448fa71ffc3e94783907e1e0a3c4c30507111ce639c87888177071405d42c7858e0b0c1dd473f8efe169c39f880c8eeb44ac3ba513183ba156c1dd512f83fe090a896c11702f542e62bf90b8a257214440051298b3a070407b81f0a24f07fc3178242a22706fc889475b905e1d6a412c8351049449635186c0a2470f74890c6f70e25447e41f87cea23b18bc120511b904a20d43e851198ed6200a3cbc8450f2d445e42188028fe7202c3f951158e761fc2886c1bf2219444e1ea81daa2231eac41c876ca21b1604886510f8f9e20fc40c510d87c6076a885c3ed07ee312a884c6b707961bfa883c5c30dbd44167c486ed1f0d440e859884aa203189436f50ff909e210287ec85321f7210c878c3c921e143e61b783b305b143de1008203077543d637486e71f8543ce1248f68a1e315ec35b86fea1df1f043b5c8450ed51d56870840c8e7b1cf43aa50ed862243ae3e087a9908a1ea2874c431086615b2872c2f921c9439e1e283c31669439613f83d90775438e0dd857b0395438642187c0a1bf0f6c86ec13703b1436e0ed81d707b6050a86cc2f3068d435e1bd81b6a1ab15ec37f50d38382058c0f750d18c0a111a867c7810f1720f43c550cd881a1f2639f87c8901f1cbc40785c0a1971c7c42b87a390661e8a3cfc8510f3d43260888024a18f07040f850c5842609e2421c8451085430e3df90c190a21dd285fc8590efb202c3be484f90a2213a85ec4112177213c42887bea1730f7c0ed50b787d242d61e181bb0822031c3e381cd21671cf43b8474f820a10563b588450e9d07660df81d8882710541c88412a16306ec2ba83c3039516ae0de858b07d607922d4c5ab0a9216a2857c4b309a1) (ReplayFast.packedGroup 6 0x29251ac3d503b115161ff81ea86db3b841b6929b0a8a13548bb8a3517220394947868318b54a8e20181ea97234a3c5c8436d86da4a860d68f56a53f135c94ec0b501a949de17d811a86db01bc428836d24ed4a6e7ae929b253a00f4221529d9d1e3d74946929b1eb212e466b529ba5363d6c2338f58a53701bc4288f5908fa3d8294cc5610b651cbe01a92750c1e1cba94bc25d00da476a94ac7ed0fa14a4e2cb81ec9e67017c0fb8f031d1e3ccc0868031252302bc3984a35946a4a3e7ad8f5f09e63cca946c04308854a2e0378850a4f717ec22350f9880243e28bbc59d03d93ffe25c84388b7b16f421c45458a8a49ec01e928b1eb915160358fff10a249ec021800f1eba45dc0d1817d0302100c2a290c69fff3d7493d800f008600f47ff928b94664a2677080fd1d1d3ffe0358fff220a4a1e0d081a31fe94a16887927e9fff121c23d8ffea50749fc2f380391032447c9224abb8a4614c455d5281896a135a93fc5e70c7549f63138462a4f701ac93c80a703423d5a93cc2711ead49de7b08f5f0dd63da23c7c78f23dd49d625c9154a42f485c8bf526f8abe159c26952658b2e431a925c57f03ad485e3f08791045d478e8a9859524cd476e16591b18c5208fa8bbd1772006119c7fe517788f611bc7fd513d8eb60022882c17d0302100c872c59d218d436e317846290a318842314845a2a61654872483d8316485a08cd0e9023120e603b926e906b096c9254833837e436a40ac3cf2361204e8828f8e901700f4932480980d249923ffc1ab23c51ff621691da8ff31b9c8bb47cb83ea44f238cc58d0e31072e0dd81ca83c306f40f041e7837a079a107c1f5041d08360fa820c839b06ec0e641cf8376073a0e4c1bb039110de2128436887b109421e41e5837a07920f1c1bd03c508ce0fb823288a7109c229422f83ee08ba116c1f70459115621384548877120421d477f8f961dfa3b9c7cb0ee51d5e3e587568f7b202c404476790161d9a39bc7bd0e6d1d1e3de87468fbf1ffc3ef47e790661f9a3c9c8330f251d4e41987528f5720e43d547b9908a1ee239ac8450e691f9642287e48f7721443dd47ad90a21eb23f6c8350fd91cb641e872c8b8320542e047f7902617022a9c7fd0aa51eee3fb85528f731fe42a943a18f760e823dbc7b707411ed63dc83a08e6b1ed41d040098e6a0022396c72d00111cde39b8008a40f018490351e583564792939c57f2309471e0d691c6a3df019c8f7436d885e0db2121c1ff0485469e0fe91a6841717bc1054501886614028bfc06722fd03760e080dc8e6710b43994f39885a3ce2168c07305a142e60df90b88237070c08d46ad8df21ab2145c201051508fe0ff823e847b07fc11e41d5837e07520ebc1bf03ad07760df81dc844707f4111422183fa088210ec1fd0439087e0fe821e847707fc11d4443885a110a328c6fb0ca11c4637b87108e1f1bdc387470d8dee1c32231c42f08c50c0e101830289db10cc276421b83fa086a0f6c1c103d907ce0e081f283d707040f547158dee1c5286ac3d121a920fe315883e84c701dc131520584024812906c0732419449e03d9126a25710b4895527187660ebc1b3526f83fe08ec0bb80f8a28b09748a2526d82b60092935c1a104e2451291bc261246d49a603681ff04ba0b2411f52678ab2135a28ec6050a39499613880a0887700e421d5263893210bc282836ca4c3010c252516f8aaa43962ac84d28ee3180422245458b2e151216ac40121c90b4e3b883a110161eea120c26100da07fc8b7862905a60b541205215883a485292fc30502854976036826123e91e463de8790a433155c90c525b815e03a2120c241069f0d3c1dd525981f20bbc8cb80b724af1a5c15852558c4a1b728b5d16b0c75494e021849f23a5450e2c49142a4a3477c31d524f8e621f62926c5670a3d0d760ff835d0c5a08f2925c1ff048208fc1a782c6a3eb07fc8fa443b884a179c21d524984b648da923d0ef081548e62139238823345442b6811909d944760ff807b0c5e096c88e823f069e0b1c19087098e121b12922c425087508c60fb8230a40b193c902524387ba0eea920c25b06b60e328c8c0fb01190d8e03b81ff06c6464291fc60f08a148de0ff9236a47b00ac0c7808ea47703bc012523989e6114a3fdc4f90fe3154c3f888390ff548de1ad911ca3eb18b48fa481f8e8e207c31d522f821a062c0ac5209834e48ba287c50f2411473603c91cca46b13342b6483f885e01e42898462902319f42e0882b107e2042411c83f1045136634784d589aa158426c523383be05f23a4c83d0e9120b641a882ca46306a4917c03f014d20c63c887bd106147b62fd91ec8f6721443d983a0a45b0f6419a435383ee0ce41a98371046648ae15982eea4531a8c36e5227a44a022a2dec5bd08a148963a387bd0fc2113e213844ea44706a4910c03f0145487e0ff911ca43b066c053521b807e028290cc5550a29111e21684468f9f159c2b0851481271f3c41f80670125485e01c810d087605643e6875d907a1d72222c42d0092111290ac31f071d484e18b82c507754846159867c862b0c7c18a83ba86b31924331435386a60d6415541ef83de465a907c10d02b14736310842f092e4732906c2c904bd482e1a883ba8f1f1e3c3ef52098a1615b2903c61508a1481616282a1016e0a2a901c57d22a5)) (q (ReplayFast.packedGroup 6 0x4c462c69310a65f1b44996c3ed0e394cae2a38518a653213c993c58925b94c4e1f09312a64b0844196532385f20cc2990c601088d4c7e3aa86fea63b164496e531b881a43843805189a3121c7298cc57f2172076402280cf025e0092423c3cb108d4c4e2be9312a62f18a411e53158afe076241dc7c910754c4e39192fca6231b4438e530f90824422423c3110f56211c37f530da21a16041569120a6170844197530988be177a983c6af06614c161138344a6070bcc3698227068a1ec442a92dca60314e48a952ff8d6e321a97cc57f25f14bf63389120a5f7212c3de85a2a5f31ca48e052f78b2e434a97ac5230b514bce1fc871d217e079a978d1510d8d4bbe427871ca5db04840e552eb90a64ba64219108a5cf43fc37f52e58de24b8e39d8854a5c315fc51a52df8db21c7296ec3f30da61c7296dc2f30f654b5e96b84c0a5b3188c11e52d78fce1dba3f9c7f310b14b56303821ca5a721243f384c4a5a3012c10d52cf82921b341b452cd8cba3b62965c5fd04394b262bf9112a58f087410d85c3001608fa962c57f03b54b0e1fd83790845453606580e503ce45347a1c7530ef538ee200834f05b138467a18e3b00ce01947084e3b9e8638ec0318e149e87015c02c805b1e854b062fe92bf8082087a945c49b2515074e0228145037e074c2b650c980e24322921c6c70d823a2617c92428f6b17a401687430e821e0c3c587cb041a3a241e3827d0f693ba62cd84c28123023c77480908f6b184402c8e8904620bcc1f782bf0f461ed216bc07305ad4af63d98795052d4aee023821e9d5b17d475652b98b36431a95bc6a706053fee304804f1ff54ad60248442a567124422152b18c12013c22452af8f82103a955c28b07754aa62ea85c50d8d4646014805523214a86132832504414a1e014860d02024a1640f808c8a07140c27f856ca4f30ae474452518c1a4942868c04d21a1497e2498446a46b132c91a525b8646088292ac5f508713ffe2fa8ffea49f185401481010fad48e617c8368a3cf044426151e5a54e1d028efc07b106945ce30b805901fe0ae40469173045d46c631084970c8946768b388350b86088410f8313053a0b1c1dd83550475459e152831d04354556317823ea1cb0a741dd500b80aa481c8b3808aa01301b405350079e422062802c2f908020da2801c5550a311f560af811a8e73157c2d945118faa1ce4106450d8a1a14427fed1df08a53fee8fe823f04420b5410f4ff38c12087a7f7c2a7043d3fae03581a101413fa6213924f0e953d8e020821a9e6701b412e80a09e431e0c1064f1f80de126c0524f1d8b3a130a758c04309420292757c03b0bd218ec40c878322b20a348e84ead8076497c1064e898c22092c11743078e861d043c1878b041a45641178231078e0c1c13e83ef0e6a364e3d783469aa70164125923c85af0b5c8d847eb804a05b407c47e9a50a49d23a5c0652471000e0018ee085470a8c327c64f0e9116f601a84b90b791cde2d287b9100516f627387eb0fd2447c8ad85bc89b30be4196436d850e177a120c55f0ace135a001c00306da3d741208f5709b21a647b544d980c2119492e8f690c3211443ec911f04c201b47b084d91ebe127c0d68f5924ea48cc7474353a3ce481a120c00306da1cdc78e874b086a18cc1a98d931b2a12947f981ad04c2497480486e7200e402c26a8241083b0c8420e838e8e9302cc14547378e6e1d247ad483182ba00923a5c74b200a128c801474b8932126c806435386a60db226cc4d91ec11d261b6849b1ec11cde00184d99eae1bac92e8f6886a712647af410b87fe4392001c0031dc103a62918a4080070db4001849b09b1039e4188232800749e4744800301ce03a47aa8f5f1ec20db42328f5d22fe1f6488f80610fc21e4424f8f5924ea18742138f5706a600fc05091e51aa635547478f670dce3da47b5842102150d4e7ae911f1e663c0c01c9155096e0d4a397c4b722a903a69508f5e81cf0db407384991eb5039e7448f5e80073a2493c836d08ca3d74035928724664a243a480610e6e000c7f7872f1d51000e1b6843500c23d74213806b24664a2423281f70c3a45fc3ec87db0fc2447c3a587911d62039c2f380e90006491239bc7371fda127c7f4473780c2109c035923308ca07dc30e917f0fb21f6c3f0874b0f223ac439b849f1d56039c92d47378e6e3fd23a4c7491fd612647f647499e3a4a1c03581f700be1d2424c8ead20091d2602f81f7201a1d247574f1d9e3a12647fd4f1da00612547fe4e899e3a3a241b68521086a12947b086ed0dd63da49548f669e3b112c7b086eb0dda495426a4e899eb20db424a90050dd61bb4955900886a73d8c15691bc82170e341a9838e81cf447c02f81f703be05f40bf919d02160ce411980e70e623c7475580391d113c7693a80311e393ab63a48eac8e6f01ac0d0880b1d5e02bc07481df02fa467408587371e3d3ac603592331d6202bc07481df02fa46740858f210e6f00c439b52559ed249547b3435186a20602956c4211ed51d2621280af24ea00d43a487cca46700f405047498e921cb4074810b24653fee24f8ffaa557401c92a84d4a55318ac9145251a4a21142953d15b22fd49d601a9274a4ab1a8c92a52a582a6114a1b6c36d24f202a294dc04324f54a3e34184d498b7187c322436da5420db25c8c06d04ba) (ReplayFast.packedGroup 6 0x47d603991f4a90301cc8fe547f808a035aa3ec1db03b201148ca547ba89251e68778412a8ef3a449a580c9165551d61268f5ca8e7089c77154719dc23bbc12682491c0e515c771546f87ce3122a36c2fd077551ae07281e6a8d305540f05467967e504c67154658b8e170c3715463a88e0cd2a30c8250f094f6621893d8a8bf2f84a098aeca8bb0f6418990e4a8b700740c0545981be05240f5545780da08eaa2ac0b70515514e18983baa88b1974a2250cf841a433c118545187d6079aa27c0e5029e0782866c3c5266e2054426839b2199513620183ba9fdf011c7f7544b82aa163c0f254498af64e22a23c3b3056151160658296a88719fc34085dea8830f6c0ec543f8b32135a9d5c0cb275545361fa914ca50f122c94345bd88ce16f28cec2592339500e2389402a7cb18449f251df8c5e477a928c47124a11fa623e87e8a87b181422054058be65012228c05b08a14f062c793c0a61b0f8498652ed87924bb2048c02901214c2e1ec930a9aa712346a9527980b249e27ffc0331ffd50be01c924486a3045c1a851e18092478255dc52d15754ef61e693bca82f1644a1752df87e64b7a92ac3d1282d00ee01d9254a79b01e49e653bf8c0e4efa8b0c03922c11c0e1e78702a2cf09948b3543b87fe499282bd0570dce1bac82454298b3a50a295bc31b256d50e6302940a9fe7013c7f9534787ae4d1a9c2c58127094b0613792c0a537128494d50db80f6436a8d3c04f234d50d61fc90c1109e50d2a1bc3ff273d50d62c8942f03ca1b340a48518a67f4cfc14953bd8af24ef2a19c579081e43bc9de53b98aea0f2429885a522324ee2a18c1db276e035aa17c3f90e394c1e1e8857b0ed6210c0e5930721a9468611a91a0a5bf163496f542d8b1a0fb43689367082550ae1e0840aa82715e4a095429880a03dc0f954278b12169298cc3df2631509640085a4a547161c2ba85a4825305dc95140af89ae15642d84031815e00c409454238b1e05440f254218b2e1ca42db541f8b4a507689f871ca837131c2d3541982c6100c1b254178af60732a08d41109ad505639f81e6a82703240e65411a32e01d4268540f8ae2169a1ccc3e708150d2e020826725410d261a583990691503612184c2a56f044c95b4ead8f063ab2a05c04d0891502601d85f52489501e28286e0a80b0c2c106540380ce49428b5c265066108be8b5822ea803031c60e53ff9ac635cc2348d688a2317d401d8510a42f019c90b4511a2c20c2c28853fd807617d48ac51818036460290bc61d242d4fde300804908911e260c38788a7e7179c21c4db5808e4fca6c8c07327ed34166828db5049a36429fdc60108814fe60b581b2a7ef07140e082c901f14fd60cd80a0a7e7180c157821ea5430aa49a4490f8c0e4a82452c8a5018e243a9f8d0cf22b111462368450859f15ac2b281c5038203e416784d0a7df06fc06c53ed81be134a9f5c24701192ba657493d4975b0d6c11d4ae9975a031c57453e98b22079a9f3c1c5038201a407c53e58bc6092c31d53e38af60f4438053e1a186103a8aac07b22a94f7e24585e9049a4a1a9eec79b0f894f6e2b5856509ad493e2c8931d217e452289ec473249d04a689e8128a7b310bc26853d79462271406689faa7ab26e44f580cd13c54f4e36692f38b224bca9e8c0cd13e54f3e2ea867488a7016c22953cd83860704283817ca33f070c0e285db233d4f2e2e68674a793162c9c7520f89de0ce402b8189241d188e311823ea78f10bc26d53c587d6103a9e1c60f0fad4f060a881e29ff718bc03d8ffaa77f0c9410e53bd819a0732947c45701ee4a3a9ddc7b10f854ee62ba92eca76f4434022936ea76b05bc0ba8024a76716240dd85750f714ec633686690bbd4ebe35e86bf0bbd4eb62c49327227e16929d5c08302114ea6201859b02ee130a9d3c5cf0b861b1a9d2d10d0b020f8c0ec80450892461c3368714a747100c0b181eaa743166c0b281eca73f166c0b284c2a73b100c0b981eaa73715d49c453998aea4e249cbd1190b494e562ba9389272744642d347578b5204143ab880ca723021c08445618ace158428c538f83ce1dd63ba85a4a71b213c86083f9269e079c33b80df09b549362cc924d09b54e2e366814923894e261e680c70399390e233847f1c854e1e28184d2a70b0f8c38853398b024ce29b7c58126dd4e0e8af832ca70304dc199537f87824cea9bec0750a3d4dc62c09370a6970f6c9a5537b80ea118a8a3c57125f6451a9bcd15109d94dde0b481b6a6eb1f242a953738afe437a9b8c13726df0f8c0ec536d8da6327a9b5c57d26654da62069367a1761c729b2c0df23c54d8e39485b8a68f15f49a353618c5a08f29afc6b719bd4d7613e8814a6b713ac08d5359807e029276cc0cd1db14d5e1eb9120a6ab0f4c1bf8422a6a701cc11d42bd84fa089c15e5351907e436c1b3534f87f2164438f430f8f560c3a9a6c4b501754d2e09b81d4a693180c10f5307823a4c1a9a3c72722411e662be872723810a6e1e382f3040e0c343cc829aa68b180c10e47a58efa1e929a1c22705754d062bf91c0a67f0e7c187479d8a4206e20e7c79d2166073a99ec6070c061c5299dc27d052d1c0e32e85770e054ce61f19120a66f15dc8a35335852e0c443ccc7ab0f314cce39191c0a6634ba43e050a7846e4682337c6c5214d19ae337866b0bbd))) (q (q (ReplayFast.packedGroup 6 0x53ce20482df29e553f60a78346a9f7052426154f399e20ba4a7954f9810a14cc0cc54f3a9e631ac1e283ed08221efc860946b17424ea4a168ceca9e700141c68ef2a9074c5ca4154df8b224522a6dc57709761c02a69c0772499530e005823aa95349bc28b5483a24e4d4c26a4e379c6e092473f545f97b602a40428e1ca89f2a4ca35931114d250ce9d48acca6ff00fc1964c6594b22bb445fc0831c3922f65688c731752513c65e48ad85f60444196439f873e32f2377c3c50dfd196e3728d8c800b001409b936f29e518de3cd877a84a30aec0b5825085ef154438e42f596ba51ac5fa4251844a0daa071c7bf08250016002825107da061c31b838106ea520c3df87c1109e1daca1994ff0da61c74a0b85490dde22f459d8afb15be032c071912929a5038e06587bf109e1f041f686d30e3a1544a0b871b26221e5c3d694fb044e536c33c867b03f60bd417b834901c6055c3af91ff0cb64dfa377d413271230a231bc00504a20fb420887c129be2cec57d80cb01b23a4a262c6cd282d09461e183c115f5043e1d682fb01bb4694863400581ba53cc00282df06ea0e0414683dd07da061c45f84130f7e1f043e287c32182213c3d6876b0fca1e4c39d86672952517c63292df0da6089ca6d946b260a1c6c1a480e305e207ec08782f70cf219ec0ab875f04a20cd435786ef0c6e47fc4c194131179094641194a90da61c742a4854f040a0944127863701f603fc8ff86610cca13144564665839a152438e86d3196d037616f82e929e61994a7c8671023a0be41f684130f7e1f04860884f0ed603741e18b07262251ac5a18adf0b360594a0c840303e60da403986db047d037617c83dd0dee3194a35931101ba1af435f94c31736504c56f40dd85f20f7437b832f0e2a085c2b781cb15be2d0ca0c84032986037403985cf047d53e617488bf827204c408e83ed08261efc3e0884f0f5a1dac3339311196e1b4ca0b871d0a92072c45f88bb16862b7c8d293a08ccf0f0c58394fd1641199616f94f307ba53e417c832d04220cc435f86bd0dee530ca8045bf8cce16fc33255018ce20fb42098f8b0f7e0a9c8608f851d2612ec07e93e9173553e616f82e929f153ee3d6884f0f661b4c1a2c3450e3553e6a7c94f3196e104c3e0876b0f7e213ca7d94d387da2c1c36983c329a553ee20987c10ed61efc3d6884f07ba0fb4a7e95012a060cb417894faa9fb0fb4a7e5503840a104c3df884f0f8a1e4c3e0876b07da5404113824f29b603fc1538ebcaa032bb436994d3a9a60732a7cd4f308261f043b580bd0ce253d4a7c94ff96420f0ca5454f988261f043b594f9160e0f0c63254f988261efc3d683ed29f253f61c983c315da53ee3699304a9f3104c10287c50f261f043b594db01f6517c113824ea9b71f043b587bf07da536ca2f41b382ca06caa7bc59921b553d61ec9447065953ce0028cf082b7056c8d254f18ca60a5aa77c715275e0a1e1439490a723137c9c854eda91a145aa75c457094d53a607281e0a9cf491ca0954e58e0e43a49d754e384260cb2a70c205065d537e3b587f4a8e30f64158870506653b8ea3892d91dc5530e0e081632832100c1dd83690c5a0a0c8c0823ea95b04e41965483881650ac1e18afa8feb0f0ca3345358786504a1cfcbeb044e31ca002c00505be520a002d4df29861bf43958375070232dc00283c507da103c3df8be50f8a1e4c3698c6b0f5a089c1cf834901be52b40a49176800b04dc1828465078a0fb420787bf109e4b7c0e387c30e761f04421818725ba1b4c2a4871b0e0219dc329869b0c661bcc29a87f50eb2001478d54df878a0fb420787c10ed60f14a3354dd81fa3f02a6dc6d3073d52b6a6c94db010e18e41298c6b044e52b2a6dcc5d01ca2e4aa6ccbb301ca2d3aa6bc06900e206c2a6ac1a50985534e2a4871ca98f115c26a412da98e3042093c16908ba146a002c12d000a049aa68d417299f42fc0f252cfa82e4b3c0f254cd82ca50a2a65d10324a953262b790de83c306f4860879f03c21ecaa63d31d16b951ae2c8946aa4db058493654c580d20292a61c6fd1de71cac7c94ee1860a3b8477954ab96ba512456f51a581e646921cfc7ad0f3e089ca554345873e0ad41a254c187ea079aa5fc8430e0152ce9838b2aa47703d491d40f18af60f44a5981ca81d703c407554bd842a04e419954bb98a632945e89353296952e6102832ca96f3b949a98f6ca96b089c7b654b3a2064352a58d37f295f1e6c3b754ad81ca2dfaa55d305073e0aeaa54cb21282632ca632cb0728263192a53d19700164652a4bc6c1065d3bc698387769dcf07142b584d109ae116c07c4ee19a6e0a341ec82ab07763a04150829d1de20cb4a4b8ee10c9217bc019820f0f0a209433184bf28723b9a88dd11b0cc55296099813b0049528e0b19428a9430fac9f09422a93f181c360549da186079aa4dc3e907d62da2a4cd3b50985525e1d983a7065d03ae0758024a78f10c49e346ad85fa1ab2a4ac32f0662012c10f47678ece1f1aa49c5770af62ceaa48c4b30ca10cee17d802483c30aec19d81e0a91f1f043b594488e7b1cf43e3548d8ace1342a45cfb71eba09247b84eef9dc63b841248eeea9130124257548783b251fc0ed436da1ee0db41dd548587d60f9c5bf5433975e2f2c5f08aed07ce50caa37c3e928dd520e61690cd19c5) (ReplayFast.packedGroup 6 0x52ea599c25f290644b212fc66705d600145e88c531666097c65282272a023db2599c2eb000a0a049b88b2b18a6199c33886f707b22e2407294f305f22ccc8908cc90aba03241558e9296670be45c486f707b21a4477094b31b22542a333c28105d619c4a9f944f080654147c58667179629cca2f86d3285a3e4c7c88be90d221a649b08f8d1f0a3e247b685e308ae1fbea018f828ccf0a04a2784030ce20f64333858126de4c3438a832b0d3246ec7ab8f8928ae5502333c28105d619c4a9f944f2a0a3e2c20183e50dfa0a347c986910d32104c7c68f851f121efc3e086490bc6183442787ad0ed61984410882722b61fbc31c86672622139422684b728263e0c7c08c65092a2ccaa82c40317a2314ca829510a89f54fc1f282eb2a36513c5d98b4f0826550e861946aaa8309247b6544faa820a04175953f2a3619c47c583e50dfa0a347c986910d32104c7c68f890f7e19242f1860d2182213c3308821289e456c41486392622020c226867d1c3a3e0ca3580a908ae2e92aa0c2eb080d546e5e88ab318a6546c5c4553f85d654f60028ccea9e7314c5e894f3194954de0728e2a917f2f4445f8ab2a14f213c98e416782ce429aa38c3ff08454dfe78e937f00d60ecc91980a1042a00fca38541987b20eec14e832c84bf0be412f94188ce70f6435f86730e1d53ce11394b6a9a3005411d54b38b220fe417c83672a4e0b06366814929a10a06a79828105820ff466753d3819e02ea80cc3d128250d86a92877885830a04175901905820d54203825b29650b061749019044a53cc1758c5305020f945e891552a0a2e2420380e528d60d843bd93d30f462acc16080830cee135403980f9235600342cc80a119a605447075505880652ce9a9823b00ee45da9e9d01929e60bac629828107ca54145c4840701ca51ac1b087770ef61dac3a99537296606ba80cc2e9203253cc1758c5305022f449e98403194a089c3958f7ea7a7314c5c4840701ca0dd4559872b010638c4a8e8ef6a0330ba417594f305024f4c2018ca518a62f441139018aa7746948bb53d3a9e60bac629828107ca0eb45c4840701ca51ac3bb877b05d21d4c5e8953b1566020c9e9836b26fe3872a9dc76b2a0a53cca599537035e05ac66995398da24bcaa9bc11d026e2cac871c3d121c552ce14083ad2a0a53cca59553588b21352a99cc4916d2493c54955318cd652442ef552f844e3dfaa39c0e528e50a06a798281199d54b63698ca4a99f0fe42c894cf269d0a0616e8280aa57156ca2055298da232eaa93c2f906c954963b18196aa471674a90c4c300e2431aa8fc3d9027603440ea5517814248cc01f81d4a8ef07040f781ea9dc746940f54e3f8aaa156426d4e37979653645a78e2b8da64bca168c4570b321342150c03d01450a0614082a104b645541ae94f307b20bac6298bd11c560be41ba835b1566020c71b8e2f1c4233f467f8e0f09ee0eec66993a917120b440728e069c6f314c78e8b892a3a03943958ef69c57096c5e88c53044a08ec9a9807703d62e240728d391b22517477144a19c6e38fa150d4f3050251dc1b9837117a20dd4559808305f20f6414683050942386c67e8cff055651741dd8df91c320a8401982491c52389c2f7868f041e388c7158785097619244128662894353cc140947706e20dcc5e8837505f202a43958d8b1b1a3dfc155945d1d4e3dac1248fd309423f047d184b9199153b62cc94eca8ef0ba4a8b828129e60bac6298ca5044e35646ab945d1eaa51dc70d824d1eea1a647bf5477871a314c65282272a3e2e240728ee300d2465ca3b8cc8aa3f32949cf8cd30daa1b847be551d80d203e40068808aa2f53cc1758bd084bf0be4a8b81c105f20f640b1817326fe097c8dd829d1abe0eea896d12d18922dfc554951b81ca020c7728e1d2a1301a4a8a80a0a25b54247b682271526020c0a78e1d1e6a01ac896937eaa3301a40529515801a03e2a84d4b516d152ee79a8ee500e244b4a84513189da15b2872d255082a040a77fc58f07f24b7c0aa94ce9de30fdc988495fa34a0bec1dd428185d60ba4a8294f307b2314c4af8b8907ea0a048728eff05f244c45958ef128d544c61ec81bf026e0cb4153829d22613bfe62980e5194a4d849a986d31dfd4396a79895f18a62e2407290e5194a0be49e98366a9670f6403e8103017a4d2ca5950e5a9e60ba45e894b518a50a066298b8901ca2f441ec8ab301060a041128d91296e0be4a8a8cff2a16381a140c3d921ca0be41b2937f19fe381c67e83bb00e20a0407c537f87b201ac9bf80a0a1cb2f446298ca5297651ca4afc2e912be4394a89c2f902c6545ca0c50e585d25404a89415b8b3a130c0ad90c6a0331cac80c495fa9e60ba45e88ab30106257ca8082f921ca545e1b4862d047e01cc0f550e585f254540e083d902e6097c67f90e5237554561ec8f3326ff08549bf495fa9e60ba45e88ab30106314c4af950507b20fdca8982f906ce0d94366817302da05dc669858d2a2a2cac38e930710a554560e083d92a2a02848b48cff077554561ec821502760cb2a89d4f305d2314c5e89511a96a32926c8cd911a6d3b7603980771db922b645691a4aa1f0214661550d8d9a1c82a85c2d1077554266ae8ee5077601c48a75507801e0602a82d4f305d63352a81c06d23f9540611d935300ee07aaa7fc01501a9)) (q (ReplayFast.packedGroup 6 0x2a47f584650082010c7b58fa31f8212e427292951ffd526e94a84e48c9f0d740ed864f0f4a031c8abca5901062bb2327c1db07fe0d742108e311e3a3fac0218fa31f82466c25c8c2886bb1084753433d825a0dfc019835d22ae54cc06595612a6d05e60968305017a05e4a4d833d0c9e0914395825b04e609c41328f7f1fa638c47b586110bd200b41068783103218ec2458fc08c9f541419ec5550c9e00cc096837d07fe0cf4a9090c7047610847188f7f232a011c7b5824717c9526e096830529365414122872b04b609cc13882651efe3f4c7188f6b00b218442f4802d041a1e043c1878b103208c431d848d2a1f11e43698fcd1f66501c7f25505825a5406327838ca9e72acc0418bd0a9c7559c56854e1a46600f400a80d2a93702f40bc81c1025a0ffc71b9441027604cc2108d8d21ee037271bc03301b11e965428083175d0cf678e806b246505e6019835d02f20cf4a4d87a52ad10cf66298c1919aa32945c483f704fa0f3c19e4179825a00cc0bc435d825a0dfc1be95331c6e54dcab18b7f0da6089c2108fe506ba3dfa8cdc0c7233551661fb8a59150a2aa4539827d0da6089ca82879f0f5a0aeca2c8348a8bf1ac44075157aae22fd23fac6a3220e1b02327c12d00660dfc0bcc38105dd04b60bc9501025a160437b83db037e00cc9b7910d276e04cc3fa82f908064ea487b83bb0c9e02cc38a828b0d7a175c2e680250dba05cc1b447f5aa365404096910d017a4dbc9db93711f26455c0bc85810dee0f6c63583f704fa333c1e0942b0f82356ca7086910d7a1afc09981bf29c61674874945f234a1fd4ab584d4a9c7174c4a386df0da63e42a2fc59b234a4c223f9c7f309f11dee275856c85eb0f6c09d94e284a31a5c38a40dd8b3a43a406e417998d60bd413e9501025a455c886825117420fdc05e945f01ca09f4a3592f30ef6430436687530f461efc08182bb057e089433b836b2856543c3688cd30b3205e422b91aaa8bf0fdc072946b25e643043df84132a5909461fb800517120394a3592f30ef61b3436986d10f4632941288cd285eb31ac1fb803322ae306417a9411a182038a8abc12d0e4a3e4a40ac7790ec606521cfc3312ade455a096c12d1f2654040198815073e1caa984c4d709aa12cc984439f8b3a0ffca9086990d220bb4a2f839f04763db240acc6b025a3e4ca8d872b1f261a6434882ed2a020ffc13e881500665044a2fd3a905f20f6c0df859d21a6130ca9090c70a82545ca2f84d122aa4d441b384af08b21b747f986a3065d50461ed94110dc232dc1ed941119ce1b647c8541187fe50dc2cd9521218e545c06f941917c922f6ab792bb06591fd609991a503d90cf60de80e528d64bcc3bb877b0e6a1e8c19e82ba825b3e4c096872a8f4b526c1e084110f7e430445e90cd0f4a1fd45cd47a596d22a4ca6f8c48825b04b41fd8c6b07ee546c13e87a517414b3e2c883f9259d04b6a08803329e654cc1fb9573025953ce6398ba9197a0394a795573aa6609f440a8ce2a59f430442792ceaae30fdc0965411aa02437c2ac855526963e4c3489410aadf0cb43038330aadb1b3428f410f8b3a043aab5c0790301513617c944ca9c31e5ca70873487430e84a355569983230cc1e2955321860bd2aa1d5432aa50e863be83a0aacf020c5f55565844e2dfa3d2c0e50f49558e07283f70fea38dc3a68083020546be13e91aeaac332cc9278b9aaa6f2aa4a9b8a68aabf193c1dd4f439e86040aaaec03f027d556e42c877d284555664279416a8cf0f34063827d28ce52bea578296aaaf05dca9355558ed61f04aa9c3ed082105ee038817aaaa3020c0cc434587de213c3d683450f65538617894e10525553e03480a0aa9b031c140550faa1e2acaaa5c41121c24352aa4c3d32a2100ee25b803aaa8f020c5f2554587fe431a8d7c3cf0e0646bca22553f8c561b7aa8dc033185954463928422aa17167486955058ed2519aa80d50100665412475c3f704fa1bdc1e680c728ce1da43b790c10f3e1d4c3cd82970526194c89085550ab2157487b946b11d62d3ca8582bb048e040aa85c0df2886135aa82c0d92a0a2cec0658e92aa0b03640638e92a8cf0f34a33550180662bec06c80331852032474954ffa16621623d2d4b328d608943d254f39c562ea2a74d4e90ed152eea578292825b0bd43be88590259439606390e4a8bf15a405c84b325551e963d282baa89f17fc2fc869aa8333e24a5b824b1c3938260808e08a6ff1da4896c3f70feb4304a3546659c3a3db41258f88864f0c9c9b742818786103c3df87c1109e1dac332403385d20a0401987f51dc30f649b7832704bd1fd616f87f49b23105408447f585d600cca9f8ccf071a104c3df87c121821dac3fa8b0707d251aca168adf27522d0a6aed1970016460a599d233007a53fa40dc58126de0c9c38a4785a43e136a0b0c16122ed199e06f810486370f649b7831b04bf160488682ad0e2900ce16f825f050219c437e828d1f1600cc5d98a7328be11947c986910d323e347c486490cf6178c330863b104a206a019c28104be00cc3338f930d324dfc7c28e1d237604041538e928067199c14086710dee1bf41ec828d060a35747c58b3305f20eec1559419053a3a4c1978f57006617bc1078785104a16fc25f94391f012cce140825f0cce1bdc1ec8b33179629cca6c8b4f029e) (q (ReplayFast.packedGroup 6 0x1a4a8a80a282f7563c0bd559581a204d40ea559387123e4aac8c0410141563e00e801701f146068c0802101f1558626784a4a9c3081c5e8530faac24c3a0aec15d29c1563685e92dea1c343848ae52e3a5c61bcaa7dc59d29f5562e0aa918aa6070fdc98154998b365262ac4c3ff1e3951ae1fb946aab0f048459f52d5a5aa4d1438755859d2646d47ab5583877e0c42ac0c3bf0782300a1a2c17728510bde42782f7068955fe0249194aac30f2c2a8c84f2ac2154496e557da9e60a820b0d1a502c20092354c62b0d5155ee26f8108a9fb537c3bc87b129f9557e13e83c70e6953f636994fcaab715dc88454fd85e653f2aa6c3f92ab64c421bbc00d003a050a1b3d36f276e050a170d339270a0f8c37b81bf07fe51c4886936f06ee4adc17082e72abd0b0606f954c846b100411a83f90b224684160836686131e5c39a8309052943ee1e490faaaf31814363477387921dcca095577803e006407c52db87de4b6aabad0bb263954061fc950086030c041b352678aaa499a8f8c3ed23e155ce2bd9564aae3007406a4347868e0524a14556f877e554aab0c2f32ac155a622b84aca9cf0f0ca73550587865412ab3c3d12179559692392ecaac700f406a55618da60d12096c57b0259551e42793108f6f430442793e9269e037caa3430f861e1edaaa6c1490d9a19dc87c55478cee0b62aa1c0df25e5550635186dea22344440e4553d87ea550aa94c4f303c9546e31085deaa1f1a8c9d386de85a70b4c0e4550587da43ee87d92aea9c30bfc8d0518b87e61b648c592de909b43049f447738ee62134878412d825a43c2a54c03f0279512e1f8944a9d43170c3614e378af61e96975931c825b212c85992ec81cf003c00b80a08067007c00880d4800b00cc09680050dee0f743d282f90802039c0df858107760a14a18435daa823e22073c12d0f4a100417c8339000a0f7437b8033295238dc1ae82b31a4a0eec34b86990d220b1c1628e9f1d3a3a847488e810c22192402f80e70cf952a6019835d1dfb0364753432787ba0c9c21147a5825a44a43d24c658da654a23d2cefd295200143d2910d025a00cca8d950e8f4b54143d248bfaab21efa3d2d4a91dfa001401987a5071a4edc8de91951f0a387407f8ee48f4b3bf4a54803329c20e3445f8e1d290a3194aa687a49dfb54f409683fd26aa1c940024ebd9d7a391407d8efca2d745ac19a5507a9e6541c06b55378da64b92a99c00b027d53ce00a800b01ad52b610994aca9c716441fc81e4a9bb00f45c853e987f24fa2a47c63d08b212a2002c12d22520012071c3db11790016a4794a919aa00145688ba907d600cc61983c101c6102c3df90c1284633cc42794dd06e6538c096872b0b224fa43418e31282e079406f80a90d9a052422b924c81c704b4a6e840105f2523ca548cd517524b3c07154dda91e52a466a800515a22ea41f5803318660f04a808cbca9b3455ca55c0410659523ea5494d929561cac5d08d8b0cb60dcc1ba812d08020be4019948f07b60eec1628ef71f8203f407f8ea7237a38c2a47cd8b0cb600cc1b98375025a100417c859107f253ccaa3948f2182213c9f481e5282e0524366836f058e0c7c78d81891c625384a6e8ea6a9e70fe460c87a5078a554c71887bf29c2430475394dd27d152aea99812d05c652a409694d908020be401994ab174204b417c8401006654dc1e783db037e04b420082f929664b3c11b87bf2a2e554ca798cff058d52aeab08b5d171252ac1e79554aac354dc9679547879e1da43df94492aa62caaa9bcc19078a0fac20892cf0f7d54cea5494d9000a2e24002812d08020be4019953316560f6c45e8235296554ce0028033183204b420082f928924b3c3b448bd826e22f49a5552d959214cc66e551da14e2102a6cd4d9295254f4096951b85c60e32a47c3cf15662964a479552aa1f03641ae8e92aa0b0b8c0965501881e430ca6f47858f0a0b62a6ccef329530b94096546d95f6177aa33c5fd0bf20ccaa2cc457252b1664a5451f1a17a1c7a8cdc2852699455e196956f043d386e37d91f09c3305cc0b68024867f0fcc2c89417067e079257dc6f928d905e60228047066504b6019812d02f20dc41b982ee8c9f389c70d82491c310cf67488e9d1bf2092c47542818ab212d4a434179825a00cc18281790c9e091412d827304e20994140910d067a1a5c1ae88eb9d223a746fc8e8f1d323a7c01685e9041a122c3c1881927c90cf6886803306ba3a9a140c03302f20f7409688eb0d2e206c19e80bd18d62cfc1fb8281199d23ae19380d88c9f541419ec12d084204b41be837f02f20f74019832718d60cf43d29157082e519c329870f0d7a1afc475954728b10cf606c8417067a0d768cd8afb019230a219ecc6b1bf202a4a2b84651d220cf478e806b1fd6003c01f8041008606047438e8f1d2a13bc2fa84571d2e187403384550fb2447ca17433da8ae3a44a8e8e8101ca5594a6c4327864e4e120bcc12d02f20c741e9831f06420cf4122872b1ed63c6c7f180370be6501412d827304e21e043c387831efe3f4c718878b0e8a206402c86110462354ca87863a867b04b40bc83d32a0105e60968179067a0d743958ea704e238c40808fc086bb04b4a80833d82f204b41ae833d020210847e0433d82f20cf41ff8033025a0dfc1be864f0aaa130c1ae84211c62) (ReplayFast.packedGroup 6 0x46540ed45838a46262a167c0510b3e002c16783d9042a1a6425484ad0092013492b83b3075e453c196859d29aa150421093a907190bf69d689c0859f0144008800b00261a64254843f009a013c16783d30e4a10849c142cf88ca037c2cf872b07ba0b3c196833307660bf438294910bbe0bbc15980f70592199431892170d9a4bccae142cf8b3e1cac1ee86e50b761a5c16782ef0e2a0b3490943a98b4a200440190c10ed64fa431642fb8022004c14fc3dd275e1c5210cc5bb02765102028c8bd0d321a5c22b8075099a132c217859f00a2108417282eb07a61c9420c949722aa08641d4829f095e47642c1815b01f2563c77380b722620eec3328d651a4e35ec25f8ae8853f115c22c8075099a132c7f9829f01f23b9c05b949115f64604302858305f60cba14fc4cd085e22b426142198e4a0f4c22b84cd0996167c71c81c1098608648ec819f0b060a7a1cfd3ad13c90a7e17d839e8433457c25740518b3e10bc266807508b21a5c34c88bd0e561b941ee8051053e0bbc10c852123b2460c8cf925905620704b1083af0985467e2cf872b07ba1a5c0fe8217053a54c435e919f0e2a2bec2ab856f07ca1ab49bcc6cd1fcf1624a0f4219885e01d434b8699117a167c22b86e50e560f74028829f043212ba14fc0ef059a0b7c16282c90752355c19d42198b3e1cac1ee8075099a10bc8aa82ef256249640e0859f0e560f7437286990d2e0864b1084c303620ebc7f6803324ad0866076945301aa35e2028c3dd08b21334217859f00223f9c25791d900a20b3416f82c5050e53bc06c855d2bf22bec10c85de80a304e400883dd05de38e410a8051053e52449d794bd066a0eb4a6a4fe780220f74024843f009e3f9c17782cd058a0b241438d5728d93f9e1ee804928c60ac414193ae917b0f6c34b845708b21334265842f0b3e22f4392858126f21c5401193af29de194414182ee917b0f6c34c869701be167c395842105ca0bac8aa8fe7026e437c45e934b037215bc17c80bd232a14840238e3313da38cc5e3c757275a2f1a7f3d15508ae01d42cf91d928a612bc7f38e352c464654af3562387b604ec02481d4a2af087c8ab562181da49b40f490f6ac3f15d44e442fb85f644c29e7c5c7279d586e3368448a2bf003c026804f0b060cb4898c3b505fa44c28abd15722be0cca9c1d38306654de60df872b2c3616049bc8714ac3b0fe49e4561b837e1cac37285810ad9586657e93c4ac2f07f40ff82788c5b585c4e843638c5a0d8ca065617936e4ef44ee53cb81922b525d3cb5b174e19745cc47d585f61f523bac5c32795078e2c5877503c558564e789e713720f0c8d956139c4612147cb56118ae615c451f435d86ba3d5a90bcfa51ee2522c90b560f95c6522c080864e9c73003400580f895c72ba406480cb15c52b9e71c8ae717aa03244f4560d89c232fab05d60b0a5e2952b05c53114a157967e195e50c1a3f1a47ec52111f958260dc81b702620612b03c5730aea2d02823d0451c8e40541259046ac0b14b44b356038a5a2cc2943c76b277935f683e909508f2399a47eca6f037204e409880250a5a23f26bccfc31c4a579c1258f729aeb3d5c1488f8a9aaf35e46be8d6d1aea355c67e8d250bc601641259286ac03092c3f455ff875a0e8c19a55fd85f60cd2afdc03f066957e609c805095fb0f0c1e083c515f957d67728f8501fa3a4aaf9c3e92b49381e70395f32bea3a62a29c53128a557de19e8e0701fa57d607d8e22abe703f407f8df8abe301bcaf7c0410149381e7758e810202381aaf6cfc51dda3ed474d8f991f8612ec07e847d1461577e2c5877503c956be1f5949ca98b0914182838104b623acaf385312b5e573aa29c523158d408602094c4a02f0c74a29500d980e286c9cc8b189fef06c419181b690ff14c443f4fe79fe656442574e39abbe27a2719cff71c6609241268e389c6738cc1258fe69fef3fdc80b82471c913fb609c8131234938f627184dd13d538d68068e350492093471e4e359c6a092c7f6500da01a39c4123902094df14c42968a6e92bf07041ec90f7053a08544af55eb8c0a1b02a31c3d900920134a3155e98ffa0cbaad7d5af0a46031c52b55e79d363f0c7da8fc71ee63f1471285e300b24a1aaf2cfc31f323a6c3f48fb4abc7148c66655e1965e42dc60e55df8eae2f52285c50b246957760b2853b0a2d576e50484dd141557662b985711739575e2b98571199557562718cdaaba70f6c0df833ba1ee0cec1dd55d18f7a169aae7c0e908ae57362968a32ab97173c2e186c0a92f07f41019496ab9314c4532531f878a4c7a3abc4e10ead525e2ee85cb292d571e2c583eb28295716ae293c907e256d650d8c072b6a3282ae2cb5513b256d45c155c3969613844e75047a02a411c75f903b208a40b430b87e8ab8314c455855bf87ea4f22aded33713c156ee27184e118ad56e62968cc0ab6f13845ea55b589c2032c3ab530587de4c12ad9c5730ae23392ad8c557023556be2918a82a71f162c1f5938eab5b159c26d55ab8a621bcaad4c3c1078a280a5ecc5230a5a2f62a2dc01528b5569e00b800b028956969de90ef2855568e1f690bda17a4c4240ac151102a508aa7ec3f329f95686179955eab3f46d496881d4ab3b081c7fc436182a20d82acdc6070d8556663628fe32b2f33c435b8c96a30355dc8c085deaa2b))))) (q (q (q (ReplayFast.packedGroup 6 0x6d2a0fc58907da0f04389541b87ba506a9bcc59d00a20c142cf93792a8a44a4348869905de1354122838104b6099406c91d92bce57dcae7541ba9ca1c52a0cc547274214faa00c58907da1c4a9bcc59d00a2167c9bc53f3898e104a9bcc3db218e206c1ff872aa42f007400780d6a2d712fc74c515f8b021c527fbc59f0e553b9e95884a880a31a440284ee187da450a71ac5630ad213426aec3d118352b9e27084e3165d28760fe820124ad275e9d689d693b714b429889ac92bf1164318487fa2be4eb450e4757890a419a1bed3ad13ed0d360e0944c863738d44ed42cd9c7a21fc4388fc72915097e43784dd10d5014616682eb00a103a6a5281d880a30b342cf872b0ce2014406f869905d20b7c0748e390886097c290854726e22ba46ae837d1f6e388c7738f8504960dd49a98f7084bf38e422180df04be4dc45748d5d063656e49bc8fb91f2e3a64ae384bf172d097e12f8ae906364de41a6431b86fa3ed212fc3d91dc2097c9b7832b1c7a46ec53740e9859a0b7c17486990b3e1cac37283d900a2037c2ce80ed01d214842a3853f21a64dc49cf9353075e0c6c92b80bd01aa01243ab8fb71c46522c7cb848515cd0c6e2ce93d901e603b40fe821522d61f5401240e98b3a4f6407980ed06362ba44af8ff71c7a5814adc916b0362104c0b287c701d21ef4823cfc721b93fde0fe821524da3fda4afc95f1c7a4de45378fb728ea388a71ece251f863ed47af824d1c79257e06f912b12be100c1c69353283229bc823431b83820f64770831b04be4dbc88682ab0d7a5294195840303fe174c71986df242d4fbea308660a6f33f1cae651dd8ae233128e4d3ad193d455e2b88c60a21f4e6456b4d57878a554a5e3c6030ce9276e7da8e251f86122c5e3437d9aae455c26e89db271e289a0bcc17923290b361be82cd07020914028919f23921c949b88ae901b21a5c34c82e31dce4de44e291dd2b713b9e7dd8e231d323e5c7db8fb9005212fc242860d24fe443c9f947d589d61f52504c3c12aa527164e28a0913fa13744fd4a09879a3b9c26e8a272be62822773cee7145127164e384dd13894de627184e12b76578465f51c9859a167c176872aa2af58744ee4d5789c61384b0e8b8c939f15c451d433da966273a166c05122ae1c94166869905de0b248e442cda2ae1c941ee86f706fa037c18283750d2e1a6417780f7059a0b14164937915d203646ab901707760cf418b960f0e2a16ecae782fd2b8a4e0e1e18ee6a6f30f7437b81bf0b020eec18b8714a3bb27fc5068a3b2be627228abc37d00a2167c39583d306fe1a6417291572393199471e8f84a31305aca93516b8b3a4f647f650478cca38f457396131f6d1336a46851e86fb01442cf837d0d321334176872b048a167c2a3919f22d6036482395e4a2d70f748b55157a3924622266c6990d2e0df42cf80510a8e13341ee872505de0b248b5866501b229bcaf344cd8d321a5c1be80510b3e1cac1e982e508321334823d5cd1f8e3e12266c59f0a8e13342dd947d01b2411c71c958f027e455c2e391891af1411e26685bb28fa03642cf854701e647746bc44cda92e467c2cf854722aa133406c8d78899b455403a84cd232e411a266c075099a10bc07684c3294a20fc0ea9195008e38d490bd0411c7b38f4adb89e8a42756f44e851dd847e173c8c4519fa2561104399860506654626039823f26a6170c17c86c1292945ae2c0910d016250c28afc4dd22634eb450f50158bfe477433a4f73a92a173c36048eb8bf217f4197437d8b3e01442a383051ee609141be872b0d2e1a6412d8265016e2ba406c8d7911d656e4ae684130f8e1ef480a90dd8b12169a80ad60b09c2138ca0047578eae28cc26e8a3a8eaf1d5c7e250078b12506a7e3c4e11f8b138c66b4f738b3e1a5c34c84210e561b941c682ef07ba0be416682c505920eec9f78d56963f588c221434dab72571cae440b7a21a4edc8ca405180a20ba405b421987e646241a640b780a2190c05b84ad04320e042cf82ed0e560f7429084a90b76037c7b989e5295a2ba417c8b1e9ee7014405b82190b3e0bb439583dd0b76437210cc59f00a20bb439583dd0d2e02dc2dd87150d7e190c256852109520b8c06f85410892086471c8ae927522c7a7a2c3e51fcd3b9e2c483ed22950c661f6931e816f0144171869705da037c2cf872b0dca0c6429091d926e202dc5748b1e816f0e0429083dd08b201d4266842f05f2434cabb80f91dce02dca4883bb275e0f9438a916b065e15bc0cf825726f20daa58fd3ad0b12169440687c92b6a0fb48a5942b07862bc218cc59f00a20bb4395845705c61a5c321824508ca12bc7a2838103722c7c18c82f9224e09e27a2c59f0e561bf4a298fc31f6a3f1c7e2860d0c92178c31d88191046197c25d93a501b23a6a5e3cfc31c4a3f147b98f5f0bc64f940169006963f0e041ee94ad163e1c1c4f24b1f87ba4ac41974afb9e8a412c1a1901495d315d42b88b36821f013ca314051821e0bac02848ad8da62c7a167c523173d014616780510b76167c395869913ca12a21d4c57112f1043e2cf80510b760b3c45686990952279439583d32c0e12b42908ff3085a037c2108449292e170c302832f05f2043ca408e330752583c5e349e587ba586c38a86bf08910ea62c49607075122f62b893ac915b0b3c02885bb07b6) (ReplayFast.packedGroup 6 0x1be437b949e9b47584c6d1923d1b5658543738dacac2b1be4b045613885e1bec2b483b90ac6156c0fe86eb1b5a1aa430386ed1b5554fe37c953eac1f09946af560ba47a345ab04c62b0a0a1b72b02cdcb0dda370a8f9c5e7090a47caacdc4851b8148f637c86f7064a566a8f2d1e524791e3e3c7917caa371bec37c842f2a3557e602382a7232957de37d85690772158c2ad8dcd1b7e10bc35455ed8df21bdc36040298052040404655e98c2218eaaf3c4bf08715796232912aabc31b4462355d1aba2370c23e8dd6aba312042438dc0ab9f16cc37255c58bd612dc21b549b807612dca4d55c387aa0752331c6490522198a117c611045d56fe23e8e1eab7b193c126824b1ea915361f685730a990e562088395057d56de1f5858b0e2556d62cb83ff098556b601b85f3041d4876035803f2439569e03480a2a7d700b49f5517d8c3a45f2a99c615101d54c68ad8454aa573d5c7b682471c39491e92390b0a6cf0fb42c693671aad5256a4a932c8abf157c2d85527ab4e4d62a0ec589283953be00b9532a9cb0f4ca368422a98b0f5c38754c18a6216a2a4cc3ff293152fe0a783f12bbd15361e2854d284d20de41b86eea96714b42d454938b52131caa95469a7e64bd2a31c3f9262150661df840ea823161c29185a48c4701cc3114e3d9c7a1352a02c3f71fcd1f561e187d4a7b70fc4a34415d86f605729c6c3d528e14e1e2b99492a33700dca02468581de466a143c685050d0c1e01b83068f6b092c3da533f878e4cfa9a8c599270d4c262c8938c9fd301947f447eb80e21faa41ec425107949c60df83232a56405a620c3f3188145061e182fca263200ca1351038b1245042d24d798a0e2f626b9c5d10ba652926aece5108fa39c2537c53114b9287619790d10659275e1e786fe938b0e8c1b44831a66e2bca3eac3cd1ab919461e294be867b4ef460342fda48e073217dd41127d10a2609887d48503213c77840518b3e0144140869109aa4764348805124ce437c2cf805105021a4434b833d0e560bf493394bd0d7a1afc1ee89d709aa10bc34c82fb143a0bbc1c0828885fb1354a9a845f0a7d0a265749267297a1af41ee84d5085e148417780d92c2e381c17e82f9295a3e144e284590a76116c14f86dd096619441d78289106248e24ebc2e30d221a5c14382df067a014493384d50d320a0429082fb0b3e1cac4eb926721bd275e2178ae901b2381cb0a82fd06ea46ec33281fd0c5e0a7a19ec0510d22499c26a869905020bec2cf872505d6108417282ed0832476429090df2c0e03648aa86651c0e0cf247ec0e52b7d160e8819336880f1c0442587bd284d0df61f5942285fb587c4eb82fd0b164e5a17ec37d05fa4ef4898432ba66e27e218dc0e529810b362cf854685030a0417582cd0502014418286910d2e1a6417482df09aa499c2179155080e06e40db8139026201e48b4866506365244217859f0e5652f419585832c0a23f422f829e8b0710bc22c84570b060a7a203c28105be0ba4348805109aa455434c8697059a0c14332831b14de115ca29431b9af20a9c18d42cd85020bec028859f0d221a5c34c82eb05d20b7c26a926722aa2aec16683750e56101ca5e8d73062e573c70393db0555287650e82829ae70c146b9945d06350b3614082eb0d22014426a842f05be0ba48aa92670d321a5c182859f0e5652f419286bf0d7a0c6ca29859908ae0b349844abb8ac615a426b49e58d1a135240dc5990a2d0a0634886990502206c0dc8131027206dc17d805109aa10bc03c89e507a61c94a4b8025038a12d426b943f0ac6582417c83fb05ca0bb41dd935122aa0a24a9a84af24e23fccaf448fda1b623f24f2c59f00a2206c1408699037204dc4f2926709aa1cac34b94bd0d7e2aea4f2d267037204e425789e50e554f1e2af95ac97b301e423148fd84f22f62140c69105010e7ea7981da867b455419e428191fa0144a2984d52b9e117c22b8e0701b20f6c140433d867a0e7a140d26703b6135414094f31c7b50fc23148fd9f0e206e34880510b3e1a5c34c842109aa499c39583dd297a1afc47e881b1577036422095ed1c0e573a47ec3dd1036135422b9267297a1afc19294b301b20a1ca6282ee85f71a4417d410f821e110a141c5df050654c217dc0510b3e0beca0c88fc943b00cc50e48fd80a21674aa2805109aa01442ce82fb1c7a2aec9e3869905d20b7c26b9463096a45dc332807911fa3e1aa26c58907da506e1e187129c7b014471e84d4a00f4c9c6574e3d9576167c395867105f601442ce83d909ae1564a5e83250d320ba440d8ae91c7a56e4ae784131f8e401a17dc0510b3a2aec2cf953509ae13542ac8569096612d4aa283d90b3a07043958671297a506c17d86bf143a112406a869926e2476425753798b86118a55dc6971575431689482ee957701442ce95450d22135c25985690ab24f1c34c93790382167c39583dd297a1afc35e8abb218a539498495350a7d43160e0961721ee10141774abb8b3e01442ce95450e561a4426b8559297a1af435f84b309aa4f1c34c9379296644a417790c52c2e4c2455d8f86a18b0bbca31961704f24314a2654bd87ba1c52a59c4af2a6a0bec2245495aba22162a0ed41d0b4d523632e8ecca90316249965475896a134aa36c3ad07460cbaa31d1270252436aa26c3dd0ab212d438a926d0656)) (q (ReplayFast.packedGroup 6 0x23642bd898f0b4925fe291897f09c221da4c7c523131d2f1e1e8876b1086536c92a48d9885a10bc25284a70036004c21885db0866190c8e182d1103602840b59100912714c4449482790c6138446c46fb897212dc37d47558d5e047407846fba9964f8a354c42f085a122423b905c86ab00f4a44434f86aa0d3a335c12115d5181e03692088b7b015407f848b011913d63c5915b254a08c2278c5e90c7500d62f68034887310e47e18fb508e23e9a273c4e71e6e13d47d844e789e613c479f443988723edc23a8fa48873121c2378fa88127119c049803a886b0f443aa93e28773158c2ad95ce876f4ac4b078d3b076e455403d8d16876f0ee469d949f076e346c21a85bd1b8a00bc2f684b708721f443f684e71a76527c1db8d1b01fe040469f95f91a6116f61dc83b71a3610d42de8da104964f9440b878b0c0e12ec69695f91a7a49e46e486911b9d181e69d949f076e01f421a960f17aa12bc2908dc28b7b346c1dc8d3b076e10d4912911f10324f946d18d9e877334eca4f842f076e346c21a960f0df61be40fe83b928be371c6f5802f097234cc02385bd1be2189c2ef86071be619ac6d3824b00b257e41538d41043603fc0468743223e45846a583231b7119aea2f8d3b0b7a37c4b07807b23b516f6a2f8d3b0b7a369cb0791550cee2aea2ded45f1a360ee46e384b91a6634eca4f8deb076e00bc21a824b22e657e46a043b99a76527c41383b700fa34eca4f83b9095e34eca2f8db9247a34aa1dccd3b293e0edc21a960f0ad22f54a2f8deb0496369c8aa862f00f6476c1648e3c876f0ee41db949f1a164b041468dbf0bfa346c21a960f28be3fbc6e98d2f0bda12dc01a87d1104a0d643478dd487730edc6b585bd1a0e0ee4a2f8d1287730edc0fe8d29195210bc37c81fd1b560ee437686eb1be637d45e3862b0cd50ee621786fb0ad20ee42b1855b03fa378c6f286030dce1aa46f34ca98082346c21a960f07620ed424c92631a1e34748e9921f0972353c6548d590686361a68ed60f1af636d46934d078b7a209ea2f8dea8b7b16f44138d071aed345e8ed8abb85922aea687c06f0932498c05391d3035a0da2683cd7f03fa1be437d842f0c4e177c303806f0082583c6838499014e06b46af4d079a0e1a446f44d078dda1a446fb48278b7a10bc37d86f903fa344468a86270bbe181c397cd170dce1bb468c96151a1d16f668d84352c1e19242de8d111a12178c30684b70e5e33dc93a87cd0fa220943f6865f2ba233e44138d0305924552413cd09084a07dc4078d070d62582a397c6772bf22aea2dec5bd0e5e181c68e8499104e581268ed60f2be1209e39786070b7a19dc32985630ab61bdc24c869b104e546c21085b30e55209e68d84b7084a18342f18649086a1bdc6f2843712e6372c672472f8b7a0104b07821f054e0edc0fe8d1d0082583c10f828d0ac610bc0fe855b0df615a41dc86a90bc601bc68d84b706b2209c3e992750e5e34d401c86eb22ca348424c92308b7b010468d8649086a583c6e285ed096e36c410f8fef051a16f46984db18c0e37b468d8dc5096e17b42128649086a57144b987cd1b62203c30b86131b4a37bc92e8db69b631bdc3588ce49a9301ac9fa4d43a422455269dc3b71ad534ae6f986e72c2a3f5a694cdc70c0634766d895f69a370edc6e8949f1bb2241c91e8db2978f1bec37b8bc6920f377437386ed1bbe58546eb45bda23600d21dbcd6f2bce1a3c2de95e7120e112cb0785690ac6352468d8d43076e57e4694824b19ee378469543b7ac1e0edc1d88d1d054e34ec8da927101b1350e22585690ac64fb268dc44b0ad2158c6988047054e465426945bdabce359422584352c1e15a42b1945f0d2235242de8deb1b4a17b404980348b7b158c2b4960f0896579c6a48d6500c249d488f88191b7a35942f3860f089610d4b078d431bc2346a030c06101fa16f2af3c44b1c69574625d80fd09cd517e37d86f70c060aa433a4de1808201a440480a5035a1292483c9071ac9376e030923e9a930b5c26949079a9217f421a960f03fa1bec37c8bd7120e57b26a4cddb1a9210d4b0795e72ba237626edcd49086a517c6ed8de11bb2579e3079282a8bf10d4b07945f2bce2f5c48395ef2c1237aaaf7d60f0df61be40fe8db50c0634c4af6c63d0bbd579eb0784b917b9517e6a4860f086a4a0a6a4cd491add00d601a95e69bc31a4c6f04d499a9257b425b84b92bde517ab04c5fd2c1e3fbc69955ef8096583c2fe8fef2c1e4a84699545f897212dca2f8d2b2c1e36d46dc545fac1e112c21a8bd728be12a2af6d60f17b93526b078d4917ba583c25b84b91a9636d469055d1896e2f72a8dc6ed1b75346e68d863aa8bf010419181a71b5f039c0a146d78dae47fa68dcd1b049636ba92dc04b24b5459637395ed1bc9372ea2f87cc9b831f348ad8450886b11946e5912b086a4594239846d1b81459668684671a1110d66e58465225610d46858dbf08fe37426e6d1651a1a11e46e84dcb9b9601a42b184350ad2134a6e5c4652c1e57ba21ac4652c1e10d4af8951a886b372ca4f84352bca37126e5c43508ca12348958dc38df2370c6d896091b9936c63738db1247a372aa8dc4352bca342221ad51b08fa121421a84652c1e3434ae8804100de029c0d68db2aa3735dca4fc1fd0bfa546a912c02f0e5d36b6912808e9b57) (q (ReplayFast.packedGroup 6 0x25b2218c013085e135406f84312a72224a433c5231fcd10c6217801309aa037c21882d110ce21d417d88e6912721d4470487b8b124cba43bc3c3073121d6009842f0862167426843a985f24b3a06dc0db0042265206dc89301b625649f983a9284d21ae2ba938290d34fcca60486781b62562432d0c1109e16ac695932c90c70f0caa9485f8ab6158c2db485da9aa51c237dc3fb0df5209e2c48d208f3325c499346fb86e248e22edc5990a3d175e1fc94228ba31284123824d204517266968f6a8b5b0d441dd4565818e3a9a269c523273110b6884852325f50e860de83f907410e5629885a484bf39bc123901e81b710bc00984d5086213442ce85d70ba217242ed82e5230100860098d16803743fc99b40138026097c46c89948027266c12f89950026165469d401392f20e54175825f132a22d43cc83950e52172400d8013085a008406d868f05da476c10f84d301921bec2d684b710ba159237dc0130b92087c2eb86750042036c2168ecd104e1bea269c0130b92087c2eb86750042036c21684d310f6219c432865d104d1e6612f89950f320e5612f8995072a15bc42f88af0af64ccc4c4485f872a15bc12f89950aee15e499988c2872b0e544ac485d9d8e3ad41248eaa904f209c42e8249200212e4759485da0ee12e476b4827a03a12e475d46fb8026008406d8903113e3b6447945ad8026172410f8f5d085a15942d68291123212fc80d824920d116b675b82491d951596481890d0cba23ca1cac25f132a0e54413885f0786159437d85ad10f621ac43a853d0a6e218c42e94a110ed209e434886f0df6209a437c3ed228121a612f89950aca22bc26f88a90a6e50b445c482784be265441388af1312031c9898918904f097c4ca80c90196228a269c85f0042004c06a887b10de175c2e488670cea0334a46425f84be0e563488fc084bf162433b842f003610c4010839510de15c4341886907ee1c7c42c87bd04be03e42698599282221da12fc6770b120e54437868310d20fdc38f88590f7a15c4a13825f085e006c009842d0866148425284a70c86028469e897e872b162433b842f08621384341892b07ee1c7c42b885910b61e8c3be87c928d6209c2ce84d301be25941ca895292cb1384341892b0cee16241fb871f10b21df4a3588270b3a097c1ff84c3085e006c009842d0d1e0bb425484a50346028212fc25f09c2138c4b24dc989c23f026e3c4b9096e3a7a6e2c3eb2855370e82c90510dce416a6dfcf9722d63ee26dec0df27d136e686193c49b6f15d41e195b68fcf15cc1e295b68d531f9c403453f8a7e1aa26dac0cb1d4d36ce2a08fcc9b634ba44014dab86e2108a6d3d0c10635368e20181632471094612893849b4316041f18d7b26711c3e1f086710e1d367e1f092fc9aff55540e54d7b8ce250c26b7c7251ad719c49ab4d6990761bd26a0c3ed1a8135961f181dc9a670f4c6994d639f06387423c8f889a9711b47134d41877e42f269fc6d121fa505a69ec59b2bb934ee37b81bf0b0243a269ad0ef039534ce17c8371066134c61e283989a5f0fb47f34d2d9c62091c7bf4d2b829234a6366851a8e2713843894d2189c2169a68ec71d12e344fc2d148a391864c4c45145658aca34a42dc494d84de088243ac57d0dee10c42198d1c8acb1aa46908d2b129a0fb4217843110ea07042b281bf11a622a41e1841126121efa43ac9710afa1bdc43a49718d5225c4695c42f085a129268ec1c11a393486354842f085a12942dc872712e323644b84d1b8b26145a687c3ff25711aa63548d2b08de346c6908d0e9a5710b468d842f1f29343e217842d1a1e4184243905c9a1f11d42379068995315f42c985b08d5332a435482751a1e3f0a68ec5970ad9343e687846b085a3e62687c42f1f4d32a62178fa708ca17442e48645085a3f0c2358f988d531aa4217842d1952394472e84671ccd32a6217842d195211cc23f905e995310bc216906708da41f24b5d53725b9236637d88d90afe22d246cd1c11a1e1bec4b587291952347446c4ca98df625ac6878ca9085e10b42528d298d1a345a46ccca90b5a10bc2188433115225342bf927307da15b446985850b264d3c4b688d910b21b443be8fcb2a523ec268ec6771a2f16549ec4d0f885e10c42b18d8d0d2213424b5c1bf116916b6217842d12d6345c2d693ff1ad2119c6874d17885e35ac23584671a4235da2d6cd1712d610c42198d1b0b5a16bc2b64d1b885e347469084389a2f25ac2178fb31a2e11a46878fcc92d725ac217842d1aca3e8c7ca8d6308de32a47cc46fb885a346c7cb86fb1a363484694846b1f6d34a668d842f1f49348634c8fc09a3b11ec2338fa69a371bec68d86991a2d346e217842d1a363e542388f9a9a37119c23e8fa89a2f10bc2168fa308ce3eca354c6a9085e10b468b8e4d08de393a68bc47b08d2396a354c4830d51160e17c83d9264907ee2c193bc83f307e40fd87349a1f35b46b78ca91f8121d62ca90e88df7004c0e3802101aa1bec4bc887501923a62683c3d305f20dc4983498f81924b5a4b5c42d1f2d23662e885db0db91bee4b586fb131e236421689951aca3e8c6b18ca98b5e16b4874498f91b214842bd8979178e44c237dc6fb12f1236646c85b911b2263c3e083d10e52554c4ac48d991b226525eac4bb1f3923662c488d91006263e5e3897891b3) (ReplayFast.packedGroup 6 0xc2c0a18e869103221c35b8898827b07f474785cb0022008c2ee813d1d0e00dc1b6830b0d8e3a8a1b6c1ff1d2207f4747824504e609c474e8df90bd2184402c90ce82c737640ff8011003207f400f836d11e223dc44080d31d1e3a4412381631bf2231c48880a0910337641b688f711e200441008019003e35540b182ef118e100448888810142020c48a8cff12810db61b688fb9bb223de008801f01ae3a4a1b6cdd903fe004400c81fd1bae3a3c748836d0492091c74e8df91e3e3ac434a8e971d2a3a640498e9e86db37646eb8d251a4e36042e985cb0bba080c47a840106da23dc1eb88fb221a227475389790e4615d448448f79b0223d42008dd91bae349c47b83711ba623ea47bcdd91bae23dc48585cb0bba1b0c35b8ea29bc3265c6efc6b71269375e008801f01ad35560df85cb03fe004410080190bba080c0fe8d549b0337642e581ff0022080400c85dd040607f400f82b31bae034c0df922b1aab0fec1ea837906e20eec05086f71aaa356467f86c3048e360447b86b71215375e6938d251bae0bba6eed5af08250bee07282fa9bb3246c06589749baf0fec6eac41b21ed2456122838e922307fc100837506f22444177891508020fac1df840b0f6e1efa0b1c4032752174c0ff85dd040637540b186dd06dd37560e08245002200640508881010633fc87b841b2189374e00f8019002208044a080d303fe07f47498e8f1d2234941b9837521ee02841ee8df9048e242c478947b113937463698a229b9f001451b4dcd800a27ba6e5c015001603522d6c3ff0b2e5484ada943b03821bdc1eb93470e4e108c90285ac9b534f840f24d9d9f223e1c3758f889b370fac9f0831a9b33054429295de9b2b19746854d8f8f9250aa6bfc4e1281d35de27085712b6d353e2028bc49a774a5426a8d2d829219dca674d2b8a8e3f32690c5250b49344e1ea857f258a344c0ec4d1989d605bc28c44c7898e169268bc3ed2622345685d88629a2756d44c4943a9a1b162c18d4d0b878a4c6a684c457103533ee400884f28c533e61e18d7e99ef04743b590e28ecf06643b3840e8e7b1cf40844cf5878a4f12645c3ed077e55ca5e2c59724ca004c2614bad878a528255dc35b28ad266e016824700b24fc411849958136025c012498981620114009497fa18e0e8c0ed4979a8f24e22326c57d0b2e0f8c0ec92c5276e499426180b10025189631291210c9a051a4b6c12128f207221dcc189077125967df8ef501fe38ba20ac103082a0732018d0e3006249524acc62905960d3c11e4013802643224a9c013293103a600980e88507004c141429f80260a7a4a6c0131fd90cee009833a9283004cae9492b8026529248cc0131c3105860098160921b004c9364907802654ea481c013288523ce0098ee282b7004c0ad48e7802648ea470c013234903ae00980ea86db004c1b648c380264c6245cc013276920be00993b08fd7004c9d747b580261faa3c4c01322d1051e00981468bbf004c2ef402580260092397c4272a651c5e15691948dcb01643da822e8daf03fc3eb46a184ae3fea325c0411299101e2b98406877300b402b808e868304440cd803f1d5900060008d5e845f01649f5422da2b61132031c8b92335001e1648bac800336341db872f000217a42f1822c800300046c688e107721cbc01d80071ab2016419c83b700c657a440c8817103a1e0c8ad874508420d041178d9c868301641db953f0dc213bc8be8d95045f00b41068789011d018e470872f000200ec369800680770edc125824d1b1d001e000872f077236344708691076e00ec6cd8da90c220164003403b80021cbc1dc8d8d076e18340318059046200ec3c5881727ca08b634b8d9880c723846ac403b8c1a001e118878b102e13c2000c013045e1cbc1dc8d8d11c21a441db8d0d1a0634546808cf5084207dc30885e9049213c4a018819102e342c88f87830f16017c67c8075118602f405886e5000e0004031820d0f9633ec1e3883f1a320d0411682b50c960acc8cb81770d2e118c68985d300761fac0248d088c97327c38b8679081a47fc3df86a10f650d061e3800703ee0d0417986d70c96192495e46e5876e3404124861109e220643c188c30162205c3c58231067254fc68c882f19f610842b1855b0dca16cc0d28507071a0ba4a8348c3876e340467b820b0d2e344a117c72f0772363447086910ad2158c46184d680bf0ae402f822e91870edc1d58563076201a4935842104e2353c2618d591aaa018c92c85e904920acc117472f918635da1dcc8c31aee3634397842107711cbe8f4872f11ce23cc245847d1a1123ceacd8d0c8e5f3734397848b120d239e37c86f72bd523866c6869104b638d455d915491b315ec8a048d3876e3552461c6991b1922e6a988780916b1b4c5e248af807e01ac0cd80a29153170c36e48a3a6be4bfc64542fd87d60f0c2ba82fc913f44e4861946a9127117c926487587660e9c196466b9e6a38740c48f068bb719ac5dd4433a7ee55e438a442f801e472a180c6a30601036e06d842f1d9212dc762442f897612fc83340dba12e3b4c25c9072804304dc99240138042004c44940218d9a008436989408043008406d842f086605ac2ed453f877e524a218c37520090086218802110ea227c29f88d2913f227c009d2f301be004c21784d4913f1b4401084310a7e)))) (q (q (ReplayFast.packedGroup 6 0x15c164845392ca4a121adc6110c1a3df47ee807b041f096c8ed408f9f221f2c7e88f191f9602b4717808f01873da4027890f1a85023e02d860f0896063c246802b1b0617a4126808f0e861d047f2878322b6108410684530e960c1427383071efa096c1ad8386815b3f2c3e58fd11e32010c6f88f690bd237cc28e8fb10c1e3e447f282711bea10843ec87dd0fc21d643c187610f2202b479f81a124820e347be8339049247ba056c03703ea0434032818b09e648bc7f48339015a0e1c182820f024a0a3406181c701a63a926fac7cb1fa2183c021874b1fd63cfa28ecfcb0f9614747e84df38f963f442438fbe9be31f2c7e88fcb1f2202ac6a1451d8a3a350e3768fe08dcb1b9475246d7a0163f72045c4730dad015602a808b0e82456c8bf900b1efa47ac7ee49e99dea015403e807b1f62139c4b28477244d1f2e34c8fe48dcb4fdc7eb44938d623f4424982731f21124e3588fd10dca38bc2fd87cb13d2124c24e8fb11a86502c78c4d438d623f443728e2f048e3f2c02c91e493d31ac47e886e51c5e091c3e585fb13d204042228ea48f9717ec23984891f6246c47e546e580d209d475846b18dca3a9402487cb1c5e01a46a184650d61350e0348049049218442f4863b102e4a9c6a18fb08f971b9475280b123c23f5c0248249005a122c9f288190f061f2c6f7c28d23291b9606f8d831bde38bc02c848b02024f7c3724def9bde09247d880670bd249447ee86911fc937be02180691a871254358c0a504e23e422e0c2450b823f849df8f908b8318342f384250d6217040fb8d431ef9219e25b860d08fa179c21b86490f9a1f448ad8829104a1fb4226867d0cbe13941fb857310cd37b60368041127537ae7e58d851b0e1bb47f28f911fc202ac7b482491efa447431984a49bcf0f8c8af466386f21b820c0c00f00160602105c4bb0bde082ca3086629bcb0f0c8a54ddb87861efc3e090c10ed616ac0c581ca9b6f15648e046a1876e1a8221ec039087935262c5914c9a3300fc6a4464d8b3634620b1c1630c99181e13086069b2f11c46ed464b861656b22fec5fd0c9534061db8d009ad70edc6cb4309878e0c220f0c3ef03c10bde1f782f681bb070406e4981a8b6541a087d3fb021d03a61ed80e88507240c141495d879e51124a8c3b728b9251e065939092770edc8ce4909876e405a474c3812959235629884068ca319443e048ab85e6462a06ac579228100ce43880d512aa00cc9b7811d02c60f9406a936b1156001449d83bf08221f043d482510d5e22ec4a38403080223a449648bb85e6560a455c03307c6160400f88ab03be521c16f88bb2aee1384174886d1ad62402455c8ab1176138401983e302c616042e981ff0bba07f400f948711aa4c3420186df127a1a6417486d31fa224048798f7c917700cc1f185810dfa07fc00881fd003e521c146930d0ce21c548c386990d220ba47cb948b1f763d747dc85ed27fa23d433c93ee915700cc0b183e505be101420088c7119a50ac443d3290f7d080e1e183eb0b1636dc20880fd293900ce06a936b0dee00441008203003e00cc16f80d31176221c69282e312120f741dd84051d32138446a88ab05fa2542491c57909c214d448bc58927252426008801f01a604f41c38e929177004400f80d303fa22ec002893b1246031c74782e3040e2422019c03301aa4dac6f28887122e26044ae88bb12460fb4ad2498189c23a6248bc9171301379610081fd07c219c41584d6b83fa07fc77786991ded035637b80110402080c00f83d71ad60bac06a88871a4a0eec6f1c4171d2535ae39283d70b0235aca4348e99276257447483bf2a79229e45380c7122509461f1858104a1245e48b8951115624a46efc575216d35561f694e6926724ec2708932932f0f24a0949758a6e454a443cdd9110d25b61e1896c836714e40d94939882e3b92490c0e51bb9246e0d2838c91f715f48c248ed8806555a360c8b10d82265c1f683c3081e552c3e086af0ed6438c08e891b11f51b0649088ed116224e41ba8d550786172c2ee86c1132e15ec20787c10ed6072c08e891b92fa246c0fd89749aab0f949cf8d54927337841e189972a960f941f5939f11b923b647689119162265c1f6857b1bc24c7a476c92111620f0c0ff9497074646249cf8d5512722444476493983fe2484a4b83a323124e7c6aa88b103fa15ec1e1841112724c7a488c4110f7e2444aac4dd9818e032448b4cf7819a4b32436c92911aa039443648fb9bbe23ec078497d840607f491649398d5e1f0467b83328eab0cbc3aa832c9113103c3df884f25be2224a5088cc924322c41e1820303fa0fb443187bf0f82213c3b5884326222674aa590e324aa43c4357811d12720cd41ec897d019a24826e9c6d126cd340e1248d029b03445ca084d658a6e16e26aac3eb07ce23324a4c58b0a6215cc2d249418b121c7a49ac573263d23ee44788fb126924562c08d649077103c41d86f292231b4c4a448fb824222c247bc3df01ad193eade864f1eea091c7b048a18db24362443c8a1019622aa440c5950b611cd639a92ae8eb70f24ab246c387824572263cf4328d5058e0df86f707c643da09ec8fb0022007c19c8dd902c60dcc1bd80d702790db6263841282571d6c095413d827a44342e585dd0d863a8c440888706da02041388df8910f07f474780110046) (ReplayFast.packedGroup 6 0x3abca7980d71dea007c903805f1f623df424c862f04ba540c7998fcb047e1004376942f05663f8478c867d0bfe069c1a086470bbe1a9c1b4400d806a3f5c00680611c5d003602d8f7d048a1f2c7e88d851b0e09347c8800d1ed1018601a8fd700b63df402a82450f963f440038fa100da01ec7b48f911bd612640d68fb11f7e202c7528fff00c21f3477a915b059248fc55d80651e7d01ee01a808e80b71f2c7e8824b049238bc1a58f68806b091402a80071f421f2c7e885e7006a3df412582491c5e3da47c88deb008206b424c88091f623efc77a84b71b2e01843ec8ea5223e0a9c8da843d06463c6201ac055000e3e843e58fd1006a3da41268e2f1bd64a5c24c8fdd1f62219c7df40359f2209140038fa10f963f442f38d8500b6476c7ee860d0c9237b449d8e2f008e3a9401a84bf0f9a1f443e9915b105220941ac865f051a1704053405b848a001c7d08d851b0e0054005807300f63bd47d88f9122ce030c153829d1d4a256402d80348187459c10d821f0626170c2e282c7047a0a2c1a7400d8c060aa4950821d001a002c18e8313106a0b1c2e6828b069e08ea048c0071f421f2c7e88717008a4a0c78c405580aa38bc3e58fd1000e3e84048911f23e5024602a8e2f0f963f440038fa10fb220ac04882450496093431a8f911efa3da40538d851b0e45548ef82b305960a9418e8fdd268a19f43248fd68157016402b8f7d24923cfa053c4511f6100a63e580291fa1024640c8743000e3e843e58fd10bce18ec307860d1f623f740038fa100aa38bc01787cb1fa2133c77a85bd1f7d01567c8809100aa3df43e58fd11f22181c78c80a71f62183c0038fa108761f348ad874b1e7e06848a240a780aa3df486d84ef0c5e53dc03681ff000e3e843e58fd10bce0974a6e9269243e455477a83390d0a029c7e580ab1e323e4491b8f3f00ba20f2056c2ff26b502ae01f921d004a045428c40a7a3d23e42048d1e91f95015602a8f690f963f447c880ab1fc247a407d408f86963f5a02ac7cb1fa218440038fa10492015440c927e80b70d4c7ee4055a23e001ca048fa0809f4a5c7ee4007800e3f4402a929b1c5d001e003804f28723f82027c04f00aa38bc24f80fa80ab0244003808f1fa217ec026805524be3ec202ac02d000e023c7e891ed1f9601f423b805b048e3df47c8920d04c63bd479f8965031a27a402a405b800e023c7e891ed1f9611dc02d844b005a029c79f84e7031a36b2053c0a71efa023c7e882631f21029e7df802d0c3a022c2498ef4811f3efc0478091a5623da2047c0a71efa023c7d8860f049a00b40458ef500e60242053c24b009e001ca1c8fe10dda3f2c24892b11f623efc0538f68811f01ec0474091800e01346c28091049a3e4449d8f688123023c7d8860f03fe013c23280071b0a02447ee86290596476c12b8f69005a3efc0458ef5015a0404752898903de090c8cb40ad805a4f0a048c08f1f62016c7df9251227a178c372408f809e11946c28fbf011e3f7430686a11ed2093401684f1103a1d142de8ef50592455412d8f90811f083c7c8404f809e3e44047809104b63df2048cf91011e09c4061808f04e202b2047c0911c5e08840478bd681f71bb47e540c39c5e0164308802d011e001c8688fe10bca3efc3588452814f184401684168123001c0d380a8811f001c1228f91011e3da412682491c5e181c7be408f8c12496a003c0071f21013e8958f68800f1f2c7e880070053183c1ad8fb0800f023c3e58fd11e3236146c380291efa096c0488e2f000e00ac7b4804f0c12459c350893b1fde087c7d8807300ee3a9414e84791dea3cfc4ac80fb03121b5a003c08f00523df412d80911c5e1f2c7e885e9049a029c8ed8fdd0186001c2488fb11f7e016c92840c38f963f44047825b012202b61108e2e800f00a47be825b011e024471780a723b63f743e58fd1049a001c75287711fae19242f48f19006e07d447f84f110321e0c8ff919b041a1a747f083052af1029e3e58fd1049a3c6401b807300f63bd47d8808b1f7d0246021849f035a4022003c0291efa096c0478f1901223f848eb8e2f04621d041dc91911e7e3bd476e8006812300a47be825b011e1f2c7e88f1923361e043ae8091015a38bc02180a6815b119412d84791f62492490f90db241e3cfa048cf1923361e1c3a280291efa030c71783b901223f9479f818708424902014c51d00923a940568f690f963f441248307018638bc02c80290e831f2c7e885e9103d00a60148fbe8a3b02b47b487cb1fa2092418380c31c5e17a478c851d1fc2466c3c188190c7514763e58fd104923c6401b808f0c0a111c2488fbf1f62105e358808b1de9030e061808e860f023c3e58fd1046238bc0218271014d08c63e58fd10443122c7df40adabca02b2053c465035a029c0378fbf08e23ec2056c609011e1f2c7e880ad0496458c71740ad809e1824132821f1b0a08844a884171fde3a944878fe1011e1f2c7e88f19015a38bc061c49f23d102b62f280ad103e0242056c18703120e341ab8f3e811f1f2c7e88fcb1f22030c3e58fd1011e3ec47c8835b1f9602b47178f190056360c2f4824d0a3a3df402c8d53060e1d0c3a081490f061e2c0d8820d04620c1419c838908423f9228ec7cb1fa202b4717824d0bd2023c7d88f9106b63c647e5848d0056492412d8f3f22aa)) (q (ReplayFast.packedGroup 6 0x1ca41758efc8c07078446f45e983c2237c2f2c3071165177e2cb857f0b6d174e21284290a6a15e44c744fd8856109c36884fc83c307842be85d28aa706f421584290aa61dfc0f245dd88ae1f3c16844f98afe16ca0f0c4f903c216e4394895683c313e42dc89990bba13e48a985590aae16544c6845705a2470c42285170d1a1a0433f9561095a078402184490b8e1b7c1af88128bbb13e48a9856f07d60f140de842b0852163c3dd80228bb3115c69d45d389f2454a27dc5d30a3913e629085370a7a13ec44b858f0856109c36885d309f113ee29b898d0a42163c27d85d3a22a2154a3144fb8856109c0a884fa8ba30d0c4cd45cd9dda44cc00345cb800a291a2e4c2f926460cd41b992ba8b8b0fb413e83c10e691706aea8cea8b7b107c88c89968ac715dc413454b885210ac3dc451d8a96152436884f889cf3e047c4846b1f05015603a8850805f00bc02a44a1808a55c409f44938b2e114e14584c2887b15cc975932688771bf418286b7086f1b147c7441f8ae2209a20dc67100a24ce220cd2670b6d105e6e78c88881b0f7c0ed43b99e0e0d6e6438ab902422cc2008c01113110d4e00889948697004431243418022353a189c01117890c1e0088d128027004400942cb8022254a074c01101d10a0e0088282853f004414f42c780222532154c01112550a2e008891882c300440b042438022243211ec011120d08c6008890284430044479415b8022056a06ec01101b9087e00888e6843b004447040eb802203aa107c01111710806008882e83ff00443f541fd8022230a0f7c0110f69078600887fc828f00440a341d18022177a012c011004904f69008710822b081c99f40fb83aa075c1d180d38aaa130a061c3bf2801029e296854c81430fdc865409381ca3a02048c6d5000d017e298914a80b71a6434a933880ab371c74a4033819a52c49de402f9b7e371c5ea40238f7e103200fc5d109423fc4125900e80331a6432740118066172c2ee80190046108420f8419002206fc87b94970d9237846dd40118032008c20c841f084200440e08d5f21ed0046438801905d6004400f80d30046108417285d90ba6172c2ee91812be9008e00c82eb05ca21c401985d90ba6172c0ff80110bba007c0179181012204f402a80d30046016c45394731149016e6928de300bd008e09e81ff118e232444d802311990156438801905d604f4019802f0bba172c2ec82e50ba6460404881ff07aa016c9a0805501ca54bc4664055924a0154496405b9272016a048c2eb05da0b9448588f5118a23c413e83cf01ca04f469b8d3911f207843b49449113a0f5449c90f6805f006417582ed10e2174c2ee813d005e23e436f808f8da6001a017c87100320bac09e83ff03820bb417281ff0022007c01780d300be229c45282271ab243dc20d8f6c805f0ffc0e081ff00220f549c690f70ac6234c6ac84c3048e3fac67f4023818e089c748401992aa023c0538573012221c401983c500460ba416f802f1162006447a83e9263e491c3578911023a25f200cc02305d202440fe8f6b03fe3dfc00880190b9209247e08fd30d2a3c7c7588fd91f66024c7d1402f83fa3dac0ff8f7f1b1a362c1e28573002200641ef90f707ca104468587c50ca61d4c01780bd01861724123805501423f0408184e101be24f49d1886c81872404055c4e1280101560ff8f7f044e37244944023814e023c2b98091004621c409e80ab018601541f3931f01f6342a02ac1fd1ed607fc008801911f2244c10385c9125e015405040fb8d5e004400f80d703fa3dac0ff801100323a9c14888f10b923e4c05081a71f8201548dc89328187004400f88b101a6376475340ab90e202440fe80a71ed607fc7bf80ab048a104c7c987c704e209cc3de8e311fa600b430885e9041a1e0c40c84f109c652ca055c0a7011e15cc9988412814f008c4c84091804600cc395408f90e200cc011899f0e563f042708984804721c401985cb0022006401189610d8215fc04880a70d32023c98085371132028c223896f010a388cadf8e26811f174c2ee808e814f00cc011896126821b02048c6c10afe174c2ee85b30b26023e4ce86dd00f71b44003402380662554360857f0046454a036c3e7263d008e048806d2752023c011803312aa1b042bf80111066007c03d80d703a2050c174838d292d0246047888f011e21c4290803312aa1b0404888dd07d60f143b3811d00f50246360857f078a020c0428091118a233c17182e912ea232409e88e307d22222048c3c52942262c29b8966811f00cc4aa86c10afe4c04036408da5ce518a036c955078a01b203dc57f0022007c0ec88f7249501b64aa95a3131501860a4956c80bf349c6ea8e9280b734dc69c90f680ab375c9a54035840e3d9a017c20103fa0f7c1584029a8264e6c615400d8da24c4429592e2800f001c7d087cb1fa2003423e8fbe801b3e443e58055000e00d42548fbf1f4238bc017800d1fa200a4055805b1032207488f8745244a49d40468fd71d4a02444b2405b8f96001c0148fa1001a49fc7e8404fa42e0d9a01ac00d000e3e843e58fd10bce00d47eb8fbf096e013c31d8819223e10da027c7cb1fa21844306804f1ef900d601a868b1fb900d60038fa106963da400680550f963f442f3860d0c76206440b911f0f06456c41493fd051a3efc3f48ea5007a) (q (ReplayFast.packedGroup 6 0x1d5635b931e8e8b4d4c11d80770a891d062bf92c503b20114249473787b64b142bf94410276124ca3e89812525124e20184930162499238ed36f0022443238bd51f21be4d2c09b8557019e090c06983ad0236058237ac0cf0c5119462c08d6e80671974019421187b2084417c87548b5b165c1ff83d70e4e16b442e86e48c7b4fcca1345538e1e19c433986bd04620a0c31e869a867f0fe40de90c1109e0cfc3d944fb90b2037c3be93e882b30f1496e90bb073103c6a7180f127d1048e370808e81e3078435b805d025a43c4078884b021a048c859815924aa4a443af442b8ed22004420925529b6169a214c52109890e5e37490d483c30e5c2a984fb0b1207842ba842b08524ecc0dd87370a421ddc429871d286e237c9a793e929c6505c33b8650872f1c5c0f084fb0aea10ac21493b31006214ca089327112e222c1cb83f907ee21f437a942911090e5e38b81e109f615d421584290376162439b852d111a4ecc4019411072e225a38bc4fb0b1207842ba842b085206ec2988736872f14841cb465181be05242b0c6cd0989154e4ab84fb03c210ac21493b30f82218a2a5c3eb228113f61f494e688671ba437f4427816a00920f0c1e109f507ce2cd820f03e50e76328941884d743ac45d41e1916609ac0f0839c884b0d2c28d41e184d61c7427e826b03c2266421985f9084a109c9b7910d276e04bc2a593a10162009403a8f948a97162429088df037a0fe42a9854b0292214c3bb9417269e4fa4366867701be13162b0943e886709ac0f0899907c616042908425084e44349b88457098a237c69e84e908663e52262c589037a0fe42a9854b0292214c262851a8bf31d04a1e8717122917de2fc85f71bcd078613581e10e3b148c4c646d58dd21c722eec0b10362535c01e802483c317742c485730dfa078421584290daa255c3958d571b124dd236ac42b085250dc46f81bd07f2154c3dd87b90292210442991090e3a4c7449b86cd0df624fa2eec26b073b14c4448439790a60b2e38e871f0d9a19dc2ee426b84d622cc27d839d131a15cc2c484250856109c21486d50e8a1cdc2d283971006210c37f8d611ae2359c2488b1f2256354439982cb1a8a0c2c465474b827608723a2c54d12ad1d0e6d885a48e83013486893211bcd0e76459826b073a26344cc89570e821c3446f474189f613f436a439d89f6162427e839c8e6b11849264717a7ee379a165c59b084a109c68783ff2b8602c426182cb00923e642838f948e1b166c68783ff221a4dbc00884c28deb05dc0b5887c8dab10ac21481bd0b161cda354d0e1266d174e275816f026649da135c8b309f625dc439858704d6109421484e10ae2174c886426b93321aa413545d3817a174a354c1e10ae615dc4c144fd83c213f44c9469d87fe056a323c40501d607aa1cec42b085216941ce8801072e1eea317c4031e3917962b98d8122110e76215842922960e7439b45d38b461aa426044fd8ae225da27dc1e11325123e1ff80d314690d26113834884d7123c1ce862e83c309ac4c684fb03c225a446f83f90da913ee27d85e50de913ee2e9895709fa191c34e81bb084e1c34293848f09f6235a386c1e10d3a258a27ec647037656d40a484fd0ade508234ec1bb04d615e44c6869d03c210ac214858d091e13f43dc85270292214cada946311a11a7613585d303c2252c4ad8527091d13f621584290b1a1fc427e464784d62632247c42b084e10a42c686d10ff509ae43989770c8e1a7437a870d0a72148421284291122123c3f187e50e2e22cc96480bd098209ac2bb8653268e266238bc425085203242bc84c08d3b078434e89768e1b4d8c37ac5d312ad1b962be87270b69174e2e989768daf083c94946d58a4e18ba1a0c3df2172033c0ec80d1068118d62be86d48ba718d42e9918d1165174e0f089690ba621ca36ac7230b69174e26f85d2891f10942138085091d1a9e35b8577263d1a7626f89688c6b18d434e86a68d930ce404846c18dc2001a34ec5210a721b042cb90d30dc2001c34e86d312851b0634e88e48d63110c220800b26f11a9e35384250d621c8c7d146b18afa078422093fb0c0a1c8c38646a7933207842a1863507da15dc1e288df081e1f0442193370dde442448e86af126e043c212842727523e54a03808f127d18d631a8591037a10ac21486a7116615e43dd87bf10c51a9e2c881bd07da10ac21486a70d621eec3df9419126d1ac60f084250aee2664391933927f63e8a353c57f03c216440de8521084a10ac21483db0d4e1efc3e190c10f761ceca6f8577127e25a44cc872326721c449fd86af20661bd41b9863912091a9e1f68cf5081e26641e09313123918d644885210a7218d2350c0430cff01bc051464783c225a2314c12f02c1180e22b88448bd315fc1ef90b9002207620f0c1e10c52191c2f4920311de49cc46045e98c06191c31481e10cfe191c47d85e90c5235544c3469d87da18ba33fc86111f621e2323c5e90a4214dc31ac3ed0c5e2632048c6e1012118be21584270c5d18a62f4842b084e18a4290853707da2634317c6d1262216343f946298c5221ca21fc457103653b494a84e909d61a34ab08231087e0872314c5e90c5e18a443780c912ed18a60f086288c5f07842bd8629916649cc46f462588ae34f2304c5571a1117a643989570bd2071c4bb86078192) (ReplayFast.packedGroup 6 0x1736993913f29810566004881107ae29042c088610b9a437c4129357270a4b0c2ff86c70d460b946b791c10fa2001c3b081590ee6352439f482580121c9440845cd801216040df881107ae444c9b787251b424d5c9c280b30cda17341fd882523ee108a2e6c0090b0220446b7872510c24d5c05b82e5148221cc2cf85410d2a1732439d1c10fa1173637080070b9a1d8407287728eff081c3bf4017802e002c0a148719a1a03947a1486da64e2a9a433c03f1b5d044e00e811325552186004858110221bdc1ff8a35276e037242ed45319d903762ce91e701b92046004936b1021212e35e81ff0462523ca9a845923a201a42688915096a0aa2143c287053d20464088cec908b18dca35483da8a636ca41ad177016a0464128482f8b1220b69f985a690530f048a54811999a29049f9841f19c11ff6298886a8fef034401247bb8ae2338237ad36f026a1bd488647b987da15d485a47b5917e21da3b8c6d317911d561e481cc811f343486088010b1635fa004c00919dd00d63708773000d0026047803500121ca417581c70dab290432cc0d90cb23a9a0fec6c51db5023e00482e5001229040478b0516724d74408408f806a4be4004ca41199a1dc46668009006a023c159912907da07f49b987b90daa4c7a0fec8b715ba052c59c408f806a00245208ccd03fa0fb4a7387fd25ee023a0fecccd006a002459e8a4103fa2e7c44f8c6883fb0fb452093730f7207f43aa87b483fb15fc33c83df03fa076400a86288f7315dc67047b5987a323c9ae8c008dab1adc64a467ba3f6135201acced006a0d661f683588cf30f7caca4359878a10443df884f0daa24d20f0c67b0cf207841ac456387aa158a303c6cd0a4234722b1d0d30e6e4e8a121c0cf0aae0584121811a806b00d41728ccc872f15cc2d39117266d05663698c0e82470a7415283ba806b00245208607024600d49c3815918de339c5a187bb17490566520856318c62ce45cc8d0d01ca0fd497987772792210c1cb4035824629041ea8159000a326cacb86c505da0bac5f4959f006a30c20acca4105d60564670858b0ae6138486e880110064304421831b266e2fca3b9c6d32bc1048e0048a4102461ed40028ce716861dcc64d47b594820bac06c86591d321384a85808f8dc2023c658473f8da632c2091c00914820f5409187d12746434c17587378aaa51f2091c12319c215cc27090dd1002200c4278843266e4c9ca858c0e8ac7158c400880321821dac80c8b051a1a2b7232cc6590196032457c4659984e031c59c46079482334c6288cc70ae61384303824f170d181e5208cd318a2181c1048b288c0f4d7460b84e10ae6578c2d48803100e210c3a9910918fe4d2ca8f80bd019e041412180df22ed093e2c5873f1a19082680c876b1006158a0accb6717324d745ad412387fe056c09a80d12b8500260048cee81c302a47194009801229043da86071582038453388950246052e2c883eb0aee0f14685931f0822196432a87bf109e4cb49a7861302571a7c3fb412381c2227c53340e1a19a2a0c07082df152103868668a8309fa295c1ef874102462a9a004c7370c0e29046ab87c10ed61ee452086070e6e0564894882907da0acc1e284110f7e1f143e190c1109e1e4c3b18683105a43344bd8b9927d2505ca7180df00ba0384366814902960b8c87c8bdf044a020c129824f0dd6081c104955102560022416c3ed078a10443df884f184e247c5ad8577269e505c685931f0c92184c34f86590fef19f441687f690530f1441490cd196254045cc4829981e54045ad48258df244ea39bc2df02b10d062bf834083c320943fb41598c0e29043da81590e6e1ee43b587c103c244e463141e1a27220a2018c1e1006100260f080088e5b078439647f783c21fda407c1e123fd1e1e0f0880e8e63078439847378f6a181c0ac8a410e6e1e1c3fe4829a19a2fca3c3c5771052102468590cd0f0e2e9a39bc15919c229042bb90cd15f22fcc1f487550e6e30020acc15914821dc66aa8ce082b331a40ac8a41113e2e7a0acca41106a20bc59c83df0ee21d042a48159196120be4178835960a0f7c3a086e1011e311a417c57714822cf43b8d1390f861d8c3e287530f82210c2bf83df24e642e40ec8521017a034408e882f010606540a4823d02660ba43b8482f8206064c06f8149252520a61f583e916cd207e1ef87408ffb318c44f8b988f774dfc80c4607958e1ff466687b5167a0b94520860718c6207c5cc87bb26fe49523ddc0c70f75207e520943b01be0bac61390e501060bb45ef46078c0e290240bc7291d4d00be0178dbe90230bac57c480b84fa2572404c0852af51ff63da92f919990d561aa80d7232a4a023fdd2b50e66492a3f9c3db0e811fc62bd92ec8f6b1ed467646d58b121b542a647b599de29043da87eb09c233823f5c3c50ae650023dac7b519991f8e25a93d28fbb16241f6805e8fa70bcc98247d1824632ea3dac7b519d91f2e3628fc88f73512480c8c268f6b33bc52087b509c21ee43ddc2eb184d1ee62c4857328a61694401884313ae1abca2985411f9a108434c88128f6b514c3c8c5411f691e2ea8b80508e03252417ec1e1079e2004401884f10864d3ca0b89d70e021a7c30985eb0cae2042101c20305f91e1e5f9889f182d1dfe2108f568ee344245de47618da62df23aec227204d)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x218689585fb1c651e2636283890e8f45b47c746b587123e1a2e8c4dd1f8112ae1ef81d888bb162ca0a4431a4de147a117c61b0bea17420f1c733256a07520eec3891f0906d622b8788824f4ea41c44097a2120f141cc8c74806f46b463e402180424e9401b86b503c61484ae6874b012e1bd44ef95cd0a42115c39a84e90d8e17dc25240978b021af409b81dd001605a4093845d012e06d425583750dbd078e0f18037139e18f20f1c0371455008643081e30b3e1cac01b96112b9a21e49d085890b4a200440690c1109e1f244ef9417269e538c3668677029208bc3a3837508620be41b5802122aa493243cd5cd0b3e1cac695486183c600dc0df88790a764e8444e886108ae34a444d489d88ae078c0df803710f24e8429d889b0d9a049c90c81dc9137277c8e2814905fd22666ab8a2a83bb0f7c09b828903b9225e2ab900290f3167c39596110e7e196c3f182d50e8d1f8eb08873f02521d2c2c485a513be200442790c1112a1b3422b94e3269e05243f1473f8e9616242d2880d0f9208be9d68a1b1aae28920f1c22f01be167c395803703c61cfc3a3422f806e1d2c2cf872b1a56078e22b803703c608bc2cf872b2b9a3f3239fc0372c22573443c87e0845f037c01b96110a4208bc39f87e18b12169440090c127d2277a117c2cd03c7037c0f1822f0fc200dc44c859b1a7a434c0b288970cf213a4275851b019e1b7c1a984aa9133277c97986cd0a3621860b58860912f34f42ab840c8fc3078c3f0422f83c611942cf872b006e13bc44b80cf01a208bc3f0828902be1772255c5c30c3e112425547e18b3e1cac01b87e0912f4d2c2cf872b0fc33f343a5c5311361078e2cf872b006e078c3a3c6c51131078e06f8521006e273c3a581e301a2033c232859f0e560f7c277822f03b21d1c2ab85552ad9078e01b8149111a078c4ec854d13c11d1e44a80eb112d08be1548fb300d201cc7188f7f22fa1f847c98747064608bc7b5474b8e961b142cf872b006e22668b68fe28e970f7c0ea8037139e148406f840d0aae15543a585890b4a20343e488970d9a147c0a481e313b2355c4f048978b12169440092ef07f234bc4ec474b82661d2a1b7c2f906dd22566979405140d22461fb8c40911b033c446488f8ace0b42446c0d1041d222e271960c8177156405d4889a4de21c2442c03f1229078691a8870815702ac0f08531275a153463c4873a3b21312438c81b0a3e1484432c6cd1a5d1fde91a851e8f0b13a48e1477387da16241df956f229636a43e385210a5a05243de82ff083e115c66b46bb877e0e62303c80d0f9250620afc16902bd106eadc845705fd07760ee811b819e1fda01bc59f0cb600dc0df811b0c0e1e1435d856f0ae256cc2068abf017a493c65782d518c2106c03e88708d77547c1fc858b0b3e1dcc9c785a51fce440caef80df10021b3433b8149249a476435d477387be14843b986bb0aae200420681d921ba3f1c22b85d900220bfa3c2c7850ae2162c64683bf1b360b7c63047858b320fe42c5859f0ebe1dcc2d28fe72bbe20043668149286a476428f47738b32148439a943508ae20048234607823600dc1fc859f0c0e547cae091dd1fce440caef93c90d9a19dc0a480df249a4764230845710e6028c0284607a3ba181a39ac59910364e2c28a460787f2167cae0875f00a63f9c88195df2792200436686770292037c2cc924d23b250d208dc0370b1619e408d937121be0a249a595b30aaa156406780250c0e11843b993090a425092303c67905124d2c067802502d24dc4ad983f908c2181c17f84e309c214ec65f411b8cf20f7c01b858b02361e142b78571081a076464680cf025e0efcab7802523e21efc0b486772182213c9f4941701be1b3439a47e38cee49323c2c0370236162c3b9852106d91dce33c83f90b161aec40090dd1f8e176427dc4fb05951aee2cc858b286a21942ab84eb08c21dca08dc67907f2477408d936f221a04bc067802502d2118417f85211fce440c9e486cd0cee037c92642ff8a361b3497980df2529046e1ef91dd0cf20fe42cf872b0d7634349f494e3189e037c0a4827f0fc6166443985211fce440c3668677249a118427f8025025e076408d8559075a0bfc16d878490e73f342ec95b88ebf0f7c2ab84eb081a076406881428d7743044008052806f1aec01b8b852b9200e431e46bb806e1d849d4859b037e167c1c48ef30dee16041b384eb02de07b491a851f2a1e1ad63388de6873b4eb465341e1953221cc54f40ab877e0fb42c495b3015625cc6578c6119ca01b41ce91f10d761ad40f040ab877e02aa075c59b080a431c261816f01d5055e91a956c80a7107c66240398ae22e5a01bc73f0cf2061c0e3859f09de22145b79371026e0a249a5872b1e36033c012805302d23d0408681570ebe1d64092802b006e00e47188f6b1f46025c8954885970a55bc3e387bd10fb107c5cb4879a6e256cc9cf83e5274205942cd86790ba6437c09b934b0aae033c2ee80250a4201d4ab68fe690e70f14055415f82be0092430ca45142a10f451047d18a7600941a993768f1346ac0b494ec8ee70094067840c8c0f16642c4867921be0a249a58557019e00940b484610a3e181c40d47618ba6547c11e821d02ea083c3c487e28e7f19e40b0d39f075a4e840b280ed02c218a49ad402187be0082351c2eb1021) (ReplayFast.packedGroup 6 0x167c05b872a8f133e247c28f8d0fde3db2251c38911820bbc12286990d221a5c25180d903ba3e247c58f8d1d26183410587e91eae469c7c044a38572115c46086990b3e02dc8ec87890d8a0e247e3903e85731a4426a845f0b32135c25992670d2e167c15c829f0e550ae634884d5224e531c1c484a31eda3e147c682b92b76576a460c2eb00411f8e9a987e2916719dca6348998a8e16648ec91ab0ad20b44a6385bb00e221fe2b387f690ef440c9a783f713a521ae2108f8490cb0fec6d547e3825253443f148279cde3d340c48f288f9f572c6e145bf8f9e146a0afc15f0b7d20862e391068fc704a4a6181f28fc346649b747cf89d21b7a0b8c45722dd02b60b880ac80c7019c0314773a2122e8a39fcc8d2212339235ec599098605bc10e4673894a12b4333c043230d09267ae903d0492404a0c1c1831c39198689391930a35182e2b98571158917b68939353262e08ec9b094d28bcf563c71c81428ad315a416880008ba315cc2b88c668b7f14ec684456b8cce04a22a9c3cb07922cb2251c3891dc90bfe1798121062102ae24684811c9d025e0b7830280430bfc0108a2a80a756e48e4402180420bfc4358fc080430b7c17f8a2b012e008402882ff00a614ec0d6888b1f09014e01082ff015656e44458fb480430bfc5158021012e0bfcae0889915d2167c14684ef00a2115c39586fd0ce2128c2708c4d00a64eb44008ca121824ea46868b84894711947da8fb91f4a127c2518f971f6e179c307844d0fb21f7c411881d0b7e18ec017824516651146252804309590bfe16f81b5836a008417f961f012e0a342cc856b0aa614ec0878fa30ba21bf433886730e1e367c7ec86bd0aae17b414182310c16117c7ef8fb30c921984410915b08a238c40d188708ba306d42b585530a76148401082ff2c3e1cfc2c485a5101a1f244ef8cf5147e174451c473f8a7614849d4887f1f81154e2b58097036a148401082ff2c3e1dcc2a9873f0fc64ea406f87e08ee70b340da456b8b3e025c0da865b0b32008417f961f07b2014439586710ad614ec0d181ad03520ba43b987cf2a3222223e7c461104d1dce9cf93a1075a1afe810832c8ad719c402885990a42587c2cf854723b2128c1f691031fce19dc36690af0b76134426a82e9053e159c2b584b512be20e43fb41b5836a1b3401082ff10ed06d63b98fcd0d7e0bfcae684570a3605940da47738d7e1dcc055c0970b32014404d88b70d2202aa3b9c6bf00420bfcb0f80970b3e1cacae688652b9a19c42cc87cf02d6225c28d87730a311f3eb0f887f1f691afe01082ff2c3e1d2c43282ff0e963f3445980970b3e166422b91c30e561f3c2ab84e90ce21344a5e86bf046122ce04b889980a20ba4054487d88ae014493088b690f30dd4476487793923454a40410f888218140874827814a57c401e94f48ee713a4a5e845f0d7e0a0a35ac45729d917062cf84e10a9a170217fc2df0d6a0bfc10183c30ee645745b2477385fe1f043b586b5040614d45cb46b585fe218c17f87bf0f82213c3b585352752401a312c5210595106e107935a85ff4fcc0108ae9004243742708b3683c315d459340c38b12525204bc02115d2189404b80c308ae0b7c2c481b5116616920dac5990a421d2c4ef88791a5a0bfa061c6b5012f008431280970dee2ba406182df083607842c485a51002200c860876b0369078622b8ae90b320fb4881867705a246ac2dd84d50ace15ac03881e08837030c16f86250ee657045c285210b3202ac696841a8ee7148422b858907da0b2c42c877d0f7a21f46de8d3a8ddf148422b95c90b160fac27d8d3a8187008431280c32b72222c2d48801100643043b582df036b1bbc0da8ad728d62bfa377cb6b28d630d2312c0970042189435a84570dde059429d8d3d087e155c6cf46ef828222749d483891e0d1ad60108a2b2b9a2ba4a13880d0f9228ccab78a13137e1374a264625812e1ad46cf85570ee618943774773a752564a35ac0210dde1dcc41386b50a764ea41c48f8510d7138466246b5887e05dc0b286b4904f1484ae08165087d1dce574863d0a4210fc0bb816507da0e247c2858909c20b2c42d87c9081e218c1df8b0e8ddf008406195b9111616a44008803109e1dac63e81b5264e4ea458c41b5932e3312061c021018606d49f985a8836b1384271886b165d030e5748fc70a5a500406183c31619025e3628ff71fc645b47fb86c50042025c7f180371f8213845748b970ee62312055c53b0369025e0108ae9012e1bbc3e088991489025e7fb86c5104e025c16f8ff7004221dc7e6853b015521de2908fc109c216841f68b3719ca559c16540979fee1b1404b8827806e3f8a04bc2df00422ba443b88270b52200c40688430f924ea404b4827904e230243bc52d21ce442c413840e812f025c5a08877197123166468c9904122c42055c02115d20a349d480aa9187138412748c18b3e13842e091392b75209e2c496070f8e1ef42d388271f8922e67d28fb708d611e47cb80431c4522de22b8599087e083c0769474916720343e488b28ddf210c51586ef148913262648502916728ac50a889b13bd22c645888b308d6352a459cfa9090a3882458cf951f3611e470f477b83861dea453c043009a06c2452cd630086139a44ec9c91362048450a489b87d6506243cc521036a5732377d16d0ddd)) (q (ReplayFast.packedGroup 6 0x34aa0abc59900c250d422f84e90401045e251811702ae168429095c90bb20fe427d4157822e128c27084570b321bdc2b888c10b1216944008803109e1dac43b80610cee274c31694c705a216ec8d59405037e159c0388156822f128c27080210e96230438683ff0382138439284570b320f5c37b85710b121694401876b04ae0fdca0291030d9a19dca6382d10b7642bca2a856722421c4409e83bb0fee19b4921811706060c5c21144a380421c947e04061909e43042cc930929c6505c2b3806084af128c4de41b5836a03240658aee836b4f444de40a787ee297a029c5310a5a2ae2010c05304ae231401080a70a6256cc31e40a7958a029c55b4053804256cc4638257118a0fb401080530e2a06d429885c10a9a28fa0dac053118a095c01083ed0e2a06d42cc84570c4a05dcad9887d10e219dc4474625918a095c010882907da103c31285730ba232d43548c2a8c4b1f1c3de87bf109e1624312942690530f041e28c2a8e2b2b144d783c50b121534011852111923f1a314c1350c511b262ba8dda83a301940e842ff87920bfa351c4ef0d9102be1f980ae8aa70efc2a946a191821a8a320c4950d4113d6034923286030f0caa5422387d636a20e8c61d09e902be0a988a0813b1654057405f87c219c438a402180a6095c462805f013a0fb429880210b12335c27189fd139e20a204ecab709c626ba02fc257118a233404e81d100be162c44287bf14120084612405f8072162402f83c100422d5a0e8c3e907d62d8a04ec8cf0b02212c0e093a5013a4e1499c866d04ba12d46d0409d87c6160442588c108ae1bdc2cc809d080604a4111948f0952190c320868d0d260e3c31190af0e2a0c040e848cf80a6095c46688c107da115c06c93a9013a3ecc7538f9315d20e34122887d227a09c471848cd957e231646282570a6215c431e48cb8b160db2425c8c10dee212c04e80510806088c09448c9909e0b2a463c2570dde572431e46ef87da1bbc44848c58ae2014c27082570b120fb446089a507821d2c8a5488b8782017a266c5751bc910a62c588530eee200ca0b934f29c64fa42d286cd0cee052406f842884af014c266888b04ae28a245ec4e1145e27e444ac3cf0cba2352297caaf09c226aa266ccc50a5e575c26685892b8216944008b85110b0fe444a452f910a095c6268aaf170622f465f852f23ba0fdc2cf940522064f2446395de8863166421848bd917a221412b8aaf0a62477446248bd84ae22145578b83164a15d445e48c78cee037c0a486cd10e61352425d3390cd219b42c08d9f270a16649d2884a918b23141fc8890918b115c2cc8b6107ee501443e86cd0cee531c16885670e3a147a12bc053110a13742b88256917b0fe42988890912b115c2cc90c1109e079c0f280df0292531c93786772a1a147a12bc59f112a2e046258aad07ea14c443e8fe72792577c33b86cd01be052412b48958b12225429888b307ee0fe45b048b38b4a440c40086772182531c06f81e7170922565448a6107ee5704448d3c92206222606f88b2910b3314266c05309ba13844d585710b36281c51383f70a624eb422b887d112a286c33b86cd02ee133243ec53122051fbe1ee81ff0e210b368ee94be80a7014c43482cc80a70b340298a8d0ae200843f748758aea15c458042cd989e014e166886923ba014a3f4c8c10fd1014e029824f145511763448de680a7014c5c242cd8cce0b34029845d07d2162c2d38801218207940a495c701be167c2cc8ee10186222433b86cd10e5117653185710b12169c40687c91412008452e42cd80a616245578a610b3215c41fb91430b4e117433b880101be531c12082cd28691fa63f48a289063329c99b8c06905f0cd432994468a9f0e5c99b865d0a9e4b4a3eacaaf156a0e5c53e456babae332c59688311835014e2b593a900a5199e2b88abe80a7014c41785710fa915ae3338c4d0ae216242d388070ea600845f6856b140d199e9d48053143628a41f786669063245c9de456b80a6032c2b5433d867a2c623f7d41f14ed1fa6517839713f11e664188b2c8d534c9c85d86c2841f083c2614631878a1aa22e6cb75020b14c42c4879880a7230431887e90b9a032c4488571083e50748a188070cee1d4c08280df0fd62024a6380528fd71b4c55045cd8c6232842e68aae8fd329f46038c130a6222f2318c8c107da18c4a1587c70f7a107c4348abe8c6318c420f8801109e21a49938a7a8c6321a453f45e38bc6507c3f586308fab21a44d74789955e2a249ae8ab48cff2fb40658c4c8ccf1b4c2b8941c8bc715cc2b885e28c6321a454345e390d22b12251d3bd13e502ee86383af017625fa21cc2b90cfd0cee1548914844716041f181c10b320ae48e8821d122a1dec25981128097088c02580471229013e1f18581009e076a15cc03d110909762cc92f084af151c26241cd8faa07320eec041014502762cc88c10b3e0bbc34b86910d3215a415c81dd00a21cac8e8826704ba01a49f3827107ba095c85785bb09a246aca2a94bd053e12d433386310d9a128c574802f087221f404e85211e8a0cea21ccae90b3e151c21c8b2f00a628c460e90b718ad128e6b9891484af115c22f80a3007e0ccc43a949103fd077646082ef048a1a6434886970712128c3f480d903ba3e247c58f8d1d26178c105878904ae3d5a3f4c8c10572) (ReplayFast.packedGroup 6 0x32c2a08e9a8cb71a5c01743958cb2008412b841f1002213c16f83951021196612b8a2a86570b7c57f40dd8dee16049db80dd26dd095e12b802102b20cac2f1c5250b3e1c946d945c187fe1674a9083d506e20bb43c5938c867b12ec701432b8042056419584e10a4a167c3c8432b804205642b885890a4a1694401884308660bac90991291006210c400884f0cb64cdc77889f284af0cf42f182eb04ae170412b80d90e4a36d42b885890a4a1694400884f1de20b9457742578ae2162429285a510061dac19582e504ad0a0614088008c4b4ef44ff433d85d6178c29285890ae216944018843067a138431289bb266e2732312c76b178e4ef4501433d8bc615c42c485250b4a200442792df05d60cf42e085e305d60b942c485250ae21694400884f25be0cf477885890e2a451c58445c18ae2162429286590b490cf62b885a510061dac31285c1067a26ec6838a028cb3200442788030ed6196232dcef11421178e01085e28cb3504c1c893108bc7290441286a10cb117363458691267117269db87e08b431cac6d9456b88663bc45b044dd8dc201ea219c3f91b310e567788c4e865714ac166c6d12809008601085a080470f141f6854d1aae008c3e0884f108610cca40402189ba230419580210b3e08e4166865b11820e540df81570b9216041f1910d290e485c142856a8b93230441495b30fb90cae0ab82cd06562d5c5bc83c1110e0e62195c157059a167c9278c0b0782554c38687be859b0084894823902ae14c45c182cd0b3e08e432d8157170628a44608c13072a06fc01082b30b9216041f1910d05c6521c05e8bcd050a0a1c19545c9929e332caeb8700859b0b346504395872a055c2e489c7004221a457391290d062b64a63858b01be37722e4c157072a00842e491290aea23044ee897916ad0e5611c88c102ae00845148c13164a15d49c4876b100644a41ca8b828b930f0c2ba858b07d61b248a545a987820f0c57a43958b160e522d0c157157d03c68788841218203c2297c9c725da284a26ed1290041055e010912902ad0cf64dd92ed13e904160828c0682af055c19e823914c215c446089a314ba10ae270941e883b0f046bb433d82ae08e419e88c10ae2008420e84dd0a5e138437789ac883b0fe42c585710b4e507420e85a1101a1f242158dc50fd516861f18581290e0a148869217037e1bdc2b5c28706cd10ae2098a7c883b20343e488030ed610749de8dc5149d10764d28a4b040629f219ec8c10ae20fe420e84e1067a269220ec58b0b4e1f5440687c919ea3714543439789c20e5a19ec4e110e226d2195c38f010638748de8e9285870504743429f865628ba0abc2c3053e06fc46085710042200c403880d10861d4c3e4815704720cf42c083e3221a521c059841d046f13842cf865b0ae208dc43485cc846f1384143823727560b8c4348b48846f08dc5aa441d93b216244e883ed11150cf690985a90b1213842f1856882af20343e48801109e430414f88c10ae200842c591490472055c27083f929c64fa49a79417083a052406f86770d9a43e419e910d276e4dbc0ff921702850cf627088bd2b52554a0abc29f02ae0cf2143c40122f5055e40090c1109e505c366934f0cee538c0a48581118202dc010859f0856055c449828688572304027441d93ee222c50d433d8b3e08e43958fc082af055c8ec8060867727040658af0853f0a7c161c5890ae216942d384e10e950a7e46080d910061dac14f862d09c2168474c429fa7e6167c11c865b100243042c591491006210c3b5884f118215c4010833d07f24d3ca0b94e327d2100429886770d9a052406f82e321f20a7c161841d0676137427088b3144d10766c58e8908550cee17186991ada3edc3738f851f7a107471d429f918222f43cc87e9041215aa11cc2e5004108deab78b5283ff1bdc0df83e308020be41dd82851c36160411c8237053e07fc19d82a90cda1722386c84f282e1b349a786772182538c0a493e901be21cc03046c987861b249e245a990964cdc53745699716451c5aa442b871e3e4a15ec3d10ae210aa12ec3ef057908c637b859904ba45442b687ef0462117c9e342fda77a0334a57411787ee5682050c2070525008605091570b12045c46080a117de282c4938a8d0042167c29893990b4a4eb4580880118860f549d48b6305fa018463391d90b021c940ab91208143045c55f80210ad22ba42d48531014116a638695b2814315a44e78039022e23042b48ae9184a09f40df83f70a92167ca3580e521821df497980a11002216436686770b52138c66b8899059515a608b8569157d176642c82ca8ad3045c51d85310b12169440090c106362e5c9d493ad195d045e43585d909c2045c2b48a11112a269a2b4c86b0bb2138426e81170ae20fdc43889b51472115c2cc83f70a6221f4a028891275a19dc36689e10ad22892438c589079e4cdc32e8841080e213c29082cb13b521ae2ec84e109ba15c446089f313f626941fb859908ae2304298887d280a22449d686770d9a27444fb85698ad2531c16885bb038205dc43f454f8ae2153a425c53114d51c56577820917ed1aa62d08ea68b8316a4401876b0b8118964fb914714491766010886b1f8117069de91471399168606593ca8947115c03043038572028a056c177015a088208bc11700a6008439281170b3e))) (q (q (ReplayFast.packedGroup 6 0xdec1b245e38da214ac97293108b8b22fc43145c184fa1eca205cbbf05e62f2a184c11710a50a46295885c83930f9c1e0840b0f8206ec09082f303910a3e1038b4e83931ea43b581c9061a0c44148828f061107ce25a81f28b4343b4a0c420f8782083a025c3e30b024cf4025456b8af21d6a2b4c6e118ca001a2b2c1af0a1206e2297c2071795147633686c681c70dd40714393ab160e4c258c3ed2b19038e17c80e2826304c409c80248797164c20640a787f2029a046c6b707960232206c57d0e4e16da1d3c4570b7625d2198d0bf27b50c9e1fb801a85c31b14767401b80364c42107d33b27ba1b0a0ccc59b041d013e0cc82eb0332013c39482e114fe26bc97c8a5301b21592170c72925f20cc214ac6d115050a063688a90846f1b44567419983320b7c55f8ab1009e06641748a8f05024c4c11b89b122721efc42783ed09fa4c444088a550afe0f7c5328741081a0e344468f9325260a9c34c935306ba29c2140d313046e0fb44da8a6b14ea539c52d83df0e820e345559483296908de11b888302962a5211bc23705f626d211bc89f136106660278199157e08dc53e89ab01964dac55a83cf0cba07ec99b8a4f108221243a9879b05020a5a142c3a7050a521a140c84f13560e6c988881105c629b44a38aad064e4a3c530423795024dac14083ed046e56948668a5a85030fb41409311102215fc1f682e328561f043e288430ea64cdc4da8a75128e25d455e42819b1e216a11bc3ed096106660278abf151e066453e89ab26d61e220ccc237052a06644d284fd1495066614a83e90a3a066414084fd14b50a062be8881050203645048ed10f7e137c42782e11de214dc40841998e46066228ec3e9096356944d04295a6821c8c56542378c622a02027c04f05d6013c17284b1150a2b0c11b8ad10a3a2a4a11bca85152609f414a8a69009e0f1c56182ed14e6081c1a3823714b11496a35863710150a565498a8515860a5456884b1150a147635b870310921e6c40589b2852b013c561829509632a7400289b2852b2a4c1e3872504fa0bb45398207068e296499c86531366211414a4347819a52ec9de434585e61712027cab3158626cc258804f15a2433416f8a84809f12c455989b3000a2a7402783ed1a8255bc56687bf0f5a0d1455482f30da60d1a027c4b1009e2aca260d5752add013e53482df07d626cc0028ac3150a56940278a58896326cc0028a9d15660efc54983e908161efc2588551155112c655989b3000a2a741df8a9307d2102c3df90c128d629a44278ef1286510ce2bb8d94872b0be419a42fd879a0bf2198c0d905023a9a193c591109e2214988815886171b4c3da42f5a0d242542418e6885c32a2c4d68aad09fa2942145c6c51fa90a0614080cb0192292a140c9a1019a2692018c10d00610666a738a5a81032cdc0908c8c80530ffc06e400d804201fc014808103320a043dd85250b3e08dc9d2854123ba21ec1f6885510b2003488a87bd0c66147497a844b08e2129466b4281810200843dd954d00710666ad9808180520a2c0cc80810501066603f802102b2066411b8cc483330664400884f08662e0c77882e516c508de3928651046d0a2e145807f004202040118ce8851700a4145807f004205642198b97198a00842e084dc8517008403f828b0332200c421873e851716246748c8f0a621d0a014cae9005201fc010828b01022ce2145c7fd00532ba40144287943e031c605402980fe0a040108029198a00842f14029850e06644008803109e1dac0148b2519963bc462682df182651245144029966e06644018801109e210c3b586d126223bc41c881cb023a0a2c63382dd005228fa145d0d50d5e34cc3604287833220044278ef110061dac29285870a5e2cdc976939918720b7c5fe4281804201fc6704257844e3d5211bc3e30b0206fc37b83ff271a0b8419380b7290e44341c585450166482a0ccc5871a41065e0418196832b18944e440c38b3e20f2060c285050d01fe03f84090ae2008406080c2829b0ecc1d38330820b008452040c380fe15c401080811481030627088110da2030a040c5250da234ba03fc3950042095c40885710d921964270841f1002201c427875325be01fc04086f7046e03040a6810527560b8c5e1414d87b6107c403875309c20d341428c1527562f3c17c837305ea0a2c8d040c184ae19640108811189e0a0420f408180fe1b2432c84e10ae2008412b8811086614941ca85890ad2107c400884f25be200c421883105f20f6c40387530b3e1cac2a08ef11bd202041a68285182a032c8a393ab1daa2f4c06b837305e90206270867f18aa153c5f6407f8042095c4088659083e201c3a984e10d920e542d0856b00fe2fe49d582e3176901fe20f88050e761d8c40187e51002213c27085250ae21b4438c86f12b561abc35c86b30c1a379c336804b1eba07d4185955129f206640ca863b010201fc0a68819223e1e0c407873123e6456425880c1098115ae20f88050e76200c3cb8801109e14943688ef1262219fc5f6839b07221bc435794f11bcd08de1f18581083e20343e488070ea6200442781bf0ae2008440884330ad64434a4380b3046d1686292859f0b411b261ca85710042095c40885250b1203642d288011006213c3b586ef0a4a00842cf93110722504c36446ef93f24ef44e146c995e6) (ReplayFast.packedGroup 6 0xa6418d9607049d0c6e86f856f049d0a669b88ae9049f28ec1fa858b0636093c47e877d1f8e14842ec41cb80522e5a03fc07f14cd068e42088490f661e6c17894b90531008e01188108247003456040238046048c06181cb0a9a1a842b888c30345158e1e183c115ed068e2c585632b9a27fc0d18a088ac70fd42c5873e8a9b1a842a68571118627fc3188a448397008c09180c30ac6072a296c52d19ad072e2c588c10b52072a2b1c6a10b16153441481cb9b3628ea091c0c30046477466288c31455008e01480c30396158c09195d90045158e5d18123824615369b880208a6309f49a1448f8ae615d457041239182048c4ef425f8aea2b6a124c00d14cd072e0148b8482472d646ef8ada8187017461d40a799f6504202ec029014e030c02e8b6503961a842b9941110024304a25880306fe0f4c12481231605092698382f91889048e62290df0ab604dc0df837f07a60fec17c812309b1072e01480c316ca2fc42c58a0d072e318202ec0c30ae6008c627403180ba00c40e540c3814e00a40618b6518da162c9b882490a461a845818a0d18c21c045f84249a6e221d42c585a5100243041fc93ad1fce538c36681490df63112061c02901862d941248c4f0a5a31642c588c104be068e44287be8187029c01480c316ca068c62a8c7107d61c542b7857521be2c2212fcdc517e1030e0148b65018631544608bf7078217448d940c3814e313c9b8887511820fac2c585a5101a1f2406142498a4631a20d1c0a70346162c9b883eb099a2c0a0d1c0a726e2314457f8cfb2545030e26680c2814f00a400680a70042455c38a8a908187371457740298052030c0d18249186a50dc01ad50b0069092662783ff286e0dfc17695130069068e014854c833b173c7504029833a1a8401488c12a1613720cec19d034628520cec0290a6250dc0d1819d04921c941eb80d90b4651c496182ed16262c2c331874515ca1b443ae4249833a00a429894370012581c361419d805214c41ff83d504924dbc3928da1221a51c400a819d28ed09262988029034609242708c8c8493158c1ea82490706567c34e8745091e108412f448f8342069c247425f84be3d72124c3d5271a0bb434c959f0d3a1d14124469d97562f049ae8bb88b473a9c06480c717f914c60d180c318f9088629186d10ae650120d1c0290186068c11083ff26aa50dc37a8824844328ac0d183f704420b34350422187ee068c1108811059b15d438a422183460fdc2ba828902ca0bbc1c082cd08064e8c6d18221058e1b3404c879d1fcd0b366518c15264e53fc9cd41a3859a14c41ff9355286e0dfc34b869905da544c370869d0b3a0144261809b0346010c01e802f138e2b9c820453187fe4d5486f934b0e2e1554aa291d100a10b365938717026e51042aa90d3059a137440842cd87b64e7c0b083ad11d20bba014c7030186003429882cd00522952298c00d0b1226ac0108aaf102215c4270852312e23bc2166c5a31562168c01080090a62575c16645a3801a08e400494531362182c2c48ef110b21ef438c85a28e0700344d8858900421bd43508ac115061c0627093948deb148c2ba82cc8d87148c166454d801a2a3a212c53114a90d669de8a828503148c59e40c3884a30ec2128a0d084a030c1ac86a105024dc443a86c885030d643508523118200341408a8d0ae234ba1acc35926e22a3c1ac9371001913f6a16881086b32c0c3dc892317dd030e21280c30d42148c2a68c6c818713f41ac870301850d661ac8b0889fb15d43dc802317ed109627e8425142913f621284fd0d861c0435086f5001a2a6427094688e0313f421286c307c616042ce86f703821c0488693b7290e51f40b088348e0310941f48409004220442c3800d14f21c3454c46c387d21b0c35085870a46133458785710d931c04a0846c3962215d485b8bfe89fb109427e8a1907d245b449a44fd884a0fa427e86a10b0e148cad9914b078a326227ec425081246fc8ae87c70f7a0d64364442589fa1b0c389842508122304408858726e2587c3a185a50e031c04400474388121c9a212c3e926e2102421285890e7f587c266914b078226ea212c4250e4f148c40844258a420f740b295cd1a12115c35a843f0aae1092389c4fd001a26c227ec4fd0d861c9c389473187d21c52393d3710d420fa457487148e2713f4350800d0e264bd438cc4e1157d1c4e1f4871289fb1b0c38c937115d213f438fcae9166e10ac57b44fda16e13f4612471987d2003433380210812204438ad4110e27551c400470d878215c438946c38d8658440118a448d87030c36187038812167c38b872b05de0e047c946c38d861a8420987bf0e03213c43d46c381860d641f48afd08221efc42786c310f60022361c16507d22bf420887c70f7a1efc42785890e3e19dcb0386c30b4e148427186b5166a42dc61140c38812167c395802101851bbe96f8a208d93107c64946c395fa581c8a546c19412507c3df84e1109e4b7c65746b985e60fbcaaf8d9288a7100c229465981561962039d155047e01cc26a46b3801e002c0c240ab8d6602ac17a46b388f6121c2448e528cff3c3c780818d1c1519b67348d7d08ea396a32ccd5d1ccd18ee026844680f301e40be428f96ba0a3c5b84637ab2e4162312c11122e9168637380068523061c14843b385e616821b2c3af0766)) (q (ReplayFast.packedGroup 6 0x213c778805c818315d4182802b00461b0c02e4057860a00ac011805d07ea1c52015c2e3005501461fc82ca805701fc086805100564dc402b95cd0a460534520405180fe04349b882e500fe030439382890056014409b95b880a301fc01580c100a21c9c1448203026e580a028d12904be01440ca40c180fe04349b8805785ca015c2c5807f0056043437b83dd01820a7c0f0823280af44a4172805681830be41ba80c0821b0494086802b05ca01fcaf195b90512026c1a984570b32087ca3a414d851204de0b38352824b043409282e514550496086802b00fe08dc14382e52bae0e740ff858b0ae6169440188431002213c860807f005608dc143810d0b3e1cac15b89d70d5e04941448137035a3f3209bc287026e0f6ca6c9381029a0eb402092bf043e170ca81868305b104960928158856f4c746034287826e0f6c17c837529b108de08681ff0b1608dc172828681830304a6c4287965a4e6460d423783fe162c0868237050e581c2c585a5214e2002143c3fd00fe0dfc1e9858b2c0e1694401884310020a1c9cc89d70d5e2c7417c8d33065e0edc06042878752303211bcc1527322c9a0ffc10d225206561728b84821b44a40ca810d13be0fac2c585212b521024ae684110f7e43042d581e70292037ca2c8726832b06540868523001256cc2c583eb046e30bc1e08dc503fe56da11bc58b07d61f9c1e2841103ff1efc86085ab03ce05240d1c0df0a4251647e34195881244a4143410d832a043403f94c91195065689481fe821b04344ff81a31475043657e810d040635dc59b410da252123c028c409032900ae03f805106fe0adc515823700fe01441bf83750056043415b82c119460fc4adc852126e2162c06c84fb1c0d0b0603f805106fe04349b882b703c208dc1ba858b04650ade11b858b00fe04349b883eb053e148415b89ff0782103c11187c102921dac0d8811d2162272215bc237040601fc08693710e3d0a7e2c58ae906d908de03f810d26e201441bf912904be0652086c02b00fe01441bf9129021a148411b813721be06c42ac8149050e0adc14f95b8856f162c11183c5078230ba143cb9717462e145ac90cd13bd08de11b810d0a4200ac03f805106fe0a1cadc84570e6a159c14fc68305a10a1e2c5852115fa0facb0c82230f7e1f040a490c10ed606c40f3811d01be42c4a2c9602846f01fc028837f2252123c0cacadb170a2d644bc89de821b00ac03f805106ea0dfc894859f021a162c11b90df0ade1694401884311962f3c3958e311f9a14ec0ca8087053e331211bc10d0b1601fc028837506fe581c2d2880d0f925864119d3ad2019043603f805106fe44a4086934b017a07fc5c58b5513b22e0c270854e83ff576431e410d80fe01441bf912900af162402b402b80fe01441bf9129102200ac291807f26e20dfc40883750b0e015c08681e10b4a20048608125a896328a086c58707d60e4c2668b1c80af097c2d2880d0f92104c11b402b860a01fc028837f10220dd489482b30b3e1cac3708e31000e148c0c38fcd123606ac7a08f1b021a015c27b802b1f66487c7bf83430c3608cc3c68759024a15d40ff423796aa443c4ec41ff8b0e07fc2d28801101a43043e4944b0826328a0ffd5d90b4a20343e484131709059e06c868481830be40b380c102610716475864480a301447c940c1838a03020cac801101a213c3e4932716ee30246e28c9e82af065451d412b81920a1a03fc12b060a0b7c03f412b801a0c1403f82b3056e0084a29812b0bb22ac411b85890cce0fb4124815703fe440c7f393c90582577a0abc02102ae15c42d28fe710021b44427886c84930084124829580721c5211bc2b70ba104ae3058a650b1206f42d2880307f2210c8818fe70c2608dc14a83cf080e1bfc0fc86570bd604aa316d32716f5176618282e500fd055e006802102ae048a2e8c00d0ba216242d2800d1002200c427876b0bb2518c1acc02102460d6452b45d994c629249de8a5c8ba315d42b88a528b7f11cc84345a9808257ea2d1c4ef09b915362c081191bcd0cfe228954e863716fc28b42b7860a44a403f42218552075203fc00d056e008c061802900fe0dc417c83fb067e0884967831a84430884535433f86e20fecaa4407f8052008c006807f14c90c6e400858709de514c30585a4857b0f4c43242b78186008c00682b70cce1cc215bc00d1561082655781cb8ae21c520abceff154501fe77f8aa48047008c1758157004601fc00493710e4a1b5203fc1570052030c091800d00fe2a0c6a48a4082af008c0e580290186082418d815711820fd42c585711186168c50189bb07a20af4860884f03ce0794a0b8941056e0524366833f0a99168e2b888c3034727240fd8a4482af23040618029041215c446189ff018615c401482091186055c9a580bd026e0c6c1fa81bd06fe0f4c13e8a45266e0f3c32e81a286372304104815706fe4dc439280d90ae2230c4e4831b13fd153637d89f686370334761424fa72e4ef2104c31b1182153412785890b4627441048b5e8b4707ec38089e08a9b230418d815706fe437c09b934b017a529c14c88011006201c42788430ea6484c27083f7128219dc084807d037206bc2838e3e8637055c9b887251182036414c88030ed61aa431642998ae2437427089de849f26dc56a935d15c1072e01080c30396) (q (ReplayFast.packedGroup 6 0xa2061d1290051029e16f8028811f0b7401c402b805600d409a402b8052023c172802a811f056c082402b805600d601482df007100ae6a089aa8053023c014802b0b124ee406180dc8057029c04780350d4200ac54740c3801a030a06ec0a7160500d6053808f09de00d40538a8e8187029c047825f151d029e00680dd014e030c1fb808f005229542de82cd0245037604780dd0072542c350943709b9037604780290472030c01c86a1011e00a46a080390d420fdc16681cb1649029e06180dd07ee00840538a4081bb0fdc12480388187023c13580c302b20ffc1fb825f01ba04f438a426b811e097c0148239804220441fb8d410411030ea1b8238811f023c0618b64849309ac35040c3811e030c1fb82488187023c01c83f7052a1a82053c00d039626ba047c00d050e029c4d8808f001a030c54685bd1499029e1438ae90072029c350408f801a023c55f4287804205641fc8287024a455c38a428787f2273c38a42818efa2164988426bac3e1c5212fc0bb0071090e5278997155d008601088c10071058687a800682b71a8401c413580fe26a205dc135025e18a405d8015023504d633c815b075a0f7c0ea824303b102ee2ce8135025e18a410e80ba821b4e840b081650219093e36888ac848309f496d41958e9e1d520bec06b02f904ae0958194846f0efc8ae41d7a36a4b440eb41e1ab4a081c1cd81e084670bcc13e8207061d087e1d289c4843309f40f041ff956231f40908b2683cf15540ed415f89d6057a0f0c3cd068d048e010812283870fbc29840ab8a4202aa056c4030159014e029952c827b182c0274113818630fa006c187001903ee2cc87f681e3070c08940518df204f2023ce3701e100e6023802b16b227fc01c8c250ae2230c1728bf0808f008c01c804700a203ec0f3821905da0f54011959f03c215cc88485e5108607fa10cc58b19320e5c64641e7804603ec3628039008e00ac5b795d917461dcc35b8841109e18b45b783d506f20bb4acf959d169903ee0288039008e0f540df802b00461604025910d0e4a0bb41729121270a4b0c6d080b70bfe02d436391510b0a03ec7b58ef701ca030c1038bb081f703ec5b741e197ce079c3bf8f6a80a300e4023802b0046277c50a80512c2229148848841109e0f1c0de83f9011a10f4a0b800914421b340b5837907f60da417282f10b822832028c3d526de443439282ed023a02f499c92c313da194c14d8a20808f00e4015802303c2014402341ff88520022028c58b03fe4e6c9ca93990ed23f1c27085210a46213c0288ce083ff2ba459b88c305ca2c0a023c023005607844e4815714761da402395cd0a46128c52041e183c2277a0f3cc99040e2f9a0f0cb6f15b616f45cb41d38b320c6a0d1c8b5000d065619d8b1a82cf1adc67240fb969a2d949818b7a808f162c2b8824e807300e460a80390056477402385212bc656e45c2858b198a28ac27085a71002213c0284047808e03ec01c91dd005616242d28801109e059c29d80511709059e2d288070ea628ac5c28cc11186251c62782e3179d011e01c91dd0056011c2d28801109e204409bd463170903ee01c8cc480bb016c25440478b0e162c5c3403981f601742c580390ae204dc02385a709c227fa09bc57100ba162c01c802313ea138441640fb8072309202ec0fb0073059c2c581370ae200e401181950782017444d83eb0f7e43040f380df0b560524427852123e2520433b8560832b107450a4167826e00ac01181672ade1f1c3de829882cf15c421589d4829b05ac86b4137826e0fac01c8023191a05344e794190f7e018422b852d19ae138c29f414d80ba0fac2c583c11b72088c51d81e70292068ca0f413780562e5a08cc26b073101761e091b28073046401583c1004600e46bb805d191900e601c941f09c22e5a08cc811139e1b2207dc02b16b103066a08810808f0fac303402b805644a401480c12b6604642c4804707fe50dc0ac859d2a16130c0a480fb026e13842164137887a32ba07dc8ab1971011e89480c10056046401186c50052167c39580fb02b205940234119805227fc51d8a0d148a0fdc21e801b14424ea40ac40fba25203042c480fb0046542c08c8c15181a30142584119ab661b04662935d19a103ee5f88c61072e31b2023c161026a03ec02391b8821b003c09a85dd01f5030601580b7274244341f18581290e02d49b7812f276e1bdc0e080230b3a08f408c854d03a64e14344824080bb3504670402b80ba00aca1b912900520f240608589021a3054627939b272a4e641fb876909c6148442782cb198104362c4857507da1ee45f8915d0f7e506c8a5884f09c614841658c1e818344a40159437141a27fc51583f7141216243df873f109e148416595cc805701748948029005616f4670950b01821a8c60640c18b12134a015d129005201740dd8a0d148200ac4ff405d93920174a1b871f164d01762c4802316222cf402e8b2707fe44a4581859d2a16130c58e814905e61b6410c822705da2baa02ecb3d004635045884057801220941eb92c28057542c51083090ddd008e182802b0052008c2c3805d00ae576427782cf021a169202bc05d00fe015ca64960680bb0c14015802900ba030403f937115b50496072953880bb01fc9b88ae9060a00ac02e8023018201fc9b884ef050223f44e4410d9002) (ReplayFast.packedGroup 6 0x2eca1c9c00d175d0e460068b4e86db00345e54369801a2f421acc00d17d50d1e0068b2a8687003459d433b801a2c52198c00d167d0c4e00689ca861f00345764309801a2f8217ac00d13dd0bc60068bda85b3003427242cf801a2c1a166c00d18dd0b2e0068c52858300345d442b7801a3362151c00d146d0a7e0068c5c853700346104299aa4e06da14ac31b0d0253b20b0c3cb0b5904260b08108851f0e3c2ed8f06850f3ebc7ca85111e150a167868f1108e23c2a13cce3103123c6a058c0b12ac509ae1f688d884bf15fc86f811884931b4439042438b2e15fc4bf924b258a03b41d18312847315e40648414846301bc23141cb8996140a045ce1d1eae00b41228f6d0c3a072c7c082311dca022c7c242319eae38747c2861d005a11cc8bf87d70fb204043c18e93009202c48f08f8b0bde37bc8ac41cb88da17d401692450c3a37020d5c57f2881066e0068cdc81bb00d40ac93a101ba4e7a08cc119004905a65b786b7174504be0979057209904be35787f920ae413a08ac03502b200942c985390c6904267e481151f9d02ce3698a20804b00940598108804b00940aa803502b206fc2c0910d0bee02cc9c292a9016902ce34c802581660094084c00d2b3102ce3958025a6de00940d381ab021217e4886815500960f8c2c086f7006a05640df80b7290e4e840598021025e0e1c1a78147815600343278bda825f0dec0558232804b00d40ac8155004a4e1499c85ff255244342c081bf016b368405b80b504610096084910d276e05540a3802529e60292012d10d276e4dbc0978147012a009405a8155016e066c0d485810dee00d40ac81bf252a143c34884c4828f04242fc8155009600d40ac8147036e05a40b58243039608e2121c27904a20b8c9d3912e828f00d40ac8155028d08e600691bb17b5051e88683e30b021bdc0df80b7290e02d49a8410987c6160401a81590a7604249c29339274e4aa42ff81470f0a1b1a084c03502b214ec9b782390211045637580068213119488680bd02aa012c01a8159274a090c03e809f04920fb412886af0e0a00340c28f8b1eae3e0420787c10f8a04543a9949b021109261048f56848744349db936f025e1f4405a853b0b021bdc0df81b70a1a12b211cc1a72ad108ce0068c891726130465640ab8cb202ac11982f508fe41c2119c48b0ead086e00686c50c6d08260068c1929c23202101c00d051d045600687a90f2e285c500811513dd072e32c80ab208a12148164185801a56020adcbe70d6e2eea0aac2eb017702ec08cc57f006a4c040ac40e3801a320466a8cc9171232942bb87a481770b7c05d40c3801a1b14acb872b1fc502ee0068021005202ec635800d05f62e82028c3bf023100d6006803526e6030a01ac03505ca01440aa815b01c646fcad1415b82aa00d40288c7b17f2038c641912900360fe45b540e3a6d6038a0aac2df006904f666b90cd183d04d629e85b880a304d42d18d4101c64bdc5c2805101c61adc2bf915328c6215439d86d10a421bc2028c03501c61004668857f037e0f8c9898723050a01449c2851d2671038e00680e3192d04de006856881c7038c09ac2e5006904960068be48247003461640e39a820082047c3ed26d100d601a808f26e630ec07184ef011e4bdc26e40e381c6023c9b98035024a2dba071c08f26e600d450a40a7801a172a047c00d006a023c0898005141d023e047800d014d023e00683f7011e290c5d08cb726220394198408f801a00d404782eb05da038c64b408f801a00d409180c3011d048e0068123001a285c0928b708247048c002c00d0009048e9b88a4681870014014408f801a320400683c5142e023c5b8408d801a325a01ac035011a030a082d293098603761d1947c8187003401a80a789de542c2b4408da5ee168a01acd41006a4be40534035970a00d466285770119029e010800d006a0bac27780a70ad100e60068038814f003418286fd0d8a565c1ea837905da567c616959d17c902860068c64811f163c6cd40359a82008c01a92f900ff0034678403587aa44349b7872505da194405e811d26724b0c329803525f200345d98bf50536312201ad36f07aa1c949619385256e1bdc0df910d26720a8c1dd83e525f200349b7812f07aa1c9496184ef221a1944a7981852672194c08e80bd05da00d45ae8b7f05362d3a01ac725270a1abc328858107aa51f418293b705da086c96181bd006a039400684ef18ca1b8476f8ef902aa00e62978c10806b00345008a2313de0f1c119402b8d4a13b2014c00d1485008e668936b0043333c006c00d014e008a006c00d006a2a6c050802b00420efcaa987c10ed6168c014402180560084ae0803902b6230426e402b80fe00ac01095c10e96514c10193a92b9101fe03f80208057023c0ad802100561092047c523004101fe291815a804300ac57485890b4a200c3b580291a8200ac57485890b4a200c3b5802100530034015815b0d420d62010c02900421372014c07f005200ac57485890b4a200442780c3001a518c5324029811e00a203fc02b15d216242d288030ed62004427800d005228ac12194a3026d00ae006802b006a00840ac83ed00fe350438a8571153100ae01580a185ca00a2015c02b006a2abc20f88030f2e00840ac807f152e00a4104839b07220b7c53e80cb01ba028453640dd85c6))))) (q (q (q (ReplayFast.packedGroup 6 0x59e0b2810d0a7200120b2c10d0a7200a20afd39f07460eb49d080f3021a14ec29c8165286e166c0af872b0d8a572c14482c7281a087447491cf02ce06b4192801f0b45059e35f81ae82bf043429c943702be4dc4012415f821a14eca1e81c102be4e7c1d893a12752043429d94cd02ca059c22f84ff099e48d4893870b0e0e1a6ca27864504d209d413982e901b23a4c7c08f351eda3d5c0038e1d1aea08ba0b3c15f273e0e8c0b2859b0a3e155c2b384e909a21a0410086912241057e9cf83a327424ea4086853b0a722084a8785052a820b1c30f8565088206b44588005054504360b2852f25ee4dac08687f5052d04362a88299036614bc1a994cd02ca4bdc9d0939f075e0e8c086815f0b360a5c14a882108be1b7c2ea81668aa30a640d9939f075a4e840b281b126b615420b3d1530ade4dac08e82c702ce06dc2a98c5921ce16f4598455384e602aa0b3c0b1034e059c2fe881282cf16e492b86750aa6059c45190311ff2162c82941678bb245b426f81670ba11766818847b209117462e88a19140a284c31889f48ba3137c646455384ea40fa14cc52f02ca10fc6b241b38a5e04349d092f702ca50dc2cd9153052e0a542be8821224a06cc1638387053106ce9cf83a3075a4bdc0b29437036206ccaf88335070d0d4ea6681650a5e4bdc9d080f30cc203b49cf83ad021a057ca1b855303624d6c058821d06a602646518cc10ba217645e78227189d176675a8eb908f63ada2e8ca2b0b5b33140648b268aa7533429792f727420434a1b811d058e328c63e82f322a615bc2be80370aa6211c18885ad18a9154604c821c8a5f50dc01094cd09c21744a1b852f004a533419d83ed059e0efc20787bf0aa24ea428e45d180520fa41e185cb881e1f043b585a48a5f14bc0b293a1058e06c2297d3a100fa0a24a6680ed043a0d4c04c9437060a001420b85a30a5e15a420986390f8a1e4c1298225044e21e42b8415f82ca229c0af45bf88261efc3e0876b0b7e143e287851c8b7f1b4c2a8808f067610742a490b48b4b14d427b415fa74203b410e815f27521694326421b8e56086a15ac3bf0d76356c7b68f8d0f7e0ad496d45bd9a6a45722dad0ef0d75143e29a850e8b3b1f4c9dd82368b070dcc2c1455b86920e722acc3d9263e342c357882e8a8b3d4473f81891e59116e1db84711ce10ede1ca83b5090e11bc72f43b5891612242df43958cda35f4246847720fd0e2e2ab873886fb0e3c335437187b20e52147c141051d0d3e79e834f1c510d9e230845b0a850d469e680ce869f0624789432d861a3d9c2f88f58861b17d42f98f9e860f1b8400382f58da21dc2173c33505f20e320c7c67f05ce06240c78f3a85cf38940c58e0e8553156494c4297912e4c02140c5c31ee5079e140837c828713ac0a141db8d6e2ffa0eac2e509c1073e1878011072106d61e681cf052d0666002802882e70484888830c82db0b3c2b483970a9a020c00281130242051e7838e1d01ce52a2085c1b5018e2c02067cd4719fa06246a640b5876a0edc19640138e4a004c9b783d50b021c943889439016a4484334804b0dee06fc9db910d242e1d248de838b0ffe0d3c02d84af028d02d61ea85810e4a448433487110bfe06fc01a910d016a0562009c3d50b021c4497092c5008a485c1b387ff006a16d42c9815880230044183802880230044183912909c1004617583ff0022343c35e8013007e00f4ae1401380220c1c00980cf07aa343c1ff80ed0566166c261842102160bb4092410b848a20e4acf80d38d3238ca067c011286e4ea49c682ed0715004e18380048023056401a816d2b12516c008817307aa16744c0801303a900460b68159006a0ffc1ea8011030203440f384c28023056401a912902da0c1c00882e70e8a5624a2d80cf0ae215a4a5a82f4819f0f540678111002616f40f340cf860e033cae1401187fe3c741ea83ff02da034c0ac8035037e042c0088071146a0d442ad82aa82e705b40ac803507fe0f540c085450e6e130a069c1db01a61554a90416d87fe3c740ac803502da05cc8828159006a05b40b9804f060e1c740cc95c3023647442a0818306e217020ccc1730e3a056401a804f060e03b415485c081a707540ed913501a5004e1ff95450026130a067c0cf07fe03440cc936f02b200d402780050b83150414885890f9516f61ff9523023516b62a887a6861b0bcc090830c8b570014216456585124e849cf8565043a0eb4a5545a79ffa13c22d2c821088d0036006958688170034205404f801a013a20bc00d082d168e0068dcc8b3f00346e8458b801a526a2c4c00d2b2d161e00694848aeb0034a374573801a25122b8c00d144515a60068a0e8ac300345fa454f801a2da22a6c00d152514fe0068c728a6300345a2452f801a28b2296c00d1479148e0068c488a3b00345904511801a31da287c00d196514360068cac8a07003465244fb801a32f227bc00d19c513b60068ba089cb003456444e3801a32da270c00d18d5134e0068c30899b00345a144cb801a33ca262c00d172512c60068ade891f00345cd443d801a2dfa216c00d16e110ae0068b888853003466a4425801a332220fc00d198510760068c02882300346484407801a32021fec00d19390fc60068c1087bb003461943cf801a2d721e5c00d18510ea60068c18873b00345df4397801a) (ReplayFast.packedGroup 6 0xebc1d183ad004a014c027859b03d20e9c03385bb09a207642b3851f06c62084220808b012e09140708f071e023c2c7848f050712074418282130f023c0c2fa820c81c30d6c109833526d61fd204bc0a9071a19aa045c5bb03b2013c045804f0b7607649b587f51042110404b84df01c222c414285a9010103862dd86992381025e04288b91c4609d462d408b8b76470451d8a2b139256942b580d513fe285405e821524ad019e029805d00c60114026803f03d2002c202859b09de13442b3851f06c6019a031c05d075a025c0458062812f014c2cd84db096a1b5a045c05d08060ffc20283a3004a014c027859b01da03cc0f4821d074e13ac051851f0e660d8c04b85d3048615fca43838902e228cc7c18e1d01060a9c0458bd6812f166c02e81e9043a13ac28f805301e610141b183a70e66009405184ef2306019e70880f1012e1a640338f6f1f4a3eb47d48e211f2a3a5c30b960080cf113c3ed87df0fda20740338fbb1f2e3dc47118fb70c2a092c93f40678cb60b6202ec05d0d7a01742cd81f309b5018e076841b0439017602e802500a6166c27791292752130c1d385bb2382463c284936b0e52018c1ed87fb0d8a0e247c28f8f1f063e0423388a280c7009c03383d901c2018c06c80071d321b4c09540e1947627245158a0d2be627fa031c3d9060a14840a483bd009e001c070891b06420c7c18e924100c5038606c919f01c24db41f6840f1d261f0c080952481c31a642734067809e05041c483b9015a03847c2406582ce4f5a02ecee902ee01740128053009e166c26a85bb09a242bc07680f70552515403383a702be142434c817501521f8c0c2819111621ccc895810f00ca176c1424191853a01940d14185804a10841c6417580ba166c85784d501ee0ba4a2a41719f0a390c7c041278da62c7202ece350b76014c932859b098603b4033805d024e10840afd1c100a5049e02987290845019e2bf85e9290d017602992650b36130c35e83a703820eec27780670b76463c8e0850900ba049c7c280071f1a3e0c7c08613089a1f643ed87830fda0b6425c84b71d263e2c06c80b1055e1a4c1468f5723764ff202ec441233e171c02e41278d32229204bc6991161019e0e083bb00a6499435e8027074e166ca9084c3275244a401281c109de049c2dd838d0712454c1228213060a0c5418b8509000e018c897826304c2170c22088b1012d018e122815f00ce3eb47bc8fdb1eca18640314067848a184c0338f6f1f5e3d6c0fb869f0be6466c3c087870c921b9c7d586931f51019e12280671ece1b9c1398f6080cf184c0b88f7b00ce11543ec8783041a1784220830c82e307d4309869f0be6466c3c0915b0e5e115432486e700ce3ddc3498f7482bf3c547858f171e0a3c0c309806708aa17cc79087d8824f014c078c5bb2381038626f808501023c94706846700863c8a056c6c5028222748b68f26812f0cb404b8f591eb63d9c30c844d22b63c0c3e69160812f0a1c1068619045a1e02032c24501c101760bb809680a70194029815f033200942e4405382be014c22b8065274a0174093815f00ca014c947858107c61bdc0cc80250b36070415c821d2a9e13ac3bd80fb09660944a878403015a0ba4078412782be014c22b80650b020f8c0cc81290862531ca87845d0695014e0af806504a20094029854702be0194027802903324e9c09393a92a1e412c0b88175030a02141818e46830b1b4c2864171804a013c0af80290b3650a418d8439224e391c57d80850a19049e0cc802502be0044093406582be004401281990e561624362821b07120e3c19c81771ea601942a3805302e1019612284ef08ca115c3219093215a01943c7860f0b4e409412c901082e31cac2c4866e82bf4ea41988025009e05c40c2815f0fe21db43d586b705fd0616012804f02be05c4096851c82e30664046415f82be13da0b3c0c901962bda0afc0290332057c19d816705be044c1fb82eb29ce101a0b3c19902ce4ea4288416783320cec20e93bd0ed61f041f981672856101a0b3c199067600940278029083a4ef43b787530ed21e7c06482ed03aa20241ce841704ba22240e1415f804a013c014819902be05941e494130eda1eac0c293a902ce00a4012804f0792504c3b787530ed215e406481bb032220240ca80df225206cc39281af02e2531c3459356835f0a7c14d82410a1906468948029004a013c1e494130eda1d8c3b48121037606cc1ff81af01be03fc0f58149032106ce28182cb04820ea20d7c029004a013c39283d705da137ca0987690f3e15e4064823901060e5c1c982f107ee09f415f81b508ae19dc32985bb224106169d482df0052009402781650792504c3b687ab0ed203240dd815f05d610a428182cb07c219c40b992db05fe081413d86af05621c3c1748dcb24661a64a41864f06d1059e27d858905fd05960af83470a620bac9d4802915ee032c06c819903be14740ea872505da0acc1eb81cf0bda4b5411382071d51057e01280290332102489493a90aea539c28e82cf02be0ba457b80d9068a032c691415f859e14741c2830f021b17b4a5a4025821a14e429d819b286e533408685390a764ea49d0939f07460ebc0af816502ce00940d783e505d200940108413030a1f043b585a50b7e0b3a0d7c387024a086c0438e1d0162408417792570e1d)) (q (ReplayFast.packedGroup 6 0x366c0a541178e82031e1c28e1c80bb10240578b310176355c3df884f00ba031c655405d833610240578b3101761fcc02e406d87da0914036814f19560be41b9930b0d5e045c98f414f848a01b420480af166202ec69887bf109e031e96f88110ec20172036c0af166203ec6428577018e32ac97f806c818f03ec519828d0336207c063889f16d902be1e28a332aa61f043b580ae828f0dcc10840fb87da066c20480fb04be2cc487d8a330812066c07d825f166204541f694e719b503ee07d83bf146604540a38b950b22366c16f8c5e828f0fb407d94190f82210c0a3955b1719051e1df8a330b22366c16f8c5881f703ec091c11519bd03ee20480c1000207041df830507da066c0918b310afe0f7c3a08341195642e43af8d3105e622343df8c5925260bdc36680fa824715ec3ad8ab8822f15dc66b4115a6d6066a02ec6fd07da0f1420787bf15720174655924f171d01765c790c1037e000420493e91466039462c82d500b904362a4896a81c73cbc79886e71e59031e61b8bb705b62fea05bd311102102be29a8cd6814f155c2af40a182ce2cdc0638c24812f063c0274093832a1392031c0d900c63a9a045d12b143901fe1f6843280b31e043254047822e00a400280470962147419d805909824bcc1a380e503a9011e2768029000a01fc2b98511008e003203fce2b0052003407280052a3a1bf487881130616038c16e809680cf1b442e240479a7e011a032c3d72a2101863918ca880bf15fc92581d9054201a40f8405b8e5204d2025c591044500b60c58222801b0034027807f005200b400a82eb005201fc0168005002a0554025805180a2101c1e1833a80a30efc1e48346809713dc014802d00fe001400a815500961444203833b0a6a43bc1cc404b805201fc0168015000a055402582df00be016c16f82cf068e017c1cc859d0f7e4304a3586d900a212c202fc5030a1e148c3b587c1046d016e17994130ed21dac86087ad0f820e64165930528d61b642158051804a2042025c39d06da0c2418783690b6a504a00ac005002a0e741c9840b06da0c241e380cb01161c940ea827d07de012c0e39339039e194c0de92bc80970e4c13e8309078e0db418781bb009650dc1ff80a129f61ae2025c30f07de0e44a749412802b001400a804b070e0142025c005002a019c06c872507ae0b940ea92d51d1e012c02f8e9080971d149a980930405005608c804b00b61c941728da10026005411d835c80bf089c01cc0390a210166369851c805b0034014807f00be0e0c1c08115048a0ba406c806704e60994138825b1d3a3a3c6fc8e9100b21844016848b1d3100b601691d509e1017e03f802905da001408a82e900a303640338e92801b00a403f80a700c20144006858100be00140c38389016e3b92006c05100fe029c0308005001a02bc032833b083a14441f395a50821019605780650a3a0fc4063896c80cb02bc0868af7030e001406c80651d26348c1c282e30321043605781c9024502be002850307520d1c20382f3078e031c090817304120b8c16583ef015d00360c38005001a0d1c203812105d20e140a38368801b00140468187000a0ba416f8385296e15d40b6822528321f043b587a9001a1a4409b82b500a610f2006c70f0d5e143c00688ba80bf017c3578117085610f42c3936f000a047421688bb21d65062028c07f014e01840a7810d00a206142d540518ce204346f380df060a1abc9b78165023a10ac028843c821b061c002838905d20b7c0b6813700a610f40868390829f01fc0538061030e053c002838902823c1c0cac00d011906461a281c9059d053e12886af029e061606f800502cb061c1c4816510220284370854102eb14ac82541658b3617240f6414f879e10ac21e858707824dbc002811d076610b208bc053026d019e0b380670795029e03081170e4a029a08bc061029e029e05382c0815f06ec063827d05a5029e27d80a707fa004429881bb05d60f74172853f022e1ebc05780530995053e0cc82eb00c205d40b2814f087a004428e4165879e004457b414f80c205d40c2802902ca053a0c2c42d00220cea0b2c06701960044247414f82ea01840a7801101b2059413e81d482cb00441e382f3030e059432994c50d5e05040068d1f062206143d34165878e059499d81d482cb00441a187950f5a05920c2c3f30f6505960088165015e13320a7c02905ca053a0bac061005206ec0ba83cf085a10f424783cd132e0b943b482410a9d05d6271802902ea10741e589970ed21eb402980af09a505d604681c700ce03640c381210585053e1e784b1085a10f4247854f04fa032c1e39339270a4dbc17986530d5e047499a406180c20b940ba82ed09c616448a487790f62053ca7e86d30ab6044a0bac2e50b2200142b88569029e45243bc87b10b3e0d2417685a280c3493c03081870ae20014ac9406183be061c0ba924f0a0615c427d8587000a0e24288813728321efc3e0876b00c2128c119850f010a10e470e41758e4a493c27d415f80a620420a3c083028d04ae0028997080d03ce1ca83b7076a116c72e40ed8b8e22a2070c19d2451025e20e93370821022e08c8021066215e44bc406780ca14b4066831280cb032c063834280c70a3403293d7018e2cba02eca33198204f466f402789aa018c013800b00ba100c1ff840507ca) (q (ReplayFast.packedGroup 6 0x1ca410180b9026a542205cc01505da0bac009817b02ce01f40858191017203945698b4704fa0bf432993470cba2d4205cc0130171080e17682eb002605ec0b3807d02161ca406c82091da1064617682eb002605ec0b3801500fa042c06c8e8503220822085c1d5061e0e4c085839083231ca40c841ef9b6e45c200ac0cb002906462dc8db7093245c2031c7290106021c09a804e802b0bac0bd801305da0754002820307ea039400a824700c62bdc20e937f132d018e13e820705760cec94387a0802b0bac17680050406004c0ea80e502f6059c2634013a5f2066417582ed05ca018c027801507f60de40098589086d005697c81d500c600540274063a5f206640ea817b05d60b941768187032203940f7820f01060e4c1ce827d078e0e84292840b00c60d62107c011020602f4ae188670bce381a0f7c1d5225a1d320c8d2f903210056175800502f60bb400680150aee16248d783f1261e10720bdc0cb09ed042e1e680e5020610543a685491b4d032e97c82eb01b21ca40508ea681730bac06c82e50216205c0ea40af82e2391a03fc061043a2e12030cb9700b201845d1807f05d22d62030c9df07da539c56d805909da4c4c3918b592672032c329820f05c62d9202cc0af0cee01845d18b970aee08745c283c513be2d3446d84ed07da084c56d825f14ca020c20990cd0632342c3df87c50bd6195442787930e361a7c36786e90dce1e1c3b3805904a902be5cb80611746277c10e8b85219a2d6416f84ed169a277c10e8b85015e097c5328083044a0884a168b9f03c2086c35a94c705a238e40bd80b903dd089610e8b85169a277c27680af04be29940308ba3172e15dc1f68d0b0ca6020c2bf822111021a6c7378209096e127472c4221843a2e140308ba3078a13b411086770d2202bc12f857f015247c42c2858d0b6214dc5cf4221972e01845d189df043a2e14276821315b6097c8668b5907be0b7ca8b950900de135210dc201032a1a6473841e18a6e02a40ca86991c4d02be10e8b8504262b6a030cb97169a08745c284ed26262d64391857d00c22b6c05781e10ca6448c5b7406189da4c4c5ac89df01962d3410e8b8504be2994041942d04362e7c104853700c10876110821d174508861758b5913be2e5c9ae82e516c908769b584ec842b0654379421387da084a046c62717b1019e2a794a10599011ea9592d9237500e60238039035a4d8a023c03926d602340338047043a0dd410a421d95b62e145d1950516dd085656d8b85042a2dea10dc73d082508561f3821393be539c5cb41a1834207cc1068fb483433e640cd8f96825705c47db406780ce00e40d6812b007206b40d0821280cf00e40d081ad00ce084e8a988970d9a550c0d3c5b90d22478a033c811011a00e40d681a70b721c8c03341a78b1e0f1467a91f10f7e19dc860936528a1019e3518067164635041ba8b1682572044515953901be03948f18683189d04963049152811b097c01c4047834e06b40d08039008e06b40d080390b2e130c20283af0746010401e82ef24ae16e2023c59709860eb48a995b1047900e601c950b00720dd4046803906f2008401c837506f2011c08c805107da506427687bf2b46128c40840c186d24ea40604047824a00e41ba83790052046402393a9032a01f409584130f7e1f043e2876b0ea61e4c12a8253044a169419d84b10686081c1048af7020e0394167840104fe1eda095c029068e1094064812b04123642023c03906f220441ba811900420144ad140398052084c1bf82eb1ec6011c01c812505ca0754a2b8256808f0dfc1758039024a069c21082e503aa515c1138117008e570c00882030d8a16248e880e51df500e610a850305d60dfc01c8f63255908562048029042700141c3405d89060172108c48500b90836240805c810f021c02e420989be0172100c53300b907d623f805c83e711f402e41eb891201720f4c52900b9077e293805c83a311e402e41cf88ee01720e4c47500b90716239805c838711c402e41bb88de01720dac46d00b906ce235805c835f11a402e41a988ce01720d1c48d00b90676245805c8337121c02e41958c7201720c8c01109d904ae29a812a831714846ce418587b6088205ac3ab016900c61e88030830715fc925803f106500b62c8857b005a33e20b9c5fb0c7505c623d805c80e301c49be416da2de2202042c08500b9042e085816717dd03ee002936b000a0f4c1bf872908460eb417680fb000a4dcc06c85b91c0e06a4a6c40fb8e5204d41e9837f05da108c1d680fb00ba51c4172951926c614e414081c526f622c20b2c1cb08c503f675e80fd1c123a0a0a7cd692add052e0dc8183009d025e0d88096827b05c402e40ab815612bc02e402ba46a072c015412387f2205208ac3eb0ecd03fe3688a4081fb03fc07e8dfc81f73fcc50e408981120172079c4ad01e60172032c4a911620172031c3fb0027004c032405d80ba018c1758c1e80c7045414680fb00c5045e37e83d72586003208ac729033503ee07d805d80ba330207dd2f900ba107c0ea805d083e004426282b70546105c07282ed05d60bc414d820701960f1c13e8293109a1e52057d5a507360bf202eca330246017409e406d8cee009a02ec11519be066c20480af166202ec1ef83c501f628cc027806d015201744988bb7190a020c08b8b6d0b22) (ReplayFast.packedGroup 6 0x37e470f82ef24e60b2429081930eca1d4c08384b90bbe00645ee412b82560e3c0808e92844f013c88680530b810886110822c820b15fc2cb8104843b0e3c10e406980d201ac68c9233249501a62cb9293098601a41d1951680bb40ac81d805d1c89073e1138f968217042c02e81cf1f2908be1008e24845b41ac84081b51cd5089e71181b51f49035621a84bf01a9089670f81c51f29088e0fa8e28844308840d481c51ca9088683181f51cc10756173838e8397072c7259043038a067481c91fb20a102e60ea80b91c3e07cc71340b9833a02e210ec221043a07d40f98e48844340ac722821120790876720819d205d072e725903303ea410a067c0cf039502e67cd81f5017108660da8f4a829b14e40a6421581561ac407942138d3202aa107d4670666572c32242078b2a45bc26a86910b6d080e34c80f283fb02ac312814a82f7165c03280f3233e05eca6a41ef83a2388a0eac0b91c4504865a0812119310686733833d1ce50656852819d2131063e1048080831b063483a909903ea39da0c6c18d20de07ac72c418d82e20174737416d833204c40c685af02da063c9468166831f02a41b985050a0e01bc91080a3247201041d184d882db05fc0b6418d8262013c0c68f39031d06461048cc4805b331459b802d19c9063e2208733251a467c302818f06be04220c6c1990b721a64031417f9f8207d4718417ba562110439986052bfd05b67d18fc11e724a347e9819d1c61059e7d18fc103523eca09ccfa31fa607cc7e0402d878600b2098c1990a7205ac2ab85550a320dd428b8167036e4fe4037813102724d62031c1a100c504e60b583750a724fe409c81b70d9a4bdc5c8836505d203649a680df25e601fa0b0c16102da3e6c0d48fa882db07cc0e18f9482cf15fc0cc4143a3860d7c684411384020852033c16700ce443405e93b703324ce439281191bce1bf434c85cd05c60e3cac28f8b1f123e347c285ef0c1a192433e882b1046197c25b91871f01019e0b393390332044c2b083c70a9e1c9408c82cb0a9a37140338591276e4dbc3df8143011e088c25185990d9a0524995416785be13820b0cfa51f2e06cc7db40eb85be191c075898082570e3c7c241179f063e140e28e1c821738840d78e1e81f7572c0974035806a0562071ce570352398a065d06d210606d473640b99f6e08447cb4005800a0462053c595014e49f494f40a7a53a45c204ec09f0071024e0538d1a80c73e6c0958fc2803f39ec84e81c52115005670e8f87031a3cd2001c2e505d6000c01487290126005433b801f2876037c6b28a0d13fe29042c683f723521e8c42b8248803f000c01480150d164d1c049805b009e4be417582e500c614dc00f8a4080c7000c9b18028803f27fc03185d70eee1dac0ab4015800600a439485b90126000c0148729002a1a6c24b80f0802b000c014872901260b9400a86010892007ca1085bb092216e200fc00b0b2a46ac71c84910139005634a800300521ca400f80150b71007e00180290126016c17282ed0b76135403294212a1100560018029012614dc34a872900b64be417582ed08b2007ca1d95b502c2481442f93cf202a1b7400a80b90282227407140b987fe07041e9834d29ca0c54afe956a802b4d1400a9348803f000c01487290b2a1064049849905da0b948aa800300521a5439482eb1c724d2400f89ec8127000c01492f90e520bac17680d901261a5405c80fb021628ec02780890152032c08b8e4f0976395208bc4b9097e39aa065c04f011202a40658e01096e37fa085cf39012503ee347800300521ca48e085b901e2499c29c8054819702a402780891c0902e6014934701b2278c4dc89eb19ee27c2049c09305da000c4f640938126000c9b580288127000c014872901261a6c175877501720bb405482e5238216e4078926722aa35e4ada8e392692007a05cc0030052165439482eb238210342dc80f124ce1dd429c937a8127000c014868b268e29140018a3b05d6000c4ff868b000600a439481950cba42a2031c9d313c20c9c4ee4013832a0952001c0cb00060bac0bd801302ce036403186fd03321c9408b800d009e024c0a093a905221504745406381960bac00980d902f6018c210819902ce16243628ec080c7032c175817b002603640cc81670b1207f200ac18107a60d32001c2eb05da005405c872900c6042c0bf820302da000c07d8f6282170054175817b0026059c06c82ed021600bc7f98e8e82170054175817b00260b94176816701b2381c71c93491d1d018e05c82eb02f6004c0b380d900c637e417682eb021602e47b1817f01f7064417580fa83230bb4394959100de07ba085c0b900c60054175817b0026059c06c8dfb021605fe39482e505da542409a951882170054175801301b24a247ae40b9802a0bac0bd801302ce036417282ed03aa02e40cc8e8f258e4b2c7b18e911d3a092c6fc40b9861e08641c94015802a004c0bd82eb05da02e40ea830f07260e442bc937f271102e605c801505d605ec009816701b20bb408582091c020214027936b01f6056c170410b85d6004c06c810b1c0d05b629b845702d9042e394801505d605ec009816701b20b941768e392b1e042c6b28135009e04fc74385db03120af40bf8e8c82170bac0bd801302ce03646fc40b9802a0bac0bd801302ce0b94176807d0216)))) (q (q (ReplayFast.packedGroup 6 0x13a008c5430022034403b9253003e015c408401f811a110407686d10199004608381370a86069406886b124a644aca1e8011003d041e06886b101e1007e8dd815b003e3ebc0e88e2c819b033484f8e7d038a423203bc0d124a601dc28381a900ee141c0689253022e108448d407781a250f4068826101a2110c068912b033e0694199810700ee494c005824122561ac422085c328ca47f4719813704bd041e0689253020e1ac42218441287a002c0c086b30b8e170c0d2817b0dc647f4430825e80ef034403b82618302110a03bc0d100020694183925322563414719807723fa173c2e18501088e15b409986b284bf056c17a826081a345e400180650a0e204441f86d101a101ae0358e12844b0e3c70e4171811202140b842239c46088671381c31c4106a6110825f0352071473f4221a14242140e88e6e8353070c12f4173844a06a40b9418997c62f345ef8bad169505ce0fa8e2081bb05cc06e8f39044105ce06e81731cc239ac0e18e7882e705cc0ce81c5211105ce84d81d12101052e0b9814a81bb03740c482231cd5062606e81f51f7103767ce86b104d2099422f80dd1af21ccc1318f391e5606247a740dd9e72037484d426984ca395479c8e7884cb099472a82691ce6066c73542698d62141c399834f04c509960ce8fb884c7013c0ae86b081c7127c94640cd819a398c0ce90828197032c07181f5038a4192130d091019a42aa12fd08f033a399212ccfc303863ed20f9c38f06de0e320e9c07d104e06742a241b386a2013a0b8c9b91a2e279a0b2cf9f1f7a07cc7e74075a2ee117c03a816482071a4c9fd80aa814b05c40d9409f8206096204cc15f0476129422488210a290036052800d013e026422140a5801a057404f827500c50036052803903a6003424d8f82841b1a3411b41d382ba02940e4c25d00c506ee1948708814b029401c8f82814b010c0378495014906be28d861f03a505c60b8819b039105c60d781bb02e241820d7d069035e41fa0e4c1b30392083482e425d82ba096e34c812a812b129c04a40af8bf6112202ec05d04b607d4057425b9c8207ac816400d82ba003212bc27700c5041612b825b0376041212dd02b035e40d212ccf991f4e06a47da40fb8c5603ea12bd037207606a481641b38366419c82f81c320e106ce12b907d0366425212bc1a903e6421a00cc6350031081e103801882f705ec00c401180220062010c0210031049609280188127024c00c41e183c2006202dc05b0031069e0d38018814f029c00c4251a40600620c1c1830031092e8c7801880bf017c00c40f181e20062124c7f30031090e27c8018848336dc00c423b871600620d5c1ab003104d609a80188473097c00c4237874e0062119c7fb003108b63a08018844f1b9400c421392ea00620f8d36b003107b69a0801883b3217c00c41d7a2a600620dbd313003106d696280188363478c00c4199a49600620c9d1c10031058e939801882bf164c00c415d8a7200620aac537003105362ca8018828b14f400c41378e460062099c597003104c63948018825716e400c411b8b6e006208cc5b3003104462d78018821715fc00c41078afa0062082c1712051040e0818fa5035e3e5a081c1bb02e23e5207ccfa503363ea2075c1bb03923eda06ec1eb2145034606880dd1cda07cc73e40dd842207d484f40d1a0f2395c0ce906c819b070c0e88e6c818f45b4145400d801a0062061d315003103067c38f3509e63e0a05dcd011a06344204ac10b1c4a3e9c0da8f9880970f14025406b83523852034cea31f7a12e47cf40679b224952029c44100c9009600c80250a724d8a012c0530032053404c853906f64fe404a802504be454c0988145003a057407c81a680a7006429c805302da454a029c0190a7205ac02981b727f2549c9ac857f04be05541ea839e80a7006429c816b007206c439982130b710066001801880a353bc91140478dc203fc0034029947e27340668a02804314f4027401980320664010840700a613f2010c021003235040af4019833200640288331005200841f685ca80330084061802902324dbc1bb801900ce011c17d842c808f0fb41df840f0f7e4304a35807e80330f8c2c08d7a802314f48cf400d8c0655841d340058022003400280bb0afe0372002c00d00220014014400d801a066400687f300220e342cb800d07b64b140d58133002204ec3f980eb05de046ca9082a7055a4c4c0348019009e0444023946d018e1abc8c380851c3e38a45e78be7097a0c6200cc00d07b6013c00884f7258a06ac3f9813302760e3403480eb05de387408880c701090036027801901a2003403580850182031e2bf897509ba0562060c04f01a20064006806b010600442018163071e1b14083406b80d2165c00880bd018e100c93284c324e6037c0a48521020654943a8400d8022034400c804f01820e1400680831c3a13d4919806b03da166c09b400d81820e74184801106d20db41f386a700190306027801101a20064082812b1c3a020c060839c825713d49ce9232820b00441c740d18032041406880112189041601480690afe00640088493070a0444082919503e246640ec4111805227b41a082a7008d041e0ad8f8e8033006488680110d8a0e3c3a34019844e492c85c8105022244dc2cb857f12fe037c0a4811d03ae01a402780110256) (ReplayFast.packedGroup 6 0x4ea403a83ad07460e3409e808b0159009602c800d0152002c002807300ba204403581e902e2009472e405d801a02a4005808d02520e3403c805c811b0034054800b0c46023404a81af23f6017204ac36b0db647e402e408d801a02a40e0838d071e100c0b6836f0db647e4285809480e701640058073275200341c6808c80e7003405480f3000a20440f48171004b28ec08180250341016600680a90016001402c8073102201ac0f481711cba20fc07f8e7480e7002c02c800d015200140bb838d00e6017203cc68d0cf501ce006814b03f9016609b800d0152001404e850700224ea40b7838d027a02b48ba912b041d00f600680a9007a038404e8177071a072a01dc1b705dd002e001800a803b055426481e300c9002e03c803b001a013c04b800b0d221a3c00e866522aa0b5c103401d80e627b4718801d1021014e053828e80170164075800d071e0f641c680790076014c04b814d0d221a3c08d81d90aae157405d81d50162002c1b3918700c902c60758053001a0e341c7803b0d2207640a6811b0aae157405d868f0d1601641ec82f9009e025c11f80b105560d5c06040bb87b2085c192829d0506468c35640b181d6025c158864f229e381c4f64059801a0e3c1c680790a4200ec027811d00b2048c408815502da1a440c94079807601c6348812a8077003404b8071007608dc0eb824b0362042c71c958f027e01e201dc00300e2003402781f102aa002401d8073979e0fb40f380588077025c058805300e600ec0f8807102aa0024001800d01d61994327838d071e0c8c152829d1dce06cc8d1807a816301c424b80d080e302c412d8070816301c404b80bb239a1a6405840bb80a601c48fc8097019901c6075809700e202e40088003001a013c399810f06f901c604b80ab088638e40d84053812e170c34080bb00e2014c22f809d042902ee34085c3012e54d4a478e39089101c60a6861f0c42134426a91ab0ace38e4038927b017503ae00182ee812f0034a8480a9012e12641034097801a54240d3407980f2025a024d2170092109a00dc01b1361039671484b71c3d038e7db8f9b09723a72070c0b101c204ac09c91c71f25038600680b1015209c40588641253640e482881c32085030613c8f4081630304718863304220674837800d0161030603b8e7f1e7205fc72c40779f8201dc79c81f51f4501de0fa800d00ee02c6027873303a500f60c68f39007a02c485081eb1cfd02c60d1819b1cdd00f60c68f39032a39da007c00f007a060a03ac50700e902961b093c080d70034058844b0182150c03580a481834a34058c44b016202ee04e809481633ce4225809d01e5029e1228225010602b201dc0bb007635ac1238da4813b00342a1405f8262017c66283bf2b4605640af824280bf042c0988305026e1b142908cc519ca0efcad186b702b2053c10986330466059202dd04101c240fa01fcb410d6e2c4200ec155010900560a6808d024a017c0eb810b002a061c3658f351f0a030401f84a12aba05440a9805b1d26007403f84b908a632ba046c015251a00540c3810500de4884365405f9022089c004405b802a19047c0401b8036272201cc05f007e22bcad3917680430554006881110ce039c0be802103323c1c79a81ff02a2018201ac00d009d00ce3ba93cf0db900c65158a3b13fe283452280331391006e5158a4519162852006c03900b6003404e8b85013a00e402d808d028a006c018803504a2332a01ac08d0da200d40648579014e039401c814500b6094462a941710a61dac16f81cc814f54e40464031830e15ec1e8858f037a1b441fc8d3f28c64bcc42988590ed607e43be803103c9006e01c805b04720274592814500360944596401b87f20234368803900b600d411c801b25e62bdc072832a813b50b4046400d801a542c26e808d8072003402d8810806b00e402d808d013a334400680351a2e273204ecdd30072016c515408d807204dc09a4043aa722e0a014ca3b13fe197401489cd13c233442bc854a8073010c046812b014e080c01c82770139029e0468043001a015405382710071015609580550d1a06c2053c00d011a1ac40554043811a010c00680a7029a006405880ab01f608c2058d28b0d320632053c0a7008702c4046800d00864a6c0a5404381e6010c223860501da04ba058c00d0d61029e046809e813b02740758258813b03e47d340259b96118c42885c3088a02ac058803d014d003604e800d287a3ce40ae802508822084084409d801a05740e4409b87f245b452283011391013657193d4801b051404e800d0372115c07984a7009a02ba006c145047604ac04d800d0896206c0b5820d0131031e8b68a3b018e3ef425d8ea2813b02740a2825d2ad1034634c868f01e10236046815d006a05140c380d10113033479c80878112021a068c2630172214402a80b9029a372c7038a3b005e1a5c343824109ad03360b981ce811b038c0468145019a498c34c8160819b000c0ae807b102102360f881ad028a0574046926304624a2c3e7408d828a038c0b34089844207140ce8fa8810f3e940f78fb680ef39640ce907a802f005c911406b84ea02a202bc049009a066200fc01f1e92086470b401f80d607140fa8f468023007c06892530022141c111401f8022057400f8089010e26c200fc01f010a27b200fc01102ba)) (q (ReplayFast.packedGroup 6 0x6fc20787bf0f820184860884f1086012c9f494170292037c366843126a2118451d84b52ab603a450a401f800a0bb451581f1000a0bb49d4800900b20fb40f893a9001209248b685e3006900760f88a448037568c004401980060062005c0870016033200cc33903e2006404880088033053400f803507ce0ce40f88005001a0064085811904261484369924f000e141441087f5003a18cc31f800b10761b7c06683bd078a0efc355803904de471c1978b7280331b4c00c8035000e0ce400288210036008422b8201010a11047c382571c490086010801108a20262010c441013d006e00f8007067220841f3852102aa501c00e86331076006c2b1401d810e458c0b04019801a26c419c804703e2291400f8019078a00141cc87c10ed60ba40ab4019829a007c1e281f10672042c08c852101665404030802122da0f6c0d585d302760534006810b042600e408c81bf000201d411e802700320072010c10d106d007e515800d15621b4c19c81f1000a001c3708821224a3344927807f003e05540b18cc5164e07ec1748c14803f0804042801f03223ed200fc14d03e2003428484c322ee0eb41d181911f7a388c01b85a92b4d006e1748004803305240068011239a49ec2a1801f0a12032a009c2e30009004632180048017015c0574005800a0b7c006804f0016148400280030036037c07b801100fa02a40aa8811014a01fa008c00500160064001800d00420e34200838f003603dc009804f004a0044408802900ca00ac32782c5064606cc484402ba3ea01ea014d2b10592193a008c15501720044000808702da1ccc067402581b20034012804e8043001400d80f70032000c006801301b2013c00580210052009602680251d3a3a646fc8155033900a600282c90cc90096408954d00fd0086005800d009e001400c8003003603dc00980d903e2008407a80a9093e564490d81550666405401782c906ba0622010c00d00a600840544013800a006c07a80ef0d0600340128013030a066490d92d103da04dc3628f850d2e0b24069815b20aa3fe4760820b1fa9004e012810b037e001400d80ef01ee0064001800d009e002c27a91952afe51fc0328013242e02d40158178804b042c002801b01ea03bc001800d01d20e3a00dc0050d06002c0a6800d24ce1354012801b0235009624c80a8803700140059129001a1a0c26a8367029a135c25a80190006013c00d947f01b2035c02481ab00270874009837c803700140059129026e003434184d506ce053426b84b50032000c00d81b50332061490a81bb01fa1a5c063401b826e381c51d80290036055424880e3005e405401985a100d1006e34b80dc8033002c002800d066e1a0c34c80f11c62125c8e6807680270554217400b800a44a400282df04b6004c055812b02620014341814d001a013c00c800b06aa4ad200cc2010a5655a4408400b800a1a14009825b001604ac098801908ae118400d81850061006e006838f208a391c0ce903a80330014342825b002602ac7f9812b0262053400c801b01ea00c40c28024806302ac7f98e251d363f0c7af824d00990096006838f00b641147238ff51d7e093408089ec8037001434181b080270014341801301be06c2009c00d0152096c005849500de48cc095813108ae204434b800d009e14ac06d942d0085002e0028683001a03cc26a833f01510016001800d009e00945d8800b00260014012801b179e218c85d80308037004c00d8085001a02a411740258026002c00d800d01060094054821b0079009600d8083000a00ec20987c10f8a1dac4218793004a0104096925521c6512486a80bf018a047408f86af0dda094c12a81f7040a192c3c0872d045608a46228bf106e230ea020c01b0076001420987c10ed614d40058133002600646724025800a006c01d800b0026104c3e18763032e05240128d17102100ee00d8005002600ec429876b008240646624041801604cc00c8cd08077002c0098c4f00630fdc988881108ae01c40134005801600ec201803108261f0c39d87bf109e00141f68013001a2baca16881102ee0104366851b00ba45540f9405d86d6455428d403b8062002c20987c30e761efc427800507da004c006838d00762bac093804182261c6c22b806c80772044370824f02e900c60058005164d009622b843f0125004e0058005004a004c593402580262f3c006804f0026002c00d80050106313c1fb80250076334466285ad2826019c3b48209109e055405b402587a20f3466881b71829004e01283c30036002c01a84130f821daca098bdd006200ec1f480128063009400d841307861f043b5941318c1004e29084130f861d8caa8811d01060f0c3e0876b28261f143c9800519ca15ec92a80bd0102028468b8559102208140aa8012804b0034027800b003650b44088155000a003401e808503c22baa00dc05d1456002c00289c90786002c1f6800d004a103c3e080050266006403980e72aba2914a16801b0af609ac40880bd147600c406a8bc70ab2010495888b720dd01ce515800b000a272400583ed000a0094006805d026600641e1840f0f821daca168a45003620442bd826b21c602f408e94eb25621564018405d804a0554408800b000a01665158d17139100960058035000a04cc0e0800d0152000401e813700b2009404e81110986) (q (ReplayFast.packedGroup 5 0x34119800101be004400780a300de27940b040018006002c0008191000200d40428005001a388c775800f2b4d00160058003164e0014001800b0045001600c800b0006328c00681f10016000c0098005028e30540fd8cc4802705040ff86c5006e3c5a008c6990171002e006804f029a00040f8800d00360044362800b002a046410980850026005c7168e230d6e082464640138002006c00a8213010a002c0f880110d8a004c2558199003a076c35b90cd19190076109800d2afa38b2009c01b002a084c0f880110d8a004c000803f1f7a063c78b4015803a004c0f880110d8a006c0008557021600fc59b8fbd1f1e3f8c10481110285002e0f880110d8a004c006800b021600fc0a081211e2d002e0a681f100020044362801d00364ea4009800d023604641098085002a2d0400583bd07be007c0cc80251c4600841048c92804b006c109800d2af9008600291b7234e09b405c401f8a421b1408e8017022a05a4716400b83e2003406181b5002e01140058e230d2e4acc072805f192500560a680010036084c042811903e200443628013001a387400f8f8f002e0e94061803e8023007400d801303e200141b982f90022005400fc213003a4ea400081f1000a3e141048b9d0b2208d44908c66802b042c5a04011800a00741b9801b1f26007c088816d1f0e00440c580151026144c339401f829a007c00e8013000a0dcc7c9801b0002003408c8213010a3874028858301b22bdc749869704ce35d200fc14d078a006c000810b03560464109811d0a4202141f68766803707c40048013003a553403095a3077a0f141168b40802707c41e18013003e055400d401f878607c400d801d002600d400081c7081207c49d4801f00c20faca73802c803f08ec0a18f868027053400e8001038e003400f8013023205b4027814104023c3c0c78fb48027007400f93a9001a004c010802500de0772012c01f004200340e38051000200749d4804f0026141c28291e91f0a3c1c10f84d9031d008600e801f27520f0c000800d009e14840428061038e00147118e1d04120dcc040811480270224103800d0026545200fc1f10012077c04e806b1f4e01543588062803b006400e8b1d000200640f88cb9195e15ec064886e803b00640068aa5003207c465c81f1078a006c0a68001021604642908019001a055404283ed078a10243b3811d03560e2421d8c7480030064510800505da28ac0f8801d000a007c00080610b220f149e2808f0096026c3e086cd02920dcc17c821f260e2722000c00505da28ac00681f1003a007c000800913be2eb44d84001829a042c1098001003a007c08c83ed078a) (ReplayFast.packedGroup 1 0xb00060064651800b000607c46688035000a002c00181f100020024aa686d1000e01fc124862f18fa0d7c21d4001829a001408582130236)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok33672 : (runProg 6 (evenMask 217) (s33672,get4 s33672 0) p33672).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H4_R1_H2_R1_H1_R1.H1 := by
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
  have Z5 := (m.upC 0 0 [1, 8] (by decide))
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
  have Z141 := (m.sepC 3 (by decide))
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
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
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z249 := (m.upC 5 0 [4, 7, 13] (by decide))
  have Z250 := (m.upC 5 0 [4, 7, 21] (by decide))
  have Z255 := (m.upC 5 0 [4, 13, 21] (by decide))
  have Z258 := (m.upC 5 0 [7, 1, 13] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z299 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z302 := (m.upC 6 0 [7, 4, 14] (by decide))
  have Z306 := (m.upC 6 0 [7, 2, 22] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z342 := (m.upC 6 1 [4, 22, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z345 := (m.upC 6 1 [2, 22, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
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
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z476 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z482 := (m.lowC 9 0 [8, 11, 13, 25, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z485 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z496 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z508 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z516 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z534 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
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
  have Z569 := (m.upC 11 0 [10, 9, 43] (by decide))
  have Z574 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z580 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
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
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z696 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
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
  have Z895 := (m.upC 17 0 [19, 21, 1] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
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
  have Z944 := (m.upC 18 0 [19, 26, 2] (by decide))
  have Z958 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z984 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z993 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z999 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z1005 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z1010 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1017 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1020 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1021 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1022 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1023 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1024 := (m.upC 19 1 [18, 27, 51] (by decide))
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
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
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
  have Z1101 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1116 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1117 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1119 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1120 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1121 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1122 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1124 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1125 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1131 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1132 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1133 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1134 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1135 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1137 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1146 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1161 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1164 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1169 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1170 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1172 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1173 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1175 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1177 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1179 := (m.upC 22 1 [23, 18, 30] (by decide))
  have Z1180 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1181 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1182 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1184 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1186 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1187 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1192 := (m.upC 22 1 [18, 30, 54] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1200 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
  have Z1228 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1229 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1231 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1232 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1234 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1236 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1238 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1240 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1242 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1245 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1248 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1266 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1267 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1281 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1286 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1287 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1292 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1315 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1316 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1328 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1335 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1336 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1337 := (m.upC 25 1 [24, 27, 57] (by decide))
  have Z1341 := (m.upC 25 1 [24, 17, 9] (by decide))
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
  have Z1374 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1375 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1376 := (m.upC 26 0 [24, 10, 58] (by decide))
  have Z1378 := (m.upC 26 0 [30, 18, 58] (by decide))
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
  have Z1392 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1393 := (m.upC 26 1 [27, 30, 58] (by decide))
  have Z1394 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1395 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1396 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1403 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1406 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1407 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1408 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1409 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1410 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1411 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1412 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1440 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1441 := (m.upC 27 1 [26, 25, 19] (by decide))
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
  have Z1468 := (m.upC 28 0 [29, 30] (by decide))
  have Z1469 := (m.upC 28 0 [29, 24] (by decide))
  have Z1470 := (m.upC 28 0 [29, 20] (by decide))
  have Z1471 := (m.upC 28 0 [29, 12] (by decide))
  have Z1473 := (m.upC 28 0 [30, 24] (by decide))
  have Z1474 := (m.upC 28 0 [30, 20] (by decide))
  have Z1475 := (m.upC 28 0 [30, 12] (by decide))
  have Z1477 := (m.upC 28 0 [24, 20] (by decide))
  have Z1483 := (m.lowC 28 0 [29, 30, 24, 20, 12, 60] (by decide))
  have Z1484 := (m.upC 28 1 [29, 30] (by decide))
  have Z1485 := (m.upC 28 1 [29, 24] (by decide))
  have Z1486 := (m.upC 28 1 [29, 20] (by decide))
  have Z1487 := (m.upC 28 1 [29, 12] (by decide))
  have Z1488 := (m.upC 28 1 [29, 60] (by decide))
  have Z1489 := (m.upC 28 1 [30, 24] (by decide))
  have Z1490 := (m.upC 28 1 [30, 20] (by decide))
  have Z1492 := (m.upC 28 1 [30, 60] (by decide))
  have Z1493 := (m.upC 28 1 [24, 20] (by decide))
  have Z1495 := (m.upC 28 1 [24, 60] (by decide))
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
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1593 := (m.upC 30 1 [28, 22, 14] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1645 := (m.upC 31 1 [29, 27, 63] (by decide))
  have Z1647 := (m.upC 31 1 [29, 23, 63] (by decide))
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
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1798 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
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
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1864 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1912 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1936 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1940 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1941 := (m.upC 37 0 [33, 45, 53] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1947 := (m.lowC 37 0 [36, 39, 33, 53, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z2015 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2021 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2026 := (m.lowC 38 1 [39, 36, 34, 54, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2043 := (m.upC 39 0 [37, 35, 7] (by decide))
  have Z2045 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2048 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2051 := (m.lowC 39 0 [38, 37, 35, 47, 55] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2197 := (m.upC 42 0 [43, 34, 58] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2199 := (m.upC 42 0 [43, 58, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2211 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2215 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2232 := (m.upC 42 1 [46, 34, 58] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2250 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2251 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2252 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2259 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2260 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2261 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2262 := (m.upC 43 0 [35, 59, 11] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2277 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2286 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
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
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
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
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2419 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2423 := (m.upC 46 1 [44, 38, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2440 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2467 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2473 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50] (by decide))
  have Z2491 := (m.upC 48 0 [49, 52] (by decide))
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
  have Z2637 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2643 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2648 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2660 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2661 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2666 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2673 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2678 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2681 := (m.sepC 52 (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2694 := (m.upC 52 0 [54, 48, 20] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2714 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2742 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2743 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2751 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2753 := (m.upC 53 0 [49, 37, 21] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2755 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2756 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2758 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2760 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2762 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2764 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2771 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2773 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2775 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2778 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2785 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2802 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2805 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2816 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2819 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2823 := (m.upC 54 1 [55, 38, 22] (by decide))
  have Z2829 := (m.upC 54 1 [52, 38, 22] (by decide))
  have Z2840 := (m.sepC 55 (by decide))
  have Z2867 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2868 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2870 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2871 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2873 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2875 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2877 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2879 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2881 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2884 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2887 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2893 := (m.sepC 56 (by decide))
  have Z2895 := (m.upC 56 0 [57, 58, 48] (by decide))
  have Z2908 := (m.upC 56 0 [58, 48, 24] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2927 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2933 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2947 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2950 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2959 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2961 := (m.upC 57 0 [59, 49, 25] (by decide))
  have Z2964 := (m.upC 57 0 [61, 49, 25] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2990 := (m.upC 57 1 [61, 49, 25] (by decide))
  have Z2993 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z2994 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z2995 := (m.lowC 57 1 [56, 59, 61, 41, 25] (by decide))
  have Z2996 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z2997 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3004 := (m.upC 58 0 [59, 62, 50] (by decide))
  have Z3005 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3006 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3009 := (m.upC 58 0 [59, 42, 26] (by decide))
  have Z3012 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3045 := (m.upC 58 1 [50, 42, 26] (by decide))
  have Z3046 := (m.lowC 58 1 [59, 56, 62, 50, 42] (by decide))
  have Z3047 := (m.lowC 58 1 [59, 56, 62, 50, 26] (by decide))
  have Z3048 := (m.lowC 58 1 [59, 56, 62, 42, 26] (by decide))
  have Z3049 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
  have Z3050 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3054 := (m.upC 59 0 [58, 57, 51] (by decide))
  have Z3055 := (m.upC 59 0 [58, 57, 43] (by decide))
  have Z3060 := (m.upC 59 0 [58, 51, 43] (by decide))
  have Z3066 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3141 := (m.upC 60 1 [61, 44, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3151 := (m.upC 60 1 [52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3195 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3196 := (m.upC 61 1 [63, 57, 45] (by decide))
  have Z3197 := (m.upC 61 1 [63, 57, 29] (by decide))
  have Z3201 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3229 := (m.upC 62 0 [58, 54, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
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
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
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
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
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
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3854 := (m.conC 2 (by decide))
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
  have Z3976 := (m.poolC true [7, 11] [32] 0 1 (by decide))
  have Z3980 := (m.poolC true [7, 13] [32] 0 1 (by decide))
  have Z3983 := (m.poolC true [7, 14] [32] 0 0 (by decide))
  have Z3984 := (m.poolC true [7, 14] [32] 0 1 (by decide))
  have Z3988 := (m.poolC true [7, 19] [32] 0 1 (by decide))
  have Z3992 := (m.poolC true [7, 21] [32] 0 1 (by decide))
  have Z3996 := (m.poolC true [7, 22] [32] 0 1 (by decide))
  have Z4012 := (m.poolC true [7, 35] [32] 0 1 (by decide))
  have Z4014 := (m.poolC true [7, 37] [16] 1 0 (by decide))
  have Z4016 := (m.poolC true [7, 37] [32] 0 1 (by decide))
  have Z4022 := (m.poolC true [7, 41] [16] 1 0 (by decide))
  have Z4023 := (m.poolC true [7, 41] [32] 0 0 (by decide))
  have Z4024 := (m.poolC true [7, 41] [32] 0 1 (by decide))
  have Z4028 := (m.poolC true [7, 42] [32] 0 1 (by decide))
  have Z4043 := (m.poolC true [7, 61] [32] 0 0 (by decide))
  have Z4044 := (m.poolC true [7, 61] [32] 0 1 (by decide))
  have Z4055 := (m.poolC true [11, 14] [32] 0 0 (by decide))
  have Z4058 := (m.poolC true [11, 19] [16] 1 0 (by decide))
  have Z4062 := (m.poolC true [11, 21] [16] 1 0 (by decide))
  have Z4065 := (m.poolC true [11, 22] [16] 0 0 (by decide))
  have Z4067 := (m.poolC true [11, 22] [32] 0 0 (by decide))
  have Z4070 := (m.poolC true [11, 25] [16] 1 0 (by decide))
  have Z4074 := (m.poolC true [11, 26] [16] 1 0 (by decide))
  have Z4075 := (m.poolC true [11, 26] [32] 0 0 (by decide))
  have Z4083 := (m.poolC true [11, 35] [32] 0 0 (by decide))
  have Z4094 := (m.poolC true [11, 41] [16] 1 0 (by decide))
  have Z4095 := (m.poolC true [11, 41] [32] 0 0 (by decide))
  have Z4096 := (m.poolC true [11, 41] [32] 0 1 (by decide))
  have Z4097 := (m.poolC true [11, 42] [16] 0 0 (by decide))
  have Z4099 := (m.poolC true [11, 42] [32] 0 0 (by decide))
  have Z4114 := (m.poolC true [11, 61] [16] 1 0 (by decide))
  have Z4122 := (m.poolC true [13, 14] [16] 1 0 (by decide))
  have Z4126 := (m.poolC true [13, 19] [16] 1 0 (by decide))
  have Z4128 := (m.poolC true [13, 19] [32] 0 1 (by decide))
  have Z4130 := (m.poolC true [13, 21] [16] 1 0 (by decide))
  have Z4132 := (m.poolC true [13, 21] [32] 0 1 (by decide))
  have Z4134 := (m.poolC true [13, 22] [16] 1 0 (by decide))
  have Z4142 := (m.poolC true [13, 26] [16] 1 0 (by decide))
  have Z4152 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4154 := (m.poolC true [13, 37] [16] 1 0 (by decide))
  have Z4155 := (m.poolC true [13, 37] [32] 0 0 (by decide))
  have Z4156 := (m.poolC true [13, 37] [32] 0 1 (by decide))
  have Z4162 := (m.poolC true [13, 41] [16] 1 0 (by decide))
  have Z4163 := (m.poolC true [13, 41] [32] 0 0 (by decide))
  have Z4164 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4165 := (m.poolC true [13, 42] [16] 0 0 (by decide))
  have Z4168 := (m.poolC true [13, 42] [32] 0 1 (by decide))
  have Z4170 := (m.poolC true [13, 47] [16] 1 0 (by decide))
  have Z4171 := (m.poolC true [13, 47] [32] 0 0 (by decide))
  have Z4172 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4183 := (m.poolC true [13, 61] [32] 0 0 (by decide))
  have Z4184 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4190 := (m.poolC true [14, 19] [16] 1 0 (by decide))
  have Z4194 := (m.poolC true [14, 21] [16] 1 0 (by decide))
  have Z4198 := (m.poolC true [14, 22] [16] 1 0 (by decide))
  have Z4203 := (m.poolC true [14, 25] [32] 0 0 (by decide))
  have Z4206 := (m.poolC true [14, 26] [16] 1 0 (by decide))
  have Z4214 := (m.poolC true [14, 35] [16] 1 0 (by decide))
  have Z4215 := (m.poolC true [14, 35] [32] 0 0 (by decide))
  have Z4216 := (m.poolC true [14, 35] [32] 0 1 (by decide))
  have Z4218 := (m.poolC true [14, 37] [16] 1 0 (by decide))
  have Z4219 := (m.poolC true [14, 37] [32] 0 0 (by decide))
  have Z4220 := (m.poolC true [14, 37] [32] 0 1 (by decide))
  have Z4225 := (m.poolC true [14, 41] [16] 0 0 (by decide))
  have Z4226 := (m.poolC true [14, 41] [16] 1 0 (by decide))
  have Z4227 := (m.poolC true [14, 41] [32] 0 0 (by decide))
  have Z4228 := (m.poolC true [14, 41] [32] 0 1 (by decide))
  have Z4230 := (m.poolC true [14, 42] [16] 1 0 (by decide))
  have Z4231 := (m.poolC true [14, 42] [32] 0 0 (by decide))
  have Z4232 := (m.poolC true [14, 42] [32] 0 1 (by decide))
  have Z4234 := (m.poolC true [14, 47] [16] 1 0 (by decide))
  have Z4236 := (m.poolC true [14, 47] [32] 0 1 (by decide))
  have Z4246 := (m.poolC true [14, 61] [16] 1 0 (by decide))
  have Z4247 := (m.poolC true [14, 61] [32] 0 0 (by decide))
  have Z4254 := (m.poolC true [19, 21] [16] 1 0 (by decide))
  have Z4256 := (m.poolC true [19, 21] [32] 0 1 (by decide))
  have Z4258 := (m.poolC true [19, 22] [16] 1 0 (by decide))
  have Z4262 := (m.poolC true [19, 25] [16] 1 0 (by decide))
  have Z4266 := (m.poolC true [19, 26] [16] 1 0 (by decide))
  have Z4270 := (m.poolC true [19, 31] [16] 1 0 (by decide))
  have Z4274 := (m.poolC true [19, 35] [16] 1 0 (by decide))
  have Z4275 := (m.poolC true [19, 35] [32] 0 0 (by decide))
  have Z4278 := (m.poolC true [19, 37] [16] 1 0 (by decide))
  have Z4280 := (m.poolC true [19, 37] [32] 0 1 (by decide))
  have Z4287 := (m.poolC true [19, 41] [32] 0 0 (by decide))
  have Z4288 := (m.poolC true [19, 41] [32] 0 1 (by decide))
  have Z4294 := (m.poolC true [19, 47] [16] 1 0 (by decide))
  have Z4306 := (m.poolC true [19, 61] [16] 1 0 (by decide))
  have Z4308 := (m.poolC true [19, 61] [32] 0 1 (by decide))
  have Z4314 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4318 := (m.poolC true [21, 25] [16] 1 0 (by decide))
  have Z4322 := (m.poolC true [21, 26] [16] 1 0 (by decide))
  have Z4326 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4334 := (m.poolC true [21, 37] [16] 1 0 (by decide))
  have Z4336 := (m.poolC true [21, 37] [32] 0 1 (by decide))
  have Z4342 := (m.poolC true [21, 41] [16] 1 0 (by decide))
  have Z4343 := (m.poolC true [21, 41] [32] 0 0 (by decide))
  have Z4345 := (m.poolC true [21, 42] [16] 0 0 (by decide))
  have Z4346 := (m.poolC true [21, 42] [16] 1 0 (by decide))
  have Z4350 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4374 := (m.poolC true [22, 26] [16] 1 0 (by decide))
  have Z4385 := (m.poolC true [22, 37] [16] 0 0 (by decide))
  have Z4386 := (m.poolC true [22, 37] [16] 1 0 (by decide))
  have Z4388 := (m.poolC true [22, 37] [32] 0 1 (by decide))
  have Z4402 := (m.poolC true [22, 47] [16] 1 0 (by decide))
  have Z4422 := (m.poolC true [25, 26] [16] 1 0 (by decide))
  have Z4429 := (m.poolC true [25, 35] [16] 0 0 (by decide))
  have Z4434 := (m.poolC true [25, 37] [16] 1 0 (by decide))
  have Z4442 := (m.poolC true [25, 41] [16] 1 0 (by decide))
  have Z4443 := (m.poolC true [25, 41] [32] 0 0 (by decide))
  have Z4446 := (m.poolC true [25, 42] [16] 1 0 (by decide))
  have Z4450 := (m.poolC true [25, 47] [16] 1 0 (by decide))
  have Z4478 := (m.poolC true [26, 37] [16] 1 0 (by decide))
  have Z4487 := (m.poolC true [26, 41] [32] 0 0 (by decide))
  have Z4488 := (m.poolC true [26, 41] [32] 0 1 (by decide))
  have Z4491 := (m.poolC true [26, 42] [32] 0 0 (by decide))
  have Z4493 := (m.poolC true [26, 47] [16] 0 0 (by decide))
  have Z4494 := (m.poolC true [26, 47] [16] 1 0 (by decide))
  have Z4506 := (m.poolC true [26, 61] [16] 1 0 (by decide))
  have Z4515 := (m.poolC true [31, 35] [32] 0 0 (by decide))
  have Z4516 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4517 := (m.poolC true [31, 37] [16] 0 0 (by decide))
  have Z4518 := (m.poolC true [31, 37] [16] 1 0 (by decide))
  have Z4520 := (m.poolC true [31, 37] [32] 0 1 (by decide))
  have Z4526 := (m.poolC true [31, 41] [16] 1 0 (by decide))
  have Z4527 := (m.poolC true [31, 41] [32] 0 0 (by decide))
  have Z4528 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4531 := (m.poolC true [31, 42] [32] 0 0 (by decide))
  have Z4534 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4536 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4546 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4555 := (m.poolC true [35, 37] [32] 0 0 (by decide))
  have Z4556 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4562 := (m.poolC true [35, 41] [16] 1 0 (by decide))
  have Z4563 := (m.poolC true [35, 41] [32] 0 0 (by decide))
  have Z4564 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4568 := (m.poolC true [35, 42] [32] 0 1 (by decide))
  have Z4582 := (m.poolC true [35, 61] [16] 1 0 (by decide))
  have Z4584 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4593 := (m.poolC true [37, 41] [16] 0 0 (by decide))
  have Z4594 := (m.poolC true [37, 41] [16] 1 0 (by decide))
  have Z4595 := (m.poolC true [37, 41] [32] 0 0 (by decide))
  have Z4596 := (m.poolC true [37, 41] [32] 0 1 (by decide))
  have Z4597 := (m.poolC true [37, 42] [16] 0 0 (by decide))
  have Z4598 := (m.poolC true [37, 42] [16] 1 0 (by decide))
  have Z4600 := (m.poolC true [37, 42] [32] 0 1 (by decide))
  have Z4602 := (m.poolC true [37, 47] [16] 1 0 (by decide))
  have Z4603 := (m.poolC true [37, 47] [32] 0 0 (by decide))
  have Z4614 := (m.poolC true [37, 61] [16] 1 0 (by decide))
  have Z4615 := (m.poolC true [37, 61] [32] 0 0 (by decide))
  have Z4616 := (m.poolC true [37, 61] [32] 0 1 (by decide))
  have Z4650 := (m.poolC true [41, 42] [16] 1 0 (by decide))
  have Z4651 := (m.poolC true [41, 42] [32] 0 0 (by decide))
  have Z4652 := (m.poolC true [41, 42] [32] 0 1 (by decide))
  have Z4654 := (m.poolC true [41, 47] [16] 1 0 (by decide))
  have Z4655 := (m.poolC true [41, 47] [32] 0 0 (by decide))
  have Z4656 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4666 := (m.poolC true [41, 61] [16] 1 0 (by decide))
  have Z4667 := (m.poolC true [41, 61] [32] 0 0 (by decide))
  have Z4668 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4686 := (m.poolC true [42, 61] [16] 1 0 (by decide))
  have Z4702 := (m.poolC true [47, 61] [16] 1 0 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [7, 11, 14] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [7, 11, 22] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [7, 11, 25] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [7, 11, 35] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [7, 11, 37] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [7, 11, 41] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [7, 11, 47] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 61] [] 0 0 (by decide))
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
  have Z4763 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 14, 19] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 14, 21] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [7, 14, 22] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [7, 14, 25] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [7, 14, 26] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 31] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 14, 35] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 14, 37] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 14, 41] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 14, 61] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [7, 19, 21] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [7, 19, 26] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [7, 19, 37] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [7, 19, 41] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [7, 19, 61] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [7, 21, 26] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 21, 37] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 21, 41] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [7, 22, 25] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [7, 22, 37] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [7, 22, 41] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [7, 22, 47] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [7, 22, 61] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [7, 25, 37] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 25, 41] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [7, 25, 47] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [7, 26, 35] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [7, 26, 37] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [7, 26, 41] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [7, 26, 47] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [7, 26, 61] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [7, 31, 37] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 35, 41] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [7, 35, 42] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [7, 37, 41] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [7, 37, 47] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 37, 61] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [7, 41, 42] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [7, 41, 47] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 14] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [11, 13, 22] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [11, 13, 61] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [11, 14, 21] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [11, 14, 22] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 14, 31] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [11, 14, 37] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [11, 14, 41] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [11, 14, 42] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 14, 47] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 14, 61] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [11, 19, 61] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [11, 21, 22] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [11, 21, 61] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [11, 22, 31] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [11, 22, 35] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [11, 22, 37] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [11, 22, 41] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [11, 22, 42] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [11, 22, 47] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [11, 22, 61] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [11, 25, 61] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [11, 26, 42] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [11, 26, 61] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [11, 35, 61] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [11, 37, 42] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [11, 37, 61] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [11, 41, 61] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [11, 42, 61] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [11, 47, 61] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [13, 14, 19] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 14, 31] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 14, 37] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 14, 41] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 14, 42] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 14, 61] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [13, 22, 37] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [13, 22, 41] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [13, 22, 42] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 26, 61] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [14, 19, 21] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [14, 19, 31] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [14, 19, 37] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [14, 19, 41] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 47] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [14, 19, 61] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [14, 21, 25] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 31] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [14, 21, 41] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [14, 21, 42] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [14, 21, 61] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [14, 22, 31] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [14, 22, 37] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [14, 22, 41] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [14, 22, 42] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 47] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [14, 25, 31] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [14, 25, 35] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [14, 25, 41] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 47] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [14, 25, 61] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 26, 31] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [14, 26, 35] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [14, 26, 37] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [14, 26, 41] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [14, 26, 42] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 47] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [14, 31, 35] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [14, 31, 37] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [14, 31, 41] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [14, 31, 42] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [14, 31, 61] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [14, 35, 37] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [14, 35, 41] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [14, 35, 42] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [14, 35, 47] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [14, 35, 61] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [14, 37, 41] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [14, 37, 42] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [14, 37, 47] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [14, 37, 61] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [14, 41, 42] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [14, 41, 47] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [14, 41, 61] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 42, 47] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [14, 42, 61] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [14, 47, 61] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [19, 22, 41] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [19, 25, 37] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [19, 25, 42] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [19, 25, 61] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [19, 26, 37] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [19, 26, 42] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [19, 37, 42] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [19, 37, 61] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [19, 41, 61] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [21, 22, 41] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [21, 22, 42] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [21, 35, 61] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [22, 25, 31] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [22, 25, 35] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [22, 25, 37] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [22, 25, 41] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [22, 25, 42] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [22, 26, 37] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [22, 26, 41] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [22, 31, 35] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [22, 31, 37] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [22, 31, 42] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [22, 35, 37] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [22, 35, 41] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [22, 35, 42] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [22, 35, 47] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [22, 35, 61] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [22, 37, 41] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [22, 37, 42] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [22, 37, 61] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [22, 41, 42] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [22, 41, 61] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [22, 42, 47] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [22, 42, 61] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [25, 26, 61] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [25, 35, 61] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [25, 41, 61] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [26, 37, 61] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [26, 41, 61] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [35, 37, 61] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [35, 41, 61] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [37, 42, 61] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [41, 42, 61] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5874 := (m.poolC false [3] [12, 60] 0 1 (by decide))
  have Z5956 := (m.poolC false [3, 5] [60] 0 1 (by decide))
  have Z5960 := (m.poolC false [3, 6] [60] 0 1 (by decide))
  have Z5968 := (m.poolC false [3, 10] [60] 0 1 (by decide))
  have Z5970 := (m.poolC false [3, 15] [12] 1 0 (by decide))
  have Z5972 := (m.poolC false [3, 15] [60] 0 1 (by decide))
  have Z5976 := (m.poolC false [3, 17] [60] 0 1 (by decide))
  have Z5980 := (m.poolC false [3, 18] [60] 0 1 (by decide))
  have Z5986 := (m.poolC false [3, 27] [12] 1 0 (by decide))
  have Z5988 := (m.poolC false [3, 27] [60] 0 1 (by decide))
  have Z5992 := (m.poolC false [3, 33] [60] 0 1 (by decide))
  have Z5996 := (m.poolC false [3, 34] [60] 0 1 (by decide))
  have Z6000 := (m.poolC false [3, 39] [60] 0 1 (by decide))
  have Z6004 := (m.poolC false [3, 43] [60] 0 1 (by decide))
  have Z6008 := (m.poolC false [3, 51] [60] 0 1 (by decide))
  have Z6012 := (m.poolC false [3, 53] [60] 0 1 (by decide))
  have Z6016 := (m.poolC false [3, 54] [60] 0 1 (by decide))
  have Z6020 := (m.poolC false [3, 57] [60] 0 1 (by decide))
  have Z6024 := (m.poolC false [3, 58] [60] 0 1 (by decide))
  have Z6028 := (m.poolC false [3, 63] [60] 0 1 (by decide))
  have Z6032 := (m.poolC false [5, 6] [60] 0 1 (by decide))
  have Z6033 := (m.poolC false [5, 9] [12] 0 0 (by decide))
  have Z6036 := (m.poolC false [5, 9] [60] 0 1 (by decide))
  have Z6041 := (m.poolC false [5, 15] [12] 0 0 (by decide))
  have Z6042 := (m.poolC false [5, 15] [12] 1 0 (by decide))
  have Z6044 := (m.poolC false [5, 15] [60] 0 1 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6060 := (m.poolC false [5, 27] [60] 0 1 (by decide))
  have Z6064 := (m.poolC false [5, 33] [60] 0 1 (by decide))
  have Z6068 := (m.poolC false [5, 34] [60] 0 1 (by decide))
  have Z6080 := (m.poolC false [5, 51] [60] 0 1 (by decide))
  have Z6084 := (m.poolC false [5, 53] [60] 0 1 (by decide))
  have Z6096 := (m.poolC false [5, 58] [60] 0 1 (by decide))
  have Z6110 := (m.poolC false [6, 15] [12] 1 0 (by decide))
  have Z6112 := (m.poolC false [6, 15] [60] 0 1 (by decide))
  have Z6128 := (m.poolC false [6, 27] [60] 0 1 (by decide))
  have Z6132 := (m.poolC false [6, 33] [60] 0 1 (by decide))
  have Z6148 := (m.poolC false [6, 51] [60] 0 1 (by decide))
  have Z6152 := (m.poolC false [6, 53] [60] 0 1 (by decide))
  have Z6168 := (m.poolC false [6, 63] [60] 0 1 (by decide))
  have Z6173 := (m.poolC false [9, 15] [12] 0 0 (by decide))
  have Z6174 := (m.poolC false [9, 15] [12] 1 0 (by decide))
  have Z6204 := (m.poolC false [9, 39] [60] 0 1 (by decide))
  have Z6216 := (m.poolC false [9, 53] [60] 0 1 (by decide))
  have Z6234 := (m.poolC false [10, 15] [12] 1 0 (by decide))
  have Z6236 := (m.poolC false [10, 15] [60] 0 1 (by decide))
  have Z6293 := (m.poolC false [15, 17] [12] 0 0 (by decide))
  have Z6294 := (m.poolC false [15, 17] [12] 1 0 (by decide))
  have Z6296 := (m.poolC false [15, 17] [60] 0 1 (by decide))
  have Z6298 := (m.poolC false [15, 18] [12] 1 0 (by decide))
  have Z6300 := (m.poolC false [15, 18] [60] 0 1 (by decide))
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
  have Z6321 := (m.poolC false [15, 43] [12] 0 0 (by decide))
  have Z6322 := (m.poolC false [15, 43] [12] 1 0 (by decide))
  have Z6326 := (m.poolC false [15, 51] [12] 1 0 (by decide))
  have Z6328 := (m.poolC false [15, 51] [60] 0 1 (by decide))
  have Z6330 := (m.poolC false [15, 53] [12] 1 0 (by decide))
  have Z6332 := (m.poolC false [15, 53] [60] 0 1 (by decide))
  have Z6334 := (m.poolC false [15, 54] [12] 1 0 (by decide))
  have Z6336 := (m.poolC false [15, 54] [60] 0 1 (by decide))
  have Z6340 := (m.poolC false [15, 57] [60] 0 1 (by decide))
  have Z6341 := (m.poolC false [15, 58] [12] 0 0 (by decide))
  have Z6342 := (m.poolC false [15, 58] [12] 1 0 (by decide))
  have Z6344 := (m.poolC false [15, 58] [60] 0 1 (by decide))
  have Z6345 := (m.poolC false [15, 63] [12] 0 0 (by decide))
  have Z6346 := (m.poolC false [15, 63] [12] 1 0 (by decide))
  have Z6348 := (m.poolC false [15, 63] [60] 0 1 (by decide))
  have Z6352 := (m.poolC false [17, 18] [60] 0 1 (by decide))
  have Z6358 := (m.poolC false [17, 27] [12] 1 0 (by decide))
  have Z6366 := (m.poolC false [17, 34] [12] 1 0 (by decide))
  have Z6368 := (m.poolC false [17, 34] [60] 0 1 (by decide))
  have Z6380 := (m.poolC false [17, 51] [60] 0 1 (by decide))
  have Z6384 := (m.poolC false [17, 53] [60] 0 1 (by decide))
  have Z6388 := (m.poolC false [17, 54] [60] 0 1 (by decide))
  have Z6396 := (m.poolC false [17, 58] [60] 0 1 (by decide))
  have Z6408 := (m.poolC false [18, 27] [60] 0 1 (by decide))
  have Z6412 := (m.poolC false [18, 33] [60] 0 1 (by decide))
  have Z6424 := (m.poolC false [18, 43] [60] 0 1 (by decide))
  have Z6428 := (m.poolC false [18, 51] [60] 0 1 (by decide))
  have Z6432 := (m.poolC false [18, 53] [60] 0 1 (by decide))
  have Z6436 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6440 := (m.poolC false [18, 57] [60] 0 1 (by decide))
  have Z6444 := (m.poolC false [18, 58] [60] 0 1 (by decide))
  have Z6448 := (m.poolC false [18, 63] [60] 0 1 (by decide))
  have Z6496 := (m.poolC false [27, 33] [60] 0 1 (by decide))
  have Z6504 := (m.poolC false [27, 39] [60] 0 1 (by decide))
  have Z6510 := (m.poolC false [27, 51] [12] 1 0 (by decide))
  have Z6512 := (m.poolC false [27, 51] [60] 0 1 (by decide))
  have Z6516 := (m.poolC false [27, 53] [60] 0 1 (by decide))
  have Z6524 := (m.poolC false [27, 57] [60] 0 1 (by decide))
  have Z6532 := (m.poolC false [27, 63] [60] 0 1 (by decide))
  have Z6536 := (m.poolC false [33, 34] [60] 0 1 (by decide))
  have Z6540 := (m.poolC false [33, 39] [60] 0 1 (by decide))
  have Z6544 := (m.poolC false [33, 43] [60] 0 1 (by decide))
  have Z6548 := (m.poolC false [33, 51] [60] 0 1 (by decide))
  have Z6552 := (m.poolC false [33, 53] [60] 0 1 (by decide))
  have Z6556 := (m.poolC false [33, 54] [60] 0 1 (by decide))
  have Z6560 := (m.poolC false [33, 57] [60] 0 1 (by decide))
  have Z6564 := (m.poolC false [33, 58] [60] 0 1 (by decide))
  have Z6568 := (m.poolC false [33, 63] [60] 0 1 (by decide))
  have Z6572 := (m.poolC false [34, 39] [60] 0 1 (by decide))
  have Z6584 := (m.poolC false [34, 53] [60] 0 1 (by decide))
  have Z6588 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6604 := (m.poolC false [39, 43] [60] 0 1 (by decide))
  have Z6608 := (m.poolC false [39, 51] [60] 0 1 (by decide))
  have Z6612 := (m.poolC false [39, 53] [60] 0 1 (by decide))
  have Z6620 := (m.poolC false [39, 57] [60] 0 1 (by decide))
  have Z6624 := (m.poolC false [39, 58] [60] 0 1 (by decide))
  have Z6628 := (m.poolC false [39, 63] [60] 0 1 (by decide))
  have Z6636 := (m.poolC false [43, 53] [60] 0 1 (by decide))
  have Z6644 := (m.poolC false [43, 57] [60] 0 1 (by decide))
  have Z6648 := (m.poolC false [43, 58] [60] 0 1 (by decide))
  have Z6652 := (m.poolC false [43, 63] [60] 0 1 (by decide))
  have Z6656 := (m.poolC false [51, 53] [60] 0 1 (by decide))
  have Z6664 := (m.poolC false [51, 57] [60] 0 1 (by decide))
  have Z6668 := (m.poolC false [51, 58] [60] 0 1 (by decide))
  have Z6676 := (m.poolC false [53, 54] [60] 0 1 (by decide))
  have Z6680 := (m.poolC false [53, 57] [60] 0 1 (by decide))
  have Z6704 := (m.poolC false [57, 58] [60] 0 1 (by decide))
  have Z6708 := (m.poolC false [57, 63] [60] 0 1 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 6, 15] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 6, 27] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 53] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 54] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 15, 57] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 58] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 15, 63] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 63] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 63] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 27, 63] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 58] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 63] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 34, 58] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 63] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 39, 58] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 39, 63] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 43, 53] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 43, 58] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 43, 63] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 51, 57] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 51, 58] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 51, 63] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 6, 27] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 10, 15] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 15, 18] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 15, 53] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 15, 54] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 15, 57] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 15, 58] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 15, 63] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 33] [] 0 0 (by decide))
  have Z6963 := (m.poolC false [5, 18, 39] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 18, 43] [] 0 0 (by decide))
  have Z6966 := (m.poolC false [5, 18, 53] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 27, 57] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 27, 63] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [5, 39, 57] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 43, 53] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 43, 63] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 53, 63] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 57, 63] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [6, 10, 15] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [6, 10, 58] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [6, 15, 17] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [6, 15, 18] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [6, 15, 27] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [6, 15, 33] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [6, 15, 34] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [6, 15, 43] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [6, 15, 51] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [6, 15, 53] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [6, 15, 54] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [6, 15, 58] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [6, 15, 63] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [6, 17, 58] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [6, 18, 57] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [6, 27, 39] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [6, 27, 58] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [9, 15, 53] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [9, 15, 54] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [9, 15, 57] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [9, 15, 58] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [9, 15, 63] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [9, 39, 63] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [9, 51, 53] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [9, 51, 63] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [9, 57, 63] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [9, 58, 63] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [10, 15, 17] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [10, 15, 53] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [10, 15, 58] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [10, 15, 63] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [10, 39, 63] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [10, 51, 53] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [10, 51, 63] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [10, 57, 63] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [15, 17, 33] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [15, 17, 34] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [15, 17, 43] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [15, 17, 53] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [15, 17, 54] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [15, 17, 57] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [15, 17, 58] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [15, 17, 63] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [15, 18, 34] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [15, 18, 43] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [15, 18, 53] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [15, 18, 54] [] 0 0 (by decide))
  have Z7420 := (m.poolC false [15, 18, 57] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 18, 58] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [15, 18, 63] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 27, 53] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 27, 54] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [15, 27, 57] [] 0 0 (by decide))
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
  have Z7457 := (m.poolC false [15, 34, 54] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [15, 34, 57] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 34, 58] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [15, 34, 63] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 39, 43] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 39, 53] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [15, 39, 54] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [15, 39, 57] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 39, 58] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [15, 39, 63] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [15, 43, 51] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [15, 43, 53] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [15, 43, 54] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [15, 43, 57] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 43, 58] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [15, 43, 63] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [15, 51, 57] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [15, 51, 58] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [15, 51, 63] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [15, 53, 57] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 53, 58] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [15, 53, 63] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [15, 54, 57] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 54, 58] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [15, 54, 63] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [15, 57, 58] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [15, 57, 63] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [15, 58, 63] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 63] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [17, 34, 57] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [17, 34, 58] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 34, 63] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [17, 51, 63] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [17, 57, 63] [] 0 0 (by decide))
  have Z7580 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 27, 63] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 33, 53] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [18, 39, 63] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 51, 63] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [18, 57, 63] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [18, 58, 63] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [27, 33, 57] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [27, 33, 63] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [27, 34, 63] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [27, 39, 57] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [27, 39, 58] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [27, 39, 63] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [27, 43, 54] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [27, 43, 57] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [27, 43, 58] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [27, 51, 57] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [27, 51, 58] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [27, 51, 63] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [27, 53, 57] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [27, 54, 57] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [27, 57, 58] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [27, 57, 63] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [27, 58, 63] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 58] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 39, 58] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [33, 43, 53] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 43, 63] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [33, 51, 58] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 51, 63] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [34, 39, 53] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [34, 39, 58] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 39, 63] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [34, 51, 53] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [34, 51, 57] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [34, 51, 58] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [34, 51, 63] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [34, 57, 58] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [34, 57, 63] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [39, 43, 53] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [39, 43, 63] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [39, 51, 57] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [39, 51, 58] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [39, 51, 63] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [43, 51, 53] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [43, 51, 63] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [43, 57, 63] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [51, 53, 63] [] 0 0 (by decide))
  have Z7840 := (m.poolC false [51, 57, 58] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [51, 57, 63] [] 0 0 (by decide))
  intro h16 h28 h42 h60 h63 h64 h72 h80 h88 h102 h103 h104 h106 h120 h124 h127
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u42 := negOk (f:=f) (i:=42) (fun eq => h42 ((cell (p:=z) (x:=41) (s:=0) (by decide) (by decide)).mp eq))
  have u60 := posOk (f:=f) (i:=60) ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mpr h60)
  have u63 := posOk (f:=f) (i:=63) ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mpr h63)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u72 := negOk (f:=f) (i:=72) (fun eq => h72 ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mp eq))
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := posOk (f:=f) (i:=88) ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mpr h88)
  have u102 := negOk (f:=f) (i:=102) (fun eq => h102 ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := posOk (f:=f) (i:=103) ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mpr h103)
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u24 := (R u88 Z1201 88)
  have u29 := Z1466
  have u93 := Z1467
  have u39 := (R u103 Z1977 103)
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have u56 := (R u120 Z2840 120)
  have u61 := (R u63 (R u45 (R u29 Z3121 29) 45) 63)
  have good : Claims4 f s33672 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3758,Z7526,(R u1 Z3 1)⟩,⟨(R u113 (R u65 Z875 65) 113),(R Z4808 u72 72),(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨(R u93 Z1590 93),Z5437,(R u93 Z1590 93),(R u93 Z1590 93)⟩,⟨(R u113 Z2554 113),(R Z6723 u104 104),(R u113 Z2554 113),(R u113 Z2554 113)⟩⟩,⟨⟨Z152,Z4062,(R Z7771 u104 104),Z152⟩,⟨(R u93 Z1076 93),(R (R Z4959 u42 42) u106 106),(R u93 Z1076 93),(R u93 Z1076 93)⟩,⟨Z1832,Z5603,Z1832,Z1832⟩,⟨(R u120 (R u103 Z2819 103) 120),(R (R Z6886 u16 16) u80 80),(R u120 (R u103 Z2819 103) 120),(R u120 (R u103 Z2819 103) 120)⟩⟩,⟨⟨Z366,(R Z4278 u102 102),Z366,Z366⟩,⟨(R u93 Z1293 93),(R Z5106 u102 102),(R u93 Z1293 93),(R u93 Z1293 93)⟩,⟨Z2219,Z5976,Z2219,Z2219⟩,⟨(R (R Z3182 u61 61) u64 64),(R (R Z7173 u16 16) u80 80),(R (R Z3182 u61 61) u64 64),(R (R Z3182 u61 61) u64 64)⟩⟩,⟨⟨Z562,(R Z4602 u102 102),Z562,Z562⟩,⟨Z1453,Z5258,Z1453,Z1453⟩,⟨(R u109 Z2365 109),(R (R Z6340 u16 16) u80 80),(R u109 Z2365 109),(R u109 Z2365 109)⟩,⟨Z3488,(R (R (R Z7434 u16 16) u28 28) u80 80),Z3488,Z3488⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3810,Z7612,(R u65 Z30 65)⟩,⟨Z933,(R (R (R Z4842 u42 42) u72 72) u106 106),Z933,Z933⟩,⟨(R u88 Z1650 88),Z5468,(R u88 Z1650 88),(R u88 Z1650 88)⟩,⟨(R u113 Z2604 113),(R (R Z6784 u16 16) u80 80),(R u113 Z2604 113),(R u113 Z2604 113)⟩⟩,⟨⟨(R Z188 u72 72),Z4130,(R (R Z7807 u64 64) u104 104),(R Z188 u72 72)⟩,⟨(R u88 Z1125 88),Z4991,(R u88 Z1125 88),(R u88 Z1125 88)⟩,⟨Z1860,(R Z5654 u102 102),Z1860,Z1860⟩,⟨(R u49 Z2908 49),(R (R Z6942 u16 16) u80 80),(R u49 Z2908 49),(R u49 Z2908 49)⟩⟩,⟨⟨Z471,Z4346,Z471,Z471⟩,⟨Z1346,Z5133,Z1346,Z1346⟩,⟨Z2242,Z6036,Z2242,Z2242⟩,⟨(R u63 (R Z3237 u61 61) 63),Z7209,(R u63 (R Z3237 u61 61) 63),(R u63 (R Z3237 u61 61) 63)⟩⟩,⟨⟨Z599,(R Z4733 u72 72),Z599,Z599⟩,⟨(R (R u29 Z1483 29) u61 61),(R (R Z5293 u42 42) u106 106),(R (R u29 Z1483 29) u61 61),(R (R u29 Z1483 29) u61 61)⟩,⟨Z2440,Z6412,Z2440,Z2440⟩,⟨Z3538,(R (R Z7451 u16 16) u80 80),Z3538,Z3538⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3873,(R (R Z7710 u28 28) u104 104),(R u65 Z64 65)⟩,⟨Z986,(R (R (R Z4883 u42 42) u72 72) u106 106),Z986,Z986⟩,⟨(R (R Z1759 u102 102) u106 106),Z5521,(R (R Z1759 u102 102) u106 106),(R (R Z1759 u102 102) u106 106)⟩,⟨(R u120 Z2666 120),(R Z6829 u28 28),(R u120 Z2666 120),(R u120 Z2666 120)⟩⟩,⟨⟨Z250,Z4183,Z250,Z250⟩,⟨(R Z1173 u24 24),(R Z5023 u102 102),(R Z1173 u24 24),(R Z1173 u24 24)⟩,⟨Z1946,(R (R Z5710 u42 42) u106 106),Z1946,Z1946⟩,⟨(R (R Z2993 u106 106) u124 124),(R Z6989 u28 28),(R (R Z2993 u106 106) u124 124),(R (R Z2993 u106 106) u124 124)⟩⟩,⟨⟨(R Z508 u106 106),(R (R Z4488 u42 42) u106 106),(R Z508 u106 106),(R Z508 u106 106)⟩,⟨Z1378,(R (R Z5176 u42 42) u106 106),Z1378,Z1378⟩,⟨(R (R Z2291 u106 106) u124 124),Z6152,(R (R Z2291 u106 106) u124 124),(R (R Z2291 u106 106) u124 124)⟩,⟨Z3351,(R (R (R Z7306 u16 16) u64 64) u80 80),Z3351,Z3351⟩⟩,⟨⟨(R u109 (R u93 Z660 93) 109),(R Z4756 u72 72),(R u109 (R u93 Z660 93) 109),(R u109 (R u93 Z660 93) 109)⟩,⟨(R u29 Z1502 29),Z5350,(R u29 Z1502 29),(R u29 Z1502 29)⟩,⟨(R u49 Z2505 49),(R Z6540 u104 104),(R u49 Z2505 49),(R u49 Z2505 49)⟩,⟨Z3615,(R (R (R (R Z7467 u16 16) u64 64) u80 80) u104 104),Z3615,Z3615⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),(R Z3983 u72 72),Z7735,(R u1 Z101 1)⟩,⟨Z1023,Z4926,Z1023,Z1023⟩,⟨(R u103 Z1809 103),(R (R (R Z5552 u42 42) u102 102) u106 106),(R u103 Z1809 103),(R u103 Z1809 103)⟩,⟨(R Z2756 u56 56),Z6851,(R Z2756 u56 56),(R Z2756 u56 56)⟩⟩,⟨⟨Z302,(R (R Z4228 u42 42) u106 106),Z302,Z302⟩,⟨(R u88 Z1232 88),Z5071,(R u88 Z1232 88),(R u88 Z1232 88)⟩,⟨Z2045,(R (R (R Z5796 u42 42) u102 102) u106 106),Z2045,Z2045⟩,⟨(R (R Z3048 u124 124) u127 127),(R (R Z7068 u16 16) u80 80),(R (R Z3048 u124 124) u127 127),(R (R Z3048 u124 124) u127 127)⟩⟩,⟨⟨Z543,Z4546,Z543,Z543⟩,⟨Z1403,Z5224,Z1403,Z1403⟩,⟨(R u109 Z2319 109),(R (R Z6309 u16 16) u80 80),(R u109 Z2319 109),(R u109 Z2319 109)⟩,⟨Z3427,(R (R Z7405 u16 16) u80 80),Z3427,Z3427⟩⟩,⟨⟨(R Z745 u16 16),(R Z4782 u72 72),(R Z745 u16 16),(R Z745 u16 16)⟩,⟨(R u93 Z1535 93),(R Z5385 u102 102),(R u93 Z1535 93),(R u93 Z1535 93)⟩,⟨Z2522,(R (R Z6628 u64 64) u104 104),Z2522,Z2522⟩,⟨Z3651,(R (R Z7486 u16 16) u80 80),Z3651,Z3651⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3762,Z7537,(R u1 Z18 1)⟩,⟨Z895,(R Z4816 u72 72),Z895,Z895⟩,⟨Z1606,Z5444,Z1606,Z1606⟩,⟨(R u113 Z2558 113),(R Z6737 u28 28),(R u113 Z2558 113),(R u113 Z2558 113)⟩⟩,⟨⟨Z161,Z4074,Z7782,Z161⟩,⟨(R u93 Z1088 93),Z4968,(R u93 Z1088 93),(R u93 Z1088 93)⟩,⟨Z1836,Z5612,Z1836,Z1836⟩,⟨(R u120 Z2868 120),Z6903,(R u120 Z2868 120),(R u120 Z2868 120)⟩⟩,⟨⟨(R (R Z379 u16 16) u24 24),Z4294,(R (R Z379 u16 16) u24 24),(R (R Z379 u16 16) u24 24)⟩,⟨Z1316,Z5113,Z1316,Z1316⟩,⟨Z2225,Z5992,Z2225,Z2225⟩,⟨Z3197,(R (R Z7192 u16 16) u80 80),Z3197,Z3197⟩⟩,⟨⟨Z567,(R Z4616 u102 102),Z567,Z567⟩,⟨(R Z1462 u124 124),Z5263,(R Z1462 u124 124),(R Z1462 u124 124)⟩,⟨(R u63 (R u45 Z2385 45) 63),(R (R (R Z6345 u16 16) u64 64) u80 80),(R u63 (R u45 Z2385 45) 63),(R u63 (R u45 Z2385 45) 63)⟩,⟨Z3496,(R (R (R Z7438 u16 16) u28 28) u80 80),Z3496,Z3496⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3818,(R Z7688 u28 28),(R u1 Z36 1)⟩,⟨Z942,(R (R Z4850 u72 72) u102 102),Z942,Z942⟩,⟨(R u49 (R u1 Z1678 1) 49),(R Z5476 u102 102),(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u113 Z2614 113),(R (R Z6788 u16 16) u80 80),(R u113 Z2614 113),(R u113 Z2614 113)⟩⟩,⟨⟨(R Z192 u72 72),Z4152,(R Z7836 u64 64),(R Z192 u72 72)⟩,⟨(R u88 Z1134 88),Z4997,(R u88 Z1134 88),(R u88 Z1134 88)⟩,⟨(R Z1867 u104 104),(R Z5663 u102 102),(R Z1867 u104 104),(R Z1867 u104 104)⟩,⟨(R u113 Z2933 113),Z6946,(R u113 Z2933 113),(R u113 Z2933 113)⟩⟩,⟨⟨(R Z483 u42 42),(R Z4386 u102 102),(R Z483 u42 42),(R Z483 u42 42)⟩,⟨Z1352,Z5142,Z1352,Z1352⟩,⟨Z2251,Z6052,Z2251,Z2251⟩,⟨(R u120 Z3310 120),(R (R Z7271 u64 64) u104 104),(R u120 Z3310 120),(R u120 Z3310 120)⟩⟩,⟨⟨Z606,(R Z4738 u72 72),Z606,Z606⟩,⟨(R u93 Z1487 93),Z5305,(R u93 Z1487 93),(R u93 Z1487 93)⟩,⟨(R (R Z2460 u16 16) u64 64),Z6436,(R (R Z2460 u16 16) u64 64),(R (R Z2460 u16 16) u64 64)⟩,⟨Z3564,(R (R Z7455 u16 16) u80 80),Z3564,Z3564⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3877,(R Z7715 u28 28),(R u65 Z68 65)⟩,⟨Z993,Z4904,Z993,Z993⟩,⟨(R (R Z1763 u102 102) u106 106),Z5527,(R (R Z1763 u102 102) u106 106),(R (R Z1763 u102 102) u106 106)⟩,⟨(R u49 Z2682 49),(R Z6833 u28 28),(R u49 Z2682 49),(R u49 Z2682 49)⟩⟩,⟨⟨Z262,Z4198,Z262,Z262⟩,⟨(R u88 Z1180 88),(R (R Z5037 u42 42) u106 106),(R u88 Z1180 88),(R u88 Z1180 88)⟩,⟨(R u103 Z2015 103),(R Z5720 u102 102),(R u103 Z2015 103),(R u103 Z2015 103)⟩,⟨(R Z2997 u106 106),(R Z7009 u104 104),(R Z2997 u106 106),(R Z2997 u106 106)⟩⟩,⟨⟨Z512,Z4506,Z512,Z512⟩,⟨(R Z1384 u28 28),Z5197,(R Z1384 u28 28),(R Z1384 u28 28)⟩,⟨(R u45 Z2297 45),(R Z6204 u104 104),(R u45 Z2297 45),(R u45 Z2297 45)⟩,⟨Z3382,(R Z7354 u104 104),Z3382,Z3382⟩⟩,⟨⟨(R Z692 u16 16),(R (R (R Z4761 u42 42) u72 72) u106 106),(R Z692 u16 16),(R Z692 u16 16)⟩,⟨(R u29 Z1506 29),Z5357,(R u29 Z1506 29),(R u29 Z1506 29)⟩,⟨(R u113 Z2509 113),Z6556,(R u113 Z2509 113),(R u113 Z2509 113)⟩,⟨Z3619,(R (R Z7471 u16 16) u80 80),Z3619,Z3619⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),(R Z3996 u72 72),(R Z7742 u104 104),(R u65 Z115 65)⟩,⟨(R u88 Z1028 88),Z4932,(R u88 Z1028 88),(R u88 Z1028 88)⟩,⟨Z1820,(R (R Z5566 u42 42) u106 106),Z1820,Z1820⟩,⟨(R u120 Z2762 120),(R Z6857 u104 104),(R u120 Z2762 120),(R u120 Z2762 120)⟩⟩,⟨⟨(R Z322 u39 39),Z4234,(R Z322 u39 39),(R Z322 u39 39)⟩,⟨(R u120 (R u88 Z1240 88) 120),(R Z5079 u102 102),(R u120 (R u88 Z1240 88) 120),(R u120 (R u88 Z1240 88) 120)⟩,⟨(R u109 Z2121 109),(R Z5805 u102 102),(R u109 Z2121 109),(R u109 Z2121 109)⟩,⟨(R u60 Z3055 60),(R (R Z7073 u16 16) u80 80),(R u60 Z3055 60),(R u60 Z3055 60)⟩⟩,⟨⟨Z547,(R (R Z4563 u42 42) u106 106),Z547,Z547⟩,⟨Z1409,Z5230,Z1409,Z1409⟩,⟨(R u109 Z2325 109),(R (R Z6314 u16 16) u80 80),(R u109 Z2325 109),(R u109 Z2325 109)⟩,⟨Z3451,(R (R Z7409 u16 16) u80 80),Z3451,Z3451⟩⟩,⟨⟨Z767,(R Z4789 u72 72),Z767,Z767⟩,⟨(R u29 Z1555 29),Z5403,(R u29 Z1555 29),(R u29 Z1555 29)⟩,⟨(R u49 Z2526 49),(R Z6652 u64 64),(R u49 Z2526 49),(R u49 Z2526 49)⟩,⟨Z3689,Z7491,Z3689,Z3689⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3767,(R Z7565 u64 64),(R u65 Z22 65)⟩,⟨Z920,(R Z4824 u72 72),Z920,Z920⟩,⟨(R (R (R Z1630 u16 16) u24 24) u64 64),Z5449,(R (R (R Z1630 u16 16) u24 24) u64 64),(R (R (R Z1630 u16 16) u24 24) u64 64)⟩,⟨(R u49 Z2579 49),Z6766,(R u49 Z2579 49),(R u49 Z2579 49)⟩⟩,⟨⟨Z166,(R (R Z4095 u42 42) u106 106),Z7794,Z166⟩,⟨Z1114,Z4973,Z1114,Z1114⟩,⟨Z1846,(R Z5620 u102 102),Z1846,Z1846⟩,⟨(R u120 (R u88 Z2875 88) 120),(R (R Z6933 u16 16) u80 80),(R u120 (R u88 Z2875 88) 120),(R u120 (R u88 Z2875 88) 120)⟩⟩,⟨⟨(R u65 Z434 65),Z4318,(R u65 Z434 65),(R u65 Z434 65)⟩,⟨(R Z1330 u28 28),(R (R Z5120 u42 42) u106 106),(R Z1330 u28 28),(R Z1330 u28 28)⟩,⟨Z2233,Z6008,Z2233,Z2233⟩,⟨Z3207,(R (R Z7196 u16 16) u80 80),Z3207,Z3207⟩⟩,⟨⟨(R (R Z586 u16 16) u28 28),(R (R Z4654 u42 42) u106 106),(R (R Z586 u16 16) u28 28),(R (R Z586 u16 16) u28 28)⟩,⟨(R u29 Z1468 29),Z5271,(R u29 Z1468 29),(R u29 Z1468 29)⟩,⟨(R u63 (R u45 Z2398 45) 63),(R Z6358 u28 28),(R u63 (R u45 Z2398 45) 63),(R u63 (R u45 Z2398 45) 63)⟩,⟨Z3506,(R (R (R Z7442 u16 16) u28 28) u80 80),Z3506,Z3506⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3825,(R Z7694 u28 28),(R u1 Z40 1)⟩,⟨Z960,(R (R Z4859 u72 72) u102 102),Z960,Z960⟩,⟨(R u113 (R u65 Z1704 65) 113),Z5494,(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨Z2626,(R (R (R Z6792 u16 16) u64 64) u80 80),Z2626,Z2626⟩⟩,⟨⟨(R u65 Z221 65),(R (R Z4162 u42 42) u106 106),(R u65 Z221 65),(R u65 Z221 65)⟩,⟨Z1146,(R (R Z5005 u42 42) u106 106),Z1146,Z1146⟩,⟨(R u45 Z1879 45),(R Z5674 u102 102),(R u45 Z1879 45),(R u45 Z1879 45)⟩,⟨(R u60 Z2947 60),Z6953,(R u60 Z2947 60),(R u60 Z2947 60)⟩⟩,⟨⟨Z488,Z4429,Z488,Z488⟩,⟨Z1356,(R (R Z5150 u42 42) u106 106),Z1356,Z1356⟩,⟨(R u60 Z2261 60),Z6080,(R u60 Z2261 60),(R u60 Z2261 60)⟩,⟨Z3319,(R Z7292 u64 64),Z3319,Z3319⟩⟩,⟨⟨(R Z613 u80 80),(R (R (R Z4744 u42 42) u72 72) u106 106),(R Z613 u80 80),(R Z613 u80 80)⟩,⟨(R u93 Z1492 93),(R (R Z5333 u42 42) u106 106),(R u93 Z1492 93),(R u93 Z1492 93)⟩,⟨(R Z2482 u104 104),(R Z6496 u28 28),(R Z2482 u104 104),(R Z2482 u104 104)⟩,⟨Z3575,(R (R Z7459 u16 16) u80 80),Z3575,Z3575⟩⟩⟩,⟨⟨⟨Z87,Z3881,(R (R Z7722 u28 28) u64 64),Z87⟩,⟨(R (R Z1011 u24 24) u28 28),Z4911,(R (R Z1011 u24 24) u28 28),(R (R Z1011 u24 24) u28 28)⟩,⟨(R Z1788 u39 39),Z5536,(R Z1788 u39 39),(R Z1788 u39 39)⟩,⟨Z2731,Z6841,Z2731,Z2731⟩⟩,⟨⟨Z290,Z4215,Z290,Z290⟩,⟨Z1186,Z5049,Z1186,Z1186⟩,⟨(R (R u103 Z2024 103) u104 104),(R (R Z5736 u42 42) u106 106),(R (R u103 Z2024 103) u104 104),(R (R u103 Z2024 103) u104 104)⟩,⟨(R u63 (R u60 Z3005 60) 63),(R (R Z7015 u64 64) u104 104),(R u63 (R u60 Z3005 60) 63),(R u63 (R u60 Z3005 60) 63)⟩⟩,⟨⟨Z519,(R Z4518 u102 102),Z519,Z519⟩,⟨Z1389,Z5206,Z1389,Z1389⟩,⟨(R u45 Z2305 45),(R (R Z6293 u16 16) u80 80),(R u45 Z2305 45),(R u45 Z2305 45)⟩,⟨Z3394,(R Z7387 u64 64),Z3394,Z3394⟩⟩,⟨⟨Z714,(R Z4769 u72 72),Z714,Z714⟩,⟨(R u29 Z1510 29),Z5368,(R u29 Z1510 29),(R u29 Z1510 29)⟩,⟨(R u113 Z2513 113),(R Z6572 u104 104),(R u113 Z2513 113),(R u113 Z2513 113)⟩,⟨Z3635,(R (R Z7477 u16 16) u80 80),Z3635,Z3635⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),(R (R (R Z4022 u42 42) u72 72) u106 106),Z7748,(R u65 Z125 65)⟩,⟨(R u88 Z1032 88),(R (R Z4945 u42 42) u106 106),(R u88 Z1032 88),(R u88 Z1032 88)⟩,⟨Z1824,Z5575,Z1824,Z1824⟩,⟨(R u120 Z2775 120),Z6863,(R u120 Z2775 120),(R u120 Z2775 120)⟩⟩,⟨⟨Z343,Z4254,Z343,Z343⟩,⟨Z1254,Z5090,Z1254,Z1254⟩,⟨Z2197,(R (R Z5845 u42 42) u106 106),Z2197,Z2197⟩,⟨(R (R u60 (R Z3075 u28 28) 60) u64 64),(R (R Z7077 u16 16) u80 80),(R (R u60 (R Z3075 u28 28) 60) u64 64),(R (R u60 (R Z3075 u28 28) 60) u64 64)⟩⟩,⟨⟨Z554,Z4584,Z554,Z554⟩,⟨Z1440,Z5242,Z1440,Z1440⟩,⟨(R u45 Z2331 45),(R (R Z6321 u16 16) u80 80),(R u45 Z2331 45),(R u45 Z2331 45)⟩,⟨Z3456,(R (R (R Z7415 u16 16) u80 80) u104 104),Z3456,Z3456⟩⟩,⟨⟨(R Z774 u80 80),(R Z4797 u72 72),(R Z774 u80 80),(R Z774 u80 80)⟩,⟨(R u29 Z1565 29),(R (R Z5424 u42 42) u106 106),(R u29 Z1565 29),(R u29 Z1565 29)⟩,⟨(R u49 Z2530 49),Z6676,(R u49 Z2530 49),(R u49 Z2530 49)⟩,⟨Z3719,(R Z7500 u64 64),Z3719,Z3719⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3794,(R (R Z7587 u28 28) u64 64),(R u65 Z26 65)⟩,⟨Z929,(R Z4836 u72 72),Z929,Z929⟩,⟨(R u88 Z1641 88),Z5459,(R u88 Z1641 88),(R u88 Z1641 88)⟩,⟨(R u49 Z2589 49),(R (R Z6779 u16 16) u80 80),(R u49 Z2589 49),(R u49 Z2589 49)⟩⟩,⟨⟨Z181,Z4114,(R (R Z7802 u64 64) u104 104),Z181⟩,⟨Z1120,(R Z4982 u102 102),Z1120,Z1120⟩,⟨Z1853,(R (R Z5636 u42 42) u106 106),Z1853,Z1853⟩,⟨(R u120 (R u88 Z2884 88) 120),(R (R (R Z6938 u16 16) u80 80) u104 104),(R u120 (R u88 Z2884 88) 120),(R u120 (R u88 Z2884 88) 120)⟩⟩,⟨⟨(R u65 Z447 65),(R Z4336 u102 102),(R u65 Z447 65),(R u65 Z447 65)⟩,⟨Z1341,Z5127,Z1341,Z1341⟩,⟨Z2238,Z6024,Z2238,Z2238⟩,⟨(R (R u63 (R Z3232 u61 61) 63) u64 64),(R (R Z7200 u16 16) u80 80),(R (R u63 (R Z3232 u61 61) 63) u64 64),(R (R u63 (R Z3232 u61 61) 63) u64 64)⟩⟩,⟨⟨(R (R Z591 u16 16) u28 28),(R (R Z4667 u42 42) u106 106),(R (R Z591 u16 16) u28 28),(R (R Z591 u16 16) u28 28)⟩,⟨(R u29 Z1473 29),(R Z5279 u102 102),(R u29 Z1473 29),(R u29 Z1473 29)⟩,⟨(R u109 (R u103 Z2419 103) 109),Z6384,(R u109 (R u103 Z2419 103) 109),(R u109 (R u103 Z2419 103) 109)⟩,⟨Z3530,(R (R Z7446 u16 16) u80 80),Z3530,Z3530⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3861,(R (R Z7704 u28 28) u64 64),(R u1 Z44 1)⟩,⟨Z980,(R Z4866 u72 72),Z980,Z980⟩,⟨Z1735,(R Z5512 u102 102),Z1735,Z1735⟩,⟨(R u60 Z2648 60),(R Z6807 u28 28),(R u60 Z2648 60),(R u60 Z2648 60)⟩⟩,⟨⟨(R u65 Z233 65),Z4168,(R u65 Z233 65),(R u65 Z233 65)⟩,⟨Z1167,(R (R Z5014 u42 42) u106 106),Z1167,Z1167⟩,⟨Z1937,(R (R Z5691 u42 42) u106 106),Z1937,Z1937⟩,⟨(R u60 Z2961 60),Z6964,(R u60 Z2961 60),(R u60 Z2961 60)⟩⟩,⟨⟨Z499,Z4446,Z499,Z499⟩,⟨Z1360,(R Z5159 u102 102),Z1360,Z1360⟩,⟨Z2275,(R (R Z6112 u16 16) u80 80),Z2275,Z2275⟩,⟨Z3328,(R (R (R Z7299 u16 16) u80 80) u104 104),Z3328,Z3328⟩⟩,⟨⟨(R Z617 u80 80),(R Z4752 u72 72),(R Z617 u80 80),(R Z617 u80 80)⟩,⟨(R u93 Z1498 93),(R Z5343 u102 102),(R u93 Z1498 93),(R u93 Z1498 93)⟩,⟨(R (R Z2486 u80 80) u104 104),(R Z6516 u28 28),(R (R Z2486 u80 80) u104 104),(R (R Z2486 u80 80) u104 104)⟩,⟨Z3594,(R (R (R Z7463 u16 16) u80 80) u104 104),Z3594,Z3594⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3885,(R (R Z7731 u28 28) u64 64),(R u1 Z91 1)⟩,⟨Z1017,Z4916,Z1017,Z1017⟩,⟨(R u103 Z1797 103),(R (R Z5544 u42 42) u106 106),(R u103 Z1797 103),(R u103 Z1797 103)⟩,⟨Z2751,(R Z6847 u64 64),Z2751,Z2751⟩⟩,⟨⟨(R (R Z297 u72 72) u102 102),(R Z4220 u102 102),(R (R Z297 u72 72) u102 102),(R (R Z297 u72 72) u102 102)⟩,⟨Z1200,(R Z5064 u102 102),Z1200,Z1200⟩,⟨(R (R u103 Z2028 103) u104 104),(R Z5756 u102 102),(R (R u103 Z2028 103) u104 104),(R (R u103 Z2028 103) u104 104)⟩,⟨(R u63 Z3018 63),(R Z7030 u64 64),(R u63 Z3018 63),(R u63 Z3018 63)⟩⟩,⟨⟨Z536,(R (R Z4528 u42 42) u106 106),Z536,Z536⟩,⟨Z1393,(R (R Z5215 u42 42) u106 106),Z1393,Z1393⟩,⟨(R u109 Z2315 109),(R (R Z6300 u16 16) u80 80),(R u109 Z2315 109),(R u109 Z2315 109)⟩,⟨Z3413,(R (R Z7401 u16 16) u80 80),Z3413,Z3413⟩⟩,⟨⟨(R Z720 u80 80),(R Z4773 u72 72),(R Z720 u80 80),(R Z720 u80 80)⟩,⟨(R u93 Z1531 93),Z5376,(R u93 Z1531 93),(R u93 Z1531 93)⟩,⟨(R u113 Z2517 113),(R Z6608 u104 104),(R u113 Z2517 113),(R u113 Z2517 113)⟩,⟨Z3644,(R (R (R Z7482 u16 16) u64 64) u80 80),Z3644,Z3644⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),(R Z4043 u72 72),Z7757,(R u65 Z129 65)⟩,⟨Z1039,Z4953,Z1039,Z1039⟩,⟨Z1828,Z5596,Z1828,Z1828⟩,⟨(R u63 Z2802 63),Z6869,(R u63 Z2802 63),(R u63 Z2802 63)⟩⟩,⟨⟨(R Z347 u72 72),Z4266,(R Z347 u72 72),(R Z347 u72 72)⟩,⟨(R u93 Z1281 93),Z5096,(R u93 Z1281 93),(R u93 Z1281 93)⟩,⟨Z2210,Z5960,Z2210,Z2210⟩,⟨(R u109 (R u93 Z3150 93) 109),Z7093,(R u109 (R u93 Z3150 93) 109),(R u109 (R u93 Z3150 93) 109)⟩⟩,⟨⟨Z558,(R (R (R Z4596 u42 42) u102 102) u106 106),Z558,Z558⟩,⟨Z1445,(R Z5249 u102 102),Z1445,Z1445⟩,⟨(R u45 Z2338 45),(R (R Z6330 u16 16) u80 80),(R u45 Z2338 45),(R u45 Z2338 45)⟩,⟨Z3463,(R (R Z7419 u16 16) u80 80),Z3463,Z3463⟩⟩,⟨⟨(R u49 (R u1 Z849 1) 49),(R Z4802 u72 72),(R u49 (R u1 Z849 1) 49),(R u49 (R u1 Z849 1) 49)⟩,⟨(R u63 (R u29 Z1569 29) 63),Z5432,(R u63 (R u29 Z1569 29) 63),(R u63 (R u29 Z1569 29) 63)⟩,⟨(R u113 Z2550 113),(R (R Z6716 u16 16) u80 80),(R u113 Z2550 113),(R u113 Z2550 113)⟩,⟨Z3735,(R Z7519 u28 28),Z3735,Z3735⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3759,Z7532,(R u1 Z4 1)⟩,⟨(R u113 (R u65 Z876 65) 113),(R Z4811 u72 72),(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨(R u93 Z1591 93),Z5438,(R u93 Z1591 93),(R u93 Z1591 93)⟩,⟨(R u113 Z2555 113),Z6724,(R u113 Z2555 113),(R u113 Z2555 113)⟩⟩,⟨⟨Z158,Z4065,(R Z7774 u104 104),Z158⟩,⟨(R u93 Z1077 93),Z4960,(R u93 Z1077 93),(R u93 Z1077 93)⟩,⟨Z1833,Z5606,Z1833,Z1833⟩,⟨(R u120 (R u103 Z2823 103) 120),(R Z6890 u28 28),(R u120 (R u103 Z2823 103) 120),(R u120 (R u103 Z2823 103) 120)⟩⟩,⟨⟨(R (R Z374 u16 16) u24 24),(R Z4280 u102 102),(R (R Z374 u16 16) u24 24),(R (R Z374 u16 16) u24 24)⟩,⟨Z1304,(R (R Z5108 u42 42) u106 106),Z1304,Z1304⟩,⟨Z2220,Z5980,Z2220,Z2220⟩,⟨(R Z3183 u61 61),(R (R Z7188 u16 16) u80 80),(R Z3183 u61 61),(R Z3183 u61 61)⟩⟩,⟨⟨Z563,(R Z4603 u102 102),Z563,Z563⟩,⟨Z1456,(R Z5259 u102 102),Z1456,Z1456⟩,⟨(R (R Z2381 u102 102) u106 106),(R (R Z6341 u16 16) u80 80),(R (R Z2381 u102 102) u106 106),(R (R Z2381 u102 102) u106 106)⟩,⟨Z3489,(R (R (R Z7435 u16 16) u28 28) u80 80),Z3489,Z3489⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3811,(R Z7622 u64 64),(R u65 Z31 65)⟩,⟨Z934,(R Z4844 u72 72),Z934,Z934⟩,⟨(R Z1655 u80 80),Z5471,(R Z1655 u80 80),(R Z1655 u80 80)⟩,⟨(R u113 Z2605 113),(R (R (R Z6785 u16 16) u80 80) u104 104),(R u113 Z2605 113),(R u113 Z2605 113)⟩⟩,⟨⟨(R Z189 u72 72),Z4132,Z7818,(R Z189 u72 72)⟩,⟨Z1131,(R Z4993 u102 102),Z1131,Z1131⟩,⟨Z1864,(R (R Z5656 u42 42) u106 106),Z1864,Z1864⟩,⟨(R u113 Z2921 113),(R (R Z6943 u16 16) u80 80),(R u113 Z2921 113),(R u113 Z2921 113)⟩⟩,⟨⟨Z476,Z4350,Z476,Z476⟩,⟨Z1347,Z5136,Z1347,Z1347⟩,⟨(R u60 Z2248 60),(R (R Z6041 u16 16) u80 80),(R u60 Z2248 60),(R u60 Z2248 60)⟩,⟨(R u120 Z3304 120),(R Z7238 u28 28),(R u120 Z3304 120),(R u120 Z3304 120)⟩⟩,⟨⟨Z600,(R Z4734 u72 72),Z600,Z600⟩,⟨(R u93 Z1484 93),(R (R Z5296 u42 42) u106 106),(R u93 Z1484 93),(R u93 Z1484 93)⟩,⟨(R Z2456 u64 64),Z6424,(R Z2456 u64 64),(R Z2456 u64 64)⟩,⟨Z3540,(R (R (R Z7452 u16 16) u64 64) u80 80),Z3540,Z3540⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3874,(R (R (R Z7711 u28 28) u64 64) u104 104),(R u65 Z65 65)⟩,⟨Z988,(R (R (R Z4884 u42 42) u72 72) u106 106),Z988,Z988⟩,⟨(R (R Z1760 u102 102) u106 106),(R Z5523 u102 102),(R (R Z1760 u102 102) u106 106),(R (R Z1760 u102 102) u106 106)⟩,⟨(R u120 Z2673 120),(R Z6830 u28 28),(R u120 Z2673 120),(R u120 Z2673 120)⟩⟩,⟨⟨Z255,Z4184,Z255,Z255⟩,⟨(R u88 Z1175 88),(R Z5024 u102 102),(R u88 Z1175 88),(R u88 Z1175 88)⟩,⟨Z1947,Z5712,Z1947,Z1947⟩,⟨(R Z2994 u124 124),(R (R Z6991 u28 28) u64 64),(R Z2994 u124 124),(R Z2994 u124 124)⟩⟩,⟨⟨(R Z509 u106 106),Z4491,(R Z509 u106 106),(R Z509 u106 106)⟩,⟨Z1380,Z5178,Z1380,Z1380⟩,⟨(R (R Z2292 u106 106) u124 124),(R Z6168 u64 64),(R (R Z2292 u106 106) u124 124),(R (R Z2292 u106 106) u124 124)⟩,⟨Z3352,Z7323,Z3352,Z3352⟩⟩,⟨⟨(R u109 (R u93 Z663 93) 109),(R Z4757 u72 72),(R u109 (R u93 Z663 93) 109),(R u109 (R u93 Z663 93) 109)⟩,⟨(R u29 Z1503 29),Z5352,(R u29 Z1503 29),(R u29 Z1503 29)⟩,⟨(R u113 Z2506 113),Z6544,(R u113 Z2506 113),(R u113 Z2506 113)⟩,⟨Z3616,(R (R Z7468 u16 16) u80 80),Z3616,Z3616⟩⟩⟩,⟨⟨⟨(R u1 Z102 1),(R Z3984 u72 72),Z7736,(R u1 Z102 1)⟩,⟨Z1024,(R Z4928 u102 102),Z1024,Z1024⟩,⟨Z1815,(R Z5553 u102 102),Z1815,Z1815⟩,⟨(R Z2757 u56 56),Z6854,(R Z2757 u56 56),(R Z2757 u56 56)⟩⟩,⟨⟨Z306,Z4230,Z306,Z306⟩,⟨(R u120 (R u88 Z1234 88) 120),Z5073,(R u120 (R u88 Z1234 88) 120),(R u120 (R u88 Z1234 88) 120)⟩,⟨Z2048,(R (R (R Z5797 u42 42) u102 102) u106 106),Z2048,Z2048⟩,⟨(R Z3049 u124 124),(R (R Z7069 u16 16) u80 80),(R Z3049 u124 124),(R Z3049 u124 124)⟩⟩,⟨⟨Z544,(R Z4555 u102 102),Z544,Z544⟩,⟨Z1406,(R Z5226 u102 102),Z1406,Z1406⟩,⟨(R u109 Z2320 109),(R (R Z6310 u16 16) u80 80),(R u109 Z2320 109),(R u109 Z2320 109)⟩,⟨Z3434,(R (R Z7406 u16 16) u80 80),Z3434,Z3434⟩⟩,⟨⟨(R Z746 u16 16),(R Z4784 u72 72),(R Z746 u16 16),(R Z746 u16 16)⟩,⟨(R u93 Z1536 93),(R Z5388 u102 102),(R u93 Z1536 93),(R u93 Z1536 93)⟩,⟨(R u49 Z2523 49),Z6636,(R u49 Z2523 49),(R u49 Z2523 49)⟩,⟨Z3653,(R (R (R Z7487 u16 16) u64 64) u80 80),Z3653,Z3653⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3763,(R Z7538 u64 64),(R u65 Z19 65)⟩,⟨Z906,(R (R Z4817 u72 72) u102 102),Z906,Z906⟩,⟨(R (R (R Z1627 u16 16) u24 24) u28 28),(R Z5445 u102 102),(R (R (R Z1627 u16 16) u24 24) u28 28),(R (R (R Z1627 u16 16) u24 24) u28 28)⟩,⟨Z2575,(R (R Z6749 u16 16) u80 80),Z2575,Z2575⟩⟩,⟨⟨Z163,Z4075,Z7784,Z163⟩,⟨Z1091,Z4969,Z1091,Z1091⟩,⟨Z1837,Z5615,Z1837,Z1837⟩,⟨(R u120 (R u88 Z2870 88) 120),Z6910,(R u120 (R u88 Z2870 88) 120),(R u120 (R u88 Z2870 88) 120)⟩⟩,⟨⟨Z406,Z4306,Z406,Z406⟩,⟨Z1327,Z5115,Z1327,Z1327⟩,⟨Z2229,Z5996,Z2229,Z2229⟩,⟨Z3201,(R (R Z7193 u16 16) u80 80),Z3201,Z3201⟩⟩,⟨⟨Z569,(R (R Z4650 u42 42) u106 106),Z569,Z569⟩,⟨(R Z1463 u124 124),Z5266,(R Z1463 u124 124),(R Z1463 u124 124)⟩,⟨(R u45 Z2386 45),(R (R (R Z6346 u16 16) u64 64) u80 80),(R u45 Z2386 45),(R u45 Z2386 45)⟩,⟨Z3498,(R (R (R Z7439 u16 16) u28 28) u80 80),Z3498,Z3498⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3820,(R (R Z7689 u28 28) u104 104),(R u1 Z37 1)⟩,⟨Z944,(R (R (R Z4852 u42 42) u72 72) u106 106),Z944,Z944⟩,⟨(R u49 (R u1 Z1679 1) 49),(R Z5479 u102 102),(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u113 Z2615 113),(R (R Z6789 u16 16) u80 80),(R u113 Z2615 113),(R u113 Z2615 113)⟩⟩,⟨⟨(R Z193 u72 72),(R Z4154 u102 102),Z7840,(R Z193 u72 72)⟩,⟨(R u88 Z1135 88),Z5000,(R u88 Z1135 88),(R u88 Z1135 88)⟩,⟨Z1868,(R (R Z5665 u42 42) u106 106),Z1868,Z1868⟩,⟨(R u113 Z2934 113),Z6949,(R u113 Z2934 113),(R u113 Z2934 113)⟩⟩,⟨⟨(R Z484 u42 42),(R Z4388 u102 102),(R Z484 u42 42),(R Z484 u42 42)⟩,⟨Z1353,Z5143,Z1353,Z1353⟩,⟨(R u60 Z2252 60),(R Z6060 u28 28),(R u60 Z2252 60),(R u60 Z2252 60)⟩,⟨(R (R Z3313 u124 124) u127 127),Z7278,(R (R Z3313 u124 124) u127 127),(R (R Z3313 u124 124) u127 127)⟩⟩,⟨⟨Z607,(R Z4740 u72 72),Z607,Z607⟩,⟨(R u93 Z1488 93),Z5314,(R u93 Z1488 93),(R u93 Z1488 93)⟩,⟨(R (R Z2461 u16 16) u64 64),Z6440,(R (R Z2461 u16 16) u64 64),(R (R Z2461 u16 16) u64 64)⟩,⟨Z3566,(R (R Z7456 u16 16) u80 80),Z3566,Z3566⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3878,(R Z7716 u28 28),(R u65 Z69 65)⟩,⟨Z999,Z4906,Z999,Z999⟩,⟨Z1765,Z5532,Z1765,Z1765⟩,⟨(R u49 Z2694 49),(R (R Z6838 u28 28) u64 64),(R u49 Z2694 49),(R u49 Z2694 49)⟩⟩,⟨⟨Z263,Z4203,Z263,Z263⟩,⟨(R u88 Z1181 88),(R (R Z5040 u42 42) u106 106),(R u88 Z1181 88),(R u88 Z1181 88)⟩,⟨(R u103 Z2016 103),(R Z5723 u102 102),(R u103 Z2016 103),(R u103 Z2016 103)⟩,⟨(R (R Z2998 u106 106) u124 124),(R Z7010 u104 104),(R (R Z2998 u106 106) u124 124),(R (R Z2998 u106 106) u124 124)⟩⟩,⟨⟨Z513,Z4515,Z513,Z513⟩,⟨(R Z1385 u28 28),(R Z5199 u102 102),(R Z1385 u28 28),(R Z1385 u28 28)⟩,⟨(R u45 Z2298 45),Z6216,(R u45 Z2298 45),(R u45 Z2298 45)⟩,⟨Z3385,(R Z7362 u104 104),Z3385,Z3385⟩⟩,⟨⟨(R Z694 u16 16),(R Z4763 u72 72),(R Z694 u16 16),(R Z694 u16 16)⟩,⟨(R u29 Z1507 29),Z5358,(R u29 Z1507 29),(R u29 Z1507 29)⟩,⟨(R u113 Z2510 113),Z6560,(R u113 Z2510 113),(R u113 Z2510 113)⟩,⟨Z3620,(R (R Z7472 u16 16) u80 80),Z3620,Z3620⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),(R Z4012 u72 72),(R Z7743 u104 104),(R u65 Z116 65)⟩,⟨Z1029,Z4935,Z1029,Z1029⟩,⟨Z1821,(R (R Z5567 u42 42) u106 106),Z1821,Z1821⟩,⟨(R u120 Z2764 120),(R Z6858 u104 104),(R u120 Z2764 120),(R u120 Z2764 120)⟩⟩,⟨⟨Z340,Z4236,Z340,Z340⟩,⟨(R u120 (R u88 Z1242 88) 120),(R (R Z5081 u42 42) u106 106),(R u120 (R u88 Z1242 88) 120),(R u120 (R u88 Z1242 88) 120)⟩,⟨(R u109 Z2122 109),(R Z5809 u102 102),(R u109 Z2122 109),(R u109 Z2122 109)⟩,⟨(R u60 Z3060 60),(R (R (R Z7074 u16 16) u80 80) u104 104),(R u60 Z3060 60),(R u60 Z3060 60)⟩⟩,⟨⟨Z548,(R (R Z4564 u42 42) u106 106),Z548,Z548⟩,⟨Z1410,Z5236,Z1410,Z1410⟩,⟨(R u109 Z2326 109),(R (R Z6316 u16 16) u80 80),(R u109 Z2326 109),(R u109 Z2326 109)⟩,⟨Z3452,(R (R (R Z7410 u16 16) u64 64) u80 80),Z3452,Z3452⟩⟩,⟨⟨(R Z771 u80 80),(R (R Z4790 u72 72) u102 102),(R Z771 u80 80),(R Z771 u80 80)⟩,⟨(R u29 Z1556 29),Z5410,(R u29 Z1556 29),(R u29 Z1556 29)⟩,⟨(R u49 Z2527 49),Z6656,(R u49 Z2527 49),(R u49 Z2527 49)⟩,⟨Z3690,Z7492,Z3690,Z3690⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3769,(R (R Z7580 u28 28) u104 104),(R u65 Z23 65)⟩,⟨Z923,(R (R Z4829 u72 72) u102 102),Z923,Z923⟩,⟨(R (R (R (R Z1631 u16 16) u24 24) u28 28) u64 64),(R Z5455 u102 102),(R (R (R (R Z1631 u16 16) u24 24) u28 28) u64 64),(R (R (R (R Z1631 u16 16) u24 24) u28 28) u64 64)⟩,⟨(R u49 Z2586 49),Z6769,(R u49 Z2586 49),(R u49 Z2586 49)⟩⟩,⟨⟨Z167,(R (R Z4096 u42 42) u106 106),(R Z7795 u64 64),Z167⟩,⟨(R Z1116 u24 24),Z4974,(R Z1116 u24 24),(R Z1116 u24 24)⟩,⟨Z1847,(R Z5623 u102 102),Z1847,Z1847⟩,⟨(R u120 Z2877 120),(R (R (R Z6935 u16 16) u28 28) u80 80),(R u120 Z2877 120),(R u120 Z2877 120)⟩⟩,⟨⟨(R u65 Z440 65),Z4322,(R u65 Z440 65),(R u65 Z440 65)⟩,⟨Z1335,Z5121,Z1335,Z1335⟩,⟨Z2235,Z6012,Z2235,Z2235⟩,⟨Z3208,(R (R Z7197 u16 16) u80 80),Z3208,Z3208⟩⟩,⟨⟨(R Z587 u16 16),(R (R Z4655 u42 42) u106 106),(R Z587 u16 16),(R Z587 u16 16)⟩,⟨(R u29 Z1469 29),Z5272,(R u29 Z1469 29),(R u29 Z1469 29)⟩,⟨(R u109 Z2409 109),Z6366,(R u109 Z2409 109),(R u109 Z2409 109)⟩,⟨Z3512,(R (R (R (R Z7443 u16 16) u28 28) u64 64) u80 80),Z3512,Z3512⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3830,(R (R Z7696 u28 28) u64 64),(R u1 Z41 1)⟩,⟨Z962,(R (R (R Z4861 u42 42) u72 72) u106 106),Z962,Z962⟩,⟨(R u113 (R u65 Z1705 65) 113),Z5501,(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨Z2628,(R Z6795 u28 28),Z2628,Z2628⟩⟩,⟨⟨(R u65 Z226 65),(R (R Z4163 u42 42) u106 106),(R u65 Z226 65),(R u65 Z226 65)⟩,⟨Z1148,Z5007,Z1148,Z1148⟩,⟨(R u109 (R u103 Z1911 103) 109),(R Z5675 u102 102),(R u109 (R u103 Z1911 103) 109),(R u109 (R u103 Z1911 103) 109)⟩,⟨(R u60 Z2950 60),Z6954,(R u60 Z2950 60),(R u60 Z2950 60)⟩⟩,⟨⟨Z491,(R Z4434 u102 102),Z491,Z491⟩,⟨Z1357,Z5152,Z1357,Z1357⟩,⟨(R u60 Z2262 60),Z6084,(R u60 Z2262 60),(R u60 Z2262 60)⟩,⟨Z3320,(R (R Z7293 u16 16) u80 80),Z3320,Z3320⟩⟩,⟨⟨(R Z614 u80 80),(R Z4746 u72 72),(R Z614 u80 80),(R Z614 u80 80)⟩,⟨(R u93 Z1493 93),Z5335,(R u93 Z1493 93),(R u93 Z1493 93)⟩,⟨(R (R Z2483 u80 80) u104 104),(R (R Z6504 u28 28) u104 104),(R (R Z2483 u80 80) u104 104),(R (R Z2483 u80 80) u104 104)⟩,⟨Z3589,(R (R (R Z7460 u16 16) u64 64) u80 80),Z3589,Z3589⟩⟩⟩,⟨⟨⟨Z88,Z3882,(R Z7724 u28 28),Z88⟩,⟨(R (R Z1014 u24 24) u28 28),(R Z4912 u102 102),(R (R Z1014 u24 24) u28 28),(R (R Z1014 u24 24) u28 28)⟩,⟨Z1789,Z5537,Z1789,Z1789⟩,⟨Z2734,Z6842,Z2734,Z2734⟩⟩,⟨⟨(R Z294 u72 72),Z4216,(R Z294 u72 72),(R Z294 u72 72)⟩,⟨Z1187,Z5057,Z1187,Z1187⟩,⟨(R (R u103 Z2025 103) u104 104),Z5738,(R (R u103 Z2025 103) u104 104),(R (R u103 Z2025 103) u104 104)⟩,⟨(R u63 (R u60 Z3006 60) 63),Z7017,(R u63 (R u60 Z3006 60) 63),(R u63 (R u60 Z3006 60) 63)⟩⟩,⟨⟨Z522,(R Z4520 u102 102),Z522,Z522⟩,⟨Z1390,Z5209,Z1390,Z1390⟩,⟨(R (R u45 Z2312 45) u61 61),(R (R Z6294 u16 16) u80 80),(R (R u45 Z2312 45) u61 61),(R (R u45 Z2312 45) u61 61)⟩,⟨Z3395,(R Z7396 u64 64),Z3395,Z3395⟩⟩,⟨⟨Z715,(R Z4770 u72 72),Z715,Z715⟩,⟨(R u93 Z1527 93),Z5371,(R u93 Z1527 93),(R u93 Z1527 93)⟩,⟨(R u113 Z2514 113),Z6584,(R u113 Z2514 113),(R u113 Z2514 113)⟩,⟨Z3639,(R (R (R Z7478 u16 16) u64 64) u80 80),Z3639,Z3639⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),(R (R (R Z4023 u42 42) u72 72) u106 106),Z7749,(R u65 Z126 65)⟩,⟨(R u88 Z1033 88),Z4947,(R u88 Z1033 88),(R u88 Z1033 88)⟩,⟨Z1825,Z5579,Z1825,Z1825⟩,⟨Z2778,Z6864,Z2778,Z2778⟩⟩,⟨⟨(R u103 Z344 103),Z4256,(R u103 Z344 103),(R u103 Z344 103)⟩,⟨(R u29 Z1255 29),Z5091,(R u29 Z1255 29),(R u29 Z1255 29)⟩,⟨Z2198,Z5855,Z2198,Z2198⟩,⟨(R (R u60 (R Z3077 u28 28) 60) u64 64),(R (R Z7078 u16 16) u80 80),(R (R u60 (R Z3077 u28 28) 60) u64 64),(R (R u60 (R Z3077 u28 28) 60) u64 64)⟩⟩,⟨⟨Z555,(R (R (R Z4593 u42 42) u102 102) u106 106),Z555,Z555⟩,⟨Z1441,Z5245,Z1441,Z1441⟩,⟨(R u45 Z2332 45),(R (R Z6322 u16 16) u80 80),(R u45 Z2332 45),(R u45 Z2332 45)⟩,⟨Z3458,(R (R Z7416 u16 16) u80 80),Z3458,Z3458⟩⟩,⟨⟨Z776,(R Z4799 u72 72),Z776,Z776⟩,⟨(R u63 (R u29 Z1566 29) 63),Z5425,(R u63 (R u29 Z1566 29) 63),(R u63 (R u29 Z1566 29) 63)⟩,⟨(R u49 Z2531 49),Z6680,(R u49 Z2531 49),(R u49 Z2531 49)⟩,⟨Z3722,(R Z7513 u28 28),Z3722,Z3722⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3795,(R Z7589 u104 104),(R u65 Z27 65)⟩,⟨Z930,(R Z4838 u72 72),Z930,Z930⟩,⟨(R u88 Z1643 88),Z5462,(R u88 Z1643 88),(R u88 Z1643 88)⟩,⟨(R u49 Z2590 49),(R (R Z6780 u16 16) u80 80),(R u49 Z2590 49),(R u49 Z2590 49)⟩⟩,⟨⟨Z182,Z4122,(R Z7803 u104 104),Z182⟩,⟨(R Z1121 u24 24),(R (R Z4984 u42 42) u106 106),(R Z1121 u24 24),(R Z1121 u24 24)⟩,⟨Z1854,Z5638,Z1854,Z1854⟩,⟨(R u120 (R Z2887 u104 104) 120),(R (R Z6939 u16 16) u80 80),(R u120 (R Z2887 u104 104) 120),(R u120 (R Z2887 u104 104) 120)⟩⟩,⟨⟨Z455,(R (R Z4342 u42 42) u106 106),Z455,Z455⟩,⟨Z1343,(R Z5129 u102 102),Z1343,Z1343⟩,⟨Z2239,(R Z6028 u64 64),Z2239,Z2239⟩,⟨(R (R u63 (R Z3233 u61 61) 63) u64 64),(R (R (R Z7201 u16 16) u64 64) u80 80),(R (R u63 (R Z3233 u61 61) 63) u64 64),(R (R u63 (R Z3233 u61 61) 63) u64 64)⟩⟩,⟨⟨Z593,(R (R Z4668 u42 42) u106 106),Z593,Z593⟩,⟨(R u29 Z1474 29),(R Z5280 u102 102),(R u29 Z1474 29),(R u29 Z1474 29)⟩,⟨(R u109 Z2421 109),Z6388,(R u109 Z2421 109),(R u109 Z2421 109)⟩,⟨Z3531,(R (R Z7447 u16 16) u80 80),Z3531,Z3531⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3864,(R (R Z7705 u28 28) u104 104),(R u1 Z45 1)⟩,⟨Z983,(R (R (R (R Z4869 u42 42) u72 72) u102 102) u106 106),Z983,Z983⟩,⟨(R Z1736 u42 42),(R (R Z5514 u42 42) u106 106),(R Z1736 u42 42),(R Z1736 u42 42)⟩,⟨(R Z2651 u56 56),Z6809,(R Z2651 u56 56),(R Z2651 u56 56)⟩⟩,⟨⟨Z244,Z4170,Z244,Z244⟩,⟨(R Z1169 u24 24),Z5015,(R Z1169 u24 24),(R Z1169 u24 24)⟩,⟨Z1940,Z5693,Z1940,Z1940⟩,⟨Z2964,Z6966,Z2964,Z2964⟩⟩,⟨⟨Z502,Z4450,Z502,Z502⟩,⟨Z1374,(R Z5160 u102 102),Z1374,Z1374⟩,⟨Z2277,(R Z6128 u28 28),Z2277,Z2277⟩,⟨Z3333,(R (R Z7300 u16 16) u80 80),Z3333,Z3333⟩⟩,⟨⟨(R u45 (R u29 Z628 29) 45),(R Z4753 u72 72),(R u45 (R u29 Z628 29) 45),(R u45 (R u29 Z628 29) 45)⟩,⟨(R u93 Z1499 93),(R (R Z5345 u42 42) u106 106),(R u93 Z1499 93),(R u93 Z1499 93)⟩,⟨(R (R Z2487 u80 80) u104 104),(R Z6524 u28 28),(R (R Z2487 u80 80) u104 104),(R (R Z2487 u80 80) u104 104)⟩,⟨Z3595,(R (R (R Z7464 u16 16) u80 80) u104 104),Z3595,Z3595⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3886,(R (R Z7732 u28 28) u64 64),(R u1 Z92 1)⟩,⟨(R u88 Z1020 88),Z4919,(R u88 Z1020 88),(R u88 Z1020 88)⟩,⟨(R u103 Z1798 103),Z5545,(R u103 Z1798 103),(R u103 Z1798 103)⟩,⟨Z2753,(R Z6848 u104 104),Z2753,Z2753⟩⟩,⟨⟨(R Z298 u102 102),(R (R Z4225 u42 42) u106 106),(R Z298 u102 102),(R Z298 u102 102)⟩,⟨(R u88 Z1228 88),(R (R Z5066 u42 42) u106 106),(R u88 Z1228 88),(R u88 Z1228 88)⟩,⟨(R u103 Z2029 103),(R Z5759 u102 102),(R u103 Z2029 103),(R u103 Z2029 103)⟩,⟨Z3045,(R Z7035 u64 64),Z3045,Z3045⟩⟩,⟨⟨Z539,Z4531,Z539,Z539⟩,⟨Z1394,Z5216,Z1394,Z1394⟩,⟨(R u109 Z2316 109),(R (R (R Z6305 u16 16) u28 28) u80 80),(R u109 Z2316 109),(R u109 Z2316 109)⟩,⟨Z3417,(R (R Z7402 u16 16) u80 80),Z3417,Z3417⟩⟩,⟨⟨(R Z721 u80 80),(R Z4774 u72 72),(R Z721 u80 80),(R Z721 u80 80)⟩,⟨(R u93 Z1532 93),Z5377,(R u93 Z1532 93),(R u93 Z1532 93)⟩,⟨(R u113 Z2518 113),(R Z6612 u104 104),(R u113 Z2518 113),(R u113 Z2518 113)⟩,⟨Z3645,(R (R Z7483 u16 16) u80 80),Z3645,Z3645⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),(R Z4044 u72 72),(R Z7758 u64 64),(R u65 Z130 65)⟩,⟨Z1042,Z4954,Z1042,Z1042⟩,⟨Z1829,(R Z5599 u102 102),Z1829,Z1829⟩,⟨(R u63 Z2805 63),Z6871,(R u63 Z2805 63),(R u63 Z2805 63)⟩⟩,⟨⟨Z354,Z4270,Z354,Z354⟩,⟨(R u93 Z1286 93),Z5097,(R u93 Z1286 93),(R u93 Z1286 93)⟩,⟨Z2211,Z5968,Z2211,Z2211⟩,⟨(R u109 (R u93 Z3151 93) 109),Z7104,(R u109 (R u93 Z3151 93) 109),(R u109 (R u93 Z3151 93) 109)⟩⟩,⟨⟨Z559,(R Z4597 u102 102),Z559,Z559⟩,⟨Z1447,(R (R Z5251 u42 42) u106 106),Z1447,Z1447⟩,⟨(R u45 Z2339 45),(R (R Z6332 u16 16) u80 80),(R u45 Z2339 45),(R u45 Z2339 45)⟩,⟨Z3464,(R (R Z7420 u16 16) u80 80),Z3464,Z3464⟩⟩,⟨⟨(R u49 (R u1 Z850 1) 49),(R Z4803 u72 72),(R u49 (R u1 Z850 1) 49),(R u49 (R u1 Z850 1) 49)⟩,⟨(R u93 Z1580 93),Z5433,(R u93 Z1580 93),(R u93 Z1580 93)⟩,⟨(R u113 Z2551 113),Z6717,(R u113 Z2551 113),(R u113 Z2551 113)⟩,⟨Z3737,Z7522,Z3737,Z3737⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3760,Z7533,(R u1 Z5 1)⟩,⟨Z883,(R Z4813 u72 72),Z883,Z883⟩,⟨(R u93 Z1593 93),Z5441,(R u93 Z1593 93),(R u93 Z1593 93)⟩,⟨(R u113 Z2556 113),Z6726,(R u113 Z2556 113),(R u113 Z2556 113)⟩⟩,⟨⟨Z159,Z4067,(R (R Z7775 u64 64) u104 104),Z159⟩,⟨(R u93 Z1082 93),Z4961,(R u93 Z1082 93),(R u93 Z1082 93)⟩,⟨Z1834,(R Z5608 u102 102),Z1834,Z1834⟩,⟨(R u103 Z2829 103),(R Z6893 u104 104),(R u103 Z2829 103),(R u103 Z2829 103)⟩⟩,⟨⟨(R (R Z377 u16 16) u24 24),(R (R Z4287 u42 42) u106 106),(R (R Z377 u16 16) u24 24),(R (R Z377 u16 16) u24 24)⟩,⟨Z1307,Z5109,Z1307,Z1307⟩,⟨Z2223,(R Z5986 u28 28),Z2223,Z2223⟩,⟨Z3195,(R (R Z7189 u16 16) u80 80),Z3195,Z3195⟩⟩,⟨⟨Z564,(R Z4614 u102 102),Z564,Z564⟩,⟨Z1460,(R (R Z5261 u42 42) u106 106),Z1460,Z1460⟩,⟨Z2382,(R (R Z6342 u16 16) u80 80),Z2382,Z2382⟩,⟨Z3491,(R (R (R (R Z7436 u16 16) u28 28) u80 80) u104 104),Z3491,Z3491⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3813,(R Z7631 u64 64),(R u65 Z34 65)⟩,⟨Z936,(R Z4847 u72 72),Z936,Z936⟩,⟨(R u49 (R u1 Z1669 1) 49),(R (R (R Z5474 u42 42) u102 102) u106 106),(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u113 Z2612 113),(R (R Z6786 u16 16) u80 80),(R u113 Z2612 113),(R u113 Z2612 113)⟩⟩,⟨⟨(R Z190 u72 72),Z4134,(R Z7822 u64 64),(R Z190 u72 72)⟩,⟨(R u88 Z1132 88),(R (R Z4995 u42 42) u106 106),(R u88 Z1132 88),(R u88 Z1132 88)⟩,⟨(R Z1865 u104 104),Z5658,(R Z1865 u104 104),(R Z1865 u104 104)⟩,⟨(R u113 Z2927 113),(R (R Z6944 u16 16) u80 80),(R u113 Z2927 113),(R u113 Z2927 113)⟩⟩,⟨⟨Z480,Z4374,Z480,Z480⟩,⟨Z1348,(R Z5139 u102 102),Z1348,Z1348⟩,⟨Z2249,(R (R Z6042 u16 16) u80 80),Z2249,Z2249⟩,⟨(R u120 Z3305 120),(R Z7239 u28 28),(R u120 Z3305 120),(R u120 Z3305 120)⟩⟩,⟨⟨Z601,(R Z4736 u72 72),Z601,Z601⟩,⟨(R u93 Z1485 93),Z5298,(R u93 Z1485 93),(R u93 Z1485 93)⟩,⟨(R (R Z2458 u16 16) u64 64),Z6428,(R (R Z2458 u16 16) u64 64),(R (R Z2458 u16 16) u64 64)⟩,⟨Z3542,(R (R (R Z7453 u16 16) u80 80) u104 104),Z3542,Z3542⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3875,(R Z7712 u28 28),(R u65 Z66 65)⟩,⟨Z989,(R (R (R Z4887 u42 42) u72 72) u106 106),Z989,Z989⟩,⟨(R Z1761 u102 102),(R (R Z5525 u42 42) u106 106),(R Z1761 u102 102),(R Z1761 u102 102)⟩,⟨(R Z2678 u124 124),(R (R Z6831 u28 28) u104 104),(R Z2678 u124 124),(R Z2678 u124 124)⟩⟩,⟨⟨Z258,Z4190,Z258,Z258⟩,⟨(R u88 Z1177 88),(R Z5027 u102 102),(R u88 Z1177 88),(R u88 Z1177 88)⟩,⟨Z1948,(R (R (R Z5718 u42 42) u102 102) u106 106),Z1948,Z1948⟩,⟨(R (R Z2995 u106 106) u124 124),Z6994,(R (R Z2995 u106 106) u124 124),(R (R Z2995 u106 106) u124 124)⟩⟩,⟨⟨(R Z510 u106 106),Z4493,(R Z510 u106 106),(R Z510 u106 106)⟩,⟨(R Z1382 u28 28),Z5185,(R Z1382 u28 28),(R Z1382 u28 28)⟩,⟨(R Z2293 u124 124),(R (R Z6173 u16 16) u80 80),(R Z2293 u124 124),(R Z2293 u124 124)⟩,⟨Z3357,(R Z7346 u28 28),Z3357,Z3357⟩⟩,⟨⟨(R u109 (R u93 Z664 93) 109),(R Z4758 u72 72),(R u109 (R u93 Z664 93) 109),(R u109 (R u93 Z664 93) 109)⟩,⟨(R u29 Z1504 29),Z5353,(R u29 Z1504 29),(R u29 Z1504 29)⟩,⟨(R u113 Z2507 113),Z6548,(R u113 Z2507 113),(R u113 Z2507 113)⟩,⟨Z3617,(R (R Z7469 u16 16) u80 80),Z3617,Z3617⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),(R Z3988 u72 72),Z7739,(R u1 Z103 1)⟩,⟨(R u88 Z1026 88),(R (R Z4930 u42 42) u106 106),(R u88 Z1026 88),(R u88 Z1026 88)⟩,⟨Z1818,(R Z5554 u102 102),Z1818,Z1818⟩,⟨(R Z2758 u56 56),(R Z6855 u64 64),(R Z2758 u56 56),(R Z2758 u56 56)⟩⟩,⟨⟨Z308,Z4231,Z308,Z308⟩,⟨(R u120 (R u88 Z1236 88) 120),Z5075,(R u120 (R u88 Z1236 88) 120),(R u120 (R u88 Z1236 88) 120)⟩,⟨(R (R Z2051 u39 39) u56 56),(R (R (R Z5800 u42 42) u102 102) u106 106),(R (R Z2051 u39 39) u56 56),(R (R Z2051 u39 39) u56 56)⟩,⟨(R (R Z3050 u124 124) u127 127),(R (R (R Z7071 u16 16) u28 28) u80 80),(R (R Z3050 u124 124) u127 127),(R (R Z3050 u124 124) u127 127)⟩⟩,⟨⟨Z545,(R Z4556 u102 102),Z545,Z545⟩,⟨Z1407,(R (R Z5228 u42 42) u106 106),Z1407,Z1407⟩,⟨(R u109 Z2321 109),(R (R Z6312 u16 16) u80 80),(R u109 Z2321 109),(R u109 Z2321 109)⟩,⟨Z3436,(R (R Z7407 u16 16) u80 80),Z3436,Z3436⟩⟩,⟨⟨(R Z747 u16 16),(R Z4787 u72 72),(R Z747 u16 16),(R Z747 u16 16)⟩,⟨Z1553,(R (R Z5398 u42 42) u106 106),Z1553,Z1553⟩,⟨(R u49 Z2524 49),Z6644,(R u49 Z2524 49),(R u49 Z2524 49)⟩,⟨Z3672,(R (R (R Z7488 u16 16) u64 64) u80 80),Z3672,Z3672⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3764,Z7546,(R u65 Z20 65)⟩,⟨Z907,(R (R (R Z4819 u42 42) u72 72) u106 106),Z907,Z907⟩,⟨(R (R (R Z1628 u24 24) u28 28) u64 64),(R (R Z5447 u42 42) u106 106),(R (R (R Z1628 u24 24) u28 28) u64 64),(R (R (R Z1628 u24 24) u28 28) u64 64)⟩,⟨(R u49 Z2576 49),(R Z6753 u28 28),(R u49 Z2576 49),(R u49 Z2576 49)⟩⟩,⟨⟨Z164,Z4083,Z7785,Z164⟩,⟨Z1095,(R Z4970 u102 102),Z1095,Z1095⟩,⟨Z1838,(R (R (R Z5618 u42 42) u102 102) u106 106),Z1838,Z1838⟩,⟨(R u120 Z2871 120),(R (R Z6917 u16 16) u80 80),(R u120 Z2871 120),(R u120 Z2871 120)⟩⟩,⟨⟨(R u1 Z408 1),Z4308,(R u1 Z408 1),(R u1 Z408 1)⟩,⟨(R Z1328 u28 28),Z5117,(R Z1328 u28 28),(R Z1328 u28 28)⟩,⟨Z2230,(R Z6000 u104 104),Z2230,Z2230⟩,⟨Z3205,(R (R (R Z7194 u16 16) u80 80) u104 104),Z3205,Z3205⟩⟩,⟨⟨Z574,(R (R Z4651 u42 42) u106 106),Z574,Z574⟩,⟨(R Z1464 u124 124),(R Z5268 u102 102),(R Z1464 u124 124),(R Z1464 u124 124)⟩,⟨(R u63 (R u45 Z2394 45) 63),(R (R (R Z6348 u16 16) u64 64) u80 80),(R u63 (R u45 Z2394 45) 63),(R u63 (R u45 Z2394 45) 63)⟩,⟨Z3500,(R (R (R Z7440 u16 16) u28 28) u80 80),Z3500,Z3500⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3821,(R Z7690 u28 28),(R u1 Z38 1)⟩,⟨Z958,(R Z4854 u72 72),Z958,Z958⟩,⟨(R u113 (R u65 Z1695 65) 113),(R (R Z5489 u42 42) u106 106),(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u113 Z2616 113),(R (R Z6790 u16 16) u80 80),(R u113 Z2616 113),(R u113 Z2616 113)⟩⟩,⟨⟨Z194,(R Z4155 u102 102),(R Z7841 u64 64),Z194⟩,⟨(R u88 Z1137 88),Z5002,(R u88 Z1137 88),(R u88 Z1137 88)⟩,⟨(R Z1869 u104 104),Z5667,(R Z1869 u104 104),(R Z1869 u104 104)⟩,⟨Z2942,Z6950,Z2942,Z2942⟩⟩,⟨⟨(R Z485 u42 42),Z4402,(R Z485 u42 42),(R Z485 u42 42)⟩,⟨Z1354,Z5146,Z1354,Z1354⟩,⟨(R u60 Z2259 60),Z6064,(R u60 Z2259 60),(R u60 Z2259 60)⟩,⟨Z3317,(R Z7282 u64 64),Z3317,Z3317⟩⟩,⟨⟨Z611,(R Z4741 u72 72),Z611,Z611⟩,⟨(R u93 Z1489 93),(R Z5318 u102 102),(R u93 Z1489 93),(R u93 Z1489 93)⟩,⟨Z2467,Z6444,Z2467,Z2467⟩,⟨Z3572,(R (R Z7457 u16 16) u80 80),Z3572,Z3572⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3879,(R Z7720 u28 28),(R u65 Z70 65)⟩,⟨Z1005,Z4907,Z1005,Z1005⟩,⟨(R Z1786 u39 39),(R Z5533 u102 102),(R Z1786 u39 39),(R Z1786 u39 39)⟩,⟨(R u113 Z2708 113),Z6839,(R u113 Z2708 113),(R u113 Z2708 113)⟩⟩,⟨⟨Z267,Z4206,Z267,Z267⟩,⟨(R u88 Z1182 88),Z5042,(R u88 Z1182 88),(R u88 Z1182 88)⟩,⟨(R u103 Z2021 103),(R (R Z5732 u42 42) u106 106),(R u103 Z2021 103),(R u103 Z2021 103)⟩,⟨Z2999,(R Z7011 u104 104),Z2999,Z2999⟩⟩,⟨⟨Z516,Z4516,Z516,Z516⟩,⟨Z1386,(R (R Z5201 u42 42) u106 106),Z1386,Z1386⟩,⟨(R u45 Z2299 45),(R (R Z6234 u16 16) u80 80),(R u45 Z2299 45),(R u45 Z2299 45)⟩,⟨Z3392,(R (R Z7376 u64 64) u104 104),Z3392,Z3392⟩⟩,⟨⟨(R Z695 u16 16),(R Z4766 u72 72),(R Z695 u16 16),(R Z695 u16 16)⟩,⟨(R u29 Z1508 29),(R Z5364 u102 102),(R u29 Z1508 29),(R u29 Z1508 29)⟩,⟨(R u113 Z2511 113),Z6564,(R u113 Z2511 113),(R u113 Z2511 113)⟩,⟨Z3632,(R (R (R Z7473 u16 16) u64 64) u80 80),Z3632,Z3632⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),(R (R Z4014 u72 72) u102 102),(R Z7746 u104 104),(R u65 Z117 65)⟩,⟨Z1030,Z4941,Z1030,Z1030⟩,⟨Z1822,(R (R Z5570 u42 42) u106 106),Z1822,Z1822⟩,⟨(R u120 Z2771 120),(R Z6861 u104 104),(R u120 Z2771 120),(R u120 Z2771 120)⟩⟩,⟨⟨(R u103 Z341 103),Z4246,(R u103 Z341 103),(R u103 Z341 103)⟩,⟨(R u120 (R u88 Z1245 88) 120),Z5083,(R u120 (R u88 Z1245 88) 120),(R u120 (R u88 Z1245 88) 120)⟩,⟨(R Z2133 u106 106),(R (R Z5838 u42 42) u106 106),(R Z2133 u106 106),(R Z2133 u106 106)⟩,⟨(R u60 Z3066 60),(R (R Z7075 u16 16) u80 80),(R u60 Z3066 60),(R u60 Z3066 60)⟩⟩,⟨⟨Z550,Z4568,Z550,Z550⟩,⟨Z1411,Z5237,Z1411,Z1411⟩,⟨(R u109 Z2328 109),(R (R (R Z6318 u16 16) u80 80) u104 104),(R u109 Z2328 109),(R u109 Z2328 109)⟩,⟨Z3454,(R (R (R Z7412 u16 16) u28 28) u80 80),Z3454,Z3454⟩⟩,⟨⟨(R Z772 u80 80),(R (R (R Z4792 u42 42) u72 72) u106 106),(R Z772 u80 80),(R Z772 u80 80)⟩,⟨(R u63 (R u29 Z1557 29) 63),Z5420,(R u63 (R u29 Z1557 29) 63),(R u63 (R u29 Z1557 29) 63)⟩,⟨(R u49 Z2528 49),Z6664,(R u49 Z2528 49),(R u49 Z2528 49)⟩,⟨Z3691,Z7494,Z3691,Z3691⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3773,(R Z7581 u28 28),(R u65 Z24 65)⟩,⟨Z926,(R (R (R Z4831 u42 42) u72 72) u106 106),Z926,Z926⟩,⟨(R (R (R (R Z1632 u16 16) u24 24) u28 28) u64 64),(R (R Z5457 u42 42) u106 106),(R (R (R (R Z1632 u16 16) u24 24) u28 28) u64 64),(R (R (R (R Z1632 u16 16) u24 24) u28 28) u64 64)⟩,⟨(R u49 Z2587 49),Z6770,(R u49 Z2587 49),(R u49 Z2587 49)⟩⟩,⟨⟨Z175,Z4097,(R Z7797 u104 104),Z175⟩,⟨(R Z1117 u24 24),Z4977,(R Z1117 u24 24),(R Z1117 u24 24)⟩,⟨Z1848,(R (R Z5632 u42 42) u106 106),Z1848,Z1848⟩,⟨(R u120 (R u88 Z2879 88) 120),(R (R Z6936 u16 16) u80 80),(R u120 (R u88 Z2879 88) 120),(R u120 (R u88 Z2879 88) 120)⟩⟩,⟨⟨(R u65 Z441 65),Z4326,(R u65 Z441 65),(R u65 Z441 65)⟩,⟨Z1336,Z5122,Z1336,Z1336⟩,⟨Z2236,Z6016,Z2236,Z2236⟩,⟨Z3209,(R (R Z7198 u16 16) u80 80),Z3209,Z3209⟩⟩,⟨⟨(R (R Z588 u16 16) u28 28),(R (R Z4656 u42 42) u106 106),(R (R Z588 u16 16) u28 28),(R (R Z588 u16 16) u28 28)⟩,⟨(R u29 Z1470 29),Z5275,(R u29 Z1470 29),(R u29 Z1470 29)⟩,⟨(R u109 (R u103 Z2410 103) 109),Z6368,(R u109 (R u103 Z2410 103) 109),(R u109 (R u103 Z2410 103) 109)⟩,⟨Z3527,(R (R Z7444 u16 16) u80 80),Z3527,Z3527⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3854,(R (R Z7697 u28 28) u104 104),(R u1 Z42 1)⟩,⟨Z967,(R Z4862 u72 72),Z967,Z967⟩,⟨Z1712,Z5510,Z1712,Z1712⟩,⟨(R u60 Z2637 60),Z6799,(R u60 Z2637 60),(R u60 Z2637 60)⟩⟩,⟨⟨(R u65 Z227 65),(R (R Z4164 u42 42) u106 106),(R u65 Z227 65),(R u65 Z227 65)⟩,⟨Z1161,Z5010,Z1161,Z1161⟩,⟨(R u109 (R u103 Z1912 103) 109),(R Z5678 u102 102),(R u109 (R u103 Z1912 103) 109),(R u109 (R u103 Z1912 103) 109)⟩,⟨Z2953,Z6961,Z2953,Z2953⟩⟩,⟨⟨Z496,(R (R Z4442 u42 42) u106 106),Z496,Z496⟩,⟨Z1358,Z5155,Z1358,Z1358⟩,⟨(R Z2264 u42 42),Z6096,(R Z2264 u42 42),(R Z2264 u42 42)⟩,⟨Z3323,(R (R (R Z7296 u16 16) u28 28) u80 80),Z3323,Z3323⟩⟩,⟨⟨Z615,(R Z4749 u72 72),Z615,Z615⟩,⟨(R u93 Z1495 93),Z5341,(R u93 Z1495 93),(R u93 Z1495 93)⟩,⟨(R Z2484 u80 80),(R Z6510 u28 28),(R Z2484 u80 80),(R Z2484 u80 80)⟩,⟨Z3591,(R (R (R Z7461 u16 16) u80 80) u104 104),Z3591,Z3591⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3883,(R Z7727 u28 28),(R u1 Z89 1)⟩,⟨(R (R Z1015 u24 24) u28 28),(R (R Z4914 u42 42) u106 106),(R (R Z1015 u24 24) u28 28),(R (R Z1015 u24 24) u28 28)⟩,⟨(R Z1791 u39 39),Z5540,(R Z1791 u39 39),(R Z1791 u39 39)⟩,⟨Z2742,Z6843,Z2742,Z2742⟩⟩,⟨⟨(R (R Z295 u72 72) u102 102),(R Z4218 u102 102),(R (R Z295 u72 72) u102 102),(R (R Z295 u72 72) u102 102)⟩,⟨Z1192,Z5058,Z1192,Z1192⟩,⟨(R (R u103 Z2026 103) u104 104),Z5745,(R (R u103 Z2026 103) u104 104),(R (R u103 Z2026 103) u104 104)⟩,⟨(R u60 Z3009 60),(R Z7021 u64 64),(R u60 Z3009 60),(R u60 Z3009 60)⟩⟩,⟨⟨Z531,(R (R Z4526 u42 42) u106 106),Z531,Z531⟩,⟨Z1391,Z5211,Z1391,Z1391⟩,⟨(R u109 Z2313 109),(R (R Z6296 u16 16) u80 80),(R u109 Z2313 109),(R u109 Z2313 109)⟩,⟨Z3397,(R (R Z7398 u16 16) u80 80),Z3397,Z3397⟩⟩,⟨⟨(R Z718 u80 80),(R Z4771 u72 72),(R Z718 u80 80),(R Z718 u80 80)⟩,⟨(R u93 Z1529 93),(R Z5373 u102 102),(R u93 Z1529 93),(R u93 Z1529 93)⟩,⟨(R u113 Z2515 113),Z6588,(R u113 Z2515 113),(R u113 Z2515 113)⟩,⟨Z3641,(R (R Z7480 u16 16) u80 80),Z3641,Z3641⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),(R (R (R Z4024 u42 42) u72 72) u106 106),(R Z7753 u64 64),(R u65 Z127 65)⟩,⟨(R u88 Z1034 88),Z4950,(R u88 Z1034 88),(R u88 Z1034 88)⟩,⟨Z1826,(R (R Z5591 u42 42) u106 106),Z1826,Z1826⟩,⟨(R Z2785 u102 102),Z6867,(R Z2785 u102 102),(R Z2785 u102 102)⟩⟩,⟨⟨(R u103 Z345 103),Z4258,(R u103 Z345 103),(R u103 Z345 103)⟩,⟨(R u29 Z1266 29),(R Z5093 u102 102),(R u29 Z1266 29),(R u29 Z1266 29)⟩,⟨Z2199,Z5874,Z2199,Z2199⟩,⟨(R (R u60 (R Z3078 u28 28) 60) u64 64),(R (R Z7080 u16 16) u80 80),(R (R u60 (R Z3078 u28 28) 60) u64 64),(R (R u60 (R Z3078 u28 28) 60) u64 64)⟩⟩,⟨⟨Z556,(R (R (R Z4594 u42 42) u102 102) u106 106),Z556,Z556⟩,⟨Z1442,Z5247,Z1442,Z1442⟩,⟨(R u45 Z2333 45),(R (R Z6326 u16 16) u80 80),(R u45 Z2333 45),(R u45 Z2333 45)⟩,⟨Z3460,(R (R Z7417 u16 16) u80 80),Z3460,Z3460⟩⟩,⟨⟨(R u49 (R u1 Z840 1) 49),(R Z4800 u72 72),(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨(R u29 Z1567 29),Z5426,(R u29 Z1567 29),(R u29 Z1567 29)⟩,⟨(R u49 Z2532 49),Z6704,(R u49 Z2532 49),(R u49 Z2532 49)⟩,⟨Z3726,(R Z7515 u28 28),Z3726,Z3726⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3799,Z7592,(R u65 Z28 65)⟩,⟨Z931,(R Z4839 u72 72),Z931,Z931⟩,⟨Z1645,(R Z5464 u102 102),Z1645,Z1645⟩,⟨(R u49 Z2591 49),(R (R (R Z6782 u16 16) u28 28) u80 80),(R u49 Z2591 49),(R u49 Z2591 49)⟩⟩,⟨⟨Z183,Z4126,(R Z7805 u104 104),Z183⟩,⟨(R u88 Z1122 88),Z4986,(R u88 Z1122 88),(R u88 Z1122 88)⟩,⟨Z1858,Z5645,Z1858,Z1858⟩,⟨Z2893,(R (R Z6940 u16 16) u80 80),Z2893,Z2893⟩⟩,⟨⟨Z459,(R (R Z4343 u42 42) u106 106),Z459,Z459⟩,⟨Z1344,(R (R Z5131 u42 42) u106 106),Z1344,Z1344⟩,⟨Z2240,Z6032,Z2240,Z2240⟩,⟨(R (R u63 (R Z3234 u61 61) 63) u64 64),Z7205,(R (R u63 (R Z3234 u61 61) 63) u64 64),(R (R u63 (R Z3234 u61 61) 63) u64 64)⟩⟩,⟨⟨Z594,Z4686,Z594,Z594⟩,⟨(R u29 Z1475 29),(R Z5283 u102 102),(R u29 Z1475 29),(R u29 Z1475 29)⟩,⟨(R u109 (R u103 Z2423 103) 109),Z6396,(R u109 (R u103 Z2423 103) 109),(R u109 (R u103 Z2423 103) 109)⟩,⟨Z3533,(R (R Z7448 u16 16) u80 80),Z3533,Z3533⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3866,(R (R Z7706 u28 28) u104 104),(R u65 Z62 65)⟩,⟨Z984,(R (R Z4871 u72 72) u102 102),Z984,Z984⟩,⟨(R Z1737 u42 42),Z5515,(R Z1737 u42 42),(R Z1737 u42 42)⟩,⟨(R u120 Z2660 120),Z6811,(R u120 Z2660 120),(R u120 Z2660 120)⟩⟩,⟨⟨Z247,Z4171,Z247,Z247⟩,⟨(R Z1170 u24 24),Z5019,(R Z1170 u24 24),(R Z1170 u24 24)⟩,⟨Z1941,Z5700,Z1941,Z1941⟩,⟨Z2979,(R (R Z6984 u28 28) u104 104),Z2979,Z2979⟩⟩,⟨⟨Z506,(R Z4478 u102 102),Z506,Z506⟩,⟨Z1375,(R (R Z5172 u42 42) u106 106),Z1375,Z1375⟩,⟨Z2286,Z6132,Z2286,Z2286⟩,⟨Z3337,(R (R Z7302 u16 16) u80 80),Z3337,Z3337⟩⟩,⟨⟨(R u45 (R u29 Z634 29) 45),(R Z4754 u72 72),(R u45 (R u29 Z634 29) 45),(R u45 (R u29 Z634 29) 45)⟩,⟨Z1500,Z5346,Z1500,Z1500⟩,⟨(R u49 Z2490 49),(R (R Z6532 u28 28) u64 64),(R u49 Z2490 49),(R u49 Z2490 49)⟩,⟨Z3613,(R (R (R Z7465 u16 16) u80 80) u104 104),Z3613,Z3613⟩⟩⟩,⟨⟨⟨(R u1 Z99 1),(R Z3976 u72 72),(R Z7733 u104 104),(R u1 Z99 1)⟩,⟨(R u88 Z1021 88),Z4922,(R u88 Z1021 88),(R u88 Z1021 88)⟩,⟨Z1800,Z5546,Z1800,Z1800⟩,⟨Z2754,Z6849,Z2754,Z2754⟩⟩,⟨⟨(R (R Z299 u72 72) u102 102),(R (R Z4226 u42 42) u106 106),(R (R Z299 u72 72) u102 102),(R (R Z299 u72 72) u102 102)⟩,⟨(R u88 Z1229 88),Z5067,(R u88 Z1229 88),(R u88 Z1229 88)⟩,⟨Z2041,(R (R Z5769 u42 42) u106 106),Z2041,Z2041⟩,⟨(R (R Z3046 u124 124) u127 127),(R (R Z7053 u16 16) u80 80),(R (R Z3046 u124 124) u127 127),(R (R Z3046 u124 124) u127 127)⟩⟩,⟨⟨Z541,Z4534,Z541,Z541⟩,⟨Z1395,Z5217,Z1395,Z1395⟩,⟨(R u109 Z2317 109),(R (R (R Z6306 u16 16) u28 28) u80 80),(R u109 Z2317 109),(R u109 Z2317 109)⟩,⟨Z3422,(R (R (R Z7403 u16 16) u80 80) u104 104),Z3422,Z3422⟩⟩,⟨⟨Z722,(R (R Z4775 u72 72) u102 102),Z722,Z722⟩,⟨(R u93 Z1533 93),(R (R (R Z5383 u42 42) u102 102) u106 106),(R u93 Z1533 93),(R u93 Z1533 93)⟩,⟨(R u113 Z2519 113),(R Z6620 u104 104),(R u113 Z2519 113),(R u113 Z2519 113)⟩,⟨Z3647,(R (R Z7484 u16 16) u80 80),Z3647,Z3647⟩⟩⟩,⟨⟨⟨Z141,Z4055,(R Z7769 u104 104),Z141⟩,⟨(R u29 Z1044 29),Z4955,(R u29 Z1044 29),(R u29 Z1044 29)⟩,⟨Z1830,(R (R Z5601 u42 42) u106 106),Z1830,Z1830⟩,⟨(R (R Z2810 u39 39) u56 56),Z6872,(R (R Z2810 u39 39) u56 56),(R (R Z2810 u39 39) u56 56)⟩⟩,⟨⟨Z357,Z4274,Z357,Z357⟩,⟨(R u93 Z1287 93),Z5100,(R u93 Z1287 93),(R u93 Z1287 93)⟩,⟨Z2215,(R (R Z5970 u16 16) u80 80),Z2215,Z2215⟩,⟨Z3158,(R (R Z7120 u28 28) u104 104),Z3158,Z3158⟩⟩,⟨⟨Z560,(R Z4598 u102 102),Z560,Z560⟩,⟨Z1450,Z5252,Z1450,Z1450⟩,⟨(R u109 Z2358 109),(R (R Z6334 u16 16) u80 80),(R u109 Z2358 109),(R u109 Z2358 109)⟩,⟨Z3465,(R (R Z7421 u16 16) u80 80),Z3465,Z3465⟩⟩,⟨⟨(R u113 (R u65 Z866 65) 113),(R (R Z4804 u72 72) u102 102),(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨(R u93 Z1581 93),(R Z5434 u102 102),(R u93 Z1581 93),(R u93 Z1581 93)⟩,⟨(R u113 Z2552 113),(R Z6720 u28 28),(R u113 Z2552 113),(R u113 Z2552 113)⟩,⟨Z3741,Z7524,Z3741,Z3741⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z11 1),Z3761,Z7536,(R u1 Z11 1)⟩,⟨Z894,(R Z4815 u72 72),Z894,Z894⟩,⟨(R Z1604 u127 127),Z5443,(R Z1604 u127 127),(R Z1604 u127 127)⟩,⟨(R u113 Z2557 113),(R (R Z6733 u16 16) u80 80),(R u113 Z2557 113),(R u113 Z2557 113)⟩⟩,⟨⟨Z160,Z4070,Z7776,Z160⟩,⟨(R u93 Z1083 93),Z4964,(R u93 Z1083 93),(R u93 Z1083 93)⟩,⟨Z1835,(R (R Z5610 u42 42) u106 106),Z1835,Z1835⟩,⟨(R u120 Z2867 120),(R (R Z6902 u16 16) u80 80),(R u120 Z2867 120),(R u120 Z2867 120)⟩⟩,⟨⟨(R (R Z378 u16 16) u24 24),(R (R Z4288 u42 42) u106 106),(R (R Z378 u16 16) u24 24),(R (R Z378 u16 16) u24 24)⟩,⟨Z1315,Z5110,Z1315,Z1315⟩,⟨Z2224,(R Z5988 u28 28),Z2224,Z2224⟩,⟨Z3196,(R (R (R Z7191 u16 16) u28 28) u80 80),Z3196,Z3196⟩⟩,⟨⟨Z565,(R Z4615 u102 102),Z565,Z565⟩,⟨(R Z1461 u124 124),Z5262,(R Z1461 u124 124),(R Z1461 u124 124)⟩,⟨(R u45 Z2383 45),(R (R Z6344 u16 16) u80 80),(R u45 Z2383 45),(R u45 Z2383 45)⟩,⟨Z3495,(R (R (R Z7437 u16 16) u28 28) u80 80),Z3495,Z3495⟩⟩⟩,⟨⟨⟨Z35,Z3816,(R Z7632 u64 64),Z35⟩,⟨Z941,(R Z4849 u72 72),Z941,Z941⟩,⟨(R u49 (R u1 Z1675 1) 49),(R Z5475 u102 102),(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u113 Z2613 113),(R (R Z6787 u16 16) u80 80),(R u113 Z2613 113),(R u113 Z2613 113)⟩⟩,⟨⟨Z191,Z4142,(R Z7831 u64 64),Z191⟩,⟨(R u88 Z1133 88),Z4996,(R u88 Z1133 88),(R u88 Z1133 88)⟩,⟨(R Z1866 u104 104),Z5661,(R Z1866 u104 104),(R Z1866 u104 104)⟩,⟨(R u113 Z2928 113),(R (R (R Z6945 u16 16) u64 64) u80 80),(R u113 Z2928 113),(R u113 Z2928 113)⟩⟩,⟨⟨(R Z482 u42 42),(R Z4385 u102 102),(R Z482 u42 42),(R Z482 u42 42)⟩,⟨Z1349,(R (R Z5141 u42 42) u106 106),Z1349,Z1349⟩,⟨(R u60 Z2250 60),(R (R Z6044 u16 16) u80 80),(R u60 Z2250 60),(R u60 Z2250 60)⟩,⟨Z3306,(R Z7245 u28 28),Z3306,Z3306⟩⟩,⟨⟨Z605,(R Z4737 u72 72),Z605,Z605⟩,⟨(R u93 Z1486 93),Z5301,(R u93 Z1486 93),(R u93 Z1486 93)⟩,⟨(R (R Z2459 u16 16) u64 64),Z6432,(R (R Z2459 u16 16) u64 64),(R (R Z2459 u16 16) u64 64)⟩,⟨Z3563,(R (R Z7454 u16 16) u80 80),Z3563,Z3563⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3876,(R Z7714 u28 28),(R u65 Z67 65)⟩,⟨Z992,(R Z4896 u72 72),Z992,Z992⟩,⟨(R Z1762 u106 106),Z5526,(R Z1762 u106 106),(R Z1762 u106 106)⟩,⟨Z2681,(R Z6832 u28 28),Z2681,Z2681⟩⟩,⟨⟨Z261,Z4194,Z261,Z261⟩,⟨(R u88 Z1179 88),(R (R Z5036 u42 42) u106 106),(R u88 Z1179 88),(R u88 Z1179 88)⟩,⟨Z1950,(R Z5719 u102 102),Z1950,Z1950⟩,⟨(R (R Z2996 u106 106) u124 124),Z6995,(R (R Z2996 u106 106) u124 124),(R (R Z2996 u106 106) u124 124)⟩⟩,⟨⟨(R Z511 u106 106),Z4494,(R Z511 u106 106),(R Z511 u106 106)⟩,⟨(R Z1383 u28 28),Z5193,(R Z1383 u28 28),(R Z1383 u28 28)⟩,⟨(R (R Z2294 u106 106) u124 124),(R (R Z6174 u16 16) u80 80),(R (R Z2294 u106 106) u124 124),(R (R Z2294 u106 106) u124 124)⟩,⟨Z3359,Z7353,Z3359,Z3359⟩⟩,⟨⟨Z671,(R (R Z4759 u72 72) u102 102),Z671,Z671⟩,⟨(R u29 Z1505 29),(R Z5354 u102 102),(R u29 Z1505 29),(R u29 Z1505 29)⟩,⟨(R u113 Z2508 113),Z6552,(R u113 Z2508 113),(R u113 Z2508 113)⟩,⟨Z3618,(R (R Z7470 u16 16) u80 80),Z3618,Z3618⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),(R Z3992 u72 72),(R Z7741 u104 104),(R u1 Z104 1)⟩,⟨(R u88 Z1027 88),Z4931,(R u88 Z1027 88),(R u88 Z1027 88)⟩,⟨Z1819,(R Z5557 u102 102),Z1819,Z1819⟩,⟨(R Z2760 u56 56),(R Z6856 u104 104),(R Z2760 u56 56),(R Z2760 u56 56)⟩⟩,⟨⟨Z314,Z4232,Z314,Z314⟩,⟨(R u88 Z1238 88),Z5078,(R u88 Z1238 88),(R u88 Z1238 88)⟩,⟨(R (R Z2053 u39 39) u56 56),(R Z5802 u102 102),(R (R Z2053 u39 39) u56 56),(R (R Z2053 u39 39) u56 56)⟩,⟨(R u60 Z3054 60),(R (R Z7072 u16 16) u80 80),(R u60 Z3054 60),(R u60 Z3054 60)⟩⟩,⟨⟨Z546,(R (R Z4562 u42 42) u106 106),Z546,Z546⟩,⟨Z1408,Z5229,Z1408,Z1408⟩,⟨(R u109 Z2322 109),(R (R Z6313 u16 16) u80 80),(R u109 Z2322 109),(R u109 Z2322 109)⟩,⟨Z3437,(R (R Z7408 u16 16) u80 80),Z3437,Z3437⟩⟩,⟨⟨(R Z748 u16 16),(R Z4788 u72 72),(R Z748 u16 16),(R Z748 u16 16)⟩,⟨(R u29 Z1554 29),(R (R Z5401 u42 42) u106 106),(R u29 Z1554 29),(R u29 Z1554 29)⟩,⟨(R u49 Z2525 49),Z6648,(R u49 Z2525 49),(R u49 Z2525 49)⟩,⟨Z3675,(R Z7490 u28 28),Z3675,Z3675⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3765,(R Z7556 u64 64),(R u65 Z21 65)⟩,⟨Z908,(R Z4821 u72 72),Z908,Z908⟩,⟨(R (R (R Z1629 u16 16) u28 28) u64 64),Z5448,(R (R (R Z1629 u16 16) u28 28) u64 64),(R (R (R Z1629 u16 16) u28 28) u64 64)⟩,⟨(R u49 Z2578 49),(R (R Z6764 u16 16) u80 80),(R u49 Z2578 49),(R u49 Z2578 49)⟩⟩,⟨⟨Z165,(R (R Z4094 u42 42) u106 106),(R Z7786 u64 64),Z165⟩,⟨Z1101,(R (R Z4972 u42 42) u106 106),Z1101,Z1101⟩,⟨Z1840,(R Z5619 u102 102),Z1840,Z1840⟩,⟨(R u120 (R u88 Z2873 88) 120),(R (R Z6932 u16 16) u80 80),(R u120 (R u88 Z2873 88) 120),(R u120 (R u88 Z2873 88) 120)⟩⟩,⟨⟨(R u1 Z420 1),Z4314,(R u1 Z420 1),(R u1 Z420 1)⟩,⟨(R Z1329 u28 28),(R Z5118 u102 102),(R Z1329 u28 28),(R Z1329 u28 28)⟩,⟨Z2232,Z6004,Z2232,Z2232⟩,⟨Z3206,(R (R Z7195 u16 16) u80 80),Z3206,Z3206⟩⟩,⟨⟨Z580,(R (R Z4652 u42 42) u106 106),Z580,Z580⟩,⟨(R Z1465 u124 124),(R (R Z5270 u42 42) u106 106),(R Z1465 u124 124),(R Z1465 u124 124)⟩,⟨(R u45 Z2395 45),Z6352,(R u45 Z2395 45),(R u45 Z2395 45)⟩,⟨Z3505,(R (R (R Z7441 u16 16) u28 28) u80 80),Z3505,Z3505⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3823,(R Z7691 u28 28),(R u1 Z39 1)⟩,⟨Z959,(R Z4857 u72 72),Z959,Z959⟩,⟨(R u113 (R u65 Z1701 65) 113),(R (R Z5492 u42 42) u106 106),(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u113 Z2617 113),(R (R Z6791 u16 16) u80 80),(R u113 Z2617 113),(R u113 Z2617 113)⟩⟩,⟨⟨(R u1 Z195 1),(R Z4156 u102 102),(R u1 Z195 1),(R u1 Z195 1)⟩,⟨Z1140,(R Z5003 u102 102),Z1140,Z1140⟩,⟨(R Z1870 u104 104),(R (R (R Z5673 u42 42) u102 102) u106 106),(R Z1870 u104 104),(R Z1870 u104 104)⟩,⟨Z2946,Z6952,Z2946,Z2946⟩⟩,⟨⟨Z486,Z4422,Z486,Z486⟩,⟨Z1355,(R Z5148 u102 102),Z1355,Z1355⟩,⟨Z2260,Z6068,Z2260,Z2260⟩,⟨Z3318,(R Z7291 u64 64),Z3318,Z3318⟩⟩,⟨⟨(R Z612 u80 80),(R (R Z4742 u72 72) u102 102),(R Z612 u80 80),(R Z612 u80 80)⟩,⟨(R u93 Z1490 93),Z5322,(R u93 Z1490 93),(R u93 Z1490 93)⟩,⟨Z2473,(R Z6448 u64 64),Z2473,Z2473⟩,⟨Z3574,(R (R Z7458 u16 16) u80 80),Z3574,Z3574⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3880,(R Z7721 u28 28),(R u65 Z71 65)⟩,⟨(R (R Z1010 u24 24) u28 28),Z4910,(R (R Z1010 u24 24) u28 28),(R (R Z1010 u24 24) u28 28)⟩,⟨(R Z1787 u39 39),(R (R Z5535 u42 42) u106 106),(R Z1787 u39 39),(R Z1787 u39 39)⟩,⟨(R u113 Z2714 113),(R Z6840 u104 104),(R u113 Z2714 113),(R u113 Z2714 113)⟩⟩,⟨⟨Z281,Z4214,Z281,Z281⟩,⟨(R u88 Z1184 88),Z5045,(R u88 Z1184 88),(R u88 Z1184 88)⟩,⟨(R u103 Z2022 103),(R (R Z5733 u42 42) u106 106),(R u103 Z2022 103),(R u103 Z2022 103)⟩,⟨(R u63 (R u60 Z3004 60) 63),(R Z7013 u104 104),(R u63 (R u60 Z3004 60) 63),(R u63 (R u60 Z3004 60) 63)⟩⟩,⟨⟨Z518,(R Z4517 u102 102),Z518,Z518⟩,⟨Z1388,Z5203,Z1388,Z1388⟩,⟨(R u45 Z2303 45),(R (R Z6236 u16 16) u80 80),(R u45 Z2303 45),(R u45 Z2303 45)⟩,⟨Z3393,Z7383,Z3393,Z3393⟩⟩,⟨⟨Z696,(R Z4768 u72 72),Z696,Z696⟩,⟨(R u29 Z1509 29),(R (R Z5366 u42 42) u106 106),(R u29 Z1509 29),(R u29 Z1509 29)⟩,⟨(R u113 Z2512 113),(R Z6568 u64 64),(R u113 Z2512 113),(R u113 Z2512 113)⟩,⟨Z3633,(R (R Z7476 u16 16) u80 80),Z3633,Z3633⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),(R (R Z4016 u72 72) u102 102),(R (R Z7747 u64 64) u104 104),(R u65 Z118 65)⟩,⟨Z1031,Z4942,Z1031,Z1031⟩,⟨Z1823,Z5572,Z1823,Z1823⟩,⟨(R u120 Z2773 120),(R (R Z6862 u64 64) u104 104),(R u120 Z2773 120),(R u120 Z2773 120)⟩⟩,⟨⟨(R u103 Z342 103),Z4247,(R u103 Z342 103),(R u103 Z342 103)⟩,⟨(R u88 (R Z1248 u72 72) 88),Z5088,(R u88 (R Z1248 u72 72) 88),(R u88 (R Z1248 u72 72) 88)⟩,⟨Z2189,(R (R Z5841 u42 42) u106 106),Z2189,Z2189⟩,⟨(R (R u60 (R Z3074 u28 28) 60) u64 64),(R (R Z7076 u16 16) u80 80),(R (R u60 (R Z3074 u28 28) 60) u64 64),(R (R u60 (R Z3074 u28 28) 60) u64 64)⟩⟩,⟨⟨Z551,Z4582,Z551,Z551⟩,⟨Z1412,(R (R Z5240 u42 42) u106 106),Z1412,Z1412⟩,⟨Z2329,(R (R (R Z6320 u16 16) u80 80) u104 104),Z2329,Z2329⟩,⟨Z3455,(R (R Z7414 u16 16) u80 80),Z3455,Z3455⟩⟩,⟨⟨(R Z773 u80 80),(R Z4794 u72 72),(R Z773 u80 80),(R Z773 u80 80)⟩,⟨(R u29 Z1564 29),(R Z5422 u102 102),(R u29 Z1564 29),(R u29 Z1564 29)⟩,⟨(R u49 Z2529 49),Z6668,(R u49 Z2529 49),(R u49 Z2529 49)⟩,⟨Z3694,Z7495,Z3694,Z3694⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3793,(R Z7582 u28 28),(R u65 Z25 65)⟩,⟨Z927,(R Z4833 u72 72),Z927,Z927⟩,⟨(R u88 Z1637 88),Z5458,(R u88 Z1637 88),(R u88 Z1637 88)⟩,⟨(R u49 Z2588 49),(R Z6771 u104 104),(R u49 Z2588 49),(R u49 Z2588 49)⟩⟩,⟨⟨Z176,Z4099,(R Z7798 u104 104),Z176⟩,⟨(R Z1119 u24 24),Z4980,(R Z1119 u24 24),(R Z1119 u24 24)⟩,⟨Z1852,(R (R Z5633 u42 42) u106 106),Z1852,Z1852⟩,⟨(R u120 (R u88 Z2881 88) 120),(R (R Z6937 u16 16) u80 80),(R u120 (R u88 Z2881 88) 120),(R u120 (R u88 Z2881 88) 120)⟩⟩,⟨⟨(R u65 Z446 65),(R Z4334 u102 102),(R u65 Z446 65),(R u65 Z446 65)⟩,⟨Z1337,Z5125,Z1337,Z1337⟩,⟨Z2237,Z6020,Z2237,Z2237⟩,⟨(R u63 Z3229 63),(R (R Z7199 u16 16) u80 80),(R u63 Z3229 63),(R u63 Z3229 63)⟩⟩,⟨⟨(R (R Z590 u16 16) u28 28),(R (R Z4666 u42 42) u106 106),(R (R Z590 u16 16) u28 28),(R (R Z590 u16 16) u28 28)⟩,⟨(R u29 Z1471 29),(R (R (R Z5278 u42 42) u102 102) u106 106),(R u29 Z1471 29),(R u29 Z1471 29)⟩,⟨(R u109 Z2412 109),Z6380,(R u109 Z2412 109),(R u109 Z2412 109)⟩,⟨Z3528,(R (R (R Z7445 u16 16) u80 80) u104 104),Z3528,Z3528⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3860,(R Z7698 u28 28),(R u1 Z43 1)⟩,⟨Z979,(R Z4863 u72 72),Z979,Z979⟩,⟨(R Z1733 u42 42),Z5511,(R Z1733 u42 42),(R Z1733 u42 42)⟩,⟨(R u60 Z2643 60),(R Z6805 u64 64),(R u60 Z2643 60),(R u60 Z2643 60)⟩⟩,⟨⟨(R u65 Z232 65),Z4165,(R u65 Z232 65),(R u65 Z232 65)⟩,⟨Z1164,(R Z5012 u102 102),Z1164,Z1164⟩,⟨Z1936,(R (R Z5688 u42 42) u106 106),Z1936,Z1936⟩,⟨(R u60 Z2959 60),(R Z6963 u104 104),(R u60 Z2959 60),(R u60 Z2959 60)⟩⟩,⟨⟨Z497,(R (R Z4443 u42 42) u106 106),Z497,Z497⟩,⟨Z1359,(R (R (R Z5158 u42 42) u102 102) u106 106),Z1359,Z1359⟩,⟨Z2273,(R (R Z6110 u16 16) u80 80),Z2273,Z2273⟩,⟨Z3327,(R (R Z7298 u16 16) u80 80),Z3327,Z3327⟩⟩,⟨⟨(R Z616 u80 80),(R Z4751 u72 72),(R Z616 u80 80),(R Z616 u80 80)⟩,⟨(R u93 Z1497 93),Z5342,(R u93 Z1497 93),(R u93 Z1497 93)⟩,⟨(R (R Z2485 u80 80) u104 104),(R Z6512 u28 28),(R (R Z2485 u80 80) u104 104),(R (R Z2485 u80 80) u104 104)⟩,⟨Z3593,(R (R (R Z7462 u16 16) u80 80) u104 104),Z3593,Z3593⟩⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3884,(R Z7730 u28 28),(R u1 Z90 1)⟩,⟨(R u88 Z1016 88),Z4915,(R u88 Z1016 88),(R u88 Z1016 88)⟩,⟨(R u103 Z1796 103),(R Z5542 u102 102),(R u103 Z1796 103),(R u103 Z1796 103)⟩,⟨Z2743,Z6846,Z2743,Z2743⟩⟩,⟨⟨(R (R Z296 u72 72) u102 102),(R Z4219 u102 102),(R (R Z296 u72 72) u102 102),(R (R Z296 u72 72) u102 102)⟩,⟨Z1193,Z5062,Z1193,Z1193⟩,⟨(R (R u103 Z2027 103) u104 104),(R (R (R Z5754 u42 42) u102 102) u106 106),(R (R u103 Z2027 103) u104 104),(R (R u103 Z2027 103) u104 104)⟩,⟨(R u63 Z3012 63),Z7022,(R u63 Z3012 63),(R u63 Z3012 63)⟩⟩,⟨⟨Z534,(R (R Z4527 u42 42) u106 106),Z534,Z534⟩,⟨Z1392,(R Z5213 u102 102),Z1392,Z1392⟩,⟨(R u109 Z2314 109),(R (R Z6298 u16 16) u80 80),(R u109 Z2314 109),(R u109 Z2314 109)⟩,⟨Z3399,(R (R (R Z7400 u16 16) u28 28) u80 80),Z3399,Z3399⟩⟩,⟨⟨(R Z719 u80 80),(R Z4772 u72 72),(R Z719 u80 80),(R Z719 u80 80)⟩,⟨(R u93 Z1530 93),(R (R Z5375 u42 42) u106 106),(R u93 Z1530 93),(R u93 Z1530 93)⟩,⟨(R u113 Z2516 113),(R Z6604 u104 104),(R u113 Z2516 113),(R u113 Z2516 113)⟩,⟨Z3642,(R (R Z7481 u16 16) u80 80),Z3642,Z3642⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),(R Z4028 u72 72),Z7754,(R u65 Z128 65)⟩,⟨Z1035,Z4952,Z1035,Z1035⟩,⟨Z1827,Z5593,Z1827,Z1827⟩,⟨Z2787,(R Z6868 u64 64),Z2787,Z2787⟩⟩,⟨⟨(R u103 Z346 103),Z4262,(R u103 Z346 103),(R u103 Z346 103)⟩,⟨(R u29 Z1267 29),(R (R Z5095 u42 42) u106 106),(R u29 Z1267 29),(R u29 Z1267 29)⟩,⟨Z2209,Z5956,Z2209,Z2209⟩,⟨(R u109 (R u93 Z3141 93) 109),(R (R (R Z7081 u16 16) u64 64) u80 80),(R u109 (R u93 Z3141 93) 109),(R u109 (R u93 Z3141 93) 109)⟩⟩,⟨⟨Z557,(R (R (R Z4595 u42 42) u102 102) u106 106),Z557,Z557⟩,⟨Z1444,Z5248,Z1444,Z1444⟩,⟨(R u45 Z2337 45),(R (R Z6328 u16 16) u80 80),(R u45 Z2337 45),(R u45 Z2337 45)⟩,⟨Z3462,(R (R Z7418 u16 16) u80 80),Z3462,Z3462⟩⟩,⟨⟨(R u49 (R u1 Z846 1) 49),(R Z4801 u72 72),(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨(R u63 (R u29 Z1568 29) 63),Z5429,(R u63 (R u29 Z1568 29) 63),(R u63 (R u29 Z1568 29) 63)⟩,⟨(R u113 Z2549 113),(R Z6708 u64 64),(R u113 Z2549 113),(R u113 Z2549 113)⟩,⟨Z3733,(R Z7516 u28 28),Z3733,Z3733⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z3800,(R (R Z7611 u64 64) u104 104),(R u65 Z29 65)⟩,⟨Z932,(R (R Z4840 u72 72) u102 102),Z932,Z932⟩,⟨(R u88 Z1647 88),(R (R Z5466 u42 42) u106 106),(R u88 Z1647 88),(R u88 Z1647 88)⟩,⟨(R u113 Z2603 113),(R (R Z6783 u16 16) u80 80),(R u113 Z2603 113),(R u113 Z2603 113)⟩⟩,⟨⟨Z187,Z4128,(R Z7806 u104 104),Z187⟩,⟨(R u88 Z1124 88),Z4989,(R u88 Z1124 88),(R u88 Z1124 88)⟩,⟨Z1859,Z5653,Z1859,Z1859⟩,⟨(R u49 Z2895 49),(R (R Z6941 u16 16) u80 80),(R u49 Z2895 49),(R u49 Z2895 49)⟩⟩,⟨⟨Z460,Z4345,Z460,Z460⟩,⟨Z1345,Z5132,Z1345,Z1345⟩,⟨Z2241,Z6033,Z2241,Z2241⟩,⟨(R (R u63 (R Z3235 u61 61) 63) u64 64),Z7208,(R (R u63 (R Z3235 u61 61) 63) u64 64),(R (R u63 (R Z3235 u61 61) 63) u64 64)⟩⟩,⟨⟨Z595,Z4702,Z595,Z595⟩,⟨(R u29 Z1477 29),(R (R Z5292 u42 42) u106 106),(R u29 Z1477 29),(R u29 Z1477 29)⟩,⟨Z2435,(R Z6408 u28 28),Z2435,Z2435⟩,⟨Z3536,(R (R Z7450 u16 16) u80 80),Z3536,Z3536⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3868,(R (R Z7709 u28 28) u104 104),(R u65 Z63 65)⟩,⟨Z985,(R (R Z4874 u72 72) u102 102),Z985,Z985⟩,⟨Z1754,Z5516,Z1754,Z1754⟩,⟨(R u120 Z2661 120),(R Z6817 u64 64),(R u120 Z2661 120),(R u120 Z2661 120)⟩⟩,⟨⟨Z249,Z4172,Z249,Z249⟩,⟨(R Z1172 u24 24),(R (R (R Z5022 u42 42) u102 102) u106 106),(R Z1172 u24 24),(R Z1172 u24 24)⟩,⟨Z1943,(R Z5708 u102 102),Z1943,Z1943⟩,⟨Z2990,(R Z6985 u28 28),Z2990,Z2990⟩⟩,⟨⟨(R Z507 u106 106),(R (R Z4487 u42 42) u106 106),(R Z507 u106 106),(R Z507 u106 106)⟩,⟨Z1376,(R (R Z5173 u42 42) u106 106),Z1376,Z1376⟩,⟨(R (R Z2289 u106 106) u124 124),Z6148,(R (R Z2289 u106 106) u124 124),(R (R Z2289 u106 106) u124 124)⟩,⟨Z3339,(R (R Z7305 u16 16) u80 80),Z3339,Z3339⟩⟩,⟨⟨(R u109 (R u93 Z654 93) 109),(R Z4755 u72 72),(R u109 (R u93 Z654 93) 109),(R u109 (R u93 Z654 93) 109)⟩,⟨(R u29 Z1501 29),Z5347,(R u29 Z1501 29),(R u29 Z1501 29)⟩,⟨(R u49 Z2491 49),Z6536,(R u49 Z2491 49),(R u49 Z2491 49)⟩,⟨Z3614,(R (R (R Z7466 u16 16) u80 80) u104 104),Z3614,Z3614⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),(R Z3980 u72 72),Z7734,(R u1 Z100 1)⟩,⟨(R u88 Z1022 88),Z4923,(R u88 Z1022 88),(R u88 Z1022 88)⟩,⟨(R u103 Z1808 103),Z5549,(R u103 Z1808 103),(R u103 Z1808 103)⟩,⟨(R Z2755 u56 56),Z6850,(R Z2755 u56 56),(R Z2755 u56 56)⟩⟩,⟨⟨Z300,(R (R Z4227 u42 42) u106 106),Z300,Z300⟩,⟨(R u120 (R u88 Z1231 88) 120),Z5068,(R u120 (R u88 Z1231 88) 120),(R u120 (R u88 Z1231 88) 120)⟩,⟨Z2043,(R (R Z5772 u42 42) u106 106),Z2043,Z2043⟩,⟨(R (R Z3047 u124 124) u127 127),Z7066,(R (R Z3047 u124 124) u127 127),(R (R Z3047 u124 124) u127 127)⟩⟩,⟨⟨Z542,Z4536,Z542,Z542⟩,⟨Z1396,Z5220,Z1396,Z1396⟩,⟨(R u109 Z2318 109),(R (R (R Z6308 u16 16) u28 28) u80 80),(R u109 Z2318 109),(R u109 Z2318 109)⟩,⟨Z3424,(R (R Z7404 u16 16) u80 80),Z3424,Z3424⟩⟩,⟨⟨Z724,(R (R (R Z4777 u42 42) u72 72) u106 106),Z724,Z724⟩,⟨(R u93 Z1534 93),(R Z5384 u102 102),(R u93 Z1534 93),(R u93 Z1534 93)⟩,⟨(R u113 Z2521 113),(R Z6624 u104 104),(R u113 Z2521 113),(R u113 Z2521 113)⟩,⟨Z3649,(R (R (R Z7485 u16 16) u64 64) u80 80),Z3649,Z3649⟩⟩⟩,⟨⟨⟨Z146,Z4058,(R Z7770 u104 104),Z146⟩,⟨(R u93 Z1070 93),(R Z4957 u102 102),(R u93 Z1070 93),(R u93 Z1070 93)⟩,⟨Z1831,Z5602,Z1831,Z1831⟩,⟨(R u120 (R u103 Z2816 103) 120),(R Z6873 u64 64),(R u120 (R u103 Z2816 103) 120),(R u120 (R u103 Z2816 103) 120)⟩⟩,⟨⟨Z360,Z4275,Z360,Z360⟩,⟨(R u93 Z1292 93),Z5104,(R u93 Z1292 93),(R u93 Z1292 93)⟩,⟨Z2217,(R (R Z5972 u16 16) u80 80),Z2217,Z2217⟩,⟨(R (R Z3181 u61 61) u64 64),(R Z7126 u28 28),(R (R Z3181 u61 61) u64 64),(R (R Z3181 u61 61) u64 64)⟩⟩,⟨⟨Z561,(R Z4600 u102 102),Z561,Z561⟩,⟨Z1451,Z5253,Z1451,Z1451⟩,⟨(R u109 Z2359 109),(R (R Z6336 u16 16) u80 80),(R u109 Z2359 109),(R u109 Z2359 109)⟩,⟨Z3467,(R (R (R Z7422 u16 16) u64 64) u80 80),Z3467,Z3467⟩⟩,⟨⟨(R u113 (R u65 Z872 65) 113),(R (R (R Z4806 u42 42) u72 72) u106 106),(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨(R u93 Z1582 93),(R (R Z5436 u42 42) u106 106),(R u93 Z1582 93),(R u93 Z1582 93)⟩,⟨(R u113 Z2553 113),Z6721,(R u113 Z2553 113),(R u113 Z2553 113)⟩,⟨Z3756,Z7525,Z3756,Z3756⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p33672 ok33672)
