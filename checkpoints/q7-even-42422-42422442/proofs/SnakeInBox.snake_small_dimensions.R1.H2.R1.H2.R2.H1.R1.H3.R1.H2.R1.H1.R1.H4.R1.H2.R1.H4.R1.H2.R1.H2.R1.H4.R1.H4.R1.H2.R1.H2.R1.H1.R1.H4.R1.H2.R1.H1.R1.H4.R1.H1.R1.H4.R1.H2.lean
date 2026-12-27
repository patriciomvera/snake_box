import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H4_R1_H2_R1_H1_R1_H4_R1_H1_R1_H4_R1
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
private def s28346 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3522881) (lf 8560181064089500958776) (lf 57349)) (node (lf 12148056197) (lf 954868685058244672) (lf 12148056197) (lf 12148056197)) (node (lf 46734412161093) (lf 7896125293534955274286) (lf 46734412161093) (lf 46734412161093)) (node (lf 1990851) (lf 7674512142180183867400) (lf 1990851) (lf 1990851))) (node (node (lf 7305658333200028598407) (lf 3309941) (lf 7305658333200028598407) (lf 7305658333200028598407)) (node (lf 1351821) (lf 8264843985735028801552) (lf 1351821) (lf 1351821)) (node (lf 1679437) (lf 9371909871923351961676) (lf 1679437) (lf 1679437)) (node (lf 130307833233612) (lf 127552744914956) (lf 130307833233612) (lf 130307833233612))) (node (node (lf 95667176464522) (lf 1143993478645571600) (lf 95667176464522) (lf 95667176464522)) (node (lf 9002857885867424645268) (lf 6715398552731947221016) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 123159329734800) (lf 16845537300) (lf 123159329734800) (lf 123159329734800)) (node (lf 17114783927) (lf 8707908119275567382548) (lf 17114783927) (lf 17114783927))) (node (node (lf 3691175943) (lf 864783498371137576) (lf 3691175943) (lf 3691175943)) (node (lf 2056381) (lf 7896107269240841109532) (lf 2056381) (lf 2056381)) (node (lf 190221686292554) (lf 1044926383417786406) (lf 190221686292554) (lf 190221686292554)) (node (lf 3178761) (lf 129755526299716) (lf 3178761) (lf 3178761)))) (node (node (node (lf 1597575) (lf 3490125) (lf 8560226106682844512324) (lf 1597575)) (node (lf 127005875364007) (lf 963880277192015907) (lf 127005875364007) (lf 127005875364007)) (node (lf 5839069255) (lf 7822320306140008218676) (lf 5839069255) (lf 5839069255)) (node (lf 15638241445) (lf 127552476479496) (lf 15638241445) (lf 15638241445))) (node (node (lf 110512261111943) (lf 3506557) (lf 110512261111943) (lf 110512261111943)) (node (lf 12819226791) (lf 7084360451406527102992) (lf 12819226791) (lf 12819226791)) (node (lf 112713566560397) (lf 828747552714588168) (lf 112713566560397) (lf 112713566560397)) (node (lf 131407344877742) (lf 107761669537806) (lf 131407344877742) (lf 131407344877742))) (node (node (lf 114908697059465) (lf 864774695835664408) (lf 114908697059465) (lf 114908697059465)) (node (lf 135801968320663) (lf 7527091320773662916632) (lf 135801968320663) (lf 135801968320663)) (node (lf 64327135043605) (lf 1130511268676403222) (lf 64327135043605) (lf 64327135043605)) (node (lf 17248985321) (lf 7231862349700968775702) (lf 17248985321) (lf 17248985321))) (node (node (lf 31337759301641) (lf 918829992434565166) (lf 31337759301641) (lf 31337759301641)) (node (lf 499765) (lf 7527082322370501181480) (lf 499765) (lf 499765)) (node (lf 6510321749) (lf 1071957876786708536) (lf 6510321749) (lf 6510321749)) (node (lf 3277079) (lf 135253889826896) (lf 3277079) (lf 3277079)))) (node (node (node (lf 4630683653) (lf 3440987) (lf 9003056057440805912656) (lf 4630683653)) (node (lf 57727112224777) (lf 963886881576763476) (lf 57727112224777) (lf 57727112224777)) (node (lf 44535120453641) (lf 7896107283534492270646) (lf 44535120453641) (lf 44535120453641)) (node (lf 6912794663) (lf 7231952413996934955016) (lf 6912794663) (lf 6912794663))) (node (node (lf 1155085) (lf 878285499884830736) (lf 1155085) (lf 1155085)) (node (lf 1384593) (lf 8265006115321614434320) (lf 1384593) (lf 1384593)) (node (lf 7449698375) (lf 1130484879725854732) (lf 7449698375) (lf 7449698375)) (node (lf 7986896979) (lf 1153011674090078222) (lf 7986896979) (lf 7986896979))) (node (node (lf 1220629) (lf 1144021517937393688) (lf 1220629) (lf 1220629)) (node (lf 31339638497305) (lf 8265096191712208519192) (lf 31339638497305) (lf 31339638497305)) (node (lf 65426780905495) (lf 13288824902) (lf 65426780905495) (lf 65426780905495)) (node (lf 2089087) (lf 1153049058022850582) (lf 2089087) (lf 2089087))) (node (node (lf 1286299) (lf 918833285130903604) (lf 1286299) (lf 1286299)) (node (lf 516143) (lf 7822338313941447966760) (lf 516143) (lf 516143)) (node (lf 15101321431) (lf 1130531063107223622) (lf 15101321431) (lf 15101321431)) (node (lf 3178789) (lf 6789149506826970382372) (lf 3178789) (lf 3178789)))) (node (node (node (lf 1543626759) (lf 3178857) (lf 1543626759) (lf 1543626759)) (node (lf 15637749897) (lf 6420151563962208682000) (lf 15637749897) (lf 15637749897)) (node (lf 128106595147913) (lf 9371864829330008408128) (lf 128106595147913) (lf 128106595147913)) (node (lf 15638257865) (lf 8781587002582412951560) (lf 15638257865) (lf 15638257865))) (node (node (lf 13758472325) (lf 900827137522073616) (lf 13758472325) (lf 13758472325)) (node (lf 64325255864341) (lf 6420169582758764707864) (lf 64325255864341) (lf 64325255864341)) (node (lf 6510223377) (lf 140754333827084) (lf 6510223377) (lf 6510223377)) (node (lf 1103514964915290292) (lf 114359142055956) (lf 1103514964915290292) (lf 1103514964915290292))) (node (node (lf 99516071190661) (lf 918820090991370268) (lf 99516071190661) (lf 99516071190661)) (node (lf 12416622761) (lf 7895990175650529263644) (lf 12416622761) (lf 12416622761)) (node (lf 1843415) (lf 747687708499165220) (lf 1843415) (lf 1843415)) (node (lf 17248821441) (lf 129753513033766) (lf 17248821441) (lf 17248821441))) (node (node (lf 157234323701774) (lf 900827140072210486) (lf 157234323701774) (lf 157234323701774)) (node (lf 12953575609) (lf 7527091332868290822190) (lf 12953575609) (lf 12953575609)) (node (lf 942183) (lf 1130537662458789992) (lf 942183) (lf 942183)) (node (lf 3522863) (lf 8707908128071660404772) (lf 3522863) (lf 3522863))))) (node (node (node (node (lf 548875) (lf 3227973) (lf 8707800052675719594040) (lf 548875)) (node (lf 30239724216359) (lf 963875879145463872) (lf 30239724216359) (lf 30239724216359)) (node (lf 97926681115941660810297348) (lf 8265105211006091182126) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 7315726437) (lf 6124994647185017716744) (lf 7315726437) (lf 7315726437))) (node (node (lf 40134925950981) (lf 3252619) (lf 40134925950981) (lf 40134925950981)) (node (lf 1941645) (lf 7379454313390888255504) (lf 1941645) (lf 1941645)) (node (lf 44535388872717) (lf 9371954913417183887446) (lf 44535388872717) (lf 44535388872717)) (node (lf 909415) (lf 17181016076) (lf 909415) (lf 909415))) (node (node (lf 9346855575561) (lf 878287699444989976) (lf 9346855575561) (lf 9346855575561)) (node (lf 65424767508519) (lf 7895990173451506008088) (lf 65424767508519) (lf 65424767508519)) (node (lf 5839167571) (lf 1130512368053829652) (lf 5839167571) (lf 5839167571)) (node (lf 140204310421687) (lf 101165136543766) (lf 140204310421687) (lf 140204310421687))) (node (node (lf 100615582834835) (lf 918841537642201128) (lf 100615582834835) (lf 100615582834835)) (node (lf 2056383) (lf 8265096193911231774748) (lf 2056383) (lf 2056383)) (node (lf 2056413) (lf 1130534359494672422) (lf 2056413) (lf 2056413)) (node (lf 3326217) (lf 17181474884) (lf 3326217) (lf 3326217)))) (node (node (node (lf 1335443) (lf 3490127) (lf 1153049061109858372) (lf 1335443)) (node (lf 8486285992611741450374) (lf 1008916280780783688) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 98531217821732469624815622) (lf 8265060178308352278580) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 16443547845) (lf 135249057988616) (lf 16443547845) (lf 16443547845))) (node (node (lf 7379454313395251101828) (lf 3408255) (lf 7379454313395251101828) (lf 7379454313395251101828)) (node (lf 16040452239) (lf 8264952072126085890064) (lf 16040452239) (lf 16040452239)) (node (lf 130306155323533) (lf 1130512367248523272) (lf 130306155323533) (lf 130306155323533)) (node (lf 7449976937) (lf 129751902421006) (lf 7449976937) (lf 7449976937))) (node (node (lf 14026940557) (lf 900827138058944536) (lf 14026940557) (lf 14026940557)) (node (lf 9076626847213796245654) (lf 7379562404179991855128) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 12544308438262509764628) (lf 1130534358420930582) (lf 12544308438262509764628) (lf 12544308438262509764628)) (node (lf 2105577) (lf 7305658333195195957270) (lf 2105577) (lf 2105577))) (node (node (lf 1261038683667218452) (lf 1008901980485607470) (lf 1261038683667218452) (lf 1261038683667218452)) (node (lf 12953559197) (lf 7527091329569755938856) (lf 12953559197) (lf 12953559197)) (node (lf 6241820749) (lf 140754334187576) (lf 6241820749) (lf 6241820749)) (node (lf 3375389) (lf 134155988795496) (lf 3375389) (lf 3375389)))) (node (node (node (lf 11074084997) (lf 3375457) (lf 11074084997) (lf 11074084997)) (node (lf 92919941079177) (lf 1144030864524427348) (lf 92919941079177) (lf 92919941079177)) (node (lf 57729259970569) (lf 8265060179407863906358) (lf 57729259970569) (lf 57729259970569)) (node (lf 15638257831) (lf 8707691939896383438856) (lf 15638257831) (lf 15638257831))) (node (node (lf 9887797105876965343236) (lf 783715955024183312) (lf 9887797105876965343236) (lf 9887797105876965343236)) (node (lf 1466419) (lf 8265042144118633463824) (lf 1466419) (lf 1466419)) (node (lf 1504262754050588742) (lf 1130494775330652172) (lf 1504262754050588742) (lf 1504262754050588742)) (node (lf 16577880243) (lf 8781587005880947834894) (lf 16577880243) (lf 16577880243))) (node (node (lf 15944596496389) (lf 783712101566103580) (lf 15944596496389) (lf 15944596496389)) (node (lf 11511025036863824265240) (lf 6420223628153316507676) (lf 11511025036863824265240) (lf 11511025036863824265240)) (node (lf 14430134471) (lf 15570526312) (lf 14430134471) (lf 14430134471)) (node (lf 1720444884563640382) (lf 108862657576996) (lf 1720444884563640382) (lf 1720444884563640382))) (node (node (lf 1279072875734867988) (lf 963869287243235380) (lf 1279072875734867988) (lf 1279072875734867988)) (node (lf 12953575599) (lf 9371909852132142661672) (lf 12953575599) (lf 12953575599)) (node (lf 193520556802128) (lf 1130538759688732742) (lf 193520556802128) (lf 193520556802128)) (node (lf 3326245) (lf 8781397866791225835556) (lf 3326245) (lf 3326245)))) (node (node (node (lf 4764917767) (lf 3342697) (lf 4764917767) (lf 4764917767)) (node (lf 7181033515) (lf 7379382255796850196496) (lf 7181033515) (lf 7181033515)) (node (lf 13490495625) (lf 8265105220901695832128) (lf 13490495625) (lf 13490495625)) (node (lf 7315742795) (lf 1153049057083326472) (lf 7315742795) (lf 7315742795))) (node (node (lf 1140973575) (lf 918841536031588368) (lf 1140973575) (lf 1140973575)) (node (lf 101716973740197) (lf 7895909108658213191704) (lf 101716973740197) (lf 101716973740197)) (node (lf 6510223437) (lf 738675560569667598) (lf 6510223437) (lf 6510223437)) (node (lf 65428660084791) (lf 134150351650836) (lf 65428660084791) (lf 65428660084791))) (node (node (lf 6641530511650192507012) (lf 954870333855924252) (lf 6641530511650192507012) (lf 6641530511650192507012)) (node (lf 12416524441) (lf 7379508363183486566428) (lf 12416524441) (lf 12416524441)) (node (lf 1761433) (lf 891802896575283236) (lf 1761433) (lf 1761433)) (node (lf 3195139) (lf 107764488110136) (lf 3195139) (lf 3195139))) (node (node (lf 352291) (lf 954870335600754742) (lf 352291) (lf 352291)) (node (lf 17248559289) (lf 7379562416274619760686) (lf 17248559289) (lf 17248559289)) (node (lf 1892581) (lf 1130537662727225452) (lf 1892581) (lf 1892581)) (node (lf 3178809) (lf 8707691956389057855526) (lf 3178809) (lf 3178809))))) (node (node (node (node (lf 1106053) (lf 3162439) (lf 8781695115361749106744) (lf 1106053)) (node (lf 88858040197222780681601030) (lf 1008911876090257472) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 125908377247941) (lf 7527091336166825705524) (lf 125908377247941) (lf 125908377247941)) (node (lf 7852630117) (lf 8559964864919107715080) (lf 7852630117) (lf 7852630117))) (node (node (lf 40134926082057) (lf 3449251) (lf 40134926082057) (lf 40134926082057)) (node (lf 25841409253391) (lf 6641611572038928285712) (lf 25841409253391) (lf 25841409253391)) (node (lf 100344237589254090412032012) (lf 1130484879457419272) (lf 100344237589254090412032012) (lf 100344237589254090412032012)) (node (lf 909359) (lf 8707908114877520871436) (lf 909359) (lf 909359))) (node (node (lf 1224988445433233416) (lf 810737553325326360) (lf 1224988445433233416) (lf 1224988445433233416)) (node (lf 93696104730989123407855638) (lf 7084360455804573614104) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 16309215443) (lf 1130534358286712852) (lf 16309215443) (lf 16309215443)) (node (lf 9372058511608756486326) (lf 127553416003606) (lf 9372058511608756486326) (lf 9372058511608756486326))) (node (node (lf 963853893275631750) (lf 1008913530189774888) (lf 963853893275631750) (lf 963853893275631750)) (node (lf 2056363) (lf 9371954881531346681884) (lf 2056363) (lf 2056363)) (node (lf 1826971) (lf 1130511270958104632) (lf 1826971) (lf 1826971)) (node (lf 3375377) (lf 130855172161606) (lf 3375377) (lf 3375377)))) (node (node (node (lf 872488965) (lf 3391829) (lf 8781587036667273412678) (lf 872488965)) (node (lf 31338833174565) (lf 954875276826345539) (lf 31338833174565) (lf 31338833174565)) (node (lf 1035937878814244998) (lf 9371909858729212428340) (lf 1035937878814244998) (lf 1035937878814244998)) (node (lf 7449944167) (lf 8560027915313891016712) (lf 7449944167) (lf 7449944167))) (node (node (lf 1138699) (lf 3539327) (lf 1138699) (lf 1138699)) (node (lf 8781505959233624260750) (lf 7527091316375616405520) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 8117504253868195217548) (lf 1130531058946473992) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 202317522370664) (lf 6125057700878335901710) (lf 202317522370664) (lf 202317522370664))) (node (node (lf 1543675923) (lf 954846689523949592) (lf 1543675923) (lf 1543675923)) (node (lf 35737953558581) (lf 8265006119719660945432) (lf 35737953558581) (lf 35737953558581)) (node (lf 14832803989) (lf 11007123492) (lf 14832803989) (lf 14832803989)) (node (lf 1153056760913526968) (lf 7674728322658879438870) (lf 1153056760913526968) (lf 1153056760913526968))) (node (node (lf 101715094462601) (lf 819754099167117364) (lf 101715094462601) (lf 101715094462601)) (node (lf 1564735) (lf 7379562412976084877352) (lf 1564735) (lf 1564735)) (node (lf 6241755165) (lf 1130531062973005892) (lf 6241755165) (lf 6241755165)) (node (lf 3490077) (lf 134156257230956) (lf 3490077) (lf 3490077)))) (node (node (node (lf 11074183301) (lf 3490145) (lf 11074183301) (lf 11074183301)) (node (lf 101716168335497) (lf 1008923977362178134) (lf 101716168335497) (lf 101716168335497)) (node (lf 12101532530700077023240) (lf 7527172407557188288576) (lf 12101532530700077023240) (lf 12101532530700077023240)) (node (lf 16577781959) (lf 8707745983091911983112) (lf 16577781959) (lf 16577781959))) (node (node (lf 112710479093899) (lf 810727102260609040) (lf 112710479093899) (lf 112710479093899)) (node (lf 16308936883) (lf 9371864802941729341456) (lf 16308936883) (lf 16308936883)) (node (lf 1712209) (lf 936833944040112140) (lf 1712209) (lf 1712209)) (node (lf 7852679221) (lf 1153052356020912142) (lf 7852679221) (lf 7852679221))) (node (node (lf 29139004465157) (lf 819744752848519196) (lf 29139004465157) (lf 29139004465157)) (node (lf 101717107974297) (lf 7379454319987958022172) (lf 101717107974297) (lf 101717107974297)) (node (lf 16577650887) (lf 15973179502) (lf 16577650887) (lf 16577650887)) (node (lf 9445881521099734106334) (lf 130852890460196) (lf 9445881521099734106334) (lf 9445881521099734106334))) (node (node (lf 846763051944411276) (lf 1008905279020490804) (lf 846763051944411276) (lf 846763051944411276)) (node (lf 17114325167) (lf 7379508373079091216430) (lf 17114325167) (lf 17114325167)) (node (lf 23623114832) (lf 1130533262801600592) (lf 23623114832) (lf 23623114832)) (node (lf 3309863) (lf 8560118002699601379364) (lf 3309863) (lf 3309863)))) (node (node (node (lf 11208302727) (lf 3457393) (lf 11208302727) (lf 11208302727)) (node (lf 1925291) (lf 8264825971336519286800) (lf 1925291) (lf 1925291)) (node (lf 128107132035209) (lf 9371864833728054919240) (lf 128107132035209) (lf 128107132035209)) (node (lf 9224444023324234301610) (lf 6051171644292049518604) (lf 9224444023324234301610) (lf 9224444023324234301610))) (node (node (lf 3154239499) (lf 963849490866135056) (lf 3154239499) (lf 3154239499)) (node (lf 101716973625493) (lf 6641584554839210524696) (lf 101716973625493) (lf 101716973625493)) (node (lf 53331750363153) (lf 1130512367651176462) (lf 53331750363153) (lf 53331750363153)) (node (lf 13798732086116386258998) (lf 6789149498030877360148) (lf 13798732086116386258998) (lf 13798732086116386258998))) (node (node (lf 7822230220957683957892) (lf 1008895937198424092) (lf 7822230220957683957892) (lf 7822230220957683957892)) (node (lf 499755) (lf 7379562406379015110684) (lf 499755) (lf 499755)) (node (lf 1745097) (lf 1130534359360454692) (lf 1745097) (lf 1745097)) (node (lf 3318163) (lf 129754720993336) (lf 3318163) (lf 3318163))) (node (node (lf 1400995) (lf 1008906378532118582) (lf 1400995) (lf 1400995)) (node (lf 581699) (lf 8265006131814288850990) (lf 581699) (lf 581699)) (node (lf 1876131) (lf 140754334629998) (lf 1876131) (lf 1876131)) (node (lf 3359035) (lf 8707800042780114944038) (lf 3359035) (lf 3359035))))) (node (node (node (node (lf 1597573) (lf 3375437) (lf 7674737355146901635140) (lf 1597573)) (node (lf 88859811120685952352403462) (lf 918844288233209928) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 8412634141899923931268) (lf 7527136372163099492404) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 7852564517) (lf 101164197019656) (lf 7852564517) (lf 7852564517))) (node (node (lf 79791760605869320014209030) (lf 3391869) (lf 79791760605869320014209030) (lf 79791760605869320014209030)) (node (lf 11142328850567594852366) (lf 7527055287578597376016) (lf 11142328850567594852366) (lf 11142328850567594852366)) (node (lf 114912724082885) (lf 738675560167014408) (lf 114912724082885) (lf 114912724082885)) (node (lf 140203773485231) (lf 1153003977508569102) (lf 140203773485231) (lf 140203773485231))) (node (node (lf 1225023080250834952) (lf 819738699561877528) (lf 1225023080250834952) (lf 1225023080250834952)) (node (lf 101717107859607) (lf 8264952076524132401176) (lf 101717107859607) (lf 101717107859607)) (node (lf 64327135158341) (lf 10403102742) (lf 64327135158341) (lf 64327135158341)) (node (lf 17249001705) (lf 135249997512726) (lf 17249001705) (lf 17249001705))) (node (node (lf 963870385950048390) (lf 819750800632234030) (lf 963870385950048390) (lf 963870385950048390)) (node (lf 4362575925) (lf 7527055300772736909352) (lf 4362575925) (lf 4362575925)) (node (lf 2056395) (lf 1130517868027969592) (lf 2056395) (lf 2056395)) (node (lf 3178773) (lf 127557308317776) (lf 3178773) (lf 3178773)))) (node (node (node (lf 1409392645) (lf 3424599) (lf 1153049061244076102) (lf 1409392645)) (node (lf 57728185999399) (lf 1008918477656555596) (lf 57728185999399) (lf 57728185999399)) (node (lf 44535120453701) (lf 7822284278442500816950) (lf 44535120453701) (lf 44535120453701)) (node (lf 7986864231) (lf 7305658325498614562824) (lf 7986864231) (lf 7986864231))) (node (node (lf 13624254603) (lf 112163272884259) (lf 13624254603) (lf 13624254603)) (node (lf 12953444521) (lf 7379562399781945344016) (lf 12953444521) (lf 12953444521)) (node (lf 8707854109071898083468) (lf 1130537656016338952) (lf 8707854109071898083468) (lf 8707854109071898083468)) (node (lf 202317388120144) (lf 8560027918612425900046) (lf 202317388120144) (lf 202317388120144))) (node (node (lf 14161191059) (lf 1008889885857701912) (lf 14161191059) (lf 14161191059)) (node (lf 35737953558553) (lf 8265042148516679974936) (lf 35737953558553) (lf 35737953558553)) (node (lf 9003002017000365523092) (lf 12349300792) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 208914994790492) (lf 8560226081394077073430) (lf 208914994790492) (lf 208914994790492))) (node (node (lf 10268876937) (lf 878307492533633076) (lf 10268876937) (lf 10268876937)) (node (lf 8523358271) (lf 7527172394363048755240) (lf 8523358271) (lf 8523358271)) (node (lf 15101304989) (lf 1130538759554515012) (lf 15101304989) (lf 15101304989)) (node (lf 3440927) (lf 17181818990) (lf 3440927) (lf 3440927)))) (node (node (node (lf 1006706695) (lf 3195235) (lf 1006706695) (lf 1006706695)) (node (lf 15637749925) (lf 1144037459110920259) (lf 15637749925) (lf 15637749925)) (node (lf 14027399367) (lf 9371846814931498893376) (lf 14027399367) (lf 14027399367)) (node (lf 1908841) (lf 8707754990291166740488) (lf 1908841) (lf 1908841))) (node (node (lf 112710479126669) (lf 864780748316999696) (lf 112710479126669) (lf 112710479126669)) (node (lf 1482805) (lf 8265105194513416765456) (lf 1482805) (lf 1482805)) (node (lf 6510223433) (lf 1130534357749841932) (lf 6510223433) (lf 6510223433)) (node (lf 13724904574675183108148) (lf 91269397528596) (lf 13724904574675183108148) (lf 13724904574675183108148))) (node (node (lf 99516339626131) (lf 878307490923020316) (lf 99516339626131) (lf 99516339626131)) (node (lf 12416639145) (lf 8264898035527627112476) (lf 12416639145) (lf 12416639145)) (node (lf 9076798001593970114710) (lf 16510050422) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 9408965512754617893054) (lf 107763280150566) (lf 9408965512754617893054) (lf 9408965512754617893054))) (node (node (lf 8117414155484147122316) (lf 1144021519816441908) (lf 8117414155484147122316) (lf 8117414155484147122316)) (node (lf 1441187619047702584) (lf 8264952088618760306734) (lf 1441187619047702584) (lf 1441187619047702584)) (node (lf 17248821469) (lf 140754334384208) (lf 17248821469) (lf 17248821469)) (node (lf 3359023) (lf 8560181053094384680996) (lf 3359023) (lf 3359023)))) (node (node (node (lf 13355835527) (lf 3178869) (lf 13355835527) (lf 13355835527)) (node (lf 1400973) (lf 7084252365015470014480) (lf 1400973) (lf 1400973)) (node (lf 630859) (lf 9371909869724328706120) (lf 630859) (lf 630859)) (node (lf 893029) (lf 101164465455116) (lf 893029) (lf 893029))) (node (node (lf 385039) (lf 1008895936393117712) (lf 385039) (lf 385039)) (node (lf 9002857885867424759972) (lf 7895963151853741735960) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 123709085556881) (lf 1130533258372415502) (lf 123709085556881) (lf 123709085556881)) (node (lf 16577880279) (lf 8560181044298291658772) (lf 16577880279) (lf 16577880279))) (node (node (lf 5838675991) (lf 1144000075715338268) (lf 5838675991) (lf 5838675991)) (node (lf 1564861) (lf 8265006121918684200988) (lf 1564861) (lf 1564861)) (node (lf 1843353) (lf 1130504672680280102) (lf 1843353) (lf 1843353)) (node (lf 3449251) (lf 17181376568) (lf 3449251) (lf 3449251))) (node (node (lf 88255274414891845003001860) (lf 900825483422728227) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 1630403) (lf 7896107279136445759534) (lf 1630403) (lf 1630403)) (node (lf 1892515) (lf 78074452492296) (lf 1892515) (lf 1892515)) (node (lf 3375425) (lf 7305793459875714990136) (lf 3375425) (lf 3375425)))))) (node (node (node (node (node (lf 155653) (lf 3547567) (lf 9002902921859335503928) (lf 155653)) (node (lf 15369412773) (lf 954868679756505152) (lf 15369412773) (lf 15369412773)) (node (lf 55531042086981) (lf 8265060175009817395246) (lf 55531042086981) (lf 55531042086981)) (node (lf 1990819) (lf 8559955857719852957704) (lf 1990819) (lf 1990819))) (node (node (lf 1122313) (lf 3342709) (lf 1122313) (lf 1122313)) (node (lf 1941669) (lf 9371648630159615164432) (lf 1941669) (lf 1941669)) (node (lf 42336231399437) (lf 9371954907919625748556) (lf 42336231399437) (lf 42336231399437)) (node (lf 1957999) (lf 129751768203276) (lf 1957999) (lf 1957999))) (node (node (lf 95667176464518) (lf 1144021517400522768) (lf 95667176464518) (lf 95667176464518)) (node (lf 1499191) (lf 7084333434206809341976) (lf 1499191) (lf 1499191)) (node (lf 123159329702032) (lf 1130493676355878932) (lf 123159329702032) (lf 123159329702032)) (node (lf 16577781943) (lf 1153051256911921172) (lf 16577781943) (lf 16577781943))) (node (node (lf 5838659591) (lf 900812289283219496) (lf 5838659591) (lf 5838659591)) (node (lf 1564851) (lf 8265042150715703230492) (lf 1564851) (lf 1564851)) (node (lf 1827037) (lf 1130531060959739942) (lf 1827037) (lf 1827037)) (node (lf 3211529) (lf 130855037943876) (lf 3211529) (lf 3211529)))) (node (node (node (lf 1204363) (lf 3359055) (lf 8707800059272789360708) (lf 1204363)) (node (lf 127005875298439) (lf 963880277192015939) (lf 127005875298439) (lf 127005875298439)) (node (lf 6912925767) (lf 8265042163909842763828) (lf 6912925767) (lf 6912925767)) (node (lf 16443613413) (lf 129751499767816) (lf 16443613413) (lf 16443613413))) (node (node (lf 110512261243017) (lf 3539325) (lf 110512261243017) (lf 110512261243017)) (node (lf 11745419407) (lf 7527082309176361648144) (lf 11745419407) (lf 11745419407)) (node (lf 121510062301381) (lf 1130504670667014152) (lf 121510062301381) (lf 121510062301381)) (node (lf 139654017663150) (lf 108861181181966) (lf 139654017663150) (lf 139654017663150))) (node (node (lf 14026940559) (lf 878307490654584856) (lf 14026940559) (lf 14026940559)) (node (lf 7010591510958326464662) (lf 7896026202248525037592) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 12544308438262509879364) (lf 1130512368188047382) (lf 12544308438262509879364) (lf 12544308438262509879364)) (node (lf 2105589) (lf 7305649325995941199894) (lf 2105589) (lf 2105589))) (node (node (lf 31337759285257) (lf 954870335063883822) (lf 31337759285257) (lf 31337759285257)) (node (lf 499741) (lf 7822230227550390878248) (lf 499741) (lf 499741)) (node (lf 6510321741) (lf 1130534360702631992) (lf 6510321741) (lf 6510321741)) (node (lf 3326231) (lf 17181573200) (lf 3326231) (lf 3326231)))) (node (node (node (lf 4630814725) (lf 3473755) (lf 1153049061915164752) (lf 4630814725)) (node (lf 57728185999369) (lf 1008922875703066708) (lf 57728185999369) (lf 57728185999369)) (node (lf 57729259986953) (lf 8265042165009354391606) (lf 57729259986953) (lf 57729259986953)) (node (lf 16040927463) (lf 7305739390291907379208) (lf 16040927463) (lf 16040927463))) (node (node (lf 15944059559947) (lf 734172510832263184) (lf 15944059559947) (lf 15944059559947)) (node (lf 1581201) (lf 9371810759746200797200) (lf 1581201) (lf 1581201)) (node (lf 5033746447) (lf 1130485979237498892) (lf 5033746447) (lf 5033746447)) (node (lf 13651122103080490516530) (lf 1153012773601722382) (lf 13651122103080490516530) (lf 13651122103080490516530))) (node (node (lf 15944596496403) (lf 756694358065217564) (lf 15944596496403) (lf 15944596496403)) (node (lf 35737953443865) (lf 8265105198911463276568) (lf 35737953443865) (lf 35737953443865)) (node (lf 1540295949585891398) (lf 16845946950) (lf 1540295949585891398) (lf 1540295949585891398)) (node (lf 210015244697710) (lf 91270471270436) (lf 210015244697710) (lf 210015244697710))) (node (node (lf 1269907) (lf 918841538447507508) (lf 1269907) (lf 1269907)) (node (lf 8523341871) (lf 8265060171711282511912) (lf 8523341871) (lf 8523341871)) (node (lf 17114603743) (lf 1130533262130511942) (lf 17114603743) (lf 17114603743)) (node (lf 3195173) (lf 7305658340891777351716) (lf 3195173) (lf 3195173)))) (node (node (node (lf 2617368583) (lf 3211625) (lf 2617368583) (lf 2617368583)) (node (lf 8560118005452542083208) (lf 6641512492847125954576) (lf 8560118005452542083208) (lf 8560118005452542083208)) (node (lf 14027399365) (lf 7896161332227578953792) (lf 14027399365) (lf 14027399365)) (node (lf 15638012073) (lf 1153035862943596552) (lf 15638012073) (lf 15638012073))) (node (node (lf 13758603405) (lf 918813493921341456) (lf 13758603405) (lf 13758603405)) (node (lf 64324987297813) (lf 6641530511643681980440) (lf 64324987297813) (lf 64324987297813)) (node (lf 663569) (lf 1130484879860072462) (lf 663569) (lf 663569)) (node (lf 2023543) (lf 127553281785876) (lf 2023543) (lf 2023543))) (node (node (lf 117110136316053) (lf 918841536836894748) (lf 117110136316053) (lf 117110136316053)) (node (lf 12416622745) (lf 8264925057125391384604) (lf 12416622745) (lf 12416622745)) (node (lf 15101255833) (lf 1130494776941264932) (lf 15101255833) (lf 15101255833)) (node (lf 141304291655872) (lf 130853024677926) (lf 141304291655872) (lf 141304291655872))) (node (node (lf 1335331) (lf 918834390481076278) (lf 1335331) (lf 1335331)) (node (lf 17248559295) (lf 7896026214343152943150) (lf 17248559295) (lf 17248559295)) (node (lf 843843) (lf 1130538761970434152) (lf 843843) (lf 843843)) (node (lf 3391797) (lf 8781695104366632828964) (lf 3391797) (lf 3391797))))) (node (node (node (node (lf 286739) (lf 3260741) (lf 8781587028970692018232) (lf 286739)) (node (lf 25841275035655) (lf 963877535526600768) (lf 25841275035655) (lf 25841275035655)) (node (lf 97926681115943859833552900) (lf 9371909855430677545006) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (node (lf 7852597349) (lf 7231799291609604079624) (lf 7852597349) (lf 7852597349))) (node (node (lf 22541666230281) (lf 3277175) (lf 22541666230281) (lf 22541666230281)) (node (lf 15906152589) (lf 7527028265980833103888) (lf 15906152589) (lf 15906152589)) (node (lf 59928820162573) (lf 1130480481410842632) (lf 59928820162573) (lf 59928820162573)) (node (lf 7449927727) (lf 7305649320498383061004) (lf 7449927727) (lf 7449927727))) (node (node (lf 44531361898509) (lf 756694357796782104) (lf 44531361898509) (lf 44531361898509)) (node (lf 65424767508503) (lf 8264925054926368129048) (lf 65424767508503) (lf 65424767508503)) (node (lf 7718232147) (lf 1130517865612050452) (lf 7718232147) (lf 7718232147)) (node (lf 140204310323415) (lf 107762206408726) (lf 140204310323415) (lf 140204310323415))) (node (node (lf 100615582834823) (lf 954870334661230632) (lf 100615582834823) (lf 100615582834823)) (node (lf 1466539) (lf 9371900838335818137628) (lf 1466539) (lf 1466539)) (node (lf 1810587) (lf 1130537658029604902) (lf 1810587) (lf 1810587)) (node (lf 3178765) (lf 114362497499206) (lf 3178765) (lf 3178765)))) (node (node (node (lf 1597587) (lf 3539279) (lf 1153051260133146692) (lf 1597587)) (node (lf 8486322021408760414342) (lf 1144024264971190339) (lf 8486322021408760414342) (lf 8486322021408760414342)) (node (lf 127008023044231) (lf 8265096207105371308084) (lf 127008023044231) (lf 127008023044231)) (node (lf 16443547813) (lf 17180983304) (lf 16443547813) (lf 16443547813))) (node (node (lf 7379454317793297612932) (lf 3441023) (lf 7379454317793297612932) (lf 7379454317793297612932)) (node (lf 96218744414351) (lf 9371756716550672252944) (lf 96218744414351) (lf 96218744414351)) (node (lf 121509793800333) (lf 936833943771676680) (lf 121509793800333) (lf 121509793800333)) (node (lf 7449976913) (lf 130851414065166) (lf 7449976913) (lf 7449976913))) (node (node (lf 14026940553) (lf 918817891968114712) (lf 14026940553) (lf 14026940553)) (node (lf 9076653869361651826838) (lf 7527136356769936703512) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 14295916741) (lf 1130537656955863062) (lf 14295916741) (lf 14295916741)) (node (lf 17248886969) (lf 7231952421693516349462) (lf 17248886969) (lf 17248886969))) (node (node (lf 1261038683667218440) (lf 1008913530592428078) (lf 1261038683667218440) (lf 1261038683667218440)) (node (lf 1548469) (lf 7822239234749645635624) (lf 1548469) (lf 1548469)) (node (lf 761941) (lf 1130512371275055172) (lf 761941) (lf 761941)) (node (lf 3391773) (lf 135255500439656) (lf 3391773) (lf 3391773)))) (node (node (node (lf 13221568645) (lf 3408225) (lf 13221568645) (lf 13221568645)) (node (lf 12416524455) (lf 1144030862041055299) (lf 12416524455) (lf 12416524455)) (node (lf 57729796874249) (lf 8265105215404137693238) (lf 57729796874249) (lf 57729796874249)) (node (lf 16577847527) (lf 9002839845076273135624) (lf 16577847527) (lf 16577847527))) (node (node (lf 86321394720907) (lf 783705504496336912) (lf 86321394720907) (lf 86321394720907)) (node (lf 3691421747) (lf 9371846788543219826704) (lf 3691421747) (lf 3691421747)) (node (lf 1504246260973486094) (lf 1130504670935449612) (lf 1504246260973486094) (lf 1504246260973486094)) (node (lf 9224480056519836713138) (lf 1153035863346249742) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 29139004497941) (lf 878297595318222876) (lf 29139004497941) (lf 29139004497941)) (node (lf 11511056563710617518104) (lf 6641584557038233780252) (lf 11511056563710617518104) (lf 11511056563710617518104)) (node (lf 14430134423) (lf 16846225512) (lf 14430134423) (lf 14430134423)) (node (lf 141304358953151) (lf 114360215797796) (lf 141304358953151) (lf 141304358953151))) (node (node (lf 1279072875734867980) (lf 963869282075697204) (lf 1279072875734867980) (lf 1279072875734867980)) (node (lf 17114341567) (lf 9371954888128416448552) (lf 17114341567) (lf 17114341567)) (node (lf 193520556802128) (lf 140754334302278) (lf 193520556802128) (lf 193520556802128)) (node (lf 3162407) (lf 1153012775078117412) (lf 3162407) (lf 3162407)))) (node (node (node (lf 4765048839) (lf 3285391) (lf 4765048839) (lf 4765048839)) (node (lf 10994736874783047434250) (lf 7526956208386795044880) (lf 10994736874783047434250) (lf 10994736874783047434250)) (node (lf 128106595131529) (lf 9371909865326282195008) (lf 128106595131529) (lf 128106595131529)) (node (lf 16040960235) (lf 1153051256106614792) (lf 16040960235) (lf 16040960235))) (node (node (lf 3154255887) (lf 954852740864573456) (lf 3154255887) (lf 3154255887)) (node (lf 101716973740181) (lf 8264843990133075312664) (lf 101716973740181) (lf 101716973740181)) (node (lf 53331750395921) (lf 1130494775464869902) (lf 53331750395921) (lf 53331750395921)) (node (lf 69826975162423) (lf 135249863294996) (lf 69826975162423) (lf 69826975162423))) (node (node (lf 7822122132367603810436) (lf 963859940924637212) (lf 7822122132367603810436) (lf 7822122132367603810436)) (node (lf 7084382990303170461848) (lf 8264952078723155656732) (lf 7084382990303170461848) (lf 7084382990303170461848)) (node (lf 15101239497) (lf 1130512369127571492) (lf 15101239497) (lf 15101239497)) (node (lf 3219847) (lf 108863999754296) (lf 3219847) (lf 3219847))) (node (node (lf 417827) (lf 963870386754863158) (lf 417827) (lf 417827)) (node (lf 1153027620231151800) (lf 7527136368864564609070) (lf 1153027620231151800) (lf 1153027620231151800)) (node (lf 1925349) (lf 140754334613612) (lf 1925349) (lf 1925349)) (node (lf 3211577) (lf 9002839861568947552294) (lf 3211577) (lf 3211577))))) (node (node (node (node (lf 1138821) (lf 3293511) (lf 9003056044246666379320) (lf 1138821)) (node (lf 88859811120685952419553314) (lf 1008913531800387648) (lf 88859811120685952419553314) (lf 88859811120685952419553314)) (node (lf 125907840311429) (lf 7896026217641687826484) (lf 125907840311429) (lf 125907840311429)) (node (lf 7315693637) (lf 1153003977105915912) (lf 7315693637) (lf 7315693637))) (node (node (lf 79790579942186610048679940) (lf 3187075) (lf 79790579942186610048679940) (lf 79790579942186610048679940)) (node (lf 61026049777679) (lf 6715398548333900709904) (lf 61026049777679) (lf 61026049777679)) (node (lf 100344827885064449117683724) (lf 1130485978969063432) (lf 100344827885064449117683724) (lf 100344827885064449117683724)) (node (lf 8523735147) (lf 6051198666989325418510) (lf 8523735147) (lf 8523735147))) (node (node (lf 10035389073414974177288) (lf 810731500307120152) (lf 10035389073414974177288) (lf 10035389073414974177288)) (node (lf 101717107957927) (lf 7379508360984463310872) (lf 101717107957927) (lf 101717107957927)) (node (lf 14430134419) (lf 1130537656821645332) (lf 14430134419) (lf 14430134419)) (node (lf 17249001717) (lf 129752439291926) (lf 17249001717) (lf 17249001717))) (node (node (lf 963870386017198226) (lf 1144006675268616232) (lf 963870386017198226) (lf 963870386017198226)) (node (lf 2056347) (lf 6641611585233067819048) (lf 2056347) (lf 2056347)) (node (lf 1728715) (lf 891813891691561016) (lf 1728715) (lf 1728715)) (node (lf 3408145) (lf 134153707094086) (lf 3408145) (lf 3408145)))) (node (node (node (lf 1409359877) (lf 3424597) (lf 1153035867104346182) (lf 1409359877)) (node (lf 22542605918217) (lf 954875284275494988) (lf 22542605918217) (lf 22542605918217)) (node (lf 8486466154191170060422) (lf 9371954894725486215220) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 7986815079) (lf 8707601867903835865096) (lf 7986815079) (lf 7986815079))) (node (node (lf 1006739467) (lf 107212852977692) (lf 1006739467) (lf 1006739467)) (node (lf 1433769) (lf 7896026197850478526480) (lf 1433769) (lf 1433769)) (node (lf 8707800064226900869260) (lf 1130533257969762312) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 1657385143260479568) (lf 6789140487533087719438) (lf 1657385143260479568) (lf 1657385143260479568))) (node (node (lf 5570224147) (lf 954870333587488792) (lf 5570224147) (lf 5570224147)) (node (lf 31339772813353) (lf 9371810764144247308312) (lf 31339772813353) (lf 31339772813353)) (node (lf 16443416773) (lf 16845668388) (lf 16443416773) (lf 16443416773)) (node (lf 2089211) (lf 8560172038198548529174) (lf 2089211) (lf 2089211))) (node (node (lf 10268893321) (lf 864790088797028387) (lf 10268893321) (lf 10268893321)) (node (lf 4362592311) (lf 7822284270745919422504) (lf 4362592311) (lf 4362592311)) (node (lf 761885) (lf 1130533261996294212) (lf 761885) (lf 761885)) (node (lf 3522845) (lf 135255768875116) (lf 3522845) (lf 3522845)))) (node (node (node (lf 13221666949) (lf 3514795) (lf 13221666949) (lf 13221666949)) (node (lf 128104447402121) (lf 1144031964036055126) (lf 128104447402121) (lf 128104447402121)) (node (lf 114912455614661) (lf 7822320312737077985344) (lf 114912455614661) (lf 114912455614661)) (node (lf 16577781927) (lf 1153029265873731592) (lf 16577781927) (lf 16577781927))) (node (node (lf 13758472331) (lf 819744752043212816) (lf 13758472331) (lf 13758472331)) (node (lf 12282388627) (lf 7896161305839299887120) (lf 12282388627) (lf 12282388627)) (node (lf 6510223437) (lf 1130517865075179532) (lf 6510223437) (lf 6510223437)) (node (lf 7852564565) (lf 82473304375316) (lf 7852564565) (lf 7852564565))) (node (node (lf 46732801187861) (lf 878301993364799516) (lf 46732801187861) (lf 46732801187861)) (node (lf 12416639157) (lf 7527028272577902870556) (lf 12416639157) (lf 12416639157)) (node (lf 14430036119) (lf 16846274670) (lf 14430036119) (lf 14430036119)) (node (lf 9445881521099734106302) (lf 135250937036836) (lf 9445881521099734106302) (lf 9445881521099734106302))) (node (node (lf 990878240020267148) (lf 1008913530995081268) (lf 990878240020267148) (lf 990878240020267148)) (node (lf 1581121) (lf 7527082325669036064814) (lf 1581121) (lf 1581121)) (node (lf 15101321425) (lf 1130534362313244752) (lf 15101321425) (lf 15101321425)) (node (lf 3326247) (lf 9076626836764408348708) (lf 3326247) (lf 3326247)))) (node (node (node (lf 13355786375) (lf 3482023) (lf 13355786375) (lf 13355786375)) (node (lf 11745452171) (lf 9371630615761105649680) (lf 11745452171) (lf 11745452171)) (node (lf 15638012041) (lf 8265096218100487585864) (lf 15638012041) (lf 15638012041)) (node (lf 1941613) (lf 6789077436038792790028) (lf 1941613) (lf 1941613))) (node (node (lf 122891) (lf 963859940119330832) (lf 122891) (lf 122891)) (node (lf 134702591025317) (lf 6715371531134182948888) (lf 134702591025317) (lf 134702591025317)) (node (lf 6510223377) (lf 1130517865209397262) (lf 6510223377) (lf 6510223377)) (node (lf 13798700558169410289718) (lf 8560117993903508357140) (lf 13798700558169410289718) (lf 13798700558169410289718))) (node (node (lf 7822230220957885309060) (lf 1008892084880957468) (lf 7822230220957885309060) (lf 7822230220957885309060)) (node (lf 516139) (lf 7527136358968959959068) (lf 516139) (lf 516139)) (node (lf 1745049) (lf 1130537657895387172) (lf 1745049) (lf 1745049)) (node (lf 3326211) (lf 130854232637496) (lf 3326211) (lf 3326211))) (node (node (lf 1466531) (lf 1008913531129298998) (lf 1466531) (lf 1466531)) (node (lf 614467) (lf 9371810776238875213870) (lf 614467) (lf 614467)) (node (lf 1925351) (lf 1130538762775740532) (lf 1925351) (lf 1925351)) (node (lf 3391803) (lf 8707908129171172032550) (lf 3391803) (lf 3391803))))) (node (node (node (node (lf 1138823) (lf 3391821) (lf 8560181070686570725444) (lf 1138823)) (node (lf 100617059377319) (lf 954873083104755784) (lf 100617059377319) (lf 100617059377319)) (node (lf 8412670170696942895236) (lf 7896071253637961613364) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 6778560549) (lf 107761266884616) (lf 6778560549) (lf 6778560549))) (node (node (lf 79791760605869320014209028) (lf 3416479) (lf 79791760605869320014209028) (lf 79791760605869320014209028)) (node (lf 11142328850567594819598) (lf 7895990169053459496976) (lf 11142328850567594819598) (lf 11142328850567594819598)) (node (lf 130306155323595) (lf 1130493675550572552) (lf 130306155323595) (lf 130306155323595)) (node (lf 140203773452463) (lf 90169483231246) (lf 140203773452463) (lf 140203773452463))) (node (node (lf 79724190736521) (lf 878301993096364056) (lf 79724190736521) (lf 79724190736521)) (node (lf 135802102669479) (lf 9371756720948718764056) (lf 135802102669479) (lf 135802102669479)) (node (lf 46734814781461) (lf 16845553686) (lf 46734814781461) (lf 46734814781461)) (node (lf 2105591) (lf 17181098006) (lf 2105591) (lf 2105591))) (node (node (lf 1253401) (lf 864786790262095907) (lf 1253401) (lf 1253401)) (node (lf 4362575901) (lf 8264925063722461151272) (lf 4362575901) (lf 4362575901)) (node (lf 1663131) (lf 1044936279022436408) (lf 1663131) (lf 1663131)) (node (lf 3277077) (lf 129756331606096) (lf 3277077) (lf 3277077)))) (node (node (node (lf 2483134469) (lf 3539287) (lf 1153051260267364422) (lf 2483134469)) (node (lf 57727112241161) (lf 1008918473160097859) (lf 57727112241161) (lf 57727112241161)) (node (lf 57729259987013) (lf 7896071254737473241142) (lf 57729259987013) (lf 57729259987013)) (node (lf 7449927719) (lf 8560036922513145774088) (lf 7449927719) (lf 7449927719))) (node (node (lf 11476787339) (lf 116561319460899) (lf 11476787339) (lf 11476787339)) (node (lf 11745435793) (lf 7527136352371890192400) (lf 11745435793) (lf 11745435793)) (node (lf 7449747527) (lf 1130538755527983112) (lf 7449747527) (lf 7449747527)) (node (lf 7986913395) (lf 8707601871202370748430) (lf 7986913395) (lf 7986913395))) (node (node (lf 12013723795) (lf 1008913529116033048) (lf 12013723795) (lf 12013723795)) (node (lf 31339772715033) (lf 9371846792941266337816) (lf 31339772715033) (lf 31339772715033)) (node (lf 1761367) (lf 16845832248) (lf 1761367) (lf 1761367)) (node (lf 208914994790460) (lf 8707800033984021921814) (lf 208914994790460) (lf 208914994790460))) (node (node (lf 12416393365) (lf 900818892459933748) (lf 12416393365) (lf 12416393365)) (node (lf 4228309039) (lf 7822320299542938452008) (lf 4228309039) (lf 4228309039)) (node (lf 14832804045) (lf 140754334285892) (lf 14832804045) (lf 14832804045)) (node (lf 3473695) (lf 135256305746036) (lf 3473695) (lf 3473695)))) (node (node (node (lf 1543577607) (lf 3260771) (lf 1543577607) (lf 1543577607)) (node (lf 128105521160357) (lf 1144037463741677664) (lf 128105521160357) (lf 128105521160357)) (node (lf 114912455614601) (lf 7822338327135587500096) (lf 114912455614601) (lf 114912455614601)) (node (lf 7047274537) (lf 1153030365385375752) (lf 7047274537) (lf 7047274537))) (node (node (lf 13758505101) (lf 878307490117713936) (lf 13758505101) (lf 13758505101)) (node (lf 64324987412501) (lf 9371909838938003128336) (lf 64324987412501) (lf 64324987412501)) (node (lf 663625) (lf 1130537656284774412) (lf 663625) (lf 663625)) (node (lf 16443662517) (lf 101165002326036) (lf 16443662517) (lf 16443662517))) (node (node (lf 117110136283283) (lf 900805692213452828) (lf 117110136283283) (lf 117110136283283)) (node (lf 12416639129) (lf 6641611578635998052380) (lf 12416639129) (lf 12416639129)) (node (lf 15101255893) (lf 16846340214) (lf 15101255893) (lf 15101255893)) (node (lf 17249067233) (lf 108862791794726) (lf 17249067233) (lf 17249067233))) (node (node (lf 19193315342) (lf 864791194952532022) (lf 19193315342) (lf 19193315342)) (node (lf 175926223028284) (lf 9371756733043346669614) (lf 175926223028284) (lf 175926223028284)) (node (lf 17248821457) (lf 1130533264412213352) (lf 17248821457) (lf 17248821457)) (node (lf 3408175) (lf 8707755005684329529380) (lf 3408175) (lf 3408175)))) (node (node (node (lf 11208417415) (lf 3195253) (lf 11208417415) (lf 11208417415)) (node (lf 1941675) (lf 7526974222785304559632) (lf 1941675) (lf 1941675)) (node (lf 15772262603) (lf 9371954905720602493000) (lf 15772262603) (lf 15772262603)) (node (lf 893005) (lf 107761535320076) (lf 893005) (lf 893005))) (node (node (lf 783705509597364358) (lf 1008885487811190800) (lf 783705509597364358) (lf 783705509597364358)) (node (lf 9002857885867424759956) (lf 8264898033328603856920) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 123709085524113) (lf 1130534357884059662) (lf 123709085524113) (lf 123709085524113)) (node (lf 16577880247) (lf 8560226080294565445652) (lf 16577880247) (lf 16577880247))) (node (node (lf 47832447000599) (lf 1144021518205829148) (lf 47832447000599) (lf 47832447000599)) (node (lf 1548467) (lf 9371810766343270563868) (lf 1548467) (lf 1548467)) (node (lf 1646745) (lf 1130511269750145062) (lf 1646745) (lf 1646745)) (node (lf 3482023) (lf 108864805060676) (lf 3482023) (lf 3482023))) (node (node (lf 10773348927598900822020) (lf 900827140743299136) (lf 10773348927598900822020) (lf 10773348927598900822020)) (node (lf 1663171) (lf 8265042160611307880494) (lf 1663171) (lf 1663171)) (node (lf 1990891) (lf 1152999579059339272) (lf 1990891) (lf 1990891)) (node (lf 3408193) (lf 7674728341350577111096) (lf 3408193) (lf 3408193)))))) (node (node (node (node (node (lf 90119) (lf 3178821) (lf 1153030368606601272) (lf 90119)) (node (lf 8412526037914533249156) (lf 954870336271843392) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 46734412128261) (lf 9371864819434403758126) (lf 46734412128261) (lf 46734412128261)) (node (lf 8929278100447367282850) (lf 1153002877594271752) (lf 8929278100447367282850) (lf 8929278100447367282850))) (node (node (lf 22541129293831) (lf 3162487) (lf 22541129293831) (lf 22541129293831)) (node (lf 1548429) (lf 6420223621556246741008) (lf 1548429) (lf 1548429)) (node (lf 59928551710733) (lf 9371909876321398472788) (lf 59928551710733) (lf 59928551710733)) (node (lf 8523735147) (lf 130851279847436) (lf 8523735147) (lf 8523735147))) (node (node (lf 95667109314694) (lf 734172511369134104) (lf 95667109314694) (lf 95667109314694)) (node (lf 31339772796967) (lf 7379481339386699038744) (lf 31339772796967) (lf 31339772796967)) (node (lf 1008921229187940496) (lf 1130494775867523092) (lf 1008921229187940496) (lf 1008921229187940496)) (node (lf 16577650871) (lf 1153055654958497812) (lf 16577650871) (lf 16577650871))) (node (node (lf 5838921751) (lf 918826688060915747) (lf 5838921751) (lf 5838921751)) (node (lf 1564843) (lf 9371846795140289593372) (lf 1564843) (lf 1564843)) (node (lf 1810643) (lf 1130533259983028262) (lf 1810643) (lf 1810643)) (node (lf 3227913) (lf 134153572876356) (lf 3227913) (lf 3227913)))) (node (node (node (lf 1335435) (lf 3408207) (lf 1153035866970128452) (lf 1335435)) (node (lf 6715398561535624495238) (lf 963880284506996808) (lf 6715398561535624495238) (lf 6715398561535624495238)) (node (lf 5839052807) (lf 9371846808334429126708) (lf 5839052807) (lf 5839052807)) (node (lf 15906676933) (lf 130851011411976) (lf 15906676933) (lf 15906676933))) (node (node (lf 6198790635083801870468) (lf 3359103) (lf 6198790635083801870468) (lf 6198790635083801870468)) (node (lf 16040452263) (lf 7822230214356251344912) (lf 16040452263) (lf 16040452263)) (node (lf 130306155323589) (lf 1130511267736879112) (lf 130306155323589) (lf 130306155323589)) (node (lf 139654017630382) (lf 114358739402766) (lf 139654017630382) (lf 139654017630382))) (node (node (lf 9731940489) (lf 900809545872900120) (lf 9731940489) (lf 9731940489)) (node (lf 9076653869361651925158) (lf 8264961083723387158552) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 12544200348022960848916) (lf 1130531059885998102) (lf 12544200348022960848916) (lf 12544200348022960848916)) (node (lf 2007273) (lf 8560027923010472411158) (lf 2007273) (lf 2007273))) (node (node (lf 10330428896601853558792) (lf 963865988708352046) (lf 10330428896601853558792) (lf 10330428896601853558792)) (node (lf 12953559221) (lf 8264952085320225423400) (lf 12953559221) (lf 12953559221)) (node (lf 794717) (lf 1130537659237564472) (lf 794717) (lf 794717)) (node (lf 3408153) (lf 129757942218856) (lf 3408153) (lf 3408153)))) (node (node (node (lf 9463472261) (lf 3539291) (lf 8781713156148537688168) (lf 9463472261)) (node (lf 11342766245) (lf 1008922871206674499) (lf 11342766245) (lf 11342766245)) (node (lf 57729796874309) (lf 9371846809433940754486) (lf 57729796874309) (lf 57729796874309)) (node (lf 16577798375) (lf 7674674271766769500168) (lf 16577798375) (lf 16577798375))) (node (node (lf 15944059559941) (lf 702640711203520528) (lf 15944059559941) (lf 15944059559941)) (node (lf 12953395345) (lf 7527172381168909221904) (lf 12953395345) (lf 12953395345)) (node (lf 7449698319) (lf 10403020812) (lf 7449698319) (lf 7449698319)) (node (lf 16443662547) (lf 1153022669206519822) (lf 16443662547) (lf 16443662547))) (node (node (lf 29139004465171) (lf 878294296783290396) (lf 29139004465171) (lf 29139004465171)) (node (lf 11511056563710617616424) (lf 9371909843336049639448) (lf 11511056563710617616424) (lf 11511056563710617616424)) (node (lf 1540278906820018198) (lf 13959913552) (lf 1540278906820018198) (lf 1540278906820018198)) (node (lf 210015244697662) (lf 101166076067876) (lf 210015244697662) (lf 210015244697662))) (node (node (lf 1269899) (lf 954862087988478004) (lf 1269899) (lf 1269899)) (node (lf 1040447) (lf 9371864816135868874792) (lf 1040447) (lf 1040447)) (node (lf 17114587351) (lf 1130534361642156102) (lf 17114587351) (lf 17114587351)) (node (lf 3260709) (lf 8560036937906308562980) (lf 3260709) (lf 3260709)))) (node (node (node (lf 4764852231) (lf 3260777) (lf 4764852231) (lf 4764852231)) (node (lf 1400875) (lf 6715299469142098378768) (lf 1400875) (lf 1400875)) (node (lf 128107132035269) (lf 8265096213702441074752) (lf 128107132035269) (lf 128107132035269)) (node (lf 1049465172316979368) (lf 8707908112678497615880) (lf 1049465172316979368) (lf 1049465172316979368))) (node (node (lf 7526974222789667537028) (lf 918823943845543952) (lf 7526974222789667537028) (lf 7526974222789667537028)) (node (lf 93089501971846011145191444) (lf 7084252369413516525592) (lf 93089501971846011145191444) (lf 93089501971846011145191444)) (node (lf 53331750395977) (lf 10403037198) (lf 53331750395977) (lf 53331750395977)) (node (lf 69826975260759) (lf 129752305074196) (lf 69826975260759) (lf 69826975260759))) (node (node (lf 99516339626117) (lf 954852741669879836) (lf 99516339626117) (lf 99516339626117)) (node (lf 12953526441) (lf 9371729701549977747484) (lf 12953526441) (lf 12953526441)) (node (lf 1761481) (lf 828752501791981604) (lf 1761481) (lf 1761481)) (node (lf 3162371) (lf 135251071254566) (lf 3162371) (lf 3162371))) (node (node (lf 303139) (lf 954863187500105782) (lf 303139) (lf 303139)) (node (lf 12953559225) (lf 8264961095818015064110) (lf 12953559225) (lf 12953559225)) (node (lf 942147) (lf 140754334580840) (lf 942147) (lf 942147)) (node (lf 3424565) (lf 9003056033251550101540) (lf 3424565) (lf 3424565))))) (node (node (node (node (lf 548883) (lf 3293509) (lf 1153035866164822072) (lf 548883)) (node (lf 56628003282983) (lf 1008911876090232867) (lf 56628003282983) (lf 56628003282983)) (node (lf 117111747322053) (lf 9371954891426951331886) (lf 117111747322053) (lf 117111747322053)) (node (lf 7047258181) (lf 7305586267904576503816) (lf 7047258181) (lf 7047258181))) (node (node (lf 40133852274697) (lf 3309943) (lf 40133852274697) (lf 40133852274697)) (node (lf 1062952877562298508) (lf 7895963147455695224848) (lf 1062952877562298508) (lf 1062952877562298508)) (node (lf 59928551661581) (lf 698136016694919176) (lf 59928551661581) (lf 59928551661581)) (node (lf 1040495) (lf 1153029266142167052) (lf 1040495) (lf 1040495))) (node (node (lf 44531361898505) (lf 878294296514854936) (lf 44531361898505) (lf 44531361898505)) (node (lf 65424633159703) (lf 9371729699350954491928) (lf 65424633159703) (lf 65424633159703)) (node (lf 102158438002440724053245970) (lf 1130531059751780372) (lf 102158438002440724053245970) (lf 102158438002440724053245970)) (node (lf 140204310323383) (lf 108861718052886) (lf 140204310323383) (lf 140204310323383))) (node (node (lf 118209782161559) (lf 1008898686447255592) (lf 118209782161559) (lf 118209782161559)) (node (lf 1466523) (lf 8265105201110486532124) (lf 1466523) (lf 1466523)) (node (lf 1827019) (lf 1130538757541249062) (lf 1827019) (lf 1827019)) (node (lf 3244301) (lf 127556637229126) (lf 3244301) (lf 3244301)))) (node (node (node (lf 7158066364012550996100) (lf 3342675) (lf 8560226107782356140102) (lf 7158066364012550996100)) (node (lf 8486322024707295297670) (lf 1144024269602144328) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 1035945575462789314) (lf 9371900851529957670964) (lf 1035945575462789314) (lf 1035945575462789314)) (node (lf 15369543845) (lf 6125057697579801018376) (lf 15369543845) (lf 15369543845))) (node (node (lf 7379454317793767399558) (lf 3473791) (lf 7379454317793767399558) (lf 7379454317793767399558)) (node (lf 131403384971431) (lf 7084369458605781860368) (lf 131403384971431) (lf 131403384971431)) (node (lf 130305886822541) (lf 1130517864806744072) (lf 130305886822541) (lf 130305886822541)) (node (lf 7449944145) (lf 135249460641806) (lf 7449944145) (lf 7449944145))) (node (node (lf 936828446616682632) (lf 918841536568459288) (lf 936828446616682632) (lf 936828446616682632)) (node (lf 9076653868811560468630) (lf 7822284261949826400280) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 14295916693) (lf 1130538756467507222) (lf 14295916693) (lf 14295916693)) (node (lf 2105529) (lf 7674674279463350894614) (lf 2105529) (lf 2105529))) (node (node (lf 84122774184073) (lf 1144009973803499566) (lf 84122774184073) (lf 84122774184073)) (node (lf 12685058205) (lf 7896026211044618059816) (lf 12685058205) (lf 12685058205)) (node (lf 6241820701) (lf 936856485035114564) (lf 6241820701) (lf 6241820701)) (node (lf 3440925) (lf 17181769832) (lf 3440925) (lf 3440925)))) (node (node (node (lf 10000375941) (lf 3440993) (lf 10000375941) (lf 10000375941)) (node (lf 11342766217) (lf 1144030866671910996) (lf 11342766217) (lf 11342766217)) (node (lf 12101532530700077023300) (lf 9371909859828724056118) (lf 12101532530700077023300) (lf 12101532530700077023300)) (node (lf 16040911047) (lf 1153022668803866632) (lf 16040911047) (lf 16040911047))) (node (node (lf 9731940491) (lf 878297594512916496) (lf 9731940491) (lf 9731940491)) (node (lf 12282405043) (lf 7822338300747308433424) (lf 12282405043) (lf 12282405043)) (node (lf 1504262754050588686) (lf 882790748511567884) (lf 1504262754050588686) (lf 1504262754050588686)) (node (lf 2007157) (lf 8707908115977032499214) (lf 2007157) (lf 2007157))) (node (node (lf 46731190542357) (lf 810737553593761820) (lf 46731190542357) (lf 46731190542357)) (node (lf 106115288719541) (lf 6715371533333206204444) (lf 106115288719541) (lf 106115288719541)) (node (lf 14967038151) (lf 15838961772) (lf 14967038151) (lf 14967038151)) (node (lf 141304358887615) (lf 127554355527716) (lf 141304358887615) (lf 141304358887615))) (node (node (lf 10478164998020038557708) (lf 1008905279020367907) (lf 10478164998020038557708) (lf 10478164998020038557708)) (node (lf 12819292335) (lf 6715425586424339398702) (lf 12819292335) (lf 12819292335)) (node (lf 23623114844) (lf 1044949473161969744) (lf 23623114844) (lf 23623114844)) (node (lf 3211559) (lf 7231952429390097743908) (lf 3211559) (lf 3211559)))) (node (node (node (lf 9597689991) (lf 3375473) (lf 9597689991) (lf 9597689991)) (node (lf 1433771) (lf 7822104113566684741648) (lf 1433771) (lf 1433771)) (node (lf 15638077641) (lf 9371954901322555981888) (lf 15638077641) (lf 15638077641)) (node (lf 16040943819) (lf 1153052355618258952) (lf 16040943819) (lf 16040943819))) (node (node (lf 139279) (lf 954842291477438480) (lf 139279) (lf 139279)) (node (lf 99517816152213) (lf 9371648634557661675544) (lf 99517816152213) (lf 99517816152213)) (node (lf 5436448785) (lf 828747553117241358) (lf 5436448785) (lf 5436448785)) (node (lf 69826975031351) (lf 17181081620) (lf 69826975031351) (lf 69826975031351))) (node (node (lf 7822230220957885309074) (lf 963856087936163868) (lf 7822230220957885309074) (lf 7822230220957885309074)) (node (lf 516157) (lf 9371756723147742019612) (lf 516157) (lf 516157)) (node (lf 1843413) (lf 1044925283906158628) (lf 1843413) (lf 1843413)) (node (lf 3260675) (lf 114361557975096) (lf 3260675) (lf 3260675))) (node (node (lf 1351843) (lf 963877534855512118) (lf 1351843) (lf 1351843)) (node (lf 1597507) (lf 7822284274044454305838) (lf 1597507) (lf 1597507)) (node (lf 1990885) (lf 1130537662861443182) (lf 1990885) (lf 1990885)) (node (lf 3277113) (lf 1153022670817132582) (lf 3277113) (lf 3277113))))) (node (node (node (node (lf 1204357) (lf 3375433) (lf 1153049060304551992) (lf 1204357)) (node (lf 88859811084653856798556166) (lf 1144019869408149568) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 8412670172896167502018) (lf 8264961099116549947444) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 7315693605) (lf 90169080578056) (lf 7315693605) (lf 7315693605))) (node (node (lf 79791760605864921497911300) (lf 3219847) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (node (lf 11142112669538808283150) (lf 7084333429808762830864) (lf 11142112669538808283150) (lf 11142112669538808283150)) (node (lf 100344827939109294114947084) (lf 10402988040) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 7449960495) (lf 82472901722126) (lf 7449960495) (lf 7449960495))) (node (node (lf 1225023080250851340) (lf 878300893584719896) (lf 1225023080250851340) (lf 1225023080250851340)) (node (lf 105015777091751) (lf 7527082313574408159256) (lf 105015777091751) (lf 105015777091751)) (node (lf 8929188018558074372242) (lf 1130538756333289492) (lf 8929188018558074372242) (lf 8929188018558074372242)) (node (lf 16577896681) (lf 130851950936086) (lf 16577896681) (lf 16577896681))) (node (node (lf 7896026202252887867526) (lf 810743593928343587) (lf 7896026202252887867526) (lf 7896026202252887867526)) (node (lf 9224227824150015983770) (lf 7084333443002902364200) (lf 9224227824150015983770) (lf 9224227824150015983770)) (node (lf 2056403) (lf 1130512370469748792) (lf 2056403) (lf 2056403)) (node (lf 3457297) (lf 135253218738246) (lf 3457297) (lf 3457297)))) (node (node (node (lf 2483101701) (lf 3359063) (lf 8707908146763358076998) (lf 2483101701)) (node (lf 57727112241189) (lf 963882476215304259) (lf 57727112241189) (lf 57727112241189)) (node (lf 1035945575395639430) (lf 7379562420672666271798) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 7047274567) (lf 1153011673687425032) (lf 7047274567) (lf 7047274567))) (node (node (lf 2885787659) (lf 95668450910254) (lf 2885787659) (lf 2885787659)) (node (lf 1581231) (lf 8264961079325340647440) (lf 1581231) (lf 1581231)) (node (lf 8707854109071898132620) (lf 1071941932593037320) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 202317522370640) (lf 7231862345302922264590) (lf 202317522370640) (lf 202317522370640))) (node (node (lf 10109185075051545919507) (lf 963877532842246168) (lf 10109185075051545919507) (lf 10109185075051545919507)) (node (lf 31339772813337) (lf 7822320290746845429784) (lf 31339772813337) (lf 31339772813337)) (node (lf 14295802005) (lf 11141341222) (lf 14295802005) (lf 14295802005)) (node (lf 2056435) (lf 1153029266813255702) (lf 2056435) (lf 2056435))) (node (node (lf 12416393367) (lf 864790095440904244) (lf 12416393367) (lf 12416393367)) (node (lf 4362592303) (lf 7896071247040891846696) (lf 4362592303) (lf 4362592303)) (node (lf 15101305045) (lf 1130534361507938372) (lf 15101305045) (lf 15101305045)) (node (lf 3359007) (lf 17181802604) (lf 3359007) (lf 3359007)))) (node (node (node (lf 13221798021) (lf 3539297) (lf 13221798021) (lf 13221798021)) (node (lf 12416524453) (lf 1144031961552699459) (lf 12416524453) (lf 12416524453)) (node (lf 13490512069) (lf 7896107289032050409536) (lf 13490512069) (lf 13490512069)) (node (lf 15503777959) (lf 7674737322161552801800) (lf 15503777959) (lf 15503777959))) (node (node (lf 9731940485) (lf 819734301515366416) (lf 9731940485) (lf 9731940485)) (node (lf 16308953267) (lf 8265096187314162008080) (lf 16308953267) (lf 16308953267)) (node (lf 663629) (lf 1130531059214909452) (lf 663629) (lf 663629)) (node (lf 7852564533) (lf 1153003977911222292) (lf 7852564533) (lf 7852564533))) (node (node (lf 83418980840614172431630340) (lf 864780749122306076) (lf 83418980840614172431630340) (lf 83418980840614172431630340)) (node (lf 106115288719513) (lf 7822176177757792567324) (lf 106115288719513) (lf 106115288719513)) (node (lf 16577650839) (lf 16375832692) (lf 16577650839) (lf 16577650839)) (node (lf 9445881521099733975230) (lf 17181212708) (lf 9445881521099733975230) (lf 9445881521099733975230))) (node (node (lf 990895282651873428) (lf 1144013269854748707) (lf 990895282651873428) (lf 990895282651873428)) (node (lf 1441187619047702584) (lf 7822230230848925761582) (lf 1441187619047702584) (lf 1441187619047702584)) (node (lf 17248821471) (lf 1130537660848177232) (lf 17248821471) (lf 17248821471)) (node (lf 3162411) (lf 1153022670682914852) (lf 3162411) (lf 3162411)))) (node (node (node (lf 10134610055) (lf 3506545) (lf 10134610055) (lf 10134610055)) (node (lf 15772016811) (lf 6420169578360718196752) (lf 15772016811) (lf 15772016811)) (node (lf 8560226109437932765320) (lf 9371900862525073948744) (lf 8560226109437932765320) (lf 8560226109437932765320)) (node (lf 893035) (lf 90169349013516) (lf 893035) (lf 893035))) (node (node (lf 3154239495) (lf 963877532305375248) (lf 3154239495) (lf 3154239495)) (node (lf 134702322458773) (lf 7084306412609045069848) (lf 134702322458773) (lf 134702322458773)) (node (lf 123709085556937) (lf 1044920335231418382) (lf 123709085556937) (lf 123709085556937)) (node (lf 13798732086115580952630) (lf 1153022669609173012) (lf 13798732086115580952630) (lf 13798732086115580952630))) (node (node (lf 1237015) (lf 1008913529384468508) (lf 1237015) (lf 1237015)) (node (lf 417835) (lf 7822284264148849655836) (lf 417835) (lf 417835)) (node (lf 1843401) (lf 140754334023716) (lf 1843401) (lf 1843401)) (node (lf 3350935) (lf 134152767569976) (lf 3350935) (lf 3350935))) (node (node (lf 10773348927599102173218) (lf 1144014371850010678) (lf 10773348927599102173218) (lf 10773348927599102173218)) (node (lf 680003) (lf 7527172397661583638574) (lf 680003) (lf 680003)) (node (lf 1990887) (lf 140754334695542) (lf 1990887) (lf 1990887)) (node (lf 3522875) (lf 9003056034351061729318) (lf 3522875) (lf 3522875))))) (node (node (node (node (lf 1204359) (lf 3440973) (lf 8707755023276515573828) (lf 1204359)) (node (lf 127005875314855) (lf 954873077803057219) (lf 127005875314855) (lf 127005875314855)) (node (lf 8412670172895966150788) (lf 8265006135112823734324) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 15906709733) (lf 108860778528776) (lf 15906709733) (lf 15906709733))) (node (node (lf 84122371432583) (lf 3441021) (lf 84122371432583) (lf 84122371432583)) (node (lf 11745452199) (lf 8264925050528321617936) (lf 11745452199) (lf 11745452199)) (node (lf 114912724082829) (lf 747682759421771784) (lf 114912724082829) (lf 114912724082829)) (node (lf 139654017663206) (lf 91268994875406) (lf 139654017663206) (lf 139654017663206))) (node (node (lf 9731956877) (lf 864774695634100248) (lf 9731956877) (lf 9731956877)) (node (lf 100617327796375) (lf 7084369463003828371480) (lf 100617327796375) (lf 100617327796375)) (node (lf 64327135158293) (lf 1130494776001740822) (lf 64327135158293) (lf 64327135158293)) (node (lf 2023657) (lf 6125057705276382412822) (lf 2023657) (lf 2023657))) (node (node (lf 13745439023113) (lf 864786796906020910) (lf 13745439023113) (lf 13745439023113)) (node (lf 532541) (lf 9371729708147047514152) (lf 532541) (lf 532541)) (node (lf 9224371956932425629850) (lf 1130531062167699512) (lf 9224371956932425629850) (lf 9224371956932425629850)) (node (lf 3326229) (lf 130855843250256) (lf 3326229) (lf 3326229)))) (node (node (node (lf 4630618117) (lf 3359067) (lf 8707908152260916215888) (lf 4630618117)) (node (lf 31338833158153) (lf 1008918479804039244) (lf 31338833158153) (lf 31338833158153)) (node (lf 40136939708425) (lf 8265006136212335362102) (lf 40136939708425) (lf 40136939708425)) (node (lf 7986798663) (lf 8707610875103090622472) (lf 7986798663) (lf 7986798663))) (node (node (lf 13624270987) (lf 734170311808974864) (lf 13624270987) (lf 13624270987)) (node (lf 12953444497) (lf 7822284257551779889168) (lf 12953444497) (lf 12953444497)) (node (lf 5436399631) (lf 140754333794312) (lf 5436399631) (lf 5436399631)) (node (lf 7852679251) (lf 8781388847497343172622) (lf 7852679251) (lf 7852679251))) (node (node (lf 14161207443) (lf 1144003925751349272) (lf 14161207443) (lf 14161207443)) (node (lf 35737953542185) (lf 8265060162915189489688) (lf 35737953542185) (lf 35737953542185)) (node (lf 47834326425623) (lf 13154607172) (lf 47834326425623) (lf 47834326425623)) (node (lf 208914994659388) (lf 1153035863883120662) (lf 208914994659388) (lf 208914994659388))) (node (node (lf 12416393353) (lf 900818886352986164) (lf 12416393353) (lf 12416393353)) (node (lf 516151) (lf 8265042157312772997160) (lf 516151) (lf 516151)) (node (lf 14832803997) (lf 1130517868967493702) (lf 14832803997) (lf 14832803997)) (node (lf 3490079) (lf 17181868148) (lf 3490079) (lf 3490079)))) (node (node (node (lf 2617319431) (lf 3309923) (lf 2617319431) (lf 2617319431)) (node (lf 128104447385737) (lf 5756068777307456864272) (lf 128104447385737) (lf 128104447385737)) (node (lf 15638012103) (lf 7896125303430559924288) (lf 15638012103) (lf 15638012103)) (node (lf 7047028777) (lf 8560226073697495678984) (lf 7047028777) (lf 7047028777))) (node (node (lf 10537246853) (lf 900799095143424016) (lf 10537246853) (lf 10537246853)) (node (lf 31339638464533) (lf 9371954874934276915216) (lf 31339638464533) (lf 31339638464533)) (node (lf 5436416017) (lf 1130538755796418572) (lf 5436416017) (lf 5436416017)) (node (lf 16443547829) (lf 107762072190996) (lf 16443547829) (lf 16443547829))) (node (node (lf 99516339658901) (lf 900827138327379996) (lf 99516339658901) (lf 99516339658901)) (node (lf 106115288703129) (lf 6715398554930970476572) (lf 106115288703129) (lf 106115288703129)) (node (lf 1761493) (lf 2097307) (lf 1761493) (lf 1761493)) (node (lf 17249067201) (lf 114360350015526) (lf 17249067201) (lf 17249067201))) (node (node (lf 19193643030) (lf 878307492667850806) (lf 19193643030) (lf 19193643030)) (node (lf 175926223028280) (lf 7084369475098456277038) (lf 175926223028280) (lf 175926223028280)) (node (lf 1153045214564942032) (lf 1071984265065775208) (lf 1153045214564942032) (lf 1153045214564942032)) (node (lf 3457327) (lf 8781541981979301953572) (lf 3457327) (lf 3457327)))) (node (node (node (lf 13355901063) (lf 3228021) (lf 13355901063) (lf 13355901063)) (node (lf 11476967565) (lf 7822122127965194256400) (lf 11476967565) (lf 11476967565)) (node (lf 13758980235) (lf 8265096220299510841420) (lf 13758980235) (lf 13758980235)) (node (lf 15906726093) (lf 108861046964236) (lf 15906726093) (lf 15906726093))) (node (node (lf 79174434898054) (lf 1008913528579162128) (lf 79174434898054) (lf 79174434898054)) (node (lf 9002839869819446395028) (lf 9371702677753190219800) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 1008921229187940496) (lf 1130485979774369812) (lf 1008921229187940496) (lf 1008921229187940496)) (node (lf 17114783975) (lf 8707800032884510294036) (lf 17114783975) (lf 17114783975))) (node (node (lf 3691175955) (lf 783718705078321192) (lf 3691175955) (lf 3691175955)) (node (lf 1548459) (lf 7527172387765978988572) (lf 1548459) (lf 1548459)) (node (lf 1008923978503880856) (lf 1130512369261789222) (lf 1008923978503880856) (lf 1008923978503880856)) (node (lf 3514795) (lf 114362363281476) (lf 3514795) (lf 3514795))) (node (node (lf 12148088997) (lf 918839888039215168) (lf 12148088997) (lf 12148088997)) (node (lf 1728707) (lf 9371846805035894243374) (lf 1728707) (lf 1728707)) (node (lf 1925315) (lf 81372987424776) (lf 1925315) (lf 1925315)) (node (lf 3473729) (lf 8560172056890246201400) (lf 3473729) (lf 3473729)))))) (node (node (node (node (node (lf 286727) (lf 3195205) (lf 8560226100085774745656) (lf 286727)) (node (lf 1368103) (lf 963875879145439267) (lf 1368103) (lf 1368103)) (node (lf 97926681079912863791333380) (lf 9371900848231422787630) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 1876069) (lf 82472499068936) (lf 1876069) (lf 1876069))) (node (node (lf 40133315338247) (lf 3211639) (lf 40133315338247) (lf 40133315338247)) (node (lf 1941693) (lf 6715371526736136437776) (lf 1941693) (lf 1941693)) (node (lf 59928820162629) (lf 9371954912317672259668) (lf 59928820162629) (lf 59928820162629)) (node (lf 8523735143) (lf 135249326424076) (lf 8523735143) (lf 8523735143))) (node (node (lf 1187857) (lf 702645109250031640) (lf 1187857) (lf 1187857)) (node (lf 31339772698647) (lf 7527055291976643887128) (lf 31339772698647) (lf 31339772698647)) (node (lf 1728595) (lf 1130504671472320532) (lf 1728595) (lf 1728595)) (node (lf 140204310421719) (lf 91269531746326) (lf 140204310421719) (lf 140204310421719))) (node (node (lf 84023517546404981246148614) (lf 918826693899681832) (lf 84023517546404981246148614) (lf 84023517546404981246148614)) (node (lf 1564827) (lf 7896125283639350624284) (lf 1564827) (lf 1564827)) (node (lf 1810635) (lf 1071947981182058534) (lf 1810635) (lf 1810635)) (node (lf 3293449) (lf 135253084520516) (lf 3293449) (lf 3293449)))) (node (node (node (lf 1597579) (lf 3457359) (lf 8707908145663846449220) (lf 1597579)) (node (lf 8486322024707362447522) (lf 1008916274136809507) (lf 8486322024707362447522) (lf 8486322024707362447522)) (node (lf 6912794631) (lf 7896125296833490157620) (lf 6912794631) (lf 6912794631)) (node (lf 15906676901) (lf 134149546344456) (lf 15906676901) (lf 15906676901))) (node (node (lf 7379382255801213173892) (lf 3383707) (lf 7379382255801213173892) (lf 7379382255801213173892)) (node (lf 16040583343) (lf 7896017190651223769104) (lf 16040583343) (lf 16040583343)) (node (lf 114912724033677) (lf 891797947497889800) (lf 114912724033677) (lf 114912724033677)) (node (lf 1144045712696983726) (lf 127552879132686) (lf 1144045712696983726) (lf 1144045712696983726))) (node (node (lf 114908697043081) (lf 900803493190197272) (lf 114908697043081) (lf 114908697043081)) (node (lf 9076653869361651925142) (lf 9371765728147973521432) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 12544308438262509879316) (lf 1130533258909286422) (lf 12544308438262509879316) (lf 12544308438262509879316)) (node (lf 2007225) (lf 9076536757075279380502) (lf 2007225) (lf 2007225))) (node (node (lf 1261021641035644936) (lf 1008901984982138926) (lf 1261021641035644936) (lf 1261021641035644936)) (node (lf 1581245) (lf 7379517376979811090472) (lf 1581245) (lf 1581245)) (node (lf 6510321693) (lf 1130538758749208632) (lf 6510321693) (lf 6510321693)) (node (lf 3424537) (lf 130857453863016) (lf 3424537) (lf 3424537)))) (node (node (node (lf 10000343173) (lf 3318163) (lf 10000343173) (lf 10000343173)) (node (lf 101716168335525) (lf 1008922877850550356) (lf 101716168335525) (lf 101716168335525)) (node (lf 44535120437257) (lf 7896125297933001785398) (lf 44535120437257) (lf 44535120437257)) (node (lf 15638257863) (lf 8560117987306438590472) (lf 15638257863) (lf 15638257863))) (node (node (lf 42333143965709) (lf 756694357259911184) (lf 42333143965709) (lf 42333143965709)) (node (lf 105564794585232) (lf 7822320286348798918672) (lf 105564794585232) (lf 105564794585232)) (node (lf 7449665551) (lf 16845471756) (lf 7449665551) (lf 7449665551)) (node (lf 16577880275) (lf 7674737325460087685134) (lf 16577880275) (lf 16577880275))) (node (node (lf 46731190509587) (lf 783715955829489692) (lf 46731190509587) (lf 46731190509587)) (node (lf 11511056563710617616408) (lf 9371954879332323426328) (lf 11511056563710617616408) (lf 11511056563710617616408)) (node (lf 1540295949585891350) (lf 16846028880) (lf 1540295949585891350) (lf 1540295949585891350)) (node (lf 210015244632126) (lf 107763145932836) (lf 210015244632126) (lf 210015244632126))) (node (node (lf 1286173) (lf 954870335466537012) (lf 1286173) (lf 1286173)) (node (lf 12953575607) (lf 8265096200508301541416) (lf 12953575607) (lf 12953575607)) (node (lf 1843297) (lf 1130537660177088582) (lf 1843297) (lf 1843297)) (node (lf 3309861) (lf 8707610890496253411364) (lf 3309861) (lf 3309861)))) (node (node (node (lf 2617434119) (lf 3309929) (lf 2617434119) (lf 2617434119)) (node (lf 3154468875) (lf 7084234350616960499728) (lf 3154468875) (lf 3154468875)) (node (lf 15638012101) (lf 9371900858127027437632) (lf 15638012101) (lf 15638012101)) (node (lf 7449976939) (lf 9003056017858387312648) (lf 7449976939) (lf 7449976939))) (node (node (lf 1171471) (lf 918813493921603600) (lf 1171471) (lf 1171471)) (node (lf 93091568025198314593337364) (lf 7379400274593406222360) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 5436448841) (lf 16845488142) (lf 5436448841) (lf 5436448841)) (node (lf 69826975260727) (lf 130851816718356) (lf 69826975260727) (lf 69826975260727))) (node (node (lf 117110136348821) (lf 954848888547205148) (lf 117110136348821) (lf 117110136348821)) (node (lf 12953526425) (lf 7084360458003596869660) (lf 12953526425) (lf 12953526425)) (node (lf 14430052505) (lf 1130504672546062372) (lf 14430052505) (lf 14430052505)) (node (lf 3187075) (lf 17181229094) (lf 3187075) (lf 3187075))) (node (node (lf 319523) (lf 954863182198366262) (lf 319523) (lf 319523)) (node (lf 17248559293) (lf 9371765740242601426990) (lf 17248559293) (lf 17248559293)) (node (lf 106994141370981130044981282) (lf 1130534364192292972) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 3424567) (lf 8560118003799113007142) (lf 3424567) (lf 3424567))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3342661) (lf 8707908139066776682552) (lf 77978150488493595035746308)) (node (lf 56628003266567) (lf 1008911880586788928) (lf 56628003266567) (lf 56628003266567)) (node (lf 125907840344261) (lf 7084369478396991160372) (lf 125907840344261) (lf 125907840344261)) (node (lf 7047258149) (lf 7674521149379438624776) (lf 7047258149) (lf 7047258149))) (node (node (lf 40134926016521) (lf 3342711) (lf 40134926016521) (lf 40134926016521)) (node (lf 1433647) (lf 8264898028930557345808) (lf 1433647) (lf 1433647)) (node (lf 100344827939109294114947140) (lf 1130481580922486792) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (node (lf 8523735087) (lf 1153035863212032012) (lf 8523735087) (lf 8523735087))) (node (node (lf 44531361882121) (lf 783715955561054232) (lf 44531361882121) (lf 44531361882121)) (node (lf 93694038668630720082395158) (lf 6715425574329711493144) (lf 93694038668630720082395158) (lf 93694038668630720082395158)) (node (lf 14295916691) (lf 1130533258775068692) (lf 14295916691) (lf 14295916691)) (node (lf 140204310192311) (lf 114359276273686) (lf 140204310192311) (lf 140204310192311))) (node (node (lf 819738705199775878) (lf 1008898681950724136) (lf 819738705199775878) (lf 819738705199775878)) (node (lf 2056371) (lf 9371909845535072895004) (lf 2056371) (lf 2056371)) (node (lf 2056415) (lf 140754334040102) (lf 2056415) (lf 2056415)) (node (lf 3260685) (lf 129755660517446) (lf 3260685) (lf 3260685)))) (node (node (node (lf 1089541) (lf 3375445) (lf 8707800060372300988486) (lf 1089541)) (node (lf 1384489) (lf 954875282128011340) (lf 1384489) (lf 1384489)) (node (lf 963880284776317062) (lf 8265105214304626065460) (lf 963880284776317062) (lf 963880284776317062)) (node (lf 1892455) (lf 6789140484234552836104) (lf 1892455) (lf 1892455))) (node (node (lf 7379454317793767399556) (lf 3506559) (lf 7379454317793767399556) (lf 7379454317793767399556)) (node (lf 131403384938639) (lf 7379517363785671557136) (lf 131403384938639) (lf 131403384938639)) (node (lf 8707854109071898132676) (lf 1044920334828765192) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 7315726417) (lf 17181032462) (lf 7315726417) (lf 7315726417))) (node (node (lf 1204243) (lf 954852741401444376) (lf 1204243) (lf 1204243)) (node (lf 1515577) (lf 7896071238244798824472) (lf 1515577) (lf 1515577)) (node (lf 14832804037) (lf 140754333909014) (lf 14832804037) (lf 14832804037)) (node (lf 1908921) (lf 1153022669743390742) (lf 1908921) (lf 1908921))) (node (node (lf 10268893333) (lf 1144021519413788718) (lf 10268893333) (lf 10268893333)) (node (lf 1548445) (lf 8264961092519480180776) (lf 1548445) (lf 1548445)) (node (lf 761933) (lf 1130517868833275972) (lf 761933) (lf 761933)) (node (lf 3473693) (lf 130857722298476) (lf 3473693) (lf 3473693)))) (node (node (node (lf 13221601413) (lf 3473761) (lf 13221601413) (lf 13221601413)) (node (lf 15637749927) (lf 1008923970718318659) (lf 15637749927) (lf 15637749927)) (node (lf 12101424440460528091144) (lf 9371954895824997842998) (lf 12101424440460528091144) (lf 12101424440460528091144)) (node (lf 16040911015) (lf 7674728314962298044424) (lf 16040911015) (lf 16040911015))) (node (node (lf 10537246859) (lf 810737552788455440) (lf 10537246859) (lf 10537246859)) (node (lf 12148170899) (lf 8265060158517142978576) (lf 12148170899) (lf 12148170899)) (node (lf 1504262754050555918) (lf 1130512367516958732) (lf 1504262754050555918) (lf 1504262754050555918)) (node (lf 7852679253) (lf 1153049057485979662) (lf 7852679253) (lf 7852679253))) (node (node (lf 46732801155093) (lf 878300893853155356) (lf 46732801155093) (lf 46732801155093)) (node (lf 101717107974313) (lf 7084306414808068325404) (lf 101717107974313) (lf 101717107974313)) (node (lf 14967038103) (lf 16846258284) (lf 14967038103) (lf 14967038103)) (node (lf 140204310388927) (lf 129753378816036) (lf 140204310388927) (lf 140204310388927))) (node (node (lf 121506572181645) (lf 1008905283517022260) (lf 121506572181645) (lf 121506572181645)) (node (lf 17114325175) (lf 7084360467899201519662) (lf 17114325175) (lf 17114325175)) (node (lf 193520556802128) (lf 1130531063778312272) (lf 193520556802128) (lf 193520556802128)) (node (lf 3260711) (lf 7305739405685070168100) (lf 3260711) (lf 3260711)))) (node (node (node (lf 10134560903) (lf 3408241) (lf 10134560903) (lf 10134560903)) (node (lf 1400971) (lf 7895891089861657165840) (lf 1400971) (lf 1400971)) (node (lf 14027399305) (lf 8265060189303468556360) (lf 14027399305) (lf 14027399305)) (node (lf 16040943787) (lf 78074720927756) (lf 16040943787) (lf 16040943787))) (node (node (lf 3154255887) (lf 954870333050617872) (lf 3154255887) (lf 3154255887)) (node (lf 103916265447573) (lf 6420223625954293252120) (lf 103916265447573) (lf 103916265447573)) (node (lf 6510223433) (lf 1130511268139532302) (lf 6510223433) (lf 6510223433)) (node (lf 13798732086116386390102) (lf 6789140490831622602772) (lf 13798732086116386390102) (lf 13798732086116386390102))) (node (node (lf 7822230218758660702340) (lf 963877533110681628) (lf 7822230218758660702340) (lf 7822230218758660702340)) (node (lf 499763) (lf 7084369465202851627036) (lf 499763) (lf 499763)) (node (lf 15101239449) (lf 1071946881670430756) (lf 15101239449) (lf 15101239449)) (node (lf 3293443) (lf 127555697705016) (lf 3293443) (lf 3293443))) (node (node (lf 1368227) (lf 1008906383028650038) (lf 1368227) (lf 1368227)) (node (lf 565315) (lf 7896071250339426730030) (lf 565315) (lf 565315)) (node (lf 1876163) (lf 1130538762373087342) (lf 1876163) (lf 1876163)) (node (lf 3326265) (lf 1153029267886997542) (lf 3326265) (lf 3326265))))) (node (node (node (node (lf 1335429) (lf 3457353) (lf 8781713129760258621496) (lf 1335429)) (node (lf 88859811120682653817520134) (lf 1144021520621748288) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 7822338331541218279556) (lf 7379562419573154644020) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 7852564549) (lf 91268592222216) (lf 7852564549) (lf 7852564549))) (node (node (lf 79791760605869319544422404) (lf 3375485) (lf 79791760605869319544422404) (lf 79791760605869319544422404)) (node (lf 11142328842320922066958) (lf 7379481334988652527632) (lf 11142328842320922066958) (lf 11142328842320922066958)) (node (lf 100344827939109294114897932) (lf 16845438984) (lf 100344827939109294114897932) (lf 100344827939109294114897932)) (node (lf 8523735087) (lf 6051207674188580175886) (lf 8523735087) (lf 8523735087))) (node (node (lf 1225023080250851336) (lf 819744752580083736) (lf 1225023080250851336) (lf 1225023080250851336)) (node (lf 105015777091735) (lf 7896017195049270280216) (lf 105015777091735) (lf 105015777091735)) (node (lf 1744981) (lf 140754333892628) (lf 1744981) (lf 1744981)) (node (lf 2023669) (lf 134150485868566) (lf 2023669) (lf 2023669))) (node (node (lf 963870386017198214) (lf 810743601377476654) (lf 963870386017198214) (lf 963870386017198214)) (node (lf 1548349) (lf 7379481348182792060968) (lf 1548349) (lf 1548349)) (node (lf 1728667) (lf 936849887965347896) (lf 1728667) (lf 1728667)) (node (lf 3522835) (lf 17181491270) (lf 3522835) (lf 3522835)))) (node (node (node (lf 4630585349) (lf 3408215) (lf 9003056051943247773766) (lf 4630585349)) (node (lf 31338833174537) (lf 963882483530252364) (lf 31338833174537) (lf 31338833174537)) (node (lf 1646665) (lf 7527136373262611120182) (lf 1646665) (lf 1646665)) (node (lf 7047274535) (lf 6789149491433807593480) (lf 7047274535) (lf 7047274535))) (node (node (lf 9597722763) (lf 98966985793588) (lf 9597722763) (lf 9597722763)) (node (lf 1433745) (lf 9371765723749927010320) (lf 1433745) (lf 1433745)) (node (lf 8707854107422429315212) (lf 1130534357481406472) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 202317522337872) (lf 7305649321597894688782) (lf 202317522337872) (lf 202317522337872))) (node (node (lf 10134659219) (lf 1008895936929988632) (lf 10134659219) (lf 10134659219)) (node (lf 35737953558569) (lf 7896107267041817853976) (lf 35737953558569) (lf 35737953558569)) (node (lf 134704470204565) (lf 16845684774) (lf 134704470204565) (lf 134704470204565)) (node (lf 2056427) (lf 1153030366324899862) (lf 2056427) (lf 2056427))) (node (node (lf 101715094446217) (lf 864790088998453300) (lf 101715094446217) (lf 101715094446217)) (node (lf 532543) (lf 8265006128515753967656) (lf 532543) (lf 532543)) (node (lf 15101305037) (lf 1130537660042870852) (lf 15101305037) (lf 15101305037)) (node (lf 3408159) (lf 135255903092846) (lf 3408159) (lf 3408159)))) (node (node (node (lf 1105927) (lf 3162467) (lf 1105927) (lf 1105927)) (node (lf 11342749833) (lf 1144031966183538774) (lf 11342749833) (lf 11342749833)) (node (lf 110514274869385) (lf 8265042170506912530496) (lf 110514274869385) (lf 110514274869385)) (node (lf 9076870068535266164902) (lf 8560181037701221892104) (lf 9076870068535266164902) (lf 9076870068535266164902))) (node (node (lf 10537279629) (lf 878301992559493136) (lf 10537279629) (lf 10537279629)) (node (lf 8929043885775664726162) (lf 9371900831738748370960) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 5436448785) (lf 1130533258238197772) (lf 5436448785) (lf 5436448785)) (node (lf 7852433461) (lf 90169885884436) (lf 7852433461) (lf 7852433461))) (node (node (lf 99516071190675) (lf 864776894858919964) (lf 99516071190675) (lf 99516071190675)) (node (lf 12953526455) (lf 7895963154052764991516) (lf 12953526455) (lf 12953526455)) (node (lf 135804116066455) (lf 16846323828) (lf 135804116066455) (lf 135804116066455)) (node (lf 9445881521099197104318) (lf 101166210285606) (lf 9445881521099197104318) (lf 9445881521099197104318))) (node (node (lf 990895282651873420) (lf 1144013272338382900) (lf 990895282651873420) (lf 990895282651873420)) (node (lf 1441187619047702584) (lf 7896017207143898185774) (lf 1441187619047702584) (lf 1441187619047702584)) (node (lf 15101305041) (lf 1130538760359821392) (lf 15101305041) (lf 15101305041)) (node (lf 3309867) (lf 7305793448880598712356) (lf 3309867) (lf 3309867)))) (node (node (node (lf 11208351879) (lf 3424627) (lf 11208351879) (lf 11208351879)) (node (lf 1400997) (lf 6641530507245635469328) (lf 1400997) (lf 1400997)) (node (lf 1663051) (lf 8265105225299742343240) (lf 1663051) (lf 1663051)) (node (lf 7315742797) (lf 91268860657676) (lf 7315742797) (lf 7315742797))) (node (node (lf 122887) (lf 1008885487810928656) (lf 122887) (lf 122887)) (node (lf 6936804533563976614036) (lf 7527028270378879615000) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 114912724066449) (lf 1130531059349127182) (lf 114912724066449) (lf 114912724066449)) (node (lf 17114783987) (lf 7674737328758622568468) (lf 17114783987) (lf 17114783987))) (node (node (lf 3691192343) (lf 1144003926019784732) (lf 3691192343) (lf 3691192343)) (node (lf 1414164371881738282) (lf 7896071240443822080028) (lf 1414164371881738282) (lf 1414164371881738282)) (node (lf 15101141145) (lf 828753601303609382) (lf 15101141145) (lf 15101141145)) (node (lf 3416479) (lf 135252279214136) (lf 3416479) (lf 3416479))) (node (node (lf 10773348921001831055364) (lf 1144014369366499382) (lf 10773348921001831055364) (lf 10773348921001831055364)) (node (lf 1614019) (lf 7822320302841473335342) (lf 1614019) (lf 1614019)) (node (lf 1892547) (lf 76974940848136) (lf 1892547) (lf 1892547)) (node (lf 3350935) (lf 1153052357631524902) (lf 3350935) (lf 3350935))))) (node (node (node (node (lf 1335431) (lf 3457357) (lf 1153030369411907652) (lf 1335431)) (node (lf 100617059360903) (lf 954873085252239432) (lf 100617059360903) (lf 100617059360903)) (node (lf 1630279) (lf 9371810779537410097204) (lf 1630279) (lf 1630279)) (node (lf 15638241477) (lf 114358336749576) (lf 15638241477) (lf 15638241477))) (node (node (lf 110510650499207) (lf 3473789) (lf 110510650499207) (lf 110510650499207)) (node (lf 11745452175) (lf 9371729694952907980816) (lf 11745452175) (lf 11745452175)) (node (lf 130305886871749) (lf 1130494775062216712) (lf 130305886871749) (lf 130305886871749)) (node (lf 1144045712696983726) (lf 101164599672846) (lf 1144045712696983726) (lf 1144045712696983726))) (node (node (lf 9731956873) (lf 864780748853870616) (lf 9731956873) (lf 9731956873)) (node (lf 105015642742935) (lf 7379517368183718068248) (lf 105015642742935) (lf 105015642742935)) (node (lf 51132995510293) (lf 1130504671606538262) (lf 51132995510293) (lf 51132995510293)) (node (lf 2023609) (lf 6789140491931134230550) (lf 2023609) (lf 2023609))) (node (node (lf 31337759301653) (lf 900827139535339566) (lf 31337759301653) (lf 31337759301653)) (node (lf 4094074909) (lf 7379508369780556333096) (lf 4094074909) (lf 4094074909)) (node (lf 1810525) (lf 1130533261190987832) (lf 1810525) (lf 1810525)) (node (lf 3162391) (lf 134154378182736) (lf 3162391) (lf 3162391)))) (node (node (node (lf 2483200005) (lf 3391835) (lf 8781695128555888640080) (lf 2483200005)) (node (lf 57728185999397) (lf 963886874261880899) (lf 57728185999397) (lf 57728185999397)) (node (lf 57729796874311) (lf 9371810780636921724982) (lf 57729796874311) (lf 57729796874311)) (node (lf 7986798631) (lf 1153012773199069192) (lf 7986798631) (lf 7986798631))) (node (node (lf 7453250302387237781643) (lf 684626312694005776) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 1581225) (lf 7896071233846752313360) (lf 1581225) (lf 1581225)) (node (lf 7449747471) (lf 1130481581190922252) (lf 7449747471) (lf 7449747471)) (node (lf 7852679219) (lf 9002749776382260445198) (lf 7852679219) (lf 7852679219))) (node (node (lf 7748434236364146507923) (lf 1143997876692082712) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 35737953542169) (lf 9371864807339775852568) (lf 35737953542169) (lf 35737953542169)) (node (lf 65426781003799) (lf 16845930564) (lf 65426781003799) (lf 65426781003799)) (node (lf 208914457788476) (lf 8707908120375079010326) (lf 208914457788476) (lf 208914457788476))) (node (node (lf 828746454143238280) (lf 900827139937992756) (lf 828746454143238280) (lf 828746454143238280)) (node (lf 8523341879) (lf 9371846801737359360040) (lf 8523341879) (lf 8523341879)) (node (lf 14832738461) (lf 1044943975603830854) (lf 14832738461) (lf 14832738461)) (node (lf 3522847) (lf 17181884534) (lf 3522847) (lf 3522847)))) (node (node (node (lf 4764803079) (lf 3342691) (lf 4764803079) (lf 4764803079)) (node (lf 12416524425) (lf 6198790635077291409424) (lf 12416524425) (lf 12416524425)) (node (lf 13490512009) (lf 8265060184905422045248) (lf 13490512009) (lf 13490512009)) (node (lf 13282128667113555558440) (lf 8707800026287440527368) (lf 13282128667113555558440) (lf 13282128667113555558440))) (node (node (lf 112710479093893) (lf 900799095143686160) (lf 112710479093893) (lf 112710479093893)) (node (lf 64325255864357) (lf 6198808653873847435288) (lf 64325255864357) (lf 64325255864357)) (node (lf 794705) (lf 140747891376140) (lf 794705) (lf 794705)) (node (lf 16443416757) (lf 108861583835156) (lf 16443416757) (lf 16443416757))) (node (node (lf 117108525703317) (lf 918823944650850332) (lf 117108525703317) (lf 117108525703317)) (node (lf 12953526453) (lf 7084333436405832597532) (lf 12953526453) (lf 12953526453)) (node (lf 14430150809) (lf 2097403) (lf 14430150809) (lf 14430150809)) (node (lf 141304358772929) (lf 127554489745446) (lf 141304358772929) (lf 141304358772929))) (node (node (lf 19193643022) (lf 900819985864613942) (lf 19193643022) (lf 19193643022)) (node (lf 175926223011896) (lf 7379517380278345973806) (lf 175926223011896) (lf 175926223011896)) (node (lf 942181) (lf 1130534363923857512) (lf 942181) (lf 942181)) (node (lf 3506479) (lf 1153030367264423972) (lf 3506479) (lf 3506479)))) (node (node (node (lf 13356032135) (lf 3277173) (lf 13356032135) (lf 13356032135)) (node (lf 1548453) (lf 7895909104260166680592) (lf 1548453) (lf 1548453)) (node (lf 1053954476615417994) (lf 9371900864724097204300) (lf 1053954476615417994) (lf 1053954476615417994)) (node (lf 15906676941) (lf 114358605185036) (lf 15906676941) (lf 15906676941))) (node (node (lf 783705509597364358) (lf 1144003925214478352) (lf 783705509597364358) (lf 783705509597364358)) (node (lf 9002857884217955877012) (lf 6641611576436974796824) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 114912656949392) (lf 10403086356) (lf 114912656949392) (lf 114912656949392)) (node (lf 17114783959) (lf 1153035863748902932) (lf 17114783959) (lf 17114783959))) (node (node (lf 5838659603) (lf 878300894658461736) (lf 5838659603) (lf 5838659603)) (node (lf 1548443) (lf 7822320292945868685340) (lf 1548443) (lf 1548443)) (node (lf 761931) (lf 1130517866820010022) (lf 761931) (lf 761931)) (node (lf 3547567) (lf 127556503011396) (lf 3547567) (lf 3547567))) (node (node (lf 125906229469349) (lf 918841539252813888) (lf 125906229469349) (lf 125906229469349)) (node (lf 1613893) (lf 7822338317239982850094) (lf 1613893) (lf 1613893)) (node (lf 1925283) (lf 7305577260705321746440) (lf 1925283) (lf 1925283)) (node (lf 3506497) (lf 1153029269094957112) (lf 3506497) (lf 3506497)))))))
set_option maxRecDepth 524288 in
private def p28346 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x68418391370131460e0de825f015946061548100a2ff219c32f516d860e0b843f4916c850b14d40b54279850a09e41ca517d908e1f42353c6090cbd153e32587110bf61a9a2a5c54f0a9616728bdd11d10c1449e1fc8457224d435603f90d4a2f318a42999128a1030fdc840400380b6061c0018096a2ef0c348b651758c7a15042145173a2b2017c43380970f0f211c3c3432b836601bc055432986520e0c195511383ca444a8b6c1e722d945c600a8011031d45be0088190a26b079c11b8215226a025a8b6c63700ce085a216c3f9085945ae0f38131033e0c1c10b9169830e1f3c3d0c86b0f41459e03c843086031bfc380819285fb0c041bd82fca2cb41740ee50bf80fe42fa0cbc5510859064e0cb801d032543de38090f6a2c7458c8b28f4d047a3dba8b2c24104863d128b1ce211c3208fc70a51619f7a3d541718eeca2bf37f471382e31c2945761db9104a2b704dc0b440d18046034484251598c6a197a8abc3cd0645455609b8190a017138c8aa5009a00e402c3549008a2ab03bc3488ec8a2a71ccc35141f783ca00ec0fb46c9816e03ea16bd0a3072a1b2416b47f586ee200c3fa515191561f9e44887e6a29f16f41ef514d8e66428a0ebc1c103ad452e1e4869ea29302dc072487b912a21ea8a3c309042d451600f8604a2870a943505141854e1d3434f513f87e201ac214487f90d621fa89ec2cd072944ee029816aa27307bc3278604a26f085c89ad07d0f0104f609e854b0a2944ce04a87c38f8644c644a8782a25f41f4430512d889610fc654512b9b4a0b746894833912220ca894c3f708d2449e025841aa24b181439a86c70b39226600787c111261d923bbc8990eee448e42585cca243169439c511f87de101a88ec8931021446e1848ba6a23307940fb51158e6a445288bc3ef0c1a111420351158d8a1672889c2dd0c1e00fc0fc47e986921f2c44987e8a22304dc0b55105a20a1732887c7330b8a1c3c3aa510d877a05dc0ee510b878203e40ef510987961ccc37b875d0ea943be1da90eea20f173c882c3db2207214442987fe892f170c8814493892615fc24b506d8b5e19ec83651038e661d7c1e5875682e7151c0b6c7790f7102be0b6801502e502b605780110159440603780aca1ff014c20b476b8046007407e4769801e1dac3b450fd8cda11fa21ac07d086943ee2e790f98e8e43ae82d88488f9321343d3c8910f4d10d61fc85570ca210d23bac3d10eb1021e30f8414800f017402f8059020e001c7518f5b00ae021a081c60f03ed001e083805b00ba016402b80071d2a3c1c043c2a3020502161fc87c8800f043c083805d00b2015c00390eb1d4a040c0428e9d05523d8a042c2a505463aaa003c10f010a021c02e805900ae001c00090eb1d4a3d7415181ef0caa0aac1148f99048a18c43ba8f4aa1ef0f3c3a942ab83de19241278228817702ec15580faa1eb16ec25a50f3859a0c92878c05302dd43be1ce83da8fd7437c3f550ed912621823acc7330eb11fb643587ec8eeb183c3ba50eb80ae10be1fc842ea1d30fdc0f680550059439e872865e8ee31dc444050e5a1be218a871c62d00aa1062870c8471019437e44a87c2a1bb0cc4578442f8aa6116421748698c8e43623e4c55308b210ca3bac65f10d207dc3ba87c88f3b1dd43ce40bf838a02fa85cc2a1053a0e5205ec0bd01f91ed685c87b4a1b70fe421750d987f210c286ac3f921a91dfe3df85cf0efe2152867d0cf0f69435e26590738ef61eea413d073104d435632a8430845b07bc11647b18b721ec2869c3af03a943462d384cb1047173c41190cf914e21220eac5bd03a9433632890cb87f210d2864d0bb0b9d431e1fc8655086942de0e090b6a18b07bc32a822c91130e9c1f5478d91121e3285ac1c12169430e453882290170554405879b90d61e6a860c895100d42fe32a822a906b229c41a50bd8f56212a3bdc77b104d42ee835884aa173229c44b47798ef220e285bc5bf216b0ea40eb50518b7e414282cc5e720b220123a9c7330ea542ce32f90b1900e225443150af838a03f2452c8a50d6942b62fa85fb0d3942ae2f485eb0d3942a63be88a0914b2294453886c90e31dec43850a7a0b6225a852c68d0e85428e0f881f3072942861ec90530e8d415e3469056a13f11f42ce509d846a3d4a84dc77b0f2a045284cc7fb0f57226c3d547d5a1120f5a3b3c7670faa09aa3f1c89b0fc5425e1fd83fd0b3942562848526a12714242a3509181c20804146486f90de1ae2847c2cd211b09b41d58394a11716cc0e45089a0d61fea843c3ad02ba0f7a842c1d703a60eb40b750838b661cf2840c629083541fe3e0907d91261f2a352c0f920f51a8e35185f30d4941ee3488eaaa0c703b483150799d560406080801b020541de458907587ae20063bf88008fc31dfc3f048578ece215c2f3507390e622b23eec8730fb941c614c886d0fb3229c3ec506f826e00b2836c6b50e7e21be437906b91362262834c3b707b6077c833c7f920cb229c3da50638d1a41861e2874720bf077c82ec8af0f7b214c3de505b914e229282cc89310ad415e1dc874720ab0f6c829c8a5114e1fe2828c1c101c61ec61d781d68efb1df43d8504f822a1eac44d8792a09b137c2e741d58382057c0ea43df838207521eec3df06da0f72825c5a707360722824c3b703b9411e19c83b307b9) (ReplayFast.packedGroup 6 0x3ae40508fe280cb019412f822f226e10dc0518eb11d66019c18382170c16183475f91791d69028e03291371e96028c7e180a11f91028e23480a304be3f3430680a1045e10dc8e88fd3097a43347e740a380c208bc21b8307097a117c8f38fd680cb097c89b80a1014608bc21b8f1d1d2e3ac475c8eb30c6e117c75b806508d23ad4306885d042e0c0c0ca8137080e3a4a78ed1371e963f6c78f825f014210dc22b90cd1e3946a6306865e9fb747a48f28f4b23520a247a584bd1fb547ae18182169f9312fc865864d1f91479689b80a1014608bc7a591e9235211a47458fc303ce12f48f283ef1fad479605980631e4a12f47eb803d23c947a622f91369fc712fc865864d1fc5479e3068216a3cb45cc402907d0eca471409791e1860606520adc15b027d4776305865ea2e700f48b951d98c2e471a620c17902ee3102760c2391d823aca8e6c53508353f0e25e8fc29e4f16342ee4f258c6e19047ec4f2387520f7a745c4bd1d153c86126807111253c7e25e8f229e3b3c9478f8f211e4e3c74306806310b944de74d91b5226e3d2a7eec4bf097a3f728dcc537210146d603990daa35312f47ec517d9ad235ac2ce461d8c3a19928bac06f03660642760c72d1d813f7e3968fdea2e7122488b5137897a3d2289ac3cd0649421603781b3014d3f6e3578fda9d7b16e40e948a7897a12ec75e489b8b861d6c2db85dc91270a943cdc64f0451003e3cd800e91231954219488b8b4e1732115c24b045521de02e913490e7110c8b9486b846e44da42fc1c12109217631b91cc90b701748da485387ee4782428c07723b9211e03691d8908b190c8dd484380ba46e2420c06b22f9200e1f8917483cb01ac8d4410383ca040a0fac1e503e907ee0f281fa83f307940fc440b87de102a10cc1e7043108460f3821088530fc4214421583ce0852109c1e7042504d640181348f7f200c3df47b390061eca414c85310a1208642988288fef214c41047738fee1dca3f7c7f70fdd1e263fb87888edf211c3b74813908e204a40fc873103d205e43988168f2b21cc3ca46c391221b0a3f2c8910fc91db644d876c86ef226c1bb481b9136206a3cbc8a70f2d20fe435888a8ecb224c3b246c390ee1b0a2f3c85f0bcd20f642e85e6905b216c2f34581908a16023f9c8410b011f5e42185808f2f20f42c0476d907e1602286c82d0a190dde3f9837684d71f5c13541358f2e04d2007c76d001d1d963b2800e8edf1dbc00747738ee6003a8f1c64d085946160359184a2cf0fe48b341f78c2a07da09ec3fd027943f61fd90fca22708fc88950ff87ee43fa217c07d085d021e1fb8086810b01f404240bb80ee02ea3d8c1c10f6104fe0e1813e8d971cd436547518e661d423aac7330ea91d5e3998756845307bc114422783de089a23fc3fb08fd07460e081d083a707040e941d983820762102c1ed040908960f78224882f0fdc20b441d87ee1072338c7370ce110ce1fc84328a2b0ff428a50838746420a20cc3f7083110561fb84148f4719443d1519b80ee466a887c3cf221d431603f90c4a1c70fdc871406580ca01ac75851e1894e10621c2c38b070a0c928efc02d0bee08a2880c24d023e44028eec24d023e02a28edc1250149085e31b81e7225e085a8ecc25f023e02928ebc11f2305475603991d38c9a43628e8c633225e45da876c66b0d011f2e31a87cb21da4562256c6250959423e1e6908ea39f193c34e519f85b205ba3e9c7f70fa5204611c919e8f97079c1f887cb1022085c21483030a7606528b6c47d096922561898394900f012c234832a8a3f17143ba4409847245b2203d15900820fc44318861112a224c4038811080e1024214851f0a3611e441cc5811072151a8e6c239013244be897865ea397029400980fea3930c2c2a08c40863707bc18d8653044d08ae0f7822b04520c4c85c40d18b7e03420cbc651032d20c644d8830a17f092c85f50c780fe431a8e3c3ef081147160f38216a33f079c31b919ea387042404a50bf83de42fa41cc8391122210285fc319217d47063059158a37f42c48ac51b1836e46c28b5c7d30bce1fdc42f48598a5a16723d1c3f900fa155c219463980ce45aa005c6390cce1bcc443888f112a1fdc42c87a30bce002c0c351bd8c8619928ddc2610cc946e60d182e1236946de30b85210db146d611b83090fd202628b4c05f033a04c4186854122d246128d9c1b92363011c05544678c3e119a8d7c7d30db21fdc44151ad8b861772233c53508cd1fc645387f106ed46ae071816a8bf717ec35051a9860e4612230c1b9008e029a218c3f90c8e118421851a783de42fa8d2c7050651468e0d680aa88370fdc20d51a18bd61a823cfc8930f3d467e1838216895b0fdc02784aca323204c8c886f285df0bbc17583948133079c04c50598cce41628cec131030d466e15182aaa33317dc2fc802ca32f0a3c07f517d87e20c348ba918522fa204a256c4ad083112ae25584a10b39465637b8604a327225442c85e6a323211c446480d83de08aa3b8c771101922164498884a28f02dc08e80fe8137079c02e80998c7e451a000c0990002026a8c7c3ef006e10228c6c66b0d41462e10d86a088cf0fdc23351898f561eda898c27507291bd689888068de31bd42f086f0a30f079c31f830d042d119e0298466a30b079c320821688cf119c20d513783ce)) (q (ReplayFast.packedGroup 6 0x15de2bb856308594c1e0088104a60b0714981c07702094c062d983a30e7d4bfe83383d8a3a301fc8e84ddd9ade09046ee428583860704142436b870e0e341b5871f0659003e0078154a5fb19348c652fb89061e5a97cc46f01594bde324861ca5eb35146a084bb1aa14bce0f6804900594bc61ec92efa2064132976c35305f54bae321869ca5d31e1c43391a8a5cf118c252853308294b9602f8428a5c7070c0e0805102d54b8617a8170a5bf19ac89c52d78c4a4b5a96ec1c30aa6064296dc6330cbd4b66312846325af129420c5199838607148cc52d588b2474a969c05b033a024a37ad11f0dea0252968c53b0606467602d819d23394b3e2a883269b5b0e6c668c3b707b13336668848b090e3332668ccd1091a36b2966c17903b5482e32a807f24154b2e39b866d0b394b262d39240a58f0fdc1fd84aea58b022c08c52c3a17a1732960c0ed09c24afe0ef92bda19e174206fc6292372106c06f81d8a577077c810d0cf0b9939768108e5d087a40b295cc447088a39a27e3d0251ca6112c8144c538ada314a719ce331fc208ec7e352b787a24ad637f85c50ea94a661d69298a56714243cb52b184360ca2957c17501ce07828a8c4d522a14ab62e1875b0eaf0f443ab52ab8b72421a829d0530e89074e06c81d2a553414c94152a78ca6089a952c3670ec20faa951c36725151d261e286ed0e914a861d2835d07d54a7e03b82248a4f149c44e529d8d1e4a6e1e28746a53305740e8522f853248bc26652578282495a94bc5af0e7d4a5609c86c78d8e14523a4c1850e9241740f051ad8ebe46b23efc7df05314a4e1af83eaa52301ec112528f8e021d523efc7bd0fbd4a361d28e38a29f0ea48a7528b87520faa85bc0d9216d125623c8494a2a30ee48a845279066149a8abc21f22ad4a261dc8744a50f13e423f528587421b5c39e40d58d1e41b2066c0d501994a0e1e29266a5030cf41eb527fa0b6499a066c0cd005949f616682faa4f7163425a5279896249de312841aa4eb1b8c0ba8328a4e70f5c938d0890e7d454634688a48fef19ec39d448f8e7e1fdc24743118dda0c448a88744a4df11e4247526d8cf6123a935c7e70f7149a63278226a4cb0ebc93252678d1a1d1a932c5b92459498e1e5875d074e0d9c1f5526189d2172292fc6730e7d49760ae82faa4b707f417c525990e21ada92bc6cd05f5495623c84cca4a7058c17d52518d1e2292927c4ed20d9493607c81e0a4971c7c1f548a5914a1d1a924d0730999491e1e3835707d5417e1e2905f0e894916328842c904f209c26452438d2e1d1a920c14b039148fe8b8832aa47b1d1c41384cc839b03040e6523b82ce0f7a91cd0a70e7948de4198522a46b16e479152338dda1d12918c649044d48be3f0882a8f4b1e940d247f78fee228223fc47f0b3948b606b81d68f4b1eac3d2522b82ea1b8c19352298b7242d2913c5b903ad3ca603e90da9c730f1c1aa83ea9c1b1e543dd4e099e52383403580691c1138367948e3900ce3832794c05b00ba017c7945225835a45521a4d1e105be0d22911c137035e0652837c07520dd001e32082148003025c0038000a443170c3aa521f80f2474a8ecc52123b1487601b88728faf1dec3eb42af80ee0aba90dc78710ce486631b865ea42f03e45305215806a1e0c909d0df020517ee2fa85faa4230f8c1ca520f8ff20f6a8f9c62d23e548363c3809484b7014412d4ebf8c363afa905c62d00aa3f5a904c229211e2032903c0510c560bd41025205906e150a901c04f082d473622a91cca403182c01991ff834621ca8fec62d00aa10728fdc037012d47e62ce81390a29470e0188059238547de2a98455112147d612a82f3040947ce02a841aa3e315342a4859ca2ff1e1c8bf51ef8a6a43fa8f6c62d08c6214a8f4c61b223146e602991b890a7013c429425b84b618848f3c2f10409478616f91e0a3cb186c88f51e18c3207e28edc47b0ce11fae166832686931fac1a450b9824603fa115c27f045617a410282e904ee42e41ca83150449474632a8228a37f09dc1ca519f80e202aa8cbc765226f1e2c064511780ce0c1c8e250cd8aa646d27f1c8330fe53f6e021843b1fb607e27e4cfc910c53a5e74b80a89fbf17a486c4fdd81b612ca7edd0df10c645627ebc80d0452423c1024fd38c5a08127e7c06f036202927e6c071049a02927e4d0df03f110c603984309f8711cc0544f25860e479a78fc15d075a3c762df83de9d83183c32f4ebf8086471c0fc8517233d12e631b823b042912ce259858709713ade83e8e8b230a008c8f04e8b8c8201ac83e919704291e6e30691bf22e50abe157879a90b3218c86084d7222d14c6298885880cb01947908e8b1e9647a44538eb69d77173475cc76d10953ad609b90f09d670b3417b4eb18ca608a213ac2750c0902860dc80a09d2f15ec0524e938a6e1072745cf4b00ca0934038889323d23f72738c487222d028628b816a80cb44dc23991371e9647a40328eb11d723adc2348eb5086e0282203c3cf0729028630680a122e639c435782891d75028686088631d824562032d1e900ca44dc7a584691f8612f479284371fb23f5c0508fdf1f9d028630682390cbe218c43090c1080e45cc03781b301423a2a408c7ab2095101e031907d10223c7a051c0671021028602291da80cb44dc33191371e96019475c84bd1fb2) (ReplayFast.packedGroup 6 0x9b41e883ab06c21ccc6ae908d05d20a34060854b16b2138c962459784da0f441d583630e6624ec57589370b66072c84180c10d9a0a341748203211a36042cb85910d961dd4997c69b0c094cb61b18361167a2f0c995c08b2653138c993c0ed022d4c9613683ab0382038c84682e905191c26384860489af135c24a5323876e077a990cc1d263f0e7498dc0ed20d1476e34c91daa5db03b40ef525f9866497c98d8c6d0ec64bb298ec80107b54c6e2cf8c6d073a4c6c3fd87ab20d61cfc98e867b19054c762df85bb1722321c8f28363168d4c6e19783dca4770eb491d5317830a0772437c67b09da21bc94b530f8756059c07181d8a52f19ec94b525f8ec6497c98752eda5da31b42bd8b47262e313c19c8f78a62f31b4166931724b61fec5e5931186860f72110c60525e60884192530fa61e4c446368f7906720d0c6278bcb059a496a98cc38b05190bb6176828ca62f0eac63682cd23d2496c5c88bcb03820d0c6d4908f058d4c462bd8b46a61f31b4976c39d25da4be6451880125ef0edc1ed525f98da0e74197836106c60f745a387fb0f5641ac2b88c870b56497c1d58c6d073a16ac8f2873f172219ec64180e303b20bc497ac28d04da0b1a976c6cd0dbe4bb439e52f38df61c0c30252ed8b56321a123c3ad07bd08ae123822a9fb7186c7ed479b887e1e6a435c05d10d5034600980d0a4af1b7c92b40df8c52037a96dc60b25b533a630c8ce8a5a700cc969525d875a4972920c39f248100060188000a4b70eac92d450d87ea1432135c1e904d51d9e0f487668813067c2045233877e48ca2a5c3a30a954b9e0919180849f093c97b400780d6001a96ec07d25b94a162d59284a3b301048ec522580de4892916c3af245948ee2de923aa39b014c8e651f780fa47da0cbc3f9032d200e0348802a5c30ea40ea4d618c523582448c07f11214b5e94190eb209949862d19260a4af0b340b392eca3d30e8c2d987ab20d6072492b9082a3cb16ac0a683a3039146562e183cf0ea9037e20a85bf01bd364e832905b03ba0c2c3a245b18b62364a8bec0d7253145a62c481d8a28b05dc824507b8e020c9a75fc4df0ba105ce0b981dc9d270cdc1ee4ddd83be383408b400f816600e40074dcd82f207726cdc5cd1b2f43ac3a2474f877249423a6c4790b5216022a5c5b303950a661e583d117d22ae46cd8c5722161edc3d582990b3e16e42db8d9685330f2c1e8810117d22ae407582990e9a41ea14cc3cb1b36315c2e185dd09a20f445f4910b0f761dec3ee87950f6e1eac0808ab901d60f3c61a83b1070e0de43998115022e1a4406082c7099a3aac267829b0532075c11784770afe1d3c1b88b711d5a072418491691d3e3a540da854b03251e4608a879120ca077a6dfc5bf03ad366e1e583d117d22ae407585c7020213842818ea49b2f2dc462883a31b27031c0e54d818dfa46526b6c071049a02a26b4c0350c1e21ca25cc05d0971359686090df1d7d35860298e9299db193434e4ce985c607e265ac62525cd32be1838216995701d40824ca781f22a5a650c04323d13276010914494c73274531814d14ed32760a9814f14b932663e0879f030d323602c9118914f183488f462388a64b5a252c45309491876864873e894b129487144738c9a1a8222ec35306c6064a017c02f1a990c6603b831886d718746578c9d04723282017c2830c463594017822f19324bcc1b58cab191a32842398caf25ee117425e8ca686d73594117802f0c463264979836b1b0233b46cb92f708ba12f46c9436b9aca08bc017862319324bcc2cd85910b16165c11e836b1e964bdc22e917d1aee229a64ccd61193232741188ca08c47359401782830e5e08bc31192f31ad2224c65a8ddd19d212fc6b64d698c4601fc6b48cab194e12f46464d6999d235a425e8d6d9e9609046e64cf5820a04b2142c053050932d66558c8d097e32d2311cd6d0c4632ba3b8c771236d33a667a824119d135de32782a5231935a66df82411ad135960178c95050635926aacd390486352230ec61d1aa935961178d9b0e5e11b497b8d619aca08f411b8d609acb35dc1198d649b3734c41208d489b03366c1208d6486d7090c1b54d6da3ca36041198d6ca3cb08ec1208d609aab366c11d8d768c47327411a8c988c3b090c11b8d8088e708fc1218c9886d732bc11e8d6c8633071415180fa805f0dac117802f0c9211cc30e402f9a6a00bc69c823106310dae0178d391a9208fc18cc2831a6100be0de8283005e070c68c806f031e0c64987402f845e4b84017804b00920114023836b0bd617cc6628d311a7a186c3118d45091235540fd87c721c247948b984370cca35226aaccff05c61c9c6aa462382564be21b5d2e1045e0dac056801108be11bc6a090af1a8a12f4672436ba5c20114025859b0b1604ac16182b709620dac2f4868086d74b840238049002205d4117837f071a08a4340862305fe0daa970c22f25c24c4405282b7045e02ac22f9199231a4bd298ac16b05fd4c4e0e181c50bfa17fc016531180e20a0c987c72f1a624c3669a82351a914c2e32586a0a5c304ac11792f8a3eb18ac8fa45378a6e4b82984c72f05f544ce31082590cc91e163c687848f871f0c88951198c36010c8999118a60b15c48fe52f385464c122f1c233012908460e181c525e505f60f3907d042a08442f1817d0ec9))) (q (q (ReplayFast.packedGroup 6 0x22c70b86fb01d63a7237dc06d01f6004c423436b86c202ea13dc5bd261d087605d931f06be2eda108cda91bca090c65e40bb843a4eec1b5872101760eac1f582cd07564df410883270ca61bec38c822900e232741388d551929084616681ef0756041c03d82ab112608a408082111f9a458c1008277050646641ca8d4f1a961aa46a942118bee0b341d581890422458c100828104ee00b48cc827a84230eac0d682f704020a0413b8211005a09ee1ca8599017d02ee166810717364e2c9e08bcb0e660f0410383ab06320e54132827b01760a5475487db0cf647a45e1905116b11c0e07687028e4308741b58207254e4a7c112807b0e42089c3249335264203b46fc82431d4d1c869c58baf26c23a541858eac8e0737ec76782431d890dae9dd872127920eac1f582cd064a1c1419183ab0e321c4c38182fb244a0daa9e4c721043a2e6c9e093b917954f1e76291cb1c991c869dd83ab278e08749dd872127924f169e293c3a7862f929e2c107278a2c2c045833b02ee3c2470c917100de02929e2d3c507763d5c19d93ad168d4f261d592f3278f1d741f54721a776087439052a1878a3cbc0ee83090f7a22bc8524721a5421d7497985690e414f1610493c28e434f149e18721041234d29e2cbe518123034783c3c5246606148b247218e424f0c1048f571e0e0c2c38d8f64a787313c9e0c3c127591c861d593c10e42055c912819900ea4f0c9df8277072a325c11b8d368e430eac17d82f70e4209dc1ca8d371a7608e46a553c1859e0664037807527824f0e0758e9ea7831ca49de53bfa77e08f411b8f42a77f385c1188e14a77b4ef411c82371c414ef67af82431c2d4bce5cd8baf17960eec9d6470387560b34138832527724df438187130d3e0be40f6827725e60e5452d89ab0d1e354a3d2c3a30f4a422a8e5c06d23954eee10e8107058d4da61d5806f26d202927e5cfed1c7e08f47e5539f847e3d0a7e6c3ab1f9a4da6100939ea6cf1d148f488a8843b0afc98f8bf126ce03ac5078a13020e4da410e831986323392359c6b318794d9e98f82bf17e20f049d68c6d26ce30f49dcc2cd0e020c929b3d31f26cd4ede5f8868f0ec64e4a9dac3cb07d54ece03d8892a76349a49538752a75f01c4406421d859a496c1d5937d0db608729d6c68f264a417494d421d84e21814979821d0649497e1e8925ea7571d8c7bc53a9a2e23f3a9d3c93b06862642995c5bd2655490e1ed87f920b6490a9d2c5af09161cfa9d1ce35046a39a29c8c2cd26fa423c39a9390a7430e6c82b470d82821c329cfc04705ed4cf699e83dca73b0e7439e539b8e1e1d629ccc10702024e5e0768eaea72b05d40ee53938d463ee29c8c2cd211e0f3439b822082c71b7c0b182fca4bf1a6c34c925ea71f03b484d479189da1e4299bd363173548c699b92311d394c860839320a71b357c851538b81d62e6a9c4c21b06494e1e1d99344a457419482d90a5245607729c2c1f3267d4dee1dc937aa70735746af908ea67b1fe4832933ca70342a42a5527b8b0649ea857c733215e423a9bfc39d20ad09c639b827107294df61d582030dba0be29bdc8971146364c83a537980da02a29bbc0eb16c54dd604181bea6e74d64845537188423e2a9b7c2030dba0bf29b6d06526c5426e84d87baa6d716cc39f508d83860b3c8465369987a4d9e3598bf0a6bf16cc1d1935f03911ace07583bd0756138c348910b1bba1f7c3dd808304ca1e543ee8871022a0a6c060820704122edc0fe828d04c619cc32c86b2a6cb3c3478784bb1e294d8e07583c103bd4d8674f929f1ead4d7e8549082a6430404990535d84ee0be20b2c07b045105660ac816500594d6e2c181d8a6b342641ed53578ff60f729aad0ef26a71fe49a8d06522154d3e2f491a0a35701348d5534d8182152a9a5cfb91f5a1aa47da5349830a2d0a625cb2502f2312a365c5ab0e7d0b4616886caa68f087c8aa47718ee24762439c0330346090c439451f8dfe147a9a2c3db26871fe49a0d06525d94cfe167802ca64303b474f525f8756423485182d10c0900be990802f24bd1f7e88583c10fbd1c3636682fe8e131c343844e9b9d3a3a6c11a8ea684eb428c13a8394a67b0edc976533ba1320f7299cc0ed1d494cde74d8ea7048208d46fc93351d394cce64e8605004e03fa992c0eb03bd4c6698c82fe8f5f442c5cd4597872a428c1388604801b00340aa44a9a5fe4432174c3ab05d246fa175c5bf1f4612a40eb402f8b2e00bc1b082c70e5a0baa017c59706c20b1c1b18b3106c22edc045873307a200bc62f932516f24ccc3d792c58f2a4ca2017c26d07a20d8c5988361176e022c1d587330cf613b4017908d05d20a3406081190f261eac2a592c516f10bae1b08bb70ce600bc5078a130e660f4484682d105d64cdc5bc93390cfa19fc3028d810d361d4a99cc4e318be140406382891cfd4cde1d5828903a14cd60388224a66747942b88c64a58b0f44399932518be140433d8f9a8b2f165c39692c4a6631a0c3ac52c586c20b1c1d58d5d0ce60e741b0832f07ba1fec835873f0b66167c3fe879506c61ccc1e8908d05d60a240ec92c515d54cb628084e31f454cae0b381d88b2f0d841ce832f07ba1fec3fe87ab20d61e542cb82c6a3b71fec8358937873a4a5a2cbc73307a209b494b932d23b64c942cb872d126d4b169958b58926f) (ReplayFast.packedGroup 6 0xe9c5a38341053605dc9238c4ea7df414461453e781d637729f2c3c326494f6e1d392469713052c5c441a5834a077297cd40527ca4f6c1e9802f18664f9c1cc92f9250a4fba9edc02f27ca30cc9ed8c4f280a0f743fd906b250a321c3fc9065221a4c5c5a3855f19114f96a0283d3005e505c1ce93e4a82f5004a02532da0a24cb29e9c1e722d6084a9b6c7f926d7416c9e2533b873a1cfa892c6512249490e1de83c5189d0b9e0a082e695f71594282426595f609945db8b5907364c6a3d2c33f26764902132c2b315f600bc1328b59174a2e6c5db839f076a0f6c3d287f884cb2bec9b58afb005e09945ec8397983a0f04921426584ca4db41db83972689422e9e9908aa66f16ec25b9337096950563138680a827138c2808ea481f7009400f80faa6ef008c00e80fe84cb2bec132936b96f24ddc1ce906884cb2bec01783a304ca2f6460e932181d641a2132c3a326da0edc1ed87f90ff61eac83593d50a96422c9b59083018219cc16d87f104ca0a3412a9320a81f1c043ac536d8b662bec9fe8c6526da49042b98b30a6db2fc49b687a8a66f10342814afb856a2bea7e6c3a728212bee15f8b590b660e9c7e6802f174a0f2c3ae83eb266e0d9c3db940f15f550463ae9246a81f1eac92053cd87464f327e6d0631f9a0acc5e5540da0ca1ebaa05c14105c950261e284a8a1430ee485054078a063e8a9fcc5f90bfe1a727e6cfcd17964f045cd4fcda80a0edc7e68c0d24874d0c8774fcda80a0edc0178fcd16c62f641cd85b327f62c2c1b4839b07a600bc5ec876324a24fe47bc4fcda80a0edc017924316d60e6c7e65243a80a0edc1cc9242a80b418c15f8c6ca8071a3c3a454018732415a5c4c14f17114ffe1d09296a7fb4f448549284a7f70cfc8b29240a0eb4f5483a53f9a7aa1fea9fbc68d0d2230329fac5e90d3d4fce0bd8310a7e30b4c19353ef8ae6321a9f6c17903514fae1ac8324a7d303b496653e798da0cfc5a353e5a0ae30729cdc3cf27354f8e3238604a7c30dec19353dfa0ce4c5a9eec3cf0e021d743aa53db86b23de29eac3a327a90c461df8310a7b305140a887728f5f0f1497647a5a0ca1eba1b9c62104090a7614e83848537022c0a587a4852f0a6c1b98296a7af19cc25953d58f5641ac84582e121054f4e1719082a7a30e7c2d6815303914f3e1d983d8a79b1acc8549296a62f0ef498b4fd380aa3f4a9e5d3cb182a0cf461e53cb86660cdc60e53c9802a00740524ecf9d9e3dba9e2c3b924cd4cbe34c932ea78700440b553bb878a07726c9c3c51b2501160228d6ca76f0f140ef53a98b7612dc2c98538a7474d0c1ea538b86763c229b4c477096d49ae43886b08db749ac1874221859a1b7436d8220a2631cdc89848a58d1a138c4525367a0ca0ef49764e159c42385c11a8e14a6c3004407f53298f721e9c0d4530f8d9a050484a4a39947228f401652f38382425c2df8a3ca58b418c606522b878a48aa947c3cf251d4a8617b862b05f5497603e81949f9b3f3492841a58f721e9c0d2479181d61e42928c3b907b548c603a818ea44b42241ed5199a112420a71bc3bb0786313a3efc6910fbd38b671b8e2d047e38ea8b4d3bd1c323d5c11d8f6ea2cb42641ec51578a0a3e8a8a4c4ed0786494282fc5ad20bd1b263648011229142be2d6839b20bf05340e44fcda0ce4c92767c2351ead39560c591569c7f17dc2fe869c8fb70064015816a8e2b042473c421d8c9e1a7a05dc20926c100be10e8361043a02ec01783c9263e0f3461e83d1020e2edc38a8b31011605dc3b18e2b27523c6a38ac36304391c0e8288c5e843b00bc15980bb005e0f2498f83cd187a0e0c0838bb7043a2cc4045817706763c249b48e18843b02ec01782a1263e02ec01783c9176e0f3461e83d118da0ec41c183ab0ec63d9c6fd8f79043a08e47df8b791f5a1c5492e46b3874616c2017c6b306c200ba0d5c1ab0f7100be08380bb0e060f2c3a082d90d6600bc98f8bf101d60f3c61e8bb70fb6082471f80ad1c2e4a7c6fc4e3f86c61ace98f80bb0e060f2c5f883cf0d651c0e98f8703276e31b238cc3a321151c0e1af87028df3144437c86db05a108769b391e9061a0872381c0bb078e0afc1f192f30e32089c94f93350c921c0a38cc0bb078e4f0c05d83c7057e4bcc1f1838307563d9c38c820918191c667b393c51ef237ec1838239046e3efc9508fad1c561c540d682fa8633140c99c41738a1205ca05dd31f0e3202ec1598bb706320a9471f87330fb6147c6348e55211e164438087749cab30f41de81851caa077271fc719175f4c7c8318c6c86330c6438c80bb263e0acc5db87db06a630f41de8e5525d90c6638c931f1c7e1a0c5d78c3d063205d49dc8c6d1d8b0f148b2929a975f1c6498f80bb05662ebc5db4e55a58a1eea71fc719263e02ec13681070562039c71f8c3d059a0c9418c86e300ea42bc82f8c6c9c7f02ec13682b101ce1c6498f82b3176e0ef43ed84e31bb937ee7b383091ef135563468fb8975f0ef497687bb0f2a4ca43edc08f0116315c2bd8b308e4310ec72a4719856a02ea18cc2cd064506ae3d381aa843b1edc0ee40bb8176087498f835f06a6092c5db8bf1040e041c94f80eb19ce0c6417492308df74e8c71f421d81760d4c10e436b87560ba414082f122d108761b5821d01764c7c1af8bf1187a082408383631662)) (q (ReplayFast.packedGroup 6 0x32ec6968dc90886028c0d087d10f0e1d3e000828119b90d2e31782571c1209641c78389064608bc32b834b060e348c694874f10c241f434880068c7310dc12b822f1962324c21d8639194a3244435c53523e50d2e117862f238a41f4430825910d60acc1a5486b8c5e095c1178dc11b8a21ac8ee8dcb0e26371a435cca9225a11246de8dab00aa4b643548dc2869708bc31791c520fa21843e787ed04b2095c1a5874f9926349422191dd1a5e1c4c695434b8e6651a41a58be70d1a1c6c6f8434b886e1ccc1a58691196e06842bd8b2686971a5c65b8ddf034221ac353834b09c61d3aa34c73328d651a465b8ddf0342110c1a587ef188951a6399868f28d23112a35cbdf28d31c6c6f284431979519e6dd843d1979519665d8dc9087a36e2a31cc9f1afa10f46bd54619af2347c6ca88411b4d33f668a84091be5304ea288cfd1a3a35f46828d8b061615041708c1299fb0c24a308d2b19fa348c30582e10d7646bc8c2546181461f3c41f94610a82371c2048d08a8c30c2431c8c130de61b44689545f8c5a4732a2ec43b1a85516ea2d843f088a36aaa2dcdbd087636baa2cc6510aae1c42a2bc5531e51433622f90cca8ab1cdc39a81ed07ee18b430254538e4636eaa28c6350c6e35f2a27cdc11b6210f46584db78c1a182c6db544d80e2012412480a8a897175c8f8544989d2511e33d861ca88b183421d9158a8870ea40e8544185c21dc27a1ce15048208ec7a153cf8b9a440c9e7543f8d1e43eaa1ec4f301d64afa883c3b7220d497e399925ea87703b42709148a8731ffc414888aa86f053438c9435a17a222aa19c177221a0cd499441fb807e18640fd51a380de011c8d14fcb820e13fa3f4c7e9230938d67e58237046238d2a18c06d014d50be09185028bc700d42f151bb88e246ea89fc11f23011906320913ea75f0c0c9d74f579e8a3d5c1198e18a85b010c0fd5077a0ee4292a15d06b2601414e9ac904a8fdf0ee48299250868f1fbc1a350eb8b9e43ac8524eef87523bba562c4ef09e62b1205dc0bb159d4f0e00e93c2a8530e941c183eaa84f05dc1de8e2ea6330eac0fe9318a17716cc2e490bb21054f5e42587ab20d6152c98080c127ad462638c918903b9509692091891b994fce16593f2a4a70b341a89252a847191c216524981f249223efc0f90fbd508694286d70a4d507e1cf81c8a83b20041ee53b986a64ee26b4c2411ad103460e080d0915b0ef44564045824a011292bc3ad24ad33a601f8ce8a5930e7c964541b806a3d2a90ac23b24291f2e03587ca9d6f01d475b417d80c205f230ec5a50c39504e1cd9412a1f343e42e654198aa64f1aa0bc2f923720bda219c57b0ad210ca0b1c36302c5477e0f791dea82745940e554058a660bea9e5c3b71b994f1e03e84329cdf39bc2e753bd8caa18129dacffd087a4002918d231082d4e8e2f484329b2f365c2e7438387060de417c53998ba2440c1ee5385891a39fa9b0c6df0a714d2609c816aa6570ee487d450f875a4caa0adc50f02b54cfe8f9828109650386070923109654cce1cd81caa4a30e74928532d9eda3e641218e1ea64b187c20d52f9877245d2918c055246149ae2d185a11465490e1d6938505f60be40f68158a04305d471742cf8efe076a0adc2cf02b53f9e1e08b949fa340840ed4fc595264c5c54d4ecf9d9e3d122cbc3ab0b2d189631284149c6338c47e28e7f0212387a7e2c10b021a37da7e0c073009202a2737d0cf03b938c67528e6f021e37e2717d02103b9101e39982cd080d38b67188fc11c5e08d41208e2c9f8338c412182391c5938be717823b1f8138c67188fc5046208f47164fc59fce08cc7234e319fa23f1411b8e30a4630eac0278053263148962fa8514a343428c99f8394a2eb0e74912939c9b7f03646df5149876e429e2e790cf03bd3c761db92ba9d8f20a42e84e958b7a48b2456c18503c11e461bc87548ed749ac45642d7a53a0a7e8539296843f0e6498d418b8316087c19440bb84ca02ec1d483cb2526041c05d826503820ea41e58f1d053e3b1c1b392b503261e440768e94853f1ccc0809181053e1dac16b87529e3b0d5c7634ef382ee3a62778c265020e4cb2625c15f03b11e463c88c4a9ddf16f40eb4ec7817609941d493b481f703ec9994e9f8af6140a636c4211d8d30361838f1a97974ddc91847e5a0a2504a3c8c17726911c5600993608d33004c00880fc85ab190c8d042d39de23bcc11a8eee84cb1e4405d810704ca08bc16383d105a61d4c154939685a71c7c05d810704ca08bc3c882c707a200bc5e58753054a0aa434c869b0fca02ec95a802f064a0ca40f982d505a645d41178c0d05021c549de86210c0a006410247159d3e1c5470c4c0da77e3d5c7a2823322ea38625e5c0bb04ca1e4401787010fcb4f2c7bc4791856a4e6236dd07724650c4633d914885cf061418840bb805e4be48318c33179602ec6368399076e0cf49d1429b875e3c7205dc0bb0752418c97c8bcb005e30cc1d0829b25c2414415a8e39190e320c6068c4f24861b5c3c882cb06661fdc060889d03a21f94173429ba0c64be415a802f18662f2c5a383410116041c60683c101d60a6c1ab93c6853700bc6198341189e4c94165817704121b6a05dd06325f20a6c1b383a7179600bc61982b51c72303462780eb066602ea14dd063005e30cc97c8bcb1722) (ReplayFast.packedGroup 6 0x323c656919300ea451c0918e8b0a16322c058803d0ede471c88f85a90e9a1fcc09a91d90d850bd60008639000605d411782f50c6a017c2218d3f006e1834a22886310c2430483e911d231e447c21485a90a1211e43f987790a8e026c69b42f5800218e4001822f03da0bd46bd8dab00ba10d404d907d10c21784225842f1b5d178631b86a70aaf0a0c6d944359b561cd43998db90f96155c32887a30c0e1c4421b91ea85eb18e4001822f0c1a112417a8ceb0bc24304431865f2432514421a8d8c8bc308bc001863905ea33ac224860d231e145c43b878710ce197c90c85e11b1633eca208d0490ef08bc001863905ea33ac2248d1510ee38246c591d91a093826224860d0e6a1ccc02e8217164e0c0c0d194591a1134563068449231e145c11780030c720bd4675813719f6017410b8b270606066c6a1855324b933ee09b80510e6e16641c9858f0b1207b46be8d8d07f21e8c892857b03fe05ba675c4490c1a0e241c786e30c660c9432f886310c2430483e809b1afa362c03e91d91a0a154c91142f58892183411787350c560bd4319865f10c643048c7851703fa1b8217ac62b0892183439b85990e6a0e4c2c7858903da33ac1fc8605224a18bc32f886310ce43043c3918f10ee145c17a86e099d71c5c6e448779b1a345402e81a3164d1f2e39b85990726163c2c48db91b560fe489240019c123c942218639045e00043e588771b161c8c6c74877a8aa192c6c6862f0e66182c8ee86bb10c621ec43b91f308c635fc25e8ceb19830aa435148778a2e14d436c82e11a091f2e20f94550cb2195c6c487171b16182c25d8d7f08c647b48f98cc90a6a00c48ff8d0480033c9470494550c72000c8bd864b0aaa1c5ca2a862f045e1f2c14182810582338c66088770336000243bc4430d2221da660c03100663302671cded24023442000c443098e33ec8ee886110ce3adc3c38ce3197e068c0004cfb8d5237a23e5c44328aa18bc09b81af0a6a47cc2318cfb1ba63754263860b19e601d43e54cfb888633ec43091dd097637b267dd07d230a12f418184bb032a01d467d517b9c12107ca2a86590cae1ccc15986a29e4b382412b8639193e3c943918cbc9e4b01aca2a8257045e32e4305917b23e6145c29a8c9105c23c9465d80990d7646ba8bdc06b086e118c42e8cad197612ec3258cb69e4b192c792453780aa14da704d45504ae3824654912d8c9a3c9666e8cb69c1318e4421d455050638246be8dc300ba18243548dc50c96372442e843723e614d42998d091086371a704d4550c5a0fdc39b85990726163c2c481ed224a19347048def0d523eca704d4550c9a38246f38d890c12017442e843723e6517c2998d11108637b2704c3ff0d521ab467e8dd108a647cca2f85331a1e210c6f44d2d8062043c04a463984b2367431c87330506367c3578da91b32176c3b182b90d45347e3468bfc8e9f1ccc71f46399b461aa41418d9e8007095c117873507121ccc1c7832304b2000c6518d791b3a347c31b86391b4e1d3c6968d91235238240f28d949c1318dc02e886110ce41f488e8787230a10a40bd8b269a5b51543258da30b1e07b41fb85890e6e16641c9862d224a365402a82591b3a12ec6cc86a925b2367a3a7c449088636446ca865128a918e612c80031b3a08bc12b8ca30506367c3a784430c7236523a7c6e328c218e660986a91b45024e246911e8007096411780030c721d3c6c18d2501361f443c381a104b2360c02e822f05020acc1608cd50062024c084810119ed1d3e693874e9a5715cc8f94d278d5234761418d4e99fb35fc6bd8d7d094a36123a7c0030c720e3c1c48323045e1d3a676c05d10b91d3e31982830e9e361468e8d890c1233f432f8861223a200c6764cfd888633b66098d7c8e9f0a0c319805d013241f4430874f1a52349c35384431826348a3a7c05d013241f443087d10f0e18cc0d0874f00021a9c141885b8502335a3a7c1a110b60b6402e80990fa21e1c593843708861d3c6098db523e6517c2998d11081237b2609c73710831ccc676474f8dc6163c2ca85591b5647cc28b85350a66304a31cc25904ae08bc6588c9f192618dc3a78cdd196e193465488410a8218e266ec6a9050632ca3a7c22f22ee41f443082570e6e1cd439981ed28aa3294a228ca907f218143138cb30d521a7465b400384b20e3c1c4832304ae08bc39a873300061d3c0f28cba8e9f1cd4399874f1b1a079632881e48e9f01741a586511bc634b405181a10fa21e1c5938db90e9e10dc8f985350a6633f2593c44923f50d2e02e83f90e6e1cd439981ed28aa1814303834b164e07946578d2c964f1cd43998b2686971cd4399834b164f07946f1434b8e6a1ccc2248db903cb1544388400384b20e3c1c4832304ae08bc39a873306965154001946528c6513c38894510a76079422184491b55079612b86391951000e70481e5000632c464f8f251949000e0f28003164d079639a87331a4a34b46918d2128a21c4429d842922f65112001c3070342000c0f280a31b81000e39a87330f9e1f443d087870006025c29d80370e2236e2593cd831a3a35f46bd81a10c1a48721a5c2571c120964117862f0696360c64f8d1d1afa3634221864b1b122c9c3c3886723ba1c5c6c54b278342110c0008097199200dc6bd84bb23da35fa1a5c25704b208bc1a5864b1bc6)))) (q (q (q (ReplayFast.packedGroup 6 0x1ccc6af85db0e861c6c3f6cda7048608e465d87ed1b191d0e5df8bbd0b4a1724424884b20b641ac3a2874306da1aa439f487d90fa355a41cc635006e463c34a92e5223e142423c85a9107121f604d887c8067017c01981a3012d21f638b8d5a8fdb11bc095944c8fd3026c38f872d1be91a4e5dd86d7173d06de02482f1036e12e69e4816e8137003439b87330d261fa404d84b91b6a1c8c3968db7239e2a1a25cc7e90e5a026c349800d1aa6142c69d860d00d634da04dc09b0fd21a4c371809d083e0034000858f07120e3c2ca8ddf0e5a367425c887d1a4a156419391c8897336743718389071e32c42858d83068b0c9411b911a81371fa434986e3013a00041c48733071e176c391846f0ec61cb42b883d30972377c6f08cb11b3a142c6c18325046e026c18487cf17561fb436b834489731a4c25c87370e66473c6a944b98fd21c8c6db872d08de1a4c0068a870972454c6d1806b1b112a1e6bd806b1b2112e61478d3700d6328c25c823b20fa2184a22406b80d62172441c1070aea1204280487d809211bc19547e98d2602746f28df11b760a0c6f5873321561fa243bc1bd06591fa6306800d00021fa41408ce1091a229c40290c1223a218c40191591a5e21dc43e93b31b1d21f611c823b1b5232f40958fce90ef1cdc39a8019009244e465e88538476363a3f4c03d050233823cec05123cd1a4e69381e59a960276236809c813708dc04d409d813a153c27f409d8246000431091bd00eb354c2638ce680471984302400d813a00340008fd3086e47cc23381e4801b02740068075013a008c39494668a9f16642c48283050212da1b9c5990b1212c414584ae83cb0e041c786df2611027604e8d4a819b03346a1409d80460274066c443192d02760068d428047003421b80010092008c0f283731fa603346e0945b065a01c40378d231afa01b46788389071e027434940cd801a00040f28fd300920dcc066802300da01bc038812b0a9e10ec6a5454f886e0e241c78db11af633bc69091830a9e36420f2c02300da003421b81e50f3a1f2c0668621108a1fa421c8cf3098e374a3f4ccef098e36d23e5c4a521c50336a2d80cc8f3b0794006879d0c4218b4a2d8dc08f3b00341418dc303ca36f421b85990b120a0425a90e328b6370442286ab1b89079621b800103ca0cb609580ac83cb0034196879d03ca37023cec02300de003469180711afa01b4678809d00020e241c786938a9e06f46ca454f865e08e4183832301da2a1a196c02303360b640378071065a10ec349832f0f961e741c0838f0a9e34823e5c381071e35ec2a7c1b90a9d1e7618382390fd11a4e1c0838f037a06e46c8854fa2f20bea196cd4b03cb008c04e807100da10dc000839107020e2431088450562140c95282c6804701240068001004617bc102843701560e041c787cb0e461c946f2945d07ee34fa09fcdc1019b36c421c8dce8047000421b8049015204fc01181ed019a000402484370b320e440548877027f00040248437071e16540f6813e801b10dc00083910b320e3c2ca81ed07f2003419680491f8201cc65c413f805a0cac8d9813e801b07943a684370d2636c487191f3050612946ed800d0c2214cc6f044a58b321624141828109690036349874d03ca36c4316843710a6335401894550c9a377c2528ddb0cce00040f6854f1b06079c2c783f90b121cdc2cc8393224a378c8f9851721c612043178fd305b2517c2998d0d1bc21aec36c88791106002442b879d011a0032004c87910fa215c3c6800901911a4e0f2843708961a4c32e8556908701fc96a455787f2107c00087370b320e4c2c7858903da155c3168fd328aa47cc2a7912505b2193428b8c8f1086374c6f785331bda1aec36c887920fa45dc2178d28908707b4316854f083e1aa414188431bd61cb46cf4c8f99fa1aa46c44557982636d435485568d27079420f84370d26514c6db469380023f4c8f986df02690cb60f28ca528aa193465b874d19ba32c20f2c3f90e6e0e442cc87350726163c1c485890e660e3c0f683ef0f46183422481e50a9e4494302862f0c9a33ac02b807d00f201cc2158c93065a0ac46478c9f197632dc186829303ce2f8c5f382190d261b948b54ceb8f4611240f681e5086e33ac39a873707f244b43024ceb83da0fe400083910b320e3c2ca80491f8232e619591b3027e00b40668877823e02fa3e5d1b3037a0bea0f2c7a3089210dc31586270bd218341f78389071e459c7ef805700fa01fc0398c93193e32cc65c8c8f0c6e304c65b866705261f2c65d871f064607923e5c1e70d760c342f387d304311e8e6a5874d83da188400141e58e6a1ccc0f246c3a34e4b3c448469580b606845934653a162476231cc6bb2881178601b8e708a9f1cdc39a83f927790c862aa83208a8f47cc29a94048a171cdc39991ce8003091400044c18976354a21ad44505eb42c417a43218e6a1ccc32983210e210c1621d91d885eb1834224918e8003095400041358c12182c6f48dd5094a371a058d0b12431000612c80011a9501d63948dca80071cdc39a83f927c5000631c800304ae000417a8c9f194a01d4654855300fa095c89690ca80eb095c11794450c1a10ec035885d19760fbc31b81e702ea1ccc431886110ce430483e911d042a4714214828f06060c1429d854f196e131c26084bb0d2a) (ReplayFast.packedGroup 6 0xa0c02894550c5e3f4c16c800d0e6637546bf87cb094a37446eb860b0d7611a422a91fd195a36f428b823b0db201a443c409f87461f549804085804612948fe85710f950146268802300a21294982405189a21f2c011c08500461d3402887370e660a0c6e186ab019502160288023010a370404f86af1b85021604280b1036e027c39b88411bcd027e02884d106e6027a0dbc6ad00a102c605880859a961abc028c02300a2021410881bb1b8206dc65841bb800218843a68ca908e246f409581bb1b89084604280230422370412d872b1b95096e011825b0cc2008c6ca86211a3a1cdc39a81ed0c0a0bc40118dab0002153c1408989091a333a178c00103da1cd439b86210c0a00640158027193a008c6d582371afa153c8cd828123be33c466782b7091a0424474425b801a00048998d9507120e3c32286491b920d146be42118f4602166938051010a08440118d42842308446098cb68423116c8ea8d52810b349c01180851b8a34743048023001a372c2858d7d00ba1cb46ca885d0e363722042cd27010a304c3968df0810b349c0288d1d0c12304c22c8659001a00041c4838f1b46090c10880850d860c8c6948d89174e0c2c1a542118caa19446c48ced1bdd06ee0248683001a00041c88389289a4de46be8cf105620a4c0768a96836f000404d40cba5d63712058c2831bb5026e22d812b1f81014639b837305e2008c6de874d1b9e014404d8d99004636f43a68dcf1b5e183400687370e661934065869f05020a946698d7f0162024a04dc0231b7a1d346e78001013635fc03f86a91126374a04dc0231b7a06dc6ea8daf03761d346e787330d52026a0ddc74d1b9e18dc0f3860d07de0fe400680010e6e166439a83930b1e16240f691250f3a18146eb8d0b0c9a1aec8ec90591ba506de0118dbd0e9a373c1fc87370e6a07b431586050c9a0142065c243047232b47908d7e813742ac6e940518d52374a011c1bb0e6e1ccc26092eb0982008c3998cc10195008e260850b01360dcc04f80230d5e361411d82391966367c028825a819712f467b4051809206f442340238136008c1b9873700a250546d940518136008c6d780510d5e36c2034d11d20fa0fc40f391850c821ba437688570cee2f12028c6210136008c6d787370e6a07b43558db50c861d3c302402381360dcc00680010e6e1cd40f680cb00a21884034848700462ee2034c05101360842028c0cb00a2050404d8373000216242ca80690c5614e417a86af1baa14840db42f59b9e37842438521178101a6065861300a2010404d837307e2003400087370e6a1ccc0f680691b9e121c4c48985178a447c33a8605100a1aac317907d1bbe215c89c864b1b06378c373918480d3032c35780cb0c26026c006828119a601a404940cb81360dcc39b80cb05e350546e840cb80a2026c1b982f105ea100c202809f0196376a202c14100020e042c480c1091207645e08b530a42054c0a68de117422bdc1b187128807014417a800d0f365114329874285eb1c8c3928de50f3637ac1458ce085e3026c1b9800d00020bd4000800d09a607962b8856d177901a686088632889014604d8373001a000402881bb00d2122417a4069837600040f2805101360dcc0068403000201a43ce862710b501a600092070e861014349851705e215c403442f185e232cc21a8dda85e300341458c8b05e233523a1cde90516336a349c60d0c2e3782202c0cb001a0004201c48705eb15c45dc42f185ea4702011c989004508463948dd880a301440ddc09b1a8d06de33d8bc0812700f4049409f8e6e5052028c1e501360dcc04f848709120144065c2810c421cdc3408cd680a312242438001001a032c0288bbb08061014034821119aa322c02f94450237219c42c920c80d3000400691a30422332c66a80691985014624384890196000490380510136107c0068475037206dc888816b2792046c6658cdb19aa330c30b806980d232bc25d81bb19920abc66c411b8516046c12dc4bd19f106de2448487000201440db80a500da06ec108c28b1a9d06ee25e8cbe836f162491640cb8002481c04d841f001a1e7417886271bd2335c3498475037606dc06b80ae813f079404d8373083e0034000858917722f0404f825b05e206ec23a80af245a06da04fc1e501360dcc0008989001a2ee49038051083e1cdc39a81ed0e861b5c5d085750af62f0c57b943716a6027c1088474813f15d45e18989013e1384545409f8702162404f92430196075a3a1c1e50002026c1b992070e6e1c4c6f086af282a37a2389cda50002262439b873507120e3c0f686210c0a192432283251b1637cc1848ba88423188401141e5842207943968d168423026c68583730b12165429c862b0e4a343439b86af0d02343a0f2c09b06e6342c0f282110e46345a108c09b1a16107c00680010e6e1cd41c0838f03da344c17d8693040a0064024860508ea12ec3218d1083cb00041c08589071e1654313862b2542343c6898539090e2f0436b8ba0813b1c4c6c7409b8fda1d0c23787e9013a08443f687e910fa0794305809b150e20e46d44a878e861fb42378cbc907318d4006865f10c2447443190c110ce20e46dd47ed8e8611bc43e81e50c161fa404d800d0e3636e46d387ed19765114431886110ce430488e88398f0e20e23a1c1e50fd2026c268800d0002)) (q (ReplayFast.packedGroup 6 0x3df4093812b0725049e05083f707f23dec07282531efe110c70d81c705b24ff45238265024e3b72132c02b003206e40b44127829615cc49d40a181ca116c12984370042028421e843b1f3238842388f6f04ca0304093854b08c21eac3d98ee31096228c2e8908305c20e4a132c0e5014210ec22d8253086e3e6421e8e2108e23dbc01580210032009c740803d090a122c2309085014e3b8c788819b02620d2c42585d1072623f451c93fd04ca291a1a5c34b27aa202c205448b81ca028421d845b04a610f4710812b1f31102e835834b2106185c20544858bfa17bc240848d0d023e92238c021003206f4235c12b014d0286072843707f2116c7c582531f1a3e5c2248e1d07f2008400c871b0e5a1c8c7ca8f6b1f26028412ec12b0151028635d860d038e0fe411780a104ae3d22050c3f90056006402182df23c21f1443f91b70db2028476f425387f2094c3948f9684a711ac21b85f70bde10f43948e2b0e3a1c943978fbf1f7a19947bc822f04ba094c7aa8f671bf6010c8c2907f23c111ae1fb87291f11116e072841f86d61ca41bbc3f907ee0ddc7bd843f1efd0dde21c84451f190dae1fc83f71f1210e47cb42f188921c82132c1c705e21c8c13242f187f60fdc1fe85bb0a7212dc0a0867306d61c6212dd0051ffe10ec80a421183d207ac1bb40e9878250f2072c2f101d2116c12d80e5038e084420f8ee10af61f6a20fca47029a15ec49d421181d2116c1788a4727fa0e4c10880e5074616cc01580210032009c27b8a3908f2107c94b445b84b6109e17a8d451a8e10d47d1441f912e22843be87190a361e5a178c57101c903a612d85b30b9e107c178821104b603941f683fb07ee2124425884f10aa1f6486187ab20d60d2c3ca88710e32152c84193010282030404986cd0ce6201440793a9096612dc45d84f70b12162c4778675018603a436886bf138e4c644c5842701de1a4414b811704761ada213c3a313461d9c15a908f0fea28141d989e881d3185c3b8885727b21a240748427099d107e108841f10961eac835854b091a4c0220fc25b080716cc2e742f184b616cc2e7821101ca212c1a5841e842303942b8840305e2096c1088471148d100e22d80e509ee0bc412d83a30b66071c2fb802b004200641fd83f708de11b42bd8571080617440b5893311de212c30e90bb0f5619cc366854b248203044e384b7263216242c5898b2412022c2358e5285e3116c12d821101ca16cc2fb802107f60fdc9fe82f109ee0e4c2e7884b0f5641ac38c854b23ca420c980814101821b3433984b70b12162c237846d0af6245498c890d241211ac729902904763fba235c72d22d10bc612d80e50b6611ac2e7884910961eac83587190a96420c980851d0f2e1214178447186e628ca235c0e5074616cc201437387465122108c21106e5116e12d837387ee3df212dc0e5074616cc12d8373080715942ba857b0ae2294449d8a470a12100a21ac5d90baa425a201d05f029a0efe3d688330a490dce2d983bf06e6448a1dfc5b3224613441fb87ab0a96030483593010ce612cc20f82f1a3ca15ec496425b81ca096c26883bf08060bc42d985cd109641ac98083f70f56152c06086730966107e2b88a32880713442b5840314650bc65238a3d0b760bc21dfc25b01ca13441d185b307ee4ff41a5884b0aea15ec2e68a3d072624ec1df905e880b0ee41ec44038b6e0bc21dfc7b311464c043398fdc872723f401789d28723122c7c0437387461eac83593a50a95096e244848704b50dae854930086971eac83587190a42420a179c6cd02824d7a072c3a3038e00641fb802705e628641a588e101ca031c2d887ab0f66212c451888b260228a41b585db0bb217546668cc7212d0dae1fb8e8d19be121c1b58e8e86970bcc50c83a30bfa17bc340867b28924a5c6a68a29112e0d2c51683450bb23ed21a5d05b253a0adc4cf43458e66170c84b42f58bb635741b542f38b660bd426882f306960dac51485cd21760d1442585bb0f56287c290871886d7176c2e985d71abe425a1a5c4d10b160d1451485db1ab90d162d983f707fa173485d884b0d9a1eac38c81410a4214e450f42f385e60bd62d983f705e216dc51493d70b990bce1798a290423176c10842f389a20e8c1fb85d12176212442586cd20ca1eac83587190a964c040a080c10ce64ea450f93fd20be26fc494856906c6289498b89e1059a0eac17d42f187f60fdc96384b10ce6030412dd381260108461fb8f8883cb148420541bb862a22520dbc14f02962d5209acba31696053457840cb80e246c2058c059021a112c04a40938c26024a042c4bd1d5901a6098889880a311ac30f88448047170c281400d8cd64fd434040018002008c7e98381071e003404284630a8d003602880230c5a0fdc39b8735001a44e403480b11ba61aa41418dd08163008c006873707ee1cd431691390e5a37c4011805525b21cb403486a91bd501a60119455001a19246a5400d8e3e00040118fd305e61cbc6a5806908c61cb400688771979003600080231fa60bcc38f872f1a9601a4396846300a251541ff800d0cae107c09a88530aad003639682831bd600040118fd305e61c7c3978d4b00d21cb46c7805d0e5e352c30486830002008c23191f31fa60e4c1c4836b001a1ccc11d8bbf16a216cc0f28217077e43e2034c0010046) (ReplayFast.packedGroup 6 0x1666523814f0b3114762df80d903b111b60a083fd07ee16f429c862706ee24ec0a083f707fa068c2368a470b7a14e42b88a290e4a0fe41fb8727276911b61bb893b029e274c23689910346184c31583771276053c4e9851703460fe41fb8a2906c24ed4394851d1ffd18ae1bb893b029e274c0d183f907ee184c514872506c24ed2309c66306c23dba2d8c10706ee24ec2d88a47029e0e4a2d8c377127605041fc83f707fa16f42b8855d0a7228a45288725011a108472b446d86ee24ec0a083f707fa11b447e808b0b6225d4309814f148e16f429c86278e4a3882309c46d072516c61bb893b02960e4a28eca470a423dd2236c5b106ee24ec0a0802b00420fdc31587250e5e189c309819d012228a42b8856508da291c28e814f12ea274c1d682fb059a0a6c06b8195147a39cc79584891e59189e11783771276050431346138e5e1c941fb8e4b0c263902315c62b1c41184e2908a470ae21574309462b86ee24ec0d1819d012228a42b88565148e053c4e98f6f005600843968353032a3d022d8c37712760fe41fb85b12036395c0d18091200228a43938571206e148452345b1845e0ddc49d814107f21c9439785b11c86189e9d383410676284c4e9855713e516c6397872506ee24ec1fc83f7034602448018ff9145214842b88a468b33091c4e94557874a155a0e9c5bf03a5162e16683cf20f50dde2c585690af615cc5288a29148e16640d9862b06ee190429086270b6119061fb812b1ef918ae1fc83f70e4a1c742d885211e163dec2a08f868b3315ec514856914a20fe41fb859908423dea2ccc57b145215cc52385210b32189e39182528c4310f4710459987f20fdc71385991f25162e47e858b0c420b640de85f70bde008400c857b06b61cb4397836914522644102880d011e1bea310c36313a5184e514842114a1162e2c581b3072615cc523857b145215a452885ef0c020b6437086d70b630fe41fb8f171f0a3e4c21d85411f521c747dd458b8ad229442b98a470a1215ec51488fd0b16284c0a085ef0c020fdc0df8175076e0e4c01781dd0f721de42a286e10dae389c2ccc43d1f09165670c8f69087a3daa2c5c58b0b1f02844ba458b82820ea41ef85bf04b617f42f786810b061624979944325c2291c1fb857b14521004273902301ae14122bed0990391155e166834d05f5094e1fc8f9704a610ec7d6454f86c207f417e4547a17a174228eca47029a24ea285ca33029a24b2260c4f30b9d12be050897a894b4efc7ab448b87f60fdc2578289096112161e793b888e313ac2e7446b8142256222dc6a11d550d160e085b90689102e410887487db02844ae436b8042009c07e9396869703ac4d742658042006405382c50155097607688cc84b719ec51e41cf87f20fdc12d41a9877a39ba035c7230bfa17bc2df81a900d61a047d841a98b7e145c394871b024e167c01580210032009c0e78a1914720ddc2e8884b20d64a1439c81a904c9073e2df81270b3e097451485cd109641ac39c873f06da0e744fd8265039e0d2a12ec5fd0bde0fdc200825c869717f42f783f70eba1a047c08e830802122451682b5287e267a0d4c5bf024e167c2c183f90056008400c83fd004e286451c89c306ee05742e8857d1096156483581750e7e0db4717406b84ca16fc2fe85ef00d61a040d442658b7e17f42f782650a421a0477242658b7e17f42f783f704bb1a047c0406b8a2e00ac00c857b02de159421b85bf0da61c8c39687290e36049c2fe85ef04ba2944340806a84bb167c2e68265109106a6369857b0aca10dc28b87230e5a1ca438d802b00320fdc0d48f810a423b943ed816f0b7e01ac51b41a98d9e1b4c2bd84370a2e1ca438d81270b3e16242c183f907da0fdc0d48f7f1f1a3eac29085190c7a3b8c3ed81cf0b7e4bcc74088b9012620142e68857109219a43cb41a98af6159421b85170e5a1c6c093859f0b12160c1fb834b04ba3da47bb85211db61f6c2df92f3146e24b42a085cd0f9206a21a5c6cf0da6145c1fc83ed07ee3dec7ca85210c663b7c3ed81cf0b7e39f445c8093100a19d442b425d8af61594391872d0e3618d436786d70da610dc28b812701420fb401580190cea1abc12e85bf116624240b5894f10ae0eac43082fb0d4e0b3419d895284bb18d421b859f0b1616242fb83ed0056008400c83f7004e28e445c8a37138624b42e78857107a1424425884d10c2204c41887a70d4e097411782430472148490481a710063d92035c58b0b1217dc1fc802b00423e3c7d98fa51ee201ac2a08f611e2648240ca831d24b509962fe85ef0b7e1a042cf83f70cf63e0429085191dca073c97d8e8284bb3df47b4852508de068c70d41278142039409382f50aea03942fe85f712ba16e41a28a2d04ca097434e868d1f3909961a28a2d0bfa17dc1fc869d0d1a3e4212ec0e5068a28b425e84bb20c1049e0e0857512b903961fc812681430fe407280a1024f049c132825d1a8210e4213426587f2350c21d82531a95097621a836b084d049e1fb8d3f1f1234f421a40a181ca10dc1fc802100320fdc22d825301423dec7be8f7f0886386c12e83f701420fe47bd80e508b6094c7bf81270ba2212c3d587190886386c21b8f7d20d6420c13281bd1ed206cc7858409049a3d62132c021003211aa093c0a107ee0fe47bd80e508b6094c7bf84431c36))) (q (q (ReplayFast.packedGroup 6 0x350a132c7610af215d4132834b05ea17bc1fb83ec8bdf15d42fb85ef057e1992322d0510d010d2e15a9265004e008407f8345092e1c9448189af06961a4432247258042009c07f868d0c8a097607c825c8c8b0d1476843f787ee1912389c56d02dd1bee2d58509029e5082373c57900d5184e2ba88e08a17134c26c8a18891727649428a4c87f712242438e82868b38fc1a2861284b70fec1fb825a868b1b9c2688e3f068a122c28584d512c5142e2ba8e3f0dce15e41a283f907ee1bec273856d0a161f6c76e84391dbd1bee37384d514311ba63ad85dc891716dc24546e79c7e0064213806a8d973df49c28f9a8c8b191495c8fc68ca70db494b425b8b7e096a309c01900d50ff61db839b07b500660108171005600640c783fd0dd111ae9e5906719a10e0e37393ca86d705e478d40d986b24ac200cc0190d960dac0b8838308d603641ce83a11371036606c94490c2627fa235c0a10b4a194c235896f0bfb137c31340d987f60fdc06c85bf096e12c433984d10c390e0e380836b0b8a0f3c3ac85fd0bee0adc350401982e21ccc2fe85f70bde00ac010801907060de41bf83ad0df61c041a9858b21e606442e2910f0aba1d64391816b05fa462c7eb4653814224221c1c1710d9600ac01083830ca61ccc2fb85ef0056008400c83cf0e020d4c2c590f3059a06442ae872305f60be497181fd1fad1bee0b886cb00560084329c18f07fa194a1c1c1710d9600ac010838306c20d4c0c783fd0df600840b8802b031e0ff4389802102e200ac0c78f1a8df7248c48d890d126a4f7c74943fd87f20ff43a1438382e21b2c1b586fb07620f3c1c187350e491d0e2e286ff0ab11cd62d2839d22090e0e1d883f7124616941ce869d22ea512426886cd125a0e0c1418fdc8e4b2774390c5a5284d1c4e0bb817913d91bee0b8802b00424ad40c8858b0dd31b2c329c4df0ca51b9e8678ebe8ca716942e7884920ca194c49a93171235194e8868653076e2772365c2c306d519860c28f1a8ca744346e689ec86d7137c34e85c70cc214041b5875d20a211aa1b5c4df0d3a05c4015802106d6236c1e592b5032223d432988d7257a4c5a361c8490ba11986013802101fa198426f869d02e200ac01088c111b60f2c3ae92b5032223d40bc8f0e8d7f169c1cd91068d3b16941ce91068ca71d742fe85f70e0243dc1ab91430651094e1fb82531f1105c60b886530d3a0b0c050846b12c61a9e1ce94488d3b05c42fe85ef0d0215ec2b984510d260fdc4fd8a0513fe100433d8f808d271694331c39d22b911461e5866282e3194c0e784df0ad205c4050896e82e315cc33b85cb109241940b8910b0142252a0b8c5730cee172c4249065106a4c5c2bd85f70bde0fe401580190d261c041ad845112ba25a421085090d3a15144a7817102ea4ac43328945040a19743538ef888a30d6c2e5884f102e212c3d58849106a4194329857b0ae6114450f84210d7e162c15e81752092281235fc9c7283e0aec4e38a1f0bee17bc1fc80190cca08144c5865d0d4f400416e8fd888a30d6c380857b0bee17bc1fc80190a124f4434e89bf084215140ba92b10cca25fc102865d1fb2400411e84508d3b0d6c329857b0b160af40ba90490a8a10844fd46938142254a33bc5a70b4225a2277c4f309de2382335c4e9158919161fc83f70c8a397421d86698886393a331c75d2545194e2bd85c70a0615a4010802701fa194c47a866189be4ce2329c653004e008407e857b0b8e140c2bd83f909be198c3ae89fb0cc2236a331c3f91d9640cc076842111c119860768c6c8ca715cc2b486530af6171c281857b07f2195c47084df26e1195e1db92c08ca723d4520865181da168478e464587f20fdc80c82f12059190675c85ca8c57207c42746278efe4f2a309c3b70b4a28dc496860182f238ba2d8c3b722060f622ccc683099114e60a794328a3b0f04a12449587824f9a1c9c6d71dd1096e06c84b080d701ac1ce83a114260b0c1c9406b814225d42fe85f70bde166403590b70d02096c7da875d14b60af44d5869f0d1e3eba236c4d5092901ae2cc806b08da16640508e9512e911b616c80a112ea17f42f78601148e1b8436b846d039f16fc916406b8b3202844ba83fb07ee274c0359297147a16fc06c84b70a1e19cc3658a4680d7274c2d8893b142602844ba88a31002411c4f9806b24ae291a035c9d31146200450985b11276411c4f982cd06a6225c82d80a112ea0fec1fb81cf0a3a16fc06c84b70ce601ac29c451d93a6284c2d8893b208e27cc05089750bfa17bc340825b00d61d8c7da406b86a600842c591550e6607042e2910f00d6425a0e7c3ad039e17f42f7851d05f61a0412d87231e0516c6050917d12e9166647e80a112ea17f42f7802b00420064013905114721a0412d84ed0a023e6a2c7c4011ef914e69e28a5a88db1a0412d8fb086ef05dc76941cf8b1e0ddc49d81cf0b7a291c0a789d3075a0e4c0a08612839f0ddc49d81410b3205047918a1308da19641bb893b07ee0ff429c85710b621c9c3918a2913a60cfc0e7446d86ee24ec313814f08da291a313c627072511b6313801906ee00842368571014d189e1bb893b0c4e274c0a5814f12ea3a5452346278282028431389748b630fdc1fe85bd26c111b62c781410b6223f41bb893b08da291c0a789d30c4f0eb4309c0d703a1) (ReplayFast.packedGroup 6 0x874403815b21d201c4039806d1eb63e2c73e8edf1e1a3a8c01c80b3021603243c5817d05221f7a10ec00921c6126424f821d1a56089400c91f30a66438c23d847d093212842c98fd30c5a07b40cb945705a2056c30290e9085601e40968e3114be2a2454681791e1e381c2258f10844b3e2c7c786af1f190026871847d0932127c250848123e6145c7e982d90a6614d4004880702b643a402b807100e601b47ad8f8b1cfa3e3c7c98edf1e1a3a8c0f38611007204c4059810b01921e2c3c7876510fe179436c4009803247cc29a853321c611ec23e8499093e12842cd85930902145c7e982d900aa18b400081ed043a08940cb920b28ae0b440ad860521d218bc32680791c6209147108df71c4637f47138e291c2e389430480390d760022122c24504763e9c75384bf1f3109167b18f5d097e3a72112c0011f1639f470e8f8d0486043c11d844b1ed63d6c11582e900ee0a84751812d194d087600c91f30a66438c23d8499093e12842c984810a2e3f4c16c862d03da087438e8f8b1cfa3e3c70e8f931f2a0b44018810f0c221aec302862f0c8619247c88f5b0013199c0f380090db1087600c90e308f63f4c31681ed0c8e181437c842c824304849bc407d835e154c03e9154836f0914905409b84ae026a066c535035e3ad203ac56d015d018e03180cd09e21eb403a8d5f036e176ca1741b79a6e1c8c69d8d57100a351c03c844b192e047c86684611a361024680406389e21eb403a8d5f0e461b9c000871b0f8a34dc6998d3b19ce356c3d9806301321f3486f81f4819b01d43d684f11abe03340008d371a6634ec673860f00c6217410e40cd89e21eb403a87c50cb2000406682631abe34dc69d81b7043b1c6c6ad413f8b4a0bd2066c06d09e21eb403a87c500020e042c48733071e047c23082f7019a34dc6998d3b07be340431b911305ba437c6128b69182e218c2d991dd25f10336000838f07020bdc6998d3b1a020b7415f8b9e80eb0a8c27890d507120e3c0668071049a3c84112807503664402066c4f1027e03341518d5f0f5a43543918001071e0e0417b879b17a21ccc6128737064201ec10e822f11261a5c309473780020e3c1c082f7037e346c5898c97033a340210ec001043a36546b58dc71b9234243e592da843b1b9c000915910c6437c10e8c9b1946444c648421d8d2e08746718da2827f357c278800107020e3c1be813f045b1c8c17c413f9abe13c43d682a3027e1c8c86a86590002458c6a18d331a7e1ecc7ed413fa1aa0e241c780530a6a106c2f4813f21e2007409b822d0e360c9a09fc0010336350c6998d69192d033615184f10f5a435432c80cd07120e3c038824d044a06cc403832d027d087639b8733043920166a1843f1a8d0a8e15290d5054601d23f6c5090fd316aca1047db8096105a112ceb1064e08923eac0011a651f2e87291128f8b00043e587c51acd1f2e000823f0472358a3e4c2b3056e02a23e2c23f046a35e23d9cd3b05be355a3d6cd4b0e52357a3d1c33928111e6e000879b1ace35cc1708d028f3744ac16f82e31a0d1dc60cf8b0f030a2c5a257c053095d1d4e126919e8bc701742f1474f824a460a373c0010c1e182c6b94613800235c41208cb6827f516c09f450b8b66504a278c72d1abd13be348868d181512ee3488d1e895f14d40b7441f808e01bc0d680a686fb01c412691b2836f0e241c786e3064a446a0b8c33f08d504d61c5837d05ed049e7848e19033a3b6a035c1b70269008600a916e8033049c035802102e20062050d29d20ba442a00cc0210af60064424841f024e01ac01080a112ba15cc50f85a10b9e142c0e784ee804f131475d401980324dac013441f883e0064093806b0d86009a245c3992501009e013857b0041009e013812700d600842b98a4d0b421734425906b095e45f42454027945a049c0358019120613c434e4019804e006450b8021078a15e40358573140a16842b48a0b0a123aec95d84c521f1109e27980e58b9e50344244019804200643734021897601ac21384e3097601ac07280210c251d36279939889771d340138019142e008446d84f30ba2212482d874f09761d1a3a7c02700320f1450b474d8e86008400c865712051b0e9b586c284b70ee412d474387721cd212dc4f304b51cfe27985d0886b0ee41cd83f98b4e4412129c811109500ae1cc833f07b100860138021005601ac00c876304a5096e39f85d080570394010c02b0042096c03585750ac224a4512819102f2346468d84351e3509962e1875084b7009c12d89fb004e006450b826509ee27fc1a2c5a325ad09962b2802712460d141fc802b00420644505817926c9096e12d8019145a009c2e383450d1a1d8c7dc425b8ae2096c2b280190b9a2124832905b04ca19dc9e58a568e7f49fc424467789be1a34995425ba4d619dc27b825a880b0e6c20244bb804e1a3450b4265804e248c9e2894084bb12ec7d040278586009c132806b09be0ad4466825d07824afa013c2b504ca01ac01380190e7e252c4d785a725ad1cfe013826500d60064132806b078203ac0ef9065109213cc2e793ad0b4e25ea392c08b022d009e1a28027004203f4132806b09be0fe482885011d4a3e742638f8a87ef0f1c1fb45f79eca3edc1498eac8bdf05dc0d443f7869a1faa1f6c3c51b990d2e1e5875285eb1ddc39f407580ea)) (q (ReplayFast.packedGroup 6 0x35c092812901b622dc38b89811286263435f8986916f05ac4ce89fd01f21a4426a8ec890831e4415b85ff0bf245041f183b10c8a22dc42086a5133922de3528946908319cc405c39b07b650ac3fd46bf89d21afa3c8c2b7003e009408246458bfe17c4322471783de07b438b476b8ed64a6a38bc8770e56129237ac3a30b4a414c171917483c7078c4da4517874e07bc0f881f31a6a3d9c69b921087b30e6c1db832f28720f620f1c3f90a2e05ac0b189cf1116212442590650f5615744e481e3279624420f1c8b703c6066c1db81df209201840bf800e87f3058c37a839b076e0fe2386c85b0ff51bd60b58163139e4ff4521416b8ac205aa191c5b307360f6c19191748ccb0e6c293d065241d0dde4d080eb11c90bfe1d582f282d70bfc1e983770eb6170c2bc816b0f2219920b5c017005207b42bc856d02d6149a332c80b002e00a40f981ed0ada1c9c98a45278e3e1c5c17e42ff87a60ddc17f832f0af21992191c6cd0ff61bd417e42f383e607b417c82f305ed0bfe2bc83d306ee17e40f7801f0052180c0f982ff0e220d4c405837903220c8a17fc3d306ee149c0b183ab07a60ddc0f981ed076e1c3452989f5127a05ec8c48141029a0bfc36f8a488e1b0e6c0f981ed0b662034386857c8a4f07bc1a988c1065112a619c84a882c7058c1e9852706ee21041ee87f920ca24141d5880b06a644344a8452792e216940b189050a4e253445cc33f25de0f72293c9710b4a058c293839d03e207b442083dd0ff641ac94b933b12be19cc44ac0db07560a32420c90503de07cc19783430672202c4a1895106f24fac24288408a4f058c48281ef1186149c4b8873f10aa200482383dd24a2254419f8977090a2532293c1630a4e0f4c1bb86658756202a293c8c3120a0e741e985f90be2005c00f832f07ba1fec3ff906b10524a5c4af873f12e20ddc1b08943014a022c29386650e5613d42718e628a4f005c00f889482c7149c4a888b9073a07b40b1894d06620ecc3e281850aba25aa45cc96503e607b445c86cd0dae25341b183ab05f122e64b285ab073a1cf4459c8a3108b20042154527873a0f4c422852712e121161ad83b70b4a40840f781f306460ca41e788418dc61fbc4bb452783de0d6c0c6896b03e607b41bb83ab02c60bdc17c896502821b342d585090a4e1cf241cc5a5273920368cc83d88e270e6c8b290ae8d2f1a5c07c874887270d9c052416986ee15e400b8029074e05a42dc871307bd05a61c980290af2005c0b483770ec217c400f860303da15b42b085750dc222e420d80a7117620340469161122120361bb87610af2233c42288bc87270b0c1bbc57906ee15b448f89b50be2005c01486030dc205bc1c98a0086ef15e400b802906ee16e445943778af217c400b80290c0605a42b686e110720ddc4a689c5029a20321bbc377029e052c4b24377803e00a477486d710821d6c2c9818f06ee2792460c01f0052064245dc1ed1c3637f48af8e270a42271245cc017005205bc2f886030dc224944dd8a1b0727053c1c948b38ada05bc1d783de907315e441c892e913315d427f4895814a07bc0f6887690fb03b476848779e8638547af82331e9921d608385f90be207bc00b801f03da28549e689fd27f2138c3468f9d1ec63d4427a82330152199470a42df8bf217c40f781ed1eaa3d9c11a82331f5a46ec71542dd9eaa3de416e82de90bb1d843ad898120ae264a42dc7ab20d64f548458f4490a707bc0f9913486d30da41b38980908b23cc46185b3284a0f141de88ff0b26234a420c9650c862922408c3b7250a422401542df85be4d7a406c1ef107220443ad88410b5a4ff44da89d7076e15f48c4832f101a05d40bc89b1234a2722420c94d12aa25dc2d586d725f1204641c85f10c06145c3708029002e05a4408894d0dae3c12408c841136a42bc3d487ab20ca1fec9e589c9102244344d84811876e164c40889d7065e1012420c6d70be2180c28b86e11e0920e648893fd120920862ff80250ba64a1a0c6c18d234920460f793952349203640683350662247a406c911067226d2405c017005207cc0f682f905ee1b7c0b54805821238aa401c4d524a91f2e0178ac887030c2c1c047c5a5fe07723d9c2cd06a20bea3d6c5ab0ed91e6e21084ce8f1f4bb4270938e8dd3170c374470ba19e1302383c70b0e0e08723bbc39d24e20f6a3b8c5a10e6f1ddc94245e5a12a17946e647098b861d7c1e587548afb0e6c2be84048deb05043d587188dcf419482446498b8a1d42321c3b90c270e642d993fa8c134ca40ee4605a492442a2f2c8330f710986130801f002e3f0a2cbc2dd0ee102de306805d0476486c593404d806e111c02e86f4803302dc02680188b271c048ca44f180f2436a250cfa11d5a0434714449fa57e0db430e442b873a4bda1c7c5a10b99003e38c800f0a950e262db84f90bb90e0640185412321089e32782a50376089a00cc01920dd0c8600c859685eb00648d0415980320562110c01904410ba600c932e8547006492f4275803209d2150c01927210a4600c8708848b00646c0423d80324b7a112c0192271087600c8604805b0064016417d8c6e0174307823d006a05f48e2821d012e0cd47e49218843b183c8bf417d8c6e183c11e912e82b748542f1410b8b8a1bfc3a84009a1c611f424c84a1090247cc7e985350012) (ReplayFast.packedGroup 6 0x3bac6ac86350c6e18c47ca8f651f6e11540db91f711223c841528f531e3214ec71490c52226016c0ce813106063262004c0a91f560024034c635120a3e52004cd591ab600247b2824b00d23d4c02a827f036e08ac7ca807704ee3ab407fc227098d01a60048f65049603fc71480a91f56090403440ff809611a40de919e80d301a43938fba80d300247b2824b01523eac7758ce90f821e7c03480ff1c52012c43040ff886e092c2218f95217e469c44892d11e3101a67758ce921be218c0548ec11f5500260548fab1dd6079c0048f53046a04240348e2900ba056c0098011009e3a1c3938fbb19d21f043e3907d0f0e08542f191c3051e041c07f8eac82b7079c0048f5301523eac11a810900d238a402e815b1d0e081c7dd86290a66106c2318fa1242a34b2103c0a91f5608d430782071dd5056e0048f5301523eac11a81090c1e3bac0ad8fbb040f439c674415b81523eac3148533083a106c25384551f423e54036808480d33bac01f804b08d245e412f91d7037a201c055874f13063eec7568f1900ae3a1c67480b300d104260048f5301523eac0818e290096097c4304103886e02a47d58235040e0174221844b1f2a3e8408180130022013c96a8e8702121f0483e8215051e42e42fb41099dd633a40fb8fbb196a3eca081c6231f6602a47d582351dd600fc6ac8d5b02061f0483e8215051e1cec32686a1085a17ac2a684a2801302a47d58eeb1ab2356c02a825505023a1c01c815b086e47cc871852f09022184714823b08863e5400491f109e23ab4a2b810901663c6496987850191218621b81bd01560cb410bc0731f4210fc7ca415b80aa09540548fab042e08ec714846923ae06f4055832d1d5a01cc0ad421780aa09541418fb305023a1c8fa8fbb01523eac77582171c5211a40de832d11ad085e305805d0072197c10b886110ce0c0c83e8787042a025c04a91c3051e066c0ce81071d5a2f2c78c49058c6e18c47b28fb700fe092c44948fd810a3e82470d0d51ec9235e3578fa0916b14cc8f944c7898e3eda0adcf95097a3e82054c7291f7d01b60368e8705121c42036c06d1c52112c087815a80db01b408f8469009602a412f8f7722f242142308fbb1e32102477547efa1be32823dac45f08de09747ca474b9e421cee3548fb68e231abc7d94705847e3d4a00cc0191dd516062d784790b011b9600890da817302e424e90fc8947106420d84a3093214ac2ce46958092467a312d4352591186e1db8433209118662d292d688670e74293422180ce10ca0f2c353044105c61cc8170836f00040db40418082079230ac2430d290bc622282f08b170cd49f9425186a6162a065c2510195177e30d942c83f70b8c0fd45938eb6164a2bfc0011ae115560008d74886708e46574221879a08821b4c62524610c8e141933e85430d4c150422b800208aa18bc5c50e0e1d52184c15f05350c1e1e5875d25690bae1da857f099a48bc415837126390a9e1db8fe6845b4d4442441f5879a234a0dac4eb035106c614785ff0bf2066635086911f71063e0f683ad0646058a0c6c1f11abe35740f9839503da0ea41d28947132e0f9416e410b83de3d9c1758fbf021605d418682a7079a0ca44ce822d06b225f2085cf1b031a3de40c7810b0331063e18b81ed1eaa07bc7b3801f0052063c1b481b1046638aa085c1b50d06042c18388fc831b0bac7df81b50d06042c0f78f670c7607b47aa83b1065e08c418482130f9a1f3c86f883f054e0f344ce89ad27760664832853b031a1fe4379890f0056177c0fa42a785d63efc0da86830216266415389da85d706d4341810b03de3d9c2fc86030c2a0c0c38882eb0aaa3032175c1ef1ece07b47aa8433036a1a0c08582eb11ae0acc4c04615836a1a0c085861511c2235a30ac199060e1c144cc4307873a07bc7b383b107a20f341538fbf0aaa3c6c175830713ea415485242eb836a1a0c1d883790bfe17c438e8fad26961ab4354868105d6027c0b14433846a1c747d642a7873a07bc7b383b1054e0c2418687c4854f0f340da868d13e906660f781b50d06042c7b385f9003e00a430182a7079a06643888f1b1f7e0c344f581790a82245c2198f96854f0e740da81ef0d06042c7b3863b03da3d544d6822d134a1a143f7897d116a07bc37186ed0dca26649e983590652185430c81750e761ed49dd410b87a20f3c0858999003e00a40cc8661134908b60f68f5503de3d9c0da83b105be08c47d186ab1f6a027c3228162836b0a9c7dc83e3054e07bc7b18379003e00a411683cf0e963edc482890906120c347b98f15036a063a484c3b113b60e741ed87fb20d64a5c82889e2920b0a9c1bc822d0e963edc1e781ed1ea207bc7b183b10e5a3dcc18489db12a205ac17989ef0dea078a116c76302d21cb40f681f30459240e2ff85f90796452a153c5ff0bf20a9c35048fd8d1a26b22c7c4e70b1d23d66ae90a291e742747b248ef90961302474d10b134d23861e689da91b70ee41da89ac88ff145423f48d7933a1a3c50a48cd914a285245bc4f3287d1afe1f186bf116e2334349899d01d22362466c3e307a21d8a45dc017003e029438b890a916f0ec450788f9005e273c1cc934490834d8c075909a8f230e6c1ed87f90ff641943d581cb0b4e269c9b188f88d7f17fc2fc914107c60de40f881ed05820adc3c88841051a))))) (q (q (q (q (ReplayFast.packedGroup 6 0x118477591130f8241f488b8102803300247c380a91f5600fc71480711f4200643c190c10bc245cc7d982891d0d00660548009007e00ec03884751f423e1c7148037006a3eac0588ead00f2006402e8f650caa012200cc0a90076002401f807108ea38a40218f771f0e3eac30a8f190aa600dc01a8fa101623ab404b8d2d0336068c74388c10031010e054803b001200fc03884751f423e1c7148037006a3eac034811b015200240218f87006a46a47d5407180123e1c01a80a91f5618340388f950c6a42cc01f8e2900e23e5402f803500123e1c01b807f012a02a47d5803b1106229a03fc0a91f5601c47ca863500123e1c01a92e880e3116401d404980b6432c2a98f18807f00ec01f80491f6e00ec22f8f95097a44fc756404981523eac01d86ad007d00d601a8fb300e20124714407181523eac1208070809300d47d9803b00921ed47db404981523eac0248f65046a01c61418f52809302a47d582831e423d4c1208e28807f11bc7d04035807602a47d5803f1eca08ec11a82391c523d4c7bb8049037a117c2378847006900fe0548fab007e3d4c120874b1c5100fe11780a91f5600fc449873a807f08bc0548fab1ab2356c03b807100fe3ab47148f9504863ddc13f827701fd00ee01f8e290076356c6ac822f01523eac1218f7704763d941208f5305063ecc3548fb7054a01f69348313062a01be13f91be807701bc01d8f9500123e1c01f8e29006e02a47d588670f0e021403e8fa0810b021474380a91f5600247c3803f1c5200dc43190c1114e120409484fe810b02a47d580091f0e00fc714803710c64304453848110ce1e1c01d8f9522e6470c7d08ead22ce19547b2805d1f96025201dc0091f0e00fc714803701523eac02f944510c6219c8608787114e0254240810710b200ea03ec0b11d5a487c0ad406f80123e1c0548fab0c1a456432f8f9500db02a47d5863711c101a602e805b1eca42fc78c4043815201a47d5403f807e3d94038806f23663bac03680431f2a02a47d580091f0e511443190c123b2081a037c06d00863e5401f8f6504923d4c0548fab00123e1ca2287ef10c501b60218f9501523eac117806d1ea608fc7bb81bd23ae0cb447e406d80863e5401f8f65289a0124428806c8087238401fc0a91f5600fc7a982831f66010c7ca809b11ad010e0548fab008608e47bb918323ae01b609588fc808700fc7a9804305063eca021c03f1ea601240548fab00123e1c3578fa104ae026c09581211f2a2a2475680432182024c03e40438f9a03bc003403f81523eac11a804310c600fa021c0091f0e010c0548fab046a484a01fc0091f0e183490c403b89fe3e8201acfa1010a3e52004c009007e00d401d84691c5100ee004803b007f119c7d5403b807e00ec7b2403f806a0344207803f001201b40378f5280db485403640d180da1e1c433823b006a10dc0048d611f76182c90c406d806a10dc04180d11ea6178c2318fa100da1282068c03f001218b4037c2550f3900fe11d8035086e3ddc0be8f5300de00fc03ec2811d0d01be31b8035086e00243c0878720fa219c05191dd1e323eec09b8d6120a214da01fc05d086e34b42318fa0807700d401f8fb708c600ea01fc03f1f2a00d4231825c807f00d42298fa102b600d4229803b9f4235dc38840358012014c8dc8fbb0c1600fc084803b00de38a403e8f53006a478486f886301a249dc7d986a91f6e06b48ac8f9500fe474a0d6c44308963e544218fa081a314d4004407d90d60022037c03b06fa002201dc00923723eec084860b1eca14d48f98f53007608840be8f191c5206b4037403b801214d48f98f531eca042401f91b91f7600ec7148443006a3e548f0807d0f823c6483e80a280773d94004853523e63d4c02992771f66042401f81b900de3c6405187cd21be07dc01d8e87024a02b2037c053083617c409b806f01a200b201dc009037214d48f98f5300a649dc7d990ff021200fc8dc8fbb03ee00ec74380a7094e085a01dc257024a3d4c743803b23c1034602990ff01a24442084cf7701971cb47df403f801208bc01f8f7700663d4c12082351c52032c7b240338c5a1e72004c0a91f5600247bb8109006600fe1178243047e08e47148f531eca012c8bc86950c5a47cc102807104fe1f249299334806700fc7ca8109036e3c6410a80091eee02a47d58eeb00663eec43984091c523d940258f211ada3edc095825c8067042401f8f9500123ddc0548fab1dd645e42998e2923e6110c01987c31ea5042601f8f95021200247bb80a91f563bac21b84691c52090c019878710ce4774103cfbb0e463efa0dbc0091eee02a47d58215036e1c14103421581523eac307860b1ea622d47dd4207807e3e540048f7701523eac77581b71ea6444c3e38787040e3eec8bc8e29088600ca103c0091eee02a47d58eeb036e3d4c88990df10c600fc7ca810910e64774714843f009642140958fa0836f00fc7ca80091eee02a47d58eeb10e638a412b8806807f00247bb80a91f563bac6ac8455007e3d4c0db91f31eca14cc7dd84090207515c78c403f88aa00247bb80a91f563bac01f823f020638a402591791f76081c78c8409033e3d941a48655049a4eba103d085283204ac3268fa102b71ab47db4103821200247bb80a91f56056c7b2810302f9056e22a90d4821300247bb80a91f56) (ReplayFast.packedGroup 6 0x56490241e389aa0fbc1f981e282db058c0b693ca835b0fc41f984d5035a499a0fac6e5082d07ce07c81b883e31dec2cc875683c70e742d781e283cb0e742d781e483df0fbc1fa85ad029a0efc85741ed8f564d320f2c3ef07e613b40f1c67b091d06f60ac88370a8906e61f883f321ae077a0c7c3c5031e37320dbc1ad278906c694181ad8d1a209a0ccc4ed0921063e3dc877902c506362d7867b0eed05ae1f783f507e616bc3cb881924d905a633d930082cf48dc3f9416387ea0fc40bc854482b7086c1ac83cd053a0ac20acc3f307ea1db204dc3a30c390216042809a813308c404c41218a8e479208dc5a308e104663e58c2282170ebc0eb41098eba0d2a081c75b04c903fe07f810315ce054c59a41038296053c5bf40ff96d22c4c0a68c20802f005c18b40fb802e1c1a001c0170005034600b8158814b005c0f2409d802e0ba2033c0170541010e00b8290807f005c122402d802e0872014c017005900960339186803f38cc00f8ff30466399200fc241046a38f200bc03f0586027400b85ff0bf2007c01286a1133a04143524017814a010c00b80288197137c34880f905d64522058d10d0153419c82340a5815200a601f8693076e0e741ed87f920ca442c15b89a6802f05ac3ad85b90382170c399803f002e00a42ee812910423af4296885e8087010c9bf80a48087029401f9283115222bc83588290162283c26f804308062552058c1690162010c4aa40b183e207b41d19301252e19cc44a89fc8087191402140a982d24aac0b540a5942a0edc04e89ad22161f7c8328371241d027615b803e81370fec73d404383e207b406b8042810b1b2c1fd839080ff0f0c45b403ba0b6419401d81dc80db1694864928480d30eac203403f807e01a4036808500fe1d8c0b4816b12aa0e8c17f836110ea217203fc06d00d2026c159807f1302005c00f8e970e2d01fe04d83d105661ccc042806d00d200fc0b5809d214601fc32b898c80ff07b469881ef00fe1cac986409d82c616cc15983ab03c60fe43d285731175026e04280690136058c2d9816b073a07c40f683b70cca1ddc1ed87910ce61fec060828d0756078c42d83d911d1026e034803f133a17fc2fc85f10c06026c07d80eb08b5026e348899c812f04f42ce408580d200fc2ff85f90be2180c0e083af20a21a0404289fd0cf6353c85183b1012e0f4407d899d01d63aa204bc8cd007d0216034806d012e41441d781c103e607b41ce8085058e026c46d816907b648ec1b087fb05f241ac366929722ea16ac517409b873a1ccc85183b107b61fec835929706ee41a204bc3af03821d8c39986bf2145021682883af038201b403482b3010a1d8c39983d12145021600b801f02d21d6c95580a50e2e261c4c980718cf64542036c069007e01b4038816b0bfe17e42718fa305be26041598199133901c677884f31f460b7c0388981056603a44ce40719f460b7c0f68f551abe35740f78f670bf217c430181f302c606c408590a304f20c841438e8903c63ed40fb82dd0dea1f0419783b320fa0f7410987fd0c6e18ec92c406d80d207041d781b102164e32034c3a7056a01a401f85ff0bf217c430180fb00da03ac6728ce7214501b62ff85f103de07c40f6818d07d201b44d385a509e6173c425884f20d61e5415f897d094a020c08c80c1051a19cc340930120a2251a036c761031901a615f86030be217fc2fc83c901f60f2c1e3890307c20f8c01f80690a2e01b4075868f1da101b60f6897d1ef208c47aa406983de27d44d6899301d60824761403f807e01a446c83e107ca0fa415f88c711ea07bc00b801f1b1e15541198393197901a601f832f076e0e741eb87fb0ffe41ac414806902c605ac2d9904d11f101a61ce929720a2239201fc1ed00e223641ce806d118e021403488cf076e00fc1ed867b0ff6239442d9051118501a60f981ed05ee0be417986cd118607040b388eb0b5601a497c83b1229a23fa042c06d118e01c446c839d03da0acc1d783ab1192058c467870d21dd01b603888d9073a07b403683af0756058c467833d10b64d5a036c07100fe08bc16388d9010a025c03687d52145025e2fc85f10c0607cc0f685551faa09d419b81f4810b01c403f822f058e23640428f7900e208bc163807f11b202140368d3b214501b61ce83cd07a2234c35f88ff0f4605ac0368168810b07bc0f981ed067a0cdc11888cf11a60be4429809d211d01fe0f781ed1a6234d41188d3880e301c41f383e3057e231c15a88c900fe1d7447f407f8bfe17e40f781ed0e821a7c347807f214636846c382311add01fe2bf8da304623622038c1ef00e20e941f58903078e0f2c1e488d311fe23243478ff7041201fa038c07100ff0afc4634071919e07bc0f680711fda3f5411a8233202a09847264071845e07bc00b801f03da38d419980a511a638e41d482dd118501b695588bc80d30e741ed87fb20d607cc0f685ab250a45d446786cd06c2063c17c4049a6a60f6a021c3af051900fe0b488f90b4a1dda01dd275214900d675788051d11006693492a70ea100260048f8701523eac00c8437087611142248f951f4238a401a90d5013623ca01ac0a91f5600247c38019089238a42228fa108763e5401a809b1ea500d60658f77003210dc0048f8701523eac2228fa108763e5403684491c5201cc86a812b1eca)) (q (ReplayFast.packedGroup 6 0x77407980f703b21fec1ed41e383c60ad454d41e383721d7c1d385c3057e078a0f8c0f303b2212a078c06101e207663d5906b03b107be2d281e515360ad43318abe83cb0f0426f80f9257d078e1e58755151a0a3c1f5831b1ece08249478ab283732b6c0dc80a11535076604183a30b661c640e59297026200e48cb41b995b606e415a8abf28022a9a0dec3c507320f6c3fc905b0e8e41949db84bf0d3906e656d81b903b22b649558a6f056a2afc928839d0f461fe455983cd059a06f491541d995b60ad43a18abe83732b6c0dc8a7e837b0d4c1af836315662afc0588a6e83730ad49d08abe835b0edc1ce81ad154e4aac537859309522aca0d6c39d0b262acc1988cd10ff641ac942856d15a506661bc922a82db1d84923414f829e00b2041c1ef010505ae1cd81850f89053e28882d08107020c0a781991421053e0a785b301060fd41f9876d0f6e442c15a89a882cf0ebc06b81d881f71d74778401781f6005c32483d108e5058e1d09448829f05ac0a785a502d9057e3668556829f058c0b5815f0106293c0a789390abe29140b389d1005e45f447d414f8106053c0d689d1067e0d04508898f01420ae44d441ad829e020c01788fb035a28441a182c1131d06b604190b7057a28ec4d483c30359053e041814f14224aa41ee414f8106053c2b48938829f020c0de81e3148a06e40a789d1005e23ec06b944283c7453c0dec083028206e42ae8a4483730fd41f985ab1fc60fbc1fa8214836316c42e8416b82be020c0b5819903de293c1838a108333020c0dc81ef11f6020c9aa82b7135105ae04181ef14b1058e0b583c502c505ae0af896d12f205ac183895682d70edc0b1c08312e64b0426f88c503c60adc4a4415f82be020c4b981b102be020c4b985a112ce15cc0b1415f82c606f410b815f043606c20afc15f010623ec51d81e51421057e0af821b01060fbc1f99443018205ac47d8a3b0332020c9708a4507de0fd440c881d20b620cc29186cd0dae11444e88a590aae48cc4f8416b82be510c060821b07de0fcc0f888e709a605aa0f8c21b03ed057e0ae815f03e2084c5188167138107c60ae815f03e1084e0ae815f0106084c10d83f507e613ac320421782c6434c10b421b810616942d78a3a842f058c8be81ef0106084e522816713a106f60b181ef037908162609341109107de1fa83f30eda23ba0f8c8ed02ce23420f7c3f307ea169475d41bd81060c2452281671e3e27420b3c3ef07ea0fcc2d586d702cd058e04181631272169404181b1127106de1d4941083630fd41f98eba82db0fc41f9868d09be208c264416382f2058a0b5c5c90c5612420b1c1630b4a06f20b1c08312e605b40bc8163142220ec3df816b11f603b40ed416b8752020c6df81f11475056603993a3224d020e0db8561044e020c0ac816b14aa25b438483cb031d05ae0ac816a831f1c7c945415982b215840db808314aa125c3418221031e0fd41f883f30f5a20942644159810605640d881ef02f224fa0f7c1b7010605640d8818513ee0f1c0ba818f0b5a089c1aa8e3906f607bc19341b1831e16b40de4159831e16b411540838362063c10285ad02b21edc10b87a9044e06dc2ba83c51b9a020c493931727a2277c94689bc810708141e281b1031e16b40ac87b71b9a085c4178815038e08840db83ef07ea0fc422781bd03ee14940418175030a1b8c0a0821d06ce06fa102c1b102d708fc0b58579040905ae0db816b0b6e3c8c0a0823f0436063a0b5c23f02d625842dc821282d708840b5423f8b56063a113c761036d08860c785ab036e1d842b0857509b6288c11f8a2b044e15842ba8a230b72256c2bc8220847f15842ba84db144608ae0db81ef0e11084e0db818f07de0fd41094227836e063c1f783f50af2088410282139e4605041094205840a241a110c1b7031e08840fb81bd078e0d5c92386e302ea4f82110c3ef07ea0fcc3f981f710661bb4292814d123108760db818f120e24640a983f7122507be37181f6836f06dc0f78579124107be0db81ef12ae063c2d6814d04370fbc1fa82138a4a084c417421787ea084e1f9879683df063c1f783f503de084c41b8831042b16ac29242138ac206dc0b18a0883df16e40c781b70282053c12389b6831f06dc0f7856d031d08160bc81bc83ef0fd41f881f6831f15e44988561031e292c10289670b6628fc2c989e702f606f2102c18f075215b452587090ebe0f2c92541f38ba616e4791922903821ccc24b80b90a6107c62d781bc836315842ba81b11445063e2bc85610ada28fc0c7893083df15b450141e3878207ca0d8c3f107e6136c0d841d388f600b20dec3f507e206f20dbc57903e2074c0db820503c616dc27c85610dd205b452a41e383c625842b681ee840b158410241ef83de28c2102c16d0aea085451141b783e2078c49584f90b6e15d449386e9036d074e0f183f5040a24ac0e98dbf02820eb4489856d0fd224c20dbc4db036e24fa102c56d042615d41028a1d1496085626d81b6840b15840f182050ac236fc1d6816d1022272a109c1e30b861d6c1c48561040b05b451a41f18af215d40dc88df117e136c0db89010b2623541d9857511be136c1f883f3040a06dc88689010f76170c3ad81f0836f0fc41f981b68373138c0dc4207885a436c2f48011083108160f988ca83730edc07681b883ef) (ReplayFast.packedGroup 6 0x137c7878fa30e461ca43968f9f1f323db435d86330dde221c447888d107e43043e9881310ca028c7ae90d50ab23e2c15c829d01be3df206ec1750216171c828850101ba15942a984df083e0bb206ec5c720a214040d886ff00120ebc0e880dd0aca154c26f9203210a3e8c7708e1f1f163df4391872d087a3e7c31c8f6c85db43fc7c58e1f1efa174421e88490dce2ae2085c55d03621bfc3a083af0b8e14ec2b2810b0aa6414400484e109fa3e8c7c587230e5218f47cf8f990d761bbc443888d107e43044098865053a3df487f920303a10a7621d9445060a10a4972822f1dc2015c8d98e1e821715940d886ff0e82171c29d810b21aa414400484e109fa3d747d18f0f061a1ca439686f11f323db444787d30145042e2b281b10216038c90185c70aca13f427086ff053a3c3c7be8f8b00121c8c394872d0c7a3e7c7cc8f6d0d7610ec1c0410b8b8a1bfc0858558858f1ffc414926083634144163856505da0bc45618ad115962aac1ce84e505ea157c539833f03610bd6555806d15ad0bc63a182f085e7200492842f185da159416390510b4a2ae455d84e50b9e212c835855d05d50bb62b282c720a20bb45618ad115960e74272944685db1d0c2e382c720a215942ae80df15762ae455e840109ca13f43b1902485d72af49428aa08217161408542e987160bb216fc67f0cfa00b206fc3af01be0da216ec7230e5a0bea168ce5d05e219a480c425f8bd21b82067c0cf04bd0a462d08290858f15a4831865720a207045998c6109d6168c2e78849109641948359363221a2fcc61f80670aba307c9428c6685730ebc2c2851302160f7c06e816e856314142c7400ba0b64294832904910724cec1ee86bb0c22364c00542a198b64a1460c429d95f63e8a148c5a318fd0826104830e850f134c56842498d06092213ac0ed02023a92135c01d002205ba132c19d1de9011e02384b884c3169ca1d425f81ba00a212ec6f70139095e2d1867684ab1a44401411b8d6642f408d424b873e072a0afc77f26c501560af857900a90886276884082bf06b498f815f056a0882115c0b903e508861108c690b4a281c0af828f00aa06b427985cf109621543d5905116ee0e8c04d854b0e3219d406180c504960d6c1b18c3b18360ef40d482cb028a4afc3fa80610455092e2d285cf109641ac84186cd0f561c640a0854b0182026c33983a3051e092c60d93fd10b6318c9d482b31fa5092e2d285cf109641ac84186cd0f561c640a0809b0cea0e8c42a8a07075647a493e82c918760ef40d492bf0fea0184098822b817209aa110c1ad18d2317410bc4eb0cf603b424f415f82be01540d69263042e0f1411085a509de138487d4221a78230220afcc6902be06b210bc2171911031e0568e2c8107184436c887f018d015602a839d263606b2007c083001d085604187728427020c3b2400b8106002a0f9c0831079039604185e6818f020c41640bf8106215a05cc0830edd0206041876880ab015404082b5165d020602a80e5165e06b4584876104262d141e585c30e124f742ba8b23166e0afc57c93b1015a0824047865d0e3a38ea02ac0b904420ad4063821501ca06b43b0805502021a8c277887c80ab06b43b085b70b86125c38493dd0aea0c04325930b248a4634337866d00aa152c3d4906503e5015608080c1017e12dc9ee83cb0e660e9c15f828d003202b47e9805501024c4c17a41f3a6c607ca042c0850d95031e15a81ad042a092c9e0821501ca06b4125876101d6031c38483010b864f740808e9902ee4f3462340c78456031c640424ba79a300210ac2b5035a138c5b08215057e2d5a124c67b09da41b435a837106da41c2122c14d231108fe827854a8173088407281ad01720ea43b0924703263c6c0bb9063189908ae64084ed1082302a110c0e5044206b48318c6b0b86138c07685930eb6064c61d875702ee3cf49738e98844f480c87f8ebc844306b45f793c118d603ac2c9875b032630ec0808ef2843716cc3d241ef8b66490207dc84b10aa4f54a0e40e5835a03ec0728b4318d200bc1db8c2f268600aa072c1ad0b4a50ec0d680fb03de039439985a5165e13cc2e78849109641943d5910d187603b4976849f06da19cc33d8c5d20a22ddc96481cb20be306c0608c63211e166c99b40e581ca1694a1d81ac81cb06b407d8c6b09c2169407241ef835a1694a1d815f81d22fba07dc15f056a06b460493c101f632220afc2b5035a07bc2d2821b02be07041d4822109e6173c828884910963004832906b0cf65124886912107422f8c3668bd7069a0b349ae8406844303a40d6415f843616940748b6109e60e8c2e78849109641943d5906b221a0724920908317c605040af8bd6843b0f2c3ae929283ef0b348f441ef83de085c828821b0e7e2124832905b27ca4eec0fb90a5180205d4371944907ee0e845eb41ef842e084c2d280a116c213cc87585cf0dc6212442590650f564eec0fb924102ea07ba10dc0e91611085e0748c0a842b03ac1e0808b1bb9084e9e08b0883ef4f940f9d10d17c507be1fb8bd6817348d491485b903821ccc2e184970e1246b405c81f3252a16720f1c0f91d31065634880f9221641cc401413b863a04ec03d8194837308b493041ad837207bc56c81e3035a2afc0c7c3cb0ebe063c38441e394fe078c55f83b70cca0edc1d188f103be))) (q (q (ReplayFast.packedGroup 6 0x82209ac277026900ae10e802a81a3010c06881b88407509c55641b98b46509c177416586422f7206fc5a309a60d12068c2b50086002c13982c30b461734424906506423f12021c02b0e66037c02182b5211e070415b837314f1010e06f85a300160b1c17481b906660b0401583cf0e660eac16681c1072a09bc021835304a2121417b816504460342021c2c101ae0f3c39983ab059a07041ca826f04e2080c02183530fd643cc0b282230c9e03449ad875885d30b1c00582e90b461734425906b0b4605a41908b5e85d30dcc5bb42c78696002c13940df81be0ad415b81631541037e00582c7069e037c174834e81bf168c16182bf01be0d041908a90869f09cc0dc42c780160b1c17481b886670c8454a42e98b46058c1908bce837306e45f742c78056171c161875d06ae140426f900c84e70b0c0d6425784e60ba2015c3330056002c083805509d6168c313402b86c2095c199800b0b4617f401541fd859a0d3c0fe82f7261e496a015c1ad01ae0edc0158c310a1e32141c7885510020b049888bc880570b1c015436180160ccc12b85a30bfa094c5c7425784ae0cca1aac14127d90cce19983548693168c27583490b950d56005834b00a9082619d8208869b002c02a43458bde30ea199c00b068a0ccc1a5c5a30b9a0d26425906b0ca61802199c2c318d50cb61e2860086430f04300431b876e12a2182c5a5284e30da17fd2c32591094e1cd85a7076e173497882531c5d0bbe0b18c0e8017010415b800a85d30f3489e42e182ee0ef402b4099a3960262005c0410586002a158c06b1dd90a7e96b8b0c84a7067c129416b877a05aa14ec4f3093d0a361d582e8850f010402a415988ae056210ec3a5043909d61cd880c84cb0edc3e2406b833601aa0f6c4e1050d015e0a591888017137c29d81ed00ae09942d2800b0d860edc2d285cf10aa2004015884920ca4434425906b17ce2f6c166939d07ba1b34197834324b62e72005cb0d07724cac8a485cf1092212c42a906520d620040ee80610015099602b81ed17d60d145f94057819607b402b85a3014231820f6c1ed076e09942d285cf1092212c42a906520d620040ee817504ea4514015893717c209445e942758b4a173c425906b126e2c1a132c0cb03db16940f68beb1606173c4249065221a2f74a24816306da2f3c0ee817504a1097e0b18b1080af0f0402b422d87460a7a05bc6f90dba00b203fc449016d010602082b500fd07ee12f873080ff01fc02083070b4a07940b741ed845a17420b7d2d7153d057e1328f2e821f17149cd407f8aca01fa06ececf01ba08e49cf40dd9e9a08c47af40999c563a240878fa280ff026402082b500fd028e0d08dfc80ff028c020855d0b4a1ca439685650ad20c1c15f80ad00fe171c282866b265a037203fc4e10b8e140c35182bf064602b47ce8e1f22c612ec046807e81c33e647b682391eb901fe577807f15f9037627985a502be2d2408d8b9881a74ddc38a816e8147414402082b50b8e13842808274813b0b847d6404180820bfc95b80dd013a169496b8ac2813b01042b280998b8e0c1202bc0f9214d01062ae80dd00ae028c53c85a505fe09b402083ab0b8e1be404c87630a3e1a6c04e904d05be080c42581ed051902662b280dd00ae2aec55e80410b8e2ae418982b080af0a742b2804105fe147c37c809d0dba080c37f873307a242343a0826d075614ec2e384e10a063d2c18d867f0566038497a80d3054a00a402b80091a8a3e7c7ae86bb0c7e1bbc443888f21be1f4c0fd80991dc20bbc7b6431b8dfe1d0416c853b062600247cf8f7d0d76177c3e088850dde18cc3948f98863308b482642ff81ba0c6426f82ff0ad2299a17fc0dd014629e409082fe8633159427985c702020c6206ec0dd0aca089218bc6a91f590c2e1d5909081bb037414ec5c70ec5037639980dd00820f44846865701461be428f809d0ad20eac2ae872d053a4dbc9be867f23560ba2178c4df1d8d03762b280dd044b171c26f940681bb159402085690df2195c2d283ab0b8e1cb43b185c50202137c2818d451eda3a9490b833901ba0b349cd83cf090a4df41388224853b0b6429d85c70aba159417885050cd60c4c38d87230e5a1ca42e88f9f1efa00247b68f9910961aec31987ab20d60c5c43c888110f6447444290e110c60a743798f8b0616154c78743178b4a46dc825933b0cf629ea18ad17122210c4e20a862906d10c16270940685ff157455e40418aca028c02085a505fe2ae45508a7909b2173c42587ab27a24b2455e855f14cd0bfe26f80a3008216942e7884b0f560bfc181c399220d0bfe53b904b0aba15a40d840418aba138402042e188763e5a020c5c7014614ec2818fa30ec61d0437f800905c212042b487290e4602bc7cc8f9f1dc2182c31986bb0dde221c86090df008207ec7be91f31e950b862e380a30a063e8c3b186ff00121d0429d85690e521c8c39680af1f323e7c7b68ee10c661aec17086ef110e437c43d81fb236e3d2c8718f7c85eb0bd456b42f18b8e0bc217aca8327fa2aaa178c66b22ad0ae615c82ed85da10ec31042ed9f1a112470e42b99ef63dfc2218e1a8363298c53e8a6d02962a92085d1f324ee0a32051c5690aba028a06ecaad152603e478e40a381ba028c0d840df950a065454540a3a0a2171c28085c50e8214ec37f80090aca) (ReplayFast.packedGroup 6 0x16941438a9f09e6173c42481fd20ca4c5c5f341b59e3e45f40e48287036a2f9a1b9c21d03010d862798368830306043498360836b3c1c0c28a9f036a30120c0c1a70d26060211cc433262d060611c81810ae62fb20c0d17d16be041c4cd83ab071e060442580df17b906061de85a50b9a38bc95d884b03021eac0ec80b30a9508e61438373152a16942798239059d0dce0ba818504a22f721b0c61917e50d762b480548393421c2c4815d03820d741d283c7059a01bc759400f80c2003c0e4429f816607620d3c29f034e2bfc1b08bd702f216947e880ed05862a421b0c1a7053e0c1c30c8bda853f069c3498bce84f71c2c9f441a786c2069c2d2821d053d069e10e81a70b4a1734a1381fd17ce0b0c196828683fb212c424835f074a0f1c16680df24562d920d3c2030b4a42dc1d285cd284e212c42688310f4e0a1c13d829b02f20cb40a081a7180e2a7c5f3808b03fa2e72013c53f004d0d861b0869316050d861b9836106ea094c3a18b6486eb0eac1ba436186e60eac1ba825306c209440ba861a86eb2d7c2d2837501be448a1bad4270cc62f721b9d05100150da60c281a886c31c845ae434f842644da11cc0ed1529057e0af81a303423b520e7ce131c9a067c702418d8a823e5a073c65b0d0e1daa05fc3c12499014616180bf183a063415b82c117e22edc02880e7024641445bc85b301b61a4411c86731fba0ffc0e78c65250a1b5c0a982d5913a20cc29441cfa1ea103423b8c570cba136c266840b0d6d014605f818d056e2fc41608bb70d2203e402884f718ae19740e74051817e0adc5f880f90d220b54339818d05822edc06d812d1fba3f4c7558f2100a23a6a16ac0bf031a414415b8bf116f24c049a8889684730e8434880f90fbe442c1ba87b70f761f8c83587dd10e24c0414b86b116f208e411a940b0535073e7558ea705aa46f20c4c3cf0e020d6c0c493f0817f02fc4e6818d020e0adc5ec82db039e2daa16dc3b721de1fe43fd906503be03c40ee40bf876e063415b905107320f6c3fd906b0f561fe43ec90650902041c10880bf22162d8a107c1dd03be03d6079806103b102fe98090830a961c6433a86790da202d60a8814505b61fc405a80c90f161d9c05f82130d16083c07a829683a712cc87a841103a50636161818c869b0d341a78239048638f21a7cff3046e39921a6d00f1c9208ec7f440138026004467a434b80264c1a1a4d06b27fd04de09b913a868b4a7c99a812c866747f404242e79ea246f47a6426989b61e6a115cf6b218e0ca20c6c18d056e317c9aa8c02841b0b9c1b783b90db506360c682c1176e083415b8bf0841b2834099c0f90d22135423c867b0b5e0f04401922f104a20ac1b8826704d2206c835876d0f7e1f84236926f0fee078414b803d0c2e1af4099820b041a08aa0f5c3cf281d05862bd8bfa82af055c0b0802883d307a40f587f0860b03b445642f181d61d22100c20100510bbe1ce82d6858f2b7c19e8ae28493092419b90dc84932bcc19e8b0e82cb1efc2c040d58d3250c204cc6a31d5501c65728b2d02a62c42006c00d167a01c404c8a71005e13b458c83a102ca2d1c15a80d516150596038875d001a3bc45388099858601c2006c071001a0b0c53580990ebe418c59f409994d602640c78164813329ac04c8165967e0ad49e08b06813329ac24b82b5160e03ac15f8eaf0d924b9c04c400d8ec20b0c33d82b502ca063c91480c104923ed40068d5484932c341108a7282cb09240b28ae127822972124c2c715da2b8452e849701d60922163d3cd032a29820b4c1930cc101c60b48071031a2cf2038c16900e20b1c17782f0801f04c400742f1856e4d5458342ef831a05a2174c8b3252d0b1e2c9818d14d60e749c38b2084df1d6c95b416980e22cc41378ae5165616bc1d1816911421df40e4889f103e225c33d847909aa49bc3cb851b0ada2cb2137d2651656164c1378a6684e71bfc081426f963a0ef49b384ed0cf616bc40c889727fe1ce4588847925da135c93787b701821db42878519165901c60388b33167e06361db818c80e301c49bf822da0c6299a038c22d00e249945984071845a01c49328b3c845b08b45998b3f15da22cc0b4422d84de4dfc1168b2a84df4dfc5958ae502d2225c82d82b7253a2c0a116ca67279a2b920b2c22d250500ae3968f088017002c2d2820304dd002e2d2820302ca00ac0058c4718ba0e7419c93ce8407080c10e81f684e3064c1b5420382ca002c0c981f7005609c41398179040605c418242738e423042138cc47184e0e840bb833504ca3174101c75d1e350596101816503ee00ac00582510b4a05d4137861b18b906de17887fe82cb1694005802b03ee059413881b704df1734424906500564f2c13782b727d22aea138c1b718ba309c104c5a511710596015800b0b4a080c10485cd109241940b293cb16e5088e2118425045505962d2800b0056080c10485cd10961eac920884920ca0594111426fa7960c845f54223a7963062104cc5d04a62e1a101cfcd03ef00ac00581f71902080c1c18c608407002c01581f71902169419082b5180907de2d2832d0056002c0fb874318b907de00582c300a905961d580df86a607da068c3a5248d010e0bd86ed212500ae353802b020e0d241a6402b8b46010c068802b0406002c06f82b70b46509c0b241b98776)) (q (ReplayFast.packedGroup 6 0xa82020c2d900761dc456b8309008101860658286801f186403080cb03ca00ec586800f017218945b240b983ca00ec03080cb161a003c181820917e501b601d85a70b422e2a030c06d20c60182036c287017200ec030806d180e16942b9827b161901b6279806d001d02e6074806183ca169401d816e808300ec5688163155500ee75f803b108a215201dc733007602e41e8908d036a055402081510b4a0d8c8268061050e2124425884f20ca1eac3ca9317155a2dbc076871903b605040ba9375053d05561d5835103fa055c1668eb31caa08020a8c0b9008206d4030828700761ccc0e09051211e169426f85cf1092419498b8aad042e30da05cc69300760adc0a880410b4a26cc55084f30b9e2124425828720ca430c3d5906b040a03b413d836d03b60a74a24873d030605fc33c8675183241445b3854b0e32031406180b904261e640aa86cf03e6088c108403b807605460a8862502ce0e640a8833f036d059e0b380410406079415b8b5e840705441018171050d080e0a8862502ce01040a885a514f209ec14341518d2605420e8c5a509e603ec2e7415182ce01040a8828701962b9459793fd0aba2cb20a8c04106aa01040b381d1074216940b380410b8e080c11584e10b9e187442586730cf219d43d5906b0e7a1b442b98ae5123a507c12580ed02a2051406080c304464cdc23b90d0845715cc53342038ee2169429d816700820a845968b7504061384380835b0e7e03b4004884b059e15049ea8175045507462e385a509be14040e885cf065a058c1ad884b16e64f547b6420385420d8461c41d18b4a0a940b184f306d230da0dbc1b719a1059e1c581670aba01042d282030ee20c641a34167840601040b381e5056e2fba0b3c04104060d542d2820303a20adc2e6884d0f4e16fc0b3814100820c849f6834105822e521aac0cb03ca0adc5814347856e2fb2101c0410406414419642038ae6080a196c00b02c62caa152c1631575080e828820285431dc455e420380820b642d28203109641ac0b182a084070e3c2e78abd09d6316a072c53d0995010615a803b01ca080c02090b7054a0cb418381e516c10cb631280e4854b03941018041216e18942d2875d0642509c9ed8b5c80830394020800f060e0a9402a404181ca010402a85a504f6169415f82030c4a0c842e68a75150a213414d83410f4e0d52072d263074e0f2c0f282c300820a1c3ae93db07d6064c580832f030a0392181d0b703a10a962d28320853f1384993425f876e1e3a10ac5bd1895045607681151c1a076a0fdc42d248a17d40fd41f18c4a0cb40b88b7a83a30b0c00580cb036a074412f8b2a83a3032c0e881b500161a9c58a41d18196002c1be830281970b0c030c2b700c100fe338803e80c315cc26f80cb00c2169c2e78849109641943d5910b0549018608380cb0b4e018207bc39f109641d442a40d7898a03dc0798797042a14fc360850c81970b0c0f880d7245a0adc1d781d121a641442cf814101960a7c0b18346819707c4916859f20a2434c15b83730732032c27491068197032c39b8bfe83e30e040f885a5209a212c835928506b107c61c081f116cd0c0e2d2830287030e041c5c5a50707137c1814381856e0dce065800e868f316c3f6834718ba159c62843598ae62dd216ac5ab05a9055e1a8815680df0d641b94001800201ba1bec4df0019080e0cd820286f3003c5ec41f7833607da005c19b00150dde23184a286eb0ee4978437387a21c049c4434789b201b216ac6d705aa4a1216ecc6727fa307a152c00f27a22fb214fc319001d09c696b8c1e84af05043f441998332037a052c15d075a070416683cd014a1eca108c689099d01861db83a30b9a3c74717884b00c21eac108829f0395055e1668e5502ae07f60e28256836b0b6401d82b705b200ec2e382b5036a019c2c88d5d0ec6121415281ea836b0b6401d82b5050e07f42d281b50e6a2c741b08a6683fb0b6401d81fd056e010439983ab04e20b348478d5d04a212149a382dc84e30b6401d82b705b200ec15a828702f21a4c2d294271fa203b455641fd85b200ec15a85c70ec64e0c2e382d900760ad43b181fd0a7609c20fec28703e30b6415b803a804f17344249065078a43e46cd93b7004e4eea0e7c54509864b320dac3b7077a2c720d3cd650f99067e2b88224814b44c4052415f82be073a051c19f0145060677681a31c55059679e900d033e3bfa08dc165017d039e076921681cb3c6c1f48f088077079400740238d1e1daa007c181001e2f3c1618181152207f40d3800f179e0d9c4ca819b09e6008c5e985a324c22124425906520d64c5c5e6811b289219ec5ad836d0e72114497082bf03ba2f6c5ea8b93007643ec6cb86d30d9e039c8e886850a8203941a38f6a8047060454884f303fa069c8288b5b0b4e173c42580230eda14241b9402383022a4427981a7001e2f3c8288b5b0b4e173c425906b21061b343d5854b0182026c33981fd1092419498b8bcd06ce11dc011842717b5008e3ae93dd0e02160c93d8731096e1194011400f83020dd40da8b5b0736169c08383b7132a069c0cd84332092077c0f89359001d07c61db843303be412403081f1071d0dd60c08a91034e19441b9c57317a907f60c081a70ad22f5a0dac181075e36fc3538bd28303069c0c083730b4a4b5c2d281b50586) (ReplayFast.packedGroup 6 0x8460058c64841f002c63b420980162e32102c00b18d1080e0058b308403002c50641fd8016317a0fdc00b18ad07de0058c2883e7002c55441f180162c620f6c00b185507960058c2e83c3002c60e41db801630ca0eac00b168507460058b248393002c5a341bf80162baa0dec00b167106de0058ba4836b002c5cd41a980162eda0cfc00b16f1062e0058b908313002c5c1418180162daa0bfc00b150105d60058bc682df002c5ac416780162f0a0b1c00b151d05860058bbc82bb002c538415b8016300a0abc00b16c505460058bf0828f002c641414580162b7209fc00b18f504860058a268237002c637411380162b2207dc00b184503de0058bfa81e73fd47f28231202503a60c08f7881cb3b84771843f1dbd03661dc850a819f136c16840cb8eb6032c1e892208197097495640c580164b12061c107007d02e62dc8246816b16cc1ce8dad282609d404f87f90ff61b4436a86750cf61f640f487ab016a1c6203fc00b073a36b43fc81e905b601fc60440a58ff21fec832820e813703d40ee407f873a09946d681830ff21fec0ec906501e6077a028c00b00a101b60058b8327fa31ca024c3b707360122030c00f0ac60152020c00b175d00fe007835c804f002c0208aa8801f003c15a800b004e0d8c00792ab02ba07049b780612532421c2c18587175e09b41518775051200fa030c00b004e4aac0078ac1014a2ad40ae829b159e0e741598a8f066e01b2013c579001e0ad4013800b183a4c7c5544027801e0ad4013403b80163bc2013c027043e0184013800b156a0cc41d0803b00db0ecc2d7867b24e50186828802707424c6c005800f159e16bc49b83b7112e228c832905b1002122c547806115ba4a6c94486830dc6056c95780d880c3002c007806f06f611e40ea92b315a90116216864703f5009e005800f15820e845d780270e06002c61e9297112e4194182402780160ebc1ad81890e02062c067821518ca16ac9428897256611e4381400f8af2002c007802706f22a74017c00b005d009e0078027008a002c228819b00c23c7c94c80c100fe01b4188868f05e23122036c00b1c6e313c64180eb115a1edc3dd881b20d61e543ee887100d901fe0058ab51e0e2b72030c00b1552305461980eb28050116005800f008a00bc030406d89da19ec94b811309261ae41b8807f05290186005800f004e011455a800b030a0eb48288acf03aa2b54284811a804f003c01384510392002c5548c3306224fba013c00b001e01141d6815d24ae1ecc3668061005e002c5608add15aa0e740134061875a05741ad8eb30382101c13e9298808b002c1cb8aa880834a1456a400f8ae60e84007931b001615e456a800b0b5614242bc9285112e1e5c23c803ba0a22b3a007c579001600ec1d0800f17e2002c82882bf18062e6c437865d02c1003e869800b007603ac1d0800f08a241440229285112e41944568041189e0b5c62440458016321c16b8c7c8083002c1e080eb1de21424942889720ca07840ba825706ce510c0df857b0e360114194400fa0a2003a01dc00b07422b0454e92e108a22b5456e86d7004f16ac91c929c801f002c62f8ac117e2319407684790a1216a43eb82548017002c0da85a5001e009c030400f801606d400782b50b8e032c01d87631aba357c84780410b4a018403683b704c208e455b406d801606d403080cb001e0ad401d8ac306c230fa020c5a5001606d4065800f056a010401d8a8328762dea005c151001601b42d380e50076094c138400b81ca002c065806d013600ec60f8253163501b602080e50b4a00ec96b8b6c801705442d2806d01ca00ec2e387630172030c06283a30016173409f884b0ce61eac83587190a96420c0a080c10d9a4ea420682248173030c05c8060818b03940208a7704b62d9a061c0e5008200ec5558b6d04c2307a005c00b013710d4588406d8c320394020803b0b8e2aac4ea8c2d16da01b4279812116360a1c44585090136054485d88491096213c33c8675183e1d8c36686cf106a1eac40b874d26661c6419780c50186051c29082230a861b8c39886590af6113461240d7828a416c83283c5276e4eec94d90a503d2035a072c61901ca03a42d382ff0196003c01d888b01f60ad459940e981ca010401d80e901ee15745c740f78b4a00ec065804115da003c15a81f081cb0544072803b0b8e1d8c0cf40e5801e169407b81570b9a2124425885520b61eac40080e5050e4f4491993d5080a0ad461c40f78082169400781570b9a212c42a87ab10020394964941f01ee4f5420282b500e103de2d281570b9a03940a88163077203da0b1c5a50b9a212c072906b05d64f541ad84e10076171c3b18e9f201903960ab85a5001e058c1cc8375067a0acc07241638082003c3b882b516e9055e020803b05ea03a40a881d105b903a6020803b0ee22e2a072c0410ee22d52020c03b008241440fb404181ca418c02040e5807603940da8b1b0b4a03a40a8c2b5001d03a61c18b3281cb4144020906301ca168c1d7803b05224b8410a8c610182097a072c42728760184007803b09c203b426082cf1092039423c82b518c1039686180e50f2d010602082b7001d010601d80410c3229ca020c061008202e62d280268083003c15a804100c2070401d8aab20a2019c2d28ab7030a07b40d44041817206f402040b98ae6)))) (q (q (q (ReplayFast.packedGroup 6 0x1f47ac4005802601cc0248575056e4d3c1608005237a3e62002c005089210ec70f91d51f15001615b934f0582041c02c8e7f041a00f47ae8075114e2024407878d0f12032400280b31d4a047c70f823b012901d624090ed0109016608381250502047470f8f4b1d4a09046464049856e01cc2fd934f00021ccc011926500fe0b041618107025604a409184f909f646f402c807501562fd45be804918a102ae03984f909f6000439982b7269e17ec09582c1237a041c03f9265004604a4091805900ea02ac16180930482090c11d80af1cea331473b807d1cf102be27d84f90906181412e8be881570adc9a782c1237a048c094812b1bee37e4035848d1c460a0c6bb887701270654071407588920bb464a91e30c9a512c336802c80b346f47108e811d4e016403a82ec80b346f4710805900d612347d282831aee0b9c43b911880eb478c8e994570ab64f0c16e40738002170c15b81071f3a04ac094812309f213ec7128e851d5601cc2248fa70e3a176c3a8407380b201ac2468faf05063d4488c823304823d8c1278fa680d703e45fa405f84b609047d34037825601cc7ce4001856e1a8c00982c1020e3e0c6a8806b00ea3dcc02f8f9d0256048c27d8e251d56515c02c8f91087a00dc7b1929100f60c7418f82ab0002458c049405f9ee6354416082b7020e01cc7128447006e3d8c8e8929100f60c7418f82ab1f2200048b1805f012744647a84037806e017411b809522321e0c7a890c105020a0c74280931f5d01ce083807280eb01ac00982b70d463e0c932807f020e02bc7ce807500e7049408f807280eb0adc351807f24ca004c03580af1f063e7471284470ada01d477385750ac202aa057c32f0d4604ac27d842f054e01d42b685611dce02ae22e80fe80eb01d422e83530ab60c52035c013056e1a8c7c180231e2a02ac0358f728157041c0d08e250256049408f8f9d00e73a14755803d091202cc064878d101245cc7d3843104ad01ae15b86a30e5a3ee2032c45f2369004e2ba856d0025012e07082a51ede3dac21f8c40802702bc00981250096105c14d91290c3e01fc16080ab24ca4f0c8f980730ea6008c161872d26de037403580e50541004e07980af0046499403f82c1056e15b48f9801301b616dc104812d0e520d2c20d92770bd245b48b3810526064f0c396936f055e01ac03240f3815e0b0415b88070aea03cc2ec856d0026036c096834b195649dc8b640f38582201c05782b70ada0824009c4172406004a057c56d015e13e427d807f082e158401040af89f613e48f785db21c604ac011926500fe0b0415b856d082a105c18980870bd2004411480af02bd01c629a813680cb3b5c77181271bfa3b64072817c804701fc00684f900ca008c14180711fb9008e03f800d09f216dc06d926505820adc16181d309623f7423e829d0ce60bac00684f90b6e158437485750e5a1ca407982af236a09240118b28849309249bf8b3a8493108432e8248855f04b49818e2c8493136c816407181b60adc038423596221b5c596420d855e3c8409641d3856e01fc032800d09f2036c03840f3965e2ba40248b0880472c0c599865d004501c62b685752252004c20d406580fe003427c85b701b6499416082b7058619fc8b68fdd096a103c209829d0ac21ba4396871b05d6019498187530259019603f800d0cfe3f743148413081e187c31683ff0bd2036c2f681d305820b0c716811f100e0194055832927864dbc0798b1100e20b5459640f384920b4c07982e316362c3c1068b1681e73fac11a80f285d72b7c577804915e90ac6010832a815f02bc396887705610ba678982e91c4502fe96e80be85d3067477242dd9e22067477142a785721cbc2ca42a385ba0a8c5a78bb3054e2ed2151c33905450b765a68bab175a0a9e153824485470a8c1cd91db19a10a8e1518b5685a30a041418332859f0d0c19d8b6f17ba30e42b083c1048a30ea152cf09247e45a2151c39d08d50a865a88bb104d30edc1ce937284bb0e74174822ba6aa2fd203fc57900fd082627c80db025a0d2c14d407f8ad215ec03f4133826607f203fc05122fa0eac16082b70586041c12e816f0cba01fc0a882050d22136c07c86b7081609a203fc65d076e08240ab839d00fe0cdc1ed822b01be1fea104c69109b61adc43690c30d22012407c8269041105be0d481b5009205ba14fc68d0d222fca14ec5871e4d0a6e2db838924f6163493c429598a227e45f4813317610a4621692450c9a040a143c3b920ed05b61d4816c84fb164c59d427b8ec203420ccc353059a1fe40cc87fa815302a49e540c5856a0312138c75d0075031616182470076091c3ae80c484cb15840d64261824e381c0d18ed281c72e5c27d81b4817f33fc64a819d1a3102ee05d803f02b902ee12581f30a7208542de83bd0176051493388a920d64ffc85a80e3046102ee3ae81f3049602fc44b93ff20a202ea05fc17720ca02fc12fc2b5048d07fe7b1823b1c49053e0ff814e84bb062409081fb05b603da036c06d01f5096e3948fb884af12f47c8424582f20912005c00b1711095600593f6801b002c00641198016046205dc00b0175094e00588f68497002c55a424780162a7211cc00b158108c60058ace8457002c5f2422580163052111c00b1885087e0058c3c842f002c639421580162b52109c00b1681) (ReplayFast.packedGroup 6 0xce41dc839d0c2601a2063c55b00a902ee13e81bc813f031c05a809f017648ec61240bb81762cec63c80c902e23162064c0bb167631e40bc813f018e02d41d085b91e4605b40a0809503260ef419a82cb262e3c240d287b70f720d943f187e7177e0b94119830e813f02ec63a80c918b2027c09f40c998f202ec59d80c7016a16ac09f85b90ec23c8c0b68141012a31041de943302e618242f28c250dc60cbc19d86cd0e622efc12c9428818f02ec59d8c79027e031c62c8761019230941af8179057e2efc06bc0d1012a064c9c540c98b6607bc3d490650a3a2ff415e93e91595031e05d8c7900022b2c59d83a308d64c841a18bfd05662efa05dc579027d006e21685f50be6436c00d801d08fd028e09380a304c1008e011834306820782011c1a9067e06da005c00b037e07c40a982128017002c0118180816f4c7c54b40b5831215e405a8b71031202dc5c080bb012a3c1c5c2875f02d102ee05b8b81016a2dc40c485930ec20d5c5c283c501762b9c1f681790f7a22bc3a286e315ce02d45b883c7016e03441f58f791e362da41bd83410042456c1928b51049a03a205dc579031102d605b80b5031102de2b08188814b0edc05240b58af2027a057c3b7073a41a41ed87f90ff641940f487ab03ba152c0c180b301da0762055d265007d027e1ce83b70156027c05783db0ff241949e59265170102be9328ae6813f0e7402a8099013d02ae000805501564f2c83287f907f902ae1ce809fa63629a204cc39d076e149c9e540918ada024204ac00101322f7c55793c1012a30d41d38aaf0446311414c82bf254a2e9c0568b1f01162c7c1118709060e0c046208e068133025415a8c34812b0edc1ce83db076e4d0c55740938ab6105a048c1c701fe1c6203fc0bb007101f603e875d000201fc01c82b5020203b412a8098810b0004041c02f007101fe000803e80fb01f4161803e80fb00ec161803880eb00fc01c407387364e7498086cd0ce6153c92d8141039a0a32034c2750e264284143809f0d76199c3758082807300e4039817f00d21d7411c9355076e091c03a81f300fe02d203ac3d10e6642340aa824b0566058c19b816b06b901a601c807302fe01f411c93551aba091c136808506c601a403a8f78810b07cc9fe8573042901f601c807306ce0f2c444403980e605fc0a2807d048e097c01c836304724eac3b18d5d00ce01d6125833700e900e611c8247074616cc0f993fd010a03646d6857d0ff200e406b408583e608e403fc33d00e901f603e814480e705fc0ae83a300e6051403f82390c861e8c0f9824b0332494203fc0c500fb094c00b40738b6601cc0ae807d060e08740d6942503e501f6039815d04720e8c30981f3075601f4123807f042a15740d68dcd06361edc06f824a80ff1c4c1a1807480fb094c16d40758566058a039c3c1076e091c15a823880d701ac0f0839b030101ae1cc839f033d01661d681c1059a0f3c203870f021e0e14193864f00b219bc03d8229016e053c17c405f8b0608e403580730b7a16fc03a8203005e00f60fe82390082078401e83a1079e017a03ac239007e01ce017807280d708e4102806b005e0782035c23905b201ac01f8073833e4f3400c85bb03f901ae10186fb042216f42dd819f279a07f202fc23900821bfc998924e80b30ab41c2404d9cd61aa4736404b845e031a024c339067e089201ec1e1042214e410f4037837a03ec19f81fa804705340f6401983c2067c9fe8210802f1a3c94e8ec520c203c44544013a012004c80b86af2021004e80480130d5a403a009c6ab2011001633684b48003000403f82c1056e0b0c0838005090241440b78013040608040a8819f0fbe1a4407c910b074616cc13387b70f761eac3ee81cb0e320a5c0a4814304160d3a009c3b7073a10ac3fc87fb20ca07a49aa81df03ba03d40ab4005801a00140098343036a06540b34013876e0e741ea87fb20d624dc9aa815a800b06a4100813302a10006002800100460adc1618013053e0edc1a185750ac212ec277809102f206ac6e64013800a0004341802324ca01fc16082b70586170c3ad81eb04e615b4081857500320a4400985d7059e1c7438f804a80271ba4095871d0e3e45a2002c56d05860adc16080010046004c00283b70ac213bc2198dcc80270004341802324ca0b0415b82c30b861d6c0f5827307120a8c3488b98800b1a445ca4001800200140098fa70e3a040a009c2c1056e4d3c009875b1f59004e2ba91bc800b000400284d10e66004c16082b70586041c32c8017088a183402480371c4a016401e856b08ea47447b1805d009a446424082d11ea101666a884d105820adc71281ff00be090c7a88f73050209dc13f81bb0689012622282c1056e0b0c2ba803d09a211142ba8059056e4d3c16082c3113643b402483fb090e0a0471182411e9d016615b934f00260b04161812500ea226c024c22b052900f65d89355172d005e000800500263e0c2ba87330026499416082b70586005c0248e1b007a2ec45a88b97076a1abc4054049856e4d3c2688125023e01d4750806b1fba4bf425e8f7a802f112c21f8e1b23aa3dea002c0010b861ccc00982c1056e001469e8f831efa4d3c095812309f213ec8de8e1b1d423dfc01e80490572176c8f185490bae4b2c00b4049812601aa01ecd3d0482090c11d8f471ed2)) (q (ReplayFast.packedGroup 6 0x37e88a8730807300e406f820281e705e4271811481e3002c0c040ef9f163df40558f9881d3398c056903281cb000407281c920c6005a073c0e5011e03a415a86a301ce04043468ed081d3023c116868d011e0ee43a382f3116103963a08049811e038c2e1875b001a0e2401e80550aea01243ad80e081c7023c01e81d5001a000400b803b0eba080c82880af037d038602c8f96811f00040478b33263e29ca047c1c9001a0ad458686a300020afc539810115fa402c27a808e81bf00e410f833503c10376855841a801f003c02a40db81b6386c71080ab1c39036e06d8f7f015a3e3206dc0b7000e3dea06cc56903e9035e008841a81933e8c7c480bb014203247d640d59cce410405a903681a7398481f80b7206103462b6857524ed023e047807f0929011e088811701821344a218eef008e034c71840cf8c9a4f1a064d4231f2d001e2248006811f023c00340898112001a063c4db000d02f622380068177111400340b78886001a05ac441000d02c621f8006815b10f400340ab8876001a050c439000d01c6225800680870b340214051876e4622024c03d052100fe0d78070807b158401e8049002e0284183803f00a20c1c02480a1007a00fc05482a90a3d02a600b810100a303b43f2403f80d64c6c00b403d809202842e2830700a200fc101855d20a200f2028c3070142157400c40498142014201cc049007102862b08001004d027e0008016813b15e400b409b8076005a04ac56d0bae174c8fc40918ac205b40c9408d811a001a03fc4dd000d01e6828800c80eb139c0034067800e02747c440598842001a005c00b00b200bc06283c300ea076a005c02f0336019c1bc807503b600bc9e681f70d1e071c08384e324ce03bc452823f247a22a433980c108ee1eac99b800b0e3101d6138805880cf016414780c480b300bc0f081c700d64d1401783b703c1010e1a994168073074419881f0806f11d40678006804f00bc00bc0170072009c1a9807500ce0944242805900f645540138039002e495c10a807502ba0d4c021806700b206b42d583ad047249f4366939d006e225a033c145004e00e400b905104620704033824700860bbc11c4043804e010c10e81448087028406240378b5614240bc9065106a073c3cb4017804e00dc00b821d0471005e03c81ad008620ec3df80172796057203cc0790ad2057203cc24b006e0c1c05882388087092c01c853b001e05740bd80430dc601e401b875d0212064c062918103c501e605482388087092c01c800f02ba05ec02190930429010e01c923b004d00de0a2824b007200dc062929d115601f482887e702ba08c40bb82d706de06e415f8162806f051411c936d0472092c03a904702b9009e01b823903e600e401f815d067e0e640b88cd100aa1fec835855d004d00de01c807f075207cc92380c50eba05141d082d720a208c200bc039001e06b2003c017006e001c03c8c54800f010c01b8017000e02d41d181fb165202443db87ab20be314a048c037002e2ca401b80170a7602f40fd40798ac207ea021c037002e15e40fd4017808601e400b80b7000e024405a40438086087404d809e808702b400b83a5016e1d8415e92470ac2010c58280950d2e02aa021c0ad01a2025488687b90ef205dc16282bd018e02dc1af809b0156035c0218bba815b031c03c8007016a02b405d91e5158e0ad49e08bf6817702dc53482b527822c12056c0c706be005c00380b500f2152c060871902820e9405b80ad001a2cec59a80bb0b6e170c384830722121bf404a8055026a4c5c28482df0616042c3db93690f5902b6063835f002e001c05a80790e32050405b91e518ea1c242c983070602310415f80ad04c1031e2b6801680f31ea48328017013601e405e8055057a442c5fc40bda62e0fb40634079802e02dc59b8079262e02542c980bc818f02542c9809e817b2cec3d78a688137158400b4079816e0af48858b04802f01e404d8121000e02d405e813f002e031205ec09b022602f404a83bd016e06f40bb8007016a16cc1e592b5041e509498b824501f61ee48c48217074a0d7c3f381410dbe031416282fb02c20b240dc40bd800e02d404d85b3016e06f409082b501ee0f0400b813f00f2443c107942501a203ea03cc09b000e02d409082b501ee005c03c40b78af201f2055c007016a288402a8bf9020e005a03cc75d027d001e8288007023601e40038037056a07ea04dc03b0eba04fc9e080c480f3065407b400781361d8401b800717d206546284007806e001c9328ab8800f00dc628828f0b5e02ac03185b90382041c01f84ed001a13fc83180ed08f231642e18ea501aa001c05e859d0a0e16043cb87bf112e194c9764007875e16e400e801100ee01e43d883df1f36387c7ae8f8b095a0a2c04580071efa069c7a540ab81361d8401b867b18a1026e932809b015648a415a80c1016e031c63882211595031e3479392816f2fd433d82891f6902ae01b8c510cf63ed414487b0813716e42e184ff0bb900de0009355016e4c7c9bf803700022b2a01bc09b076e0e741ed803724ca02ac53483b70ff241946e6826f00a9026e05a839b01361fec97b409b816a00041cd88dd076e149c1db809b264501b60b880c6806f0f4c0008113005e01b401f8037267901b61db8001023202d4089802f0c2601b42b981bc80d3) (ReplayFast.packedGroup 6 0x8e063802280df003401380238046387a005c00b006501b60199457100e0092005c021001501a600b803300c3414404c4043a3e600fc06683ad008501761a982fc80b7030405f80711ded014e048804d807200b40c94033806606cc1588553003100cea2b803680630294069800700e23cc2012c0310172009405a8e688063410c81980b71cc5009605880b880473b840d18f6c800700940018023017a005c0438047264a013c93d80610e5200960118003004a396472f80b11cc900960128071016a40d2012d03d016e40ba011c00300be000401c802300a9007e01d805100ea47bc0298535094e12641bb80af0bda007c09c806d0a29007e029813910be4d22001c0d10006007c0128e6500be013401c91e2804b001c7d2401f81a2000c04180848007024c02d80030186435406b80cb1fe6079c02e8025045e022400f834d23e600cc14080731e023a442168f2909e2478c922862f1e7e3b3404f8fb3061a04c40598080804b43547f98d4d00de515c0cb8f3f1f660c3401287cd0f9e437c3d080690a7601f42a48073233a12ac8f98f011d223f848e680310c0e17a40fc90d905b209aa034c1971f6643547f994571e7e00943e887871a9a01a481e808d09e214d47668f01021a4b4a065c0cb01af016c81380d18072508a049cf81040e024c00890d90bd201cc20a40039bb636cc30f80028197187ca118869002201cc20d405b80b6030e728803901a1016e03880c300b6032c1038d4d00d2023429a8efd033a515c79d40cb80b601c46a68553019601a47cd40cba3de0ba202dc0711a9a032c034806f01a214ec03985510aa647cc7d98f3b1e96506c86a805b0c1e09047f8830d004a1f343e790df0f4207e48ce818705b23bf409784ae81a3005c046d0db01a210b2037c06d00de023486d80d18bd2035a065c00d00de0362034c05100ea126403480af0a92031686d842d003a4892061c0712046017c81540c181ee380205fc0b70162380205cd03900e2396a034c06900ea14ac057c03b0b39028679a80a11e7902a605f800c814b383c70580bb1c21027e7f98ecd05264112040c0810f9a086204ec047038a427a005c0d10015025604a800a8127024c005409b8172002a04cc227001502462c9800a811b15dc005408ba44e002a03fd265001501f62e0800a80f3175400540758ba6002a039c55b001501be2b7800a80db158c00540698b6a002a030c5dd0015017e2ed800a80a3175c00540478b6e002a016c57900150016005864f0b6e08f4002802c80831d84005403d8aea002a01dc00b0aea018a01cc5610015003e0078036805f05e402a402b9132002a013c07f00ea014200bc56d0015003e39480568017027c00780170016418c0e4400b84e2002a00bc07d001700ec083800b0ec5003e083800f00160102007c02f001e03c407a8107002e015406285b30a39005e01e8103018a041c14780eb0d46095483c400f801e005c03c81070ec21584048836b00a9005e007810700c1003e15f810701360314147807d20a21d7400b8107004e0a3c00780eb2782011c0ed83490f25003e01581070072003c072808d011601542b882bf004e06dc37d8174807315a42b2808d00f100ae083802b00c201e2015c5750119005e0a393c102b5002e0058741002e030c071803d00aa02643a08017005e030c071809b007a015402f802b01521d0406180e301e6138c07693e901821eec0eb879506f61c9403781a8805705e401c81930055015e05780e880a3015c5518051157601a410e8ad080d301a455880171e0e0992034c057154601440808aba80a301b453d88e300a202941ee405180ae2a8c028806d14f6238c04e8ab100d200341b1839b26f616cc19b8d9315161ea4039409d80a201b453d839b076e015c551819907b5014600b8ad10b262b44558806d14f6015c55188e3002e00f40d6818505b605ac0288a99065e05049b780ca80db005c0368ad10b260424558406d80ae2a8c1ce8017255600343d18ab1059a0d4c036906524564edc1e680f880db015c5518017255600341ce87a31562495c56685ab06a60b343fc889707ba1cf41a186cd24b62a2a02bc057013a003202bc01700ae2b442c98ab105c229ec085818f1575015e00b8057157620440368acc80af005c13283c5002e05e42c58057156205b453d410b94f604261ce803d001e0c6c0064105a786118207cc0f91531040e01e8040820309ec00b40bd817a3e6a074c0e9204903fe0109084817b02f405080b51ca102f680e80bd1cb103ee70d80bb1c4103de70180b11bfd03be07b80ef017a02ec72340f79ff63914003900681df39040388ffc81a73ce405e8f32815f02bc05080b51ca502be72d80bd203d02b69228328810b40f405e8e64810702ec0038e5e80d71abc35480d280b338ac7c480ad1f2d008e02c903a803303bc00c8f7f01423e3200cc0bb01623dea005c0010046020c00585730031008e000803d01ea02bc02a400b8e8203d407180ff0046005c10d800a804703fc042874101c600f407b806b01ea0aec01180fa81ff1d04071803d01ee03d40f0820503de1ea483293e9013d03ee6d687fb0f5611ac0f781e481ef021415b8082810b021407a803d0b6603dc057826903aa052c0f240f7840605440f0851d040903d6000801701ea4c7c0cf40f5813e00ec3ae90630315))) (q (q (ReplayFast.packedGroup 5 0x34f405580071a82019464a40158032002c006807500be011c002803d0072005c05780c500cd003e00e800b001a017c0e080190002001401e8039005a005c00a849d01160eb4022800f01b50076006805f0032001401e8039002e026c0228066802b003403a800b008e02bc00c803b00be00e400b801480331c7401c803d001a508c000805500be0014016800900b203fc010400f84d61182006c00d007a00e4394800501910036002803d001e00dca2b8031001a00f401c8005001e00dc448801904c6002c00b832280330014007803d006200b401c800100aa00dc4488019030a02b45794019807a00e4002800f006e22440058017064638b2007c005007a00e40328018801b03bc0d080fb1c3d002e005800f007200b40068001005d002e01e94570015003e01c800f007a508c005400f8016001401e8039002e003c018807500a200ec68c801a802b025409c86c701bd003e005803900c9002e01e80050016008c00a800f0e52009200ac00f007a0014011872900ae003c016800d002a1ca4011800b007a005c0008105004e059200ac02d001a00e40bc807f00a9003e0118005007a0062005c023005a00f401c800b000203fa005c03d001e0016019802b007a00e40168017000a000402f801f00aa002c00e80150e3a0024010c18d1e35007600687db01450056002803b00a201d402f80330072005c24c859d003a005428a86c70d8a1cc200ec005007600cc03a80510932167400b802d007200f4005801f0002017c20d85ed0a2a007405380a301cd002e01d805100ea008420d84170bda126404b400580160012009c0490dda2992005c03d002e0182002c02d000200e402a803d00c600cc015801723e6010c394871b00f21c8c020803f0042064c002908500160bf420d841704c606c42f6813b063e04f413c809d002638c2020c009008215040638f8a8087000401c8055005600f407040419e1a3c440588f0e806700cc0168285007a005c8f9803903260dfc1c682f71a3233fc69885971a7100ce0e18387071a00e40168041032201ec019832480830e1c1c6832700671c6c6ae402b8072005c01e808c804b028479b4023800200aa009c07701f9001601c80048017030402d8ef9016a3bea002c00b019e00cc40380050e5a0092002c017001600cc0298005009e0372002c033100e000402680170086002c0168013019e014c8f980250e46017403790ad2156008c002808f00962bc4a008af4802701049ed400b805a005c019804d008647cc005805d00424202005c069002e00cca2b804d0086014c403806d0e5a0104391800b0006008c047801300d6035411a93a1058d) (ReplayFast.packedGroup 2 0x436c008842d0bd2106c062872f0936001c0574009a1b6004400d81c50382070c05493c300510006000803900aa00f4002872d01c1001601e8005001a017c00c8067001a002c01c803d000a00640038015093a003c000805500be00b400b889100ca515c86d84f1248a4f0c1948009014600d400940079a92)) (q (ReplayFast.packedGroup 1 0x3e8c7d680bb00e23e240ac8e2a80070014396872f007a00e4000806523c6001c00183171f71001e00b802d007200f403a80510076000400280650012) (ReplayFast.packedGroup 0 0xc002872d0e5e00f401c80170002))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok28346 : (runProg 6 (evenMask 217) (s28346,get4 s28346 0) p28346).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H4_R1_H2_R1_H1_R1_H4_R1_H1_R1_H4_R1.H2 := by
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
  have Z14 := (m.upC 0 0 [4, 32] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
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
  have Z147 := (m.upC 3 0 [2, 7, 19] (by decide))
  have Z148 := (m.upC 3 0 [2, 7, 35] (by decide))
  have Z157 := (m.upC 3 0 [1, 19, 35] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z249 := (m.upC 5 0 [4, 7, 13] (by decide))
  have Z258 := (m.upC 5 0 [7, 1, 13] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z283 := (m.upC 5 1 [4, 21, 37] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z307 := (m.upC 6 0 [7, 2, 38] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
  have Z318 := (m.upC 6 0 [2, 14, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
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
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z376 := (m.lowC 7 0 [6, 5, 3, 23, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z389 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z395 := (m.upC 7 1 [5, 23, 39] (by decide))
  have Z398 := (m.upC 7 1 [3, 23, 39] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z465 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z466 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z470 := (m.upC 9 0 [11, 13, 1] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z476 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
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
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z529 := (m.upC 10 0 [14, 2, 26] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z536 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z546 := (m.upC 10 1 [11, 2, 26] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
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
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z601 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z607 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z611 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z696 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z830 := (m.sepC 16 (by decide))
  have Z840 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z846 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z849 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z850 := (m.upC 16 0 [24, 0, 48] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z872 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z875 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z876 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z905 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z942 := (m.upC 18 0 [19, 22, 2] (by decide))
  have Z943 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z955 := (m.upC 18 0 [22, 2, 50] (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z958 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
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
  have Z1017 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1020 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1021 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1022 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1023 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1025 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1026 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1027 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1028 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1030 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1032 := (m.upC 19 1 [23, 27, 3] (by decide))
  have Z1034 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1056 := (m.upC 20 0 [22, 28, 4] (by decide))
  have Z1057 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1076 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1082 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1083 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1122 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1124 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1125 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1127 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1132 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1133 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1134 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1135 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1136 := (m.upC 21 1 [23, 29, 53] (by decide))
  have Z1137 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1146 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1160 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1169 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1171 := (m.lowC 22 0 [23, 20, 18, 6, 54] (by decide))
  have Z1172 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1173 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1175 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1177 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1179 := (m.upC 22 1 [23, 18, 30] (by decide))
  have Z1180 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1181 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1183 := (m.upC 22 1 [23, 30, 54] (by decide))
  have Z1184 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1186 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1187 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1200 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
  have Z1228 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1229 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1230 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1232 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1233 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1235 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1238 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1239 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1241 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1244 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1252 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1281 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1286 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1287 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1292 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1317 := (m.upC 25 0 [24, 9, 57] (by decide))
  have Z1321 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1322 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1323 := (m.upC 25 0 [27, 9, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1328 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1335 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1336 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1341 := (m.upC 25 1 [24, 17, 9] (by decide))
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
  have Z1360 := (m.sepC 26 (by decide))
  have Z1362 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1368 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1369 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1370 := (m.upC 26 0 [27, 10, 58] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1381 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1388 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1391 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1392 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1394 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1395 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1400 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1403 := (m.upC 26 1 [30, 18, 10] (by decide))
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
  have Z1418 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1419 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1421 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1424 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1425 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1427 := (m.upC 27 0 [25, 19, 11] (by decide))
  have Z1430 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1435 := (m.lowC 27 0 [26, 25, 31, 19, 59] (by decide))
  have Z1436 := (m.lowC 27 0 [26, 25, 31, 11, 59] (by decide))
  have Z1437 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1438 := (m.lowC 27 0 [26, 31, 19, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1441 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1442 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1443 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1445 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1446 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1448 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1449 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1451 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1452 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1454 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1455 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1457 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1458 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1459 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1460 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1466 := (m.pinC 28 0 (by decide))
  have Z1467 := (m.pinC 28 1 (by decide))
  have Z1468 := (m.upC 28 0 [29, 30] (by decide))
  have Z1469 := (m.upC 28 0 [29, 24] (by decide))
  have Z1470 := (m.upC 28 0 [29, 20] (by decide))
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
  have Z1497 := (m.upC 28 1 [20, 60] (by decide))
  have Z1498 := (m.upC 28 1 [12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [29, 30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1531 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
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
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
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
  have Z1647 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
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
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1730 := (m.upC 33 0 [37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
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
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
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
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1849 := (m.upC 35 1 [34, 39, 43] (by decide))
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
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1934 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1936 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1940 := (m.upC 37 0 [39, 53, 5] (by decide))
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
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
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
  have Z2030 := (m.sepC 39 (by decide))
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2033 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2034 := (m.upC 39 0 [38, 37, 7] (by decide))
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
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
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2069 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2074 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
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
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2173 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2175 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2176 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2182 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2205 := (m.upC 42 0 [40, 58, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2211 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2277 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2278 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2279 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2281 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2282 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2284 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2285 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2286 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2287 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2288 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2299 := (m.upC 44 0 [45, 36] (by decide))
  have Z2312 := (m.lowC 44 0 [45, 46, 40, 36, 60, 12] (by decide))
  have Z2313 := (m.upC 44 1 [45, 46] (by decide))
  have Z2314 := (m.upC 44 1 [45, 40] (by decide))
  have Z2315 := (m.upC 44 1 [45, 36] (by decide))
  have Z2316 := (m.upC 44 1 [45, 60] (by decide))
  have Z2317 := (m.upC 44 1 [45, 12] (by decide))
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
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2360 := (m.upC 45 1 [44, 41, 37] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2364 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2397 := (m.upC 46 0 [44, 38, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2466 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2467 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2473 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2478 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2492 := (m.upC 48 0 [49, 56] (by decide))
  have Z2496 := (m.upC 48 0 [50, 56] (by decide))
  have Z2497 := (m.upC 48 0 [50, 32] (by decide))
  have Z2502 := (m.upC 48 0 [56, 32] (by decide))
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
  have Z2586 := (m.upC 50 0 [48, 54, 58] (by decide))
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
  have Z2635 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2647 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2652 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2662 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2674 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2677 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2687 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2719 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2720 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2736 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2742 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2745 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2770 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2779 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2781 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2789 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2792 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2793 := (m.upC 54 0 [55, 50, 38] (by decide))
  have Z2794 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2795 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2796 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2797 := (m.upC 54 0 [55, 38, 22] (by decide))
  have Z2801 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2803 := (m.upC 54 0 [52, 38, 22] (by decide))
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
  have Z2863 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2864 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2865 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2866 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2895 := (m.upC 56 0 [57, 58, 48] (by decide))
  have Z2901 := (m.upC 56 0 [57, 48, 40] (by decide))
  have Z2902 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2907 := (m.upC 56 0 [58, 48, 40] (by decide))
  have Z2916 := (m.lowC 56 0 [57, 58, 60, 40, 24] (by decide))
  have Z2927 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2933 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2952 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2963 := (m.upC 57 0 [61, 49, 41] (by decide))
  have Z2964 := (m.upC 57 0 [61, 49, 25] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2987 := (m.upC 57 1 [59, 49, 25] (by decide))
  have Z2988 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z2997 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3012 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3015 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3017 := (m.upC 58 0 [62, 50, 26] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3020 := (m.lowC 58 0 [59, 56, 62, 50, 42] (by decide))
  have Z3022 := (m.lowC 58 0 [59, 56, 62, 42, 26] (by decide))
  have Z3023 := (m.lowC 58 0 [59, 56, 50, 42, 26] (by decide))
  have Z3024 := (m.lowC 58 0 [59, 62, 50, 42, 26] (by decide))
  have Z3026 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3028 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3029 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3030 := (m.upC 58 1 [59, 62, 50] (by decide))
  have Z3031 := (m.upC 58 1 [59, 62, 42] (by decide))
  have Z3032 := (m.upC 58 1 [59, 62, 26] (by decide))
  have Z3034 := (m.upC 58 1 [59, 50, 26] (by decide))
  have Z3035 := (m.upC 58 1 [59, 42, 26] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3042 := (m.upC 58 1 [62, 50, 42] (by decide))
  have Z3043 := (m.upC 58 1 [62, 50, 26] (by decide))
  have Z3044 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3051 := (m.lowC 58 1 [56, 62, 50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3079 := (m.upC 59 1 [58, 57, 63] (by decide))
  have Z3080 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3081 := (m.upC 59 1 [58, 57, 43] (by decide))
  have Z3083 := (m.upC 59 1 [58, 63, 51] (by decide))
  have Z3084 := (m.upC 59 1 [58, 63, 43] (by decide))
  have Z3086 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3088 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3089 := (m.upC 59 1 [57, 63, 51] (by decide))
  have Z3090 := (m.upC 59 1 [57, 63, 43] (by decide))
  have Z3092 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3094 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3095 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3096 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3097 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3098 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3147 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3151 := (m.upC 60 1 [52, 44, 28] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3244 := (m.upC 62 1 [63, 58, 30] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3309 := (m.upC 63 1 [59, 47, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3376 := (m.bitC 5 3 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3410 := (m.bitC 8 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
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
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3587 := (m.bitC 27 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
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
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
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
  have Z3852 := (m.bitC 58 1 (by decide))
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
  have Z3902 := (m.poolC true [13] [16, 32] 0 1 (by decide))
  have Z3919 := (m.poolC true [22] [16, 32] 1 0 (by decide))
  have Z3923 := (m.poolC true [25] [16, 32] 1 0 (by decide))
  have Z3938 := (m.poolC true [37] [16, 32] 0 1 (by decide))
  have Z3946 := (m.poolC true [41] [16, 32] 0 1 (by decide))
  have Z3974 := (m.poolC true [7, 11] [16] 1 0 (by decide))
  have Z3975 := (m.poolC true [7, 11] [32] 0 0 (by decide))
  have Z3976 := (m.poolC true [7, 11] [32] 0 1 (by decide))
  have Z3978 := (m.poolC true [7, 13] [16] 1 0 (by decide))
  have Z3979 := (m.poolC true [7, 13] [32] 0 0 (by decide))
  have Z3986 := (m.poolC true [7, 19] [16] 1 0 (by decide))
  have Z3994 := (m.poolC true [7, 22] [16] 1 0 (by decide))
  have Z3995 := (m.poolC true [7, 22] [32] 0 0 (by decide))
  have Z3996 := (m.poolC true [7, 22] [32] 0 1 (by decide))
  have Z3998 := (m.poolC true [7, 25] [16] 1 0 (by decide))
  have Z3999 := (m.poolC true [7, 25] [32] 0 0 (by decide))
  have Z4002 := (m.poolC true [7, 26] [16] 1 0 (by decide))
  have Z4003 := (m.poolC true [7, 26] [32] 0 0 (by decide))
  have Z4004 := (m.poolC true [7, 26] [32] 0 1 (by decide))
  have Z4006 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4008 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4009 := (m.poolC true [7, 35] [16] 0 0 (by decide))
  have Z4011 := (m.poolC true [7, 35] [32] 0 0 (by decide))
  have Z4012 := (m.poolC true [7, 35] [32] 0 1 (by decide))
  have Z4013 := (m.poolC true [7, 37] [16] 0 0 (by decide))
  have Z4014 := (m.poolC true [7, 37] [16] 1 0 (by decide))
  have Z4015 := (m.poolC true [7, 37] [32] 0 0 (by decide))
  have Z4016 := (m.poolC true [7, 37] [32] 0 1 (by decide))
  have Z4022 := (m.poolC true [7, 41] [16] 1 0 (by decide))
  have Z4023 := (m.poolC true [7, 41] [32] 0 0 (by decide))
  have Z4024 := (m.poolC true [7, 41] [32] 0 1 (by decide))
  have Z4025 := (m.poolC true [7, 42] [16] 0 0 (by decide))
  have Z4026 := (m.poolC true [7, 42] [16] 1 0 (by decide))
  have Z4028 := (m.poolC true [7, 42] [32] 0 1 (by decide))
  have Z4029 := (m.poolC true [7, 47] [16] 0 0 (by decide))
  have Z4030 := (m.poolC true [7, 47] [16] 1 0 (by decide))
  have Z4031 := (m.poolC true [7, 47] [32] 0 0 (by decide))
  have Z4032 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4046 := (m.poolC true [7, 62] [16] 1 0 (by decide))
  have Z4047 := (m.poolC true [7, 62] [32] 0 0 (by decide))
  have Z4048 := (m.poolC true [7, 62] [32] 0 1 (by decide))
  have Z4050 := (m.poolC true [11, 13] [16] 1 0 (by decide))
  have Z4051 := (m.poolC true [11, 13] [32] 0 0 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4058 := (m.poolC true [11, 19] [16] 1 0 (by decide))
  have Z4060 := (m.poolC true [11, 19] [32] 0 1 (by decide))
  have Z4066 := (m.poolC true [11, 22] [16] 1 0 (by decide))
  have Z4070 := (m.poolC true [11, 25] [16] 1 0 (by decide))
  have Z4071 := (m.poolC true [11, 25] [32] 0 0 (by decide))
  have Z4072 := (m.poolC true [11, 25] [32] 0 1 (by decide))
  have Z4074 := (m.poolC true [11, 26] [16] 1 0 (by decide))
  have Z4075 := (m.poolC true [11, 26] [32] 0 0 (by decide))
  have Z4076 := (m.poolC true [11, 26] [32] 0 1 (by decide))
  have Z4077 := (m.poolC true [11, 31] [16] 0 0 (by decide))
  have Z4078 := (m.poolC true [11, 31] [16] 1 0 (by decide))
  have Z4079 := (m.poolC true [11, 31] [32] 0 0 (by decide))
  have Z4080 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4082 := (m.poolC true [11, 35] [16] 1 0 (by decide))
  have Z4083 := (m.poolC true [11, 35] [32] 0 0 (by decide))
  have Z4084 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4087 := (m.poolC true [11, 37] [32] 0 0 (by decide))
  have Z4088 := (m.poolC true [11, 37] [32] 0 1 (by decide))
  have Z4094 := (m.poolC true [11, 41] [16] 1 0 (by decide))
  have Z4095 := (m.poolC true [11, 41] [32] 0 0 (by decide))
  have Z4096 := (m.poolC true [11, 41] [32] 0 1 (by decide))
  have Z4100 := (m.poolC true [11, 42] [32] 0 1 (by decide))
  have Z4102 := (m.poolC true [11, 47] [16] 1 0 (by decide))
  have Z4103 := (m.poolC true [11, 47] [32] 0 0 (by decide))
  have Z4104 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4118 := (m.poolC true [11, 62] [16] 1 0 (by decide))
  have Z4119 := (m.poolC true [11, 62] [32] 0 0 (by decide))
  have Z4120 := (m.poolC true [11, 62] [32] 0 1 (by decide))
  have Z4126 := (m.poolC true [13, 19] [16] 1 0 (by decide))
  have Z4128 := (m.poolC true [13, 19] [32] 0 1 (by decide))
  have Z4134 := (m.poolC true [13, 22] [16] 1 0 (by decide))
  have Z4135 := (m.poolC true [13, 22] [32] 0 0 (by decide))
  have Z4136 := (m.poolC true [13, 22] [32] 0 1 (by decide))
  have Z4138 := (m.poolC true [13, 25] [16] 1 0 (by decide))
  have Z4140 := (m.poolC true [13, 25] [32] 0 1 (by decide))
  have Z4142 := (m.poolC true [13, 26] [16] 1 0 (by decide))
  have Z4144 := (m.poolC true [13, 26] [32] 0 1 (by decide))
  have Z4146 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4147 := (m.poolC true [13, 31] [32] 0 0 (by decide))
  have Z4148 := (m.poolC true [13, 31] [32] 0 1 (by decide))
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
  have Z4186 := (m.poolC true [13, 62] [16] 1 0 (by decide))
  have Z4187 := (m.poolC true [13, 62] [32] 0 0 (by decide))
  have Z4188 := (m.poolC true [13, 62] [32] 0 1 (by decide))
  have Z4258 := (m.poolC true [19, 22] [16] 1 0 (by decide))
  have Z4264 := (m.poolC true [19, 25] [32] 0 1 (by decide))
  have Z4270 := (m.poolC true [19, 31] [16] 1 0 (by decide))
  have Z4275 := (m.poolC true [19, 35] [32] 0 0 (by decide))
  have Z4277 := (m.poolC true [19, 37] [16] 0 0 (by decide))
  have Z4278 := (m.poolC true [19, 37] [16] 1 0 (by decide))
  have Z4280 := (m.poolC true [19, 37] [32] 0 1 (by decide))
  have Z4288 := (m.poolC true [19, 41] [32] 0 1 (by decide))
  have Z4294 := (m.poolC true [19, 47] [16] 1 0 (by decide))
  have Z4295 := (m.poolC true [19, 47] [32] 0 0 (by decide))
  have Z4296 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4310 := (m.poolC true [19, 62] [16] 1 0 (by decide))
  have Z4369 := (m.poolC true [22, 25] [16] 0 0 (by decide))
  have Z4370 := (m.poolC true [22, 25] [16] 1 0 (by decide))
  have Z4374 := (m.poolC true [22, 26] [16] 1 0 (by decide))
  have Z4377 := (m.poolC true [22, 31] [16] 0 0 (by decide))
  have Z4378 := (m.poolC true [22, 31] [16] 1 0 (by decide))
  have Z4384 := (m.poolC true [22, 35] [32] 0 1 (by decide))
  have Z4386 := (m.poolC true [22, 37] [16] 1 0 (by decide))
  have Z4396 := (m.poolC true [22, 41] [32] 0 1 (by decide))
  have Z4398 := (m.poolC true [22, 42] [16] 1 0 (by decide))
  have Z4402 := (m.poolC true [22, 47] [16] 1 0 (by decide))
  have Z4403 := (m.poolC true [22, 47] [32] 0 0 (by decide))
  have Z4404 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4418 := (m.poolC true [22, 62] [16] 1 0 (by decide))
  have Z4420 := (m.poolC true [22, 62] [32] 0 1 (by decide))
  have Z4422 := (m.poolC true [25, 26] [16] 1 0 (by decide))
  have Z4425 := (m.poolC true [25, 31] [16] 0 0 (by decide))
  have Z4426 := (m.poolC true [25, 31] [16] 1 0 (by decide))
  have Z4427 := (m.poolC true [25, 31] [32] 0 0 (by decide))
  have Z4428 := (m.poolC true [25, 31] [32] 0 1 (by decide))
  have Z4430 := (m.poolC true [25, 35] [16] 1 0 (by decide))
  have Z4431 := (m.poolC true [25, 35] [32] 0 0 (by decide))
  have Z4432 := (m.poolC true [25, 35] [32] 0 1 (by decide))
  have Z4435 := (m.poolC true [25, 37] [32] 0 0 (by decide))
  have Z4436 := (m.poolC true [25, 37] [32] 0 1 (by decide))
  have Z4442 := (m.poolC true [25, 41] [16] 1 0 (by decide))
  have Z4444 := (m.poolC true [25, 41] [32] 0 1 (by decide))
  have Z4446 := (m.poolC true [25, 42] [16] 1 0 (by decide))
  have Z4447 := (m.poolC true [25, 42] [32] 0 0 (by decide))
  have Z4449 := (m.poolC true [25, 47] [16] 0 0 (by decide))
  have Z4450 := (m.poolC true [25, 47] [16] 1 0 (by decide))
  have Z4451 := (m.poolC true [25, 47] [32] 0 0 (by decide))
  have Z4452 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4465 := (m.poolC true [25, 62] [16] 0 0 (by decide))
  have Z4466 := (m.poolC true [25, 62] [16] 1 0 (by decide))
  have Z4468 := (m.poolC true [25, 62] [32] 0 1 (by decide))
  have Z4470 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4472 := (m.poolC true [26, 31] [32] 0 1 (by decide))
  have Z4475 := (m.poolC true [26, 35] [32] 0 0 (by decide))
  have Z4476 := (m.poolC true [26, 35] [32] 0 1 (by decide))
  have Z4478 := (m.poolC true [26, 37] [16] 1 0 (by decide))
  have Z4486 := (m.poolC true [26, 41] [16] 1 0 (by decide))
  have Z4487 := (m.poolC true [26, 41] [32] 0 0 (by decide))
  have Z4488 := (m.poolC true [26, 41] [32] 0 1 (by decide))
  have Z4490 := (m.poolC true [26, 42] [16] 1 0 (by decide))
  have Z4492 := (m.poolC true [26, 42] [32] 0 1 (by decide))
  have Z4494 := (m.poolC true [26, 47] [16] 1 0 (by decide))
  have Z4495 := (m.poolC true [26, 47] [32] 0 0 (by decide))
  have Z4496 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4510 := (m.poolC true [26, 62] [16] 1 0 (by decide))
  have Z4511 := (m.poolC true [26, 62] [32] 0 0 (by decide))
  have Z4513 := (m.poolC true [31, 35] [16] 0 0 (by decide))
  have Z4516 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4518 := (m.poolC true [31, 37] [16] 1 0 (by decide))
  have Z4520 := (m.poolC true [31, 37] [32] 0 1 (by decide))
  have Z4526 := (m.poolC true [31, 41] [16] 1 0 (by decide))
  have Z4527 := (m.poolC true [31, 41] [32] 0 0 (by decide))
  have Z4528 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4529 := (m.poolC true [31, 42] [16] 0 0 (by decide))
  have Z4531 := (m.poolC true [31, 42] [32] 0 0 (by decide))
  have Z4532 := (m.poolC true [31, 42] [32] 0 1 (by decide))
  have Z4533 := (m.poolC true [31, 47] [16] 0 0 (by decide))
  have Z4534 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4535 := (m.poolC true [31, 47] [32] 0 0 (by decide))
  have Z4536 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4550 := (m.poolC true [31, 62] [16] 1 0 (by decide))
  have Z4552 := (m.poolC true [31, 62] [32] 0 1 (by decide))
  have Z4556 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4562 := (m.poolC true [35, 41] [16] 1 0 (by decide))
  have Z4563 := (m.poolC true [35, 41] [32] 0 0 (by decide))
  have Z4564 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4565 := (m.poolC true [35, 42] [16] 0 0 (by decide))
  have Z4567 := (m.poolC true [35, 42] [32] 0 0 (by decide))
  have Z4568 := (m.poolC true [35, 42] [32] 0 1 (by decide))
  have Z4569 := (m.poolC true [35, 47] [16] 0 0 (by decide))
  have Z4572 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4587 := (m.poolC true [35, 62] [32] 0 0 (by decide))
  have Z4588 := (m.poolC true [35, 62] [32] 0 1 (by decide))
  have Z4594 := (m.poolC true [37, 41] [16] 1 0 (by decide))
  have Z4595 := (m.poolC true [37, 41] [32] 0 0 (by decide))
  have Z4596 := (m.poolC true [37, 41] [32] 0 1 (by decide))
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
  have Z4670 := (m.poolC true [41, 62] [16] 1 0 (by decide))
  have Z4671 := (m.poolC true [41, 62] [32] 0 0 (by decide))
  have Z4672 := (m.poolC true [41, 62] [32] 0 1 (by decide))
  have Z4675 := (m.poolC true [42, 47] [32] 0 0 (by decide))
  have Z4676 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4690 := (m.poolC true [42, 62] [16] 1 0 (by decide))
  have Z4691 := (m.poolC true [42, 62] [32] 0 0 (by decide))
  have Z4692 := (m.poolC true [42, 62] [32] 0 1 (by decide))
  have Z4707 := (m.poolC true [47, 62] [32] 0 0 (by decide))
  have Z4708 := (m.poolC true [47, 62] [32] 0 1 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [7, 11, 19] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [7, 11, 22] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [7, 11, 25] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [7, 11, 26] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [7, 11, 35] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [7, 11, 37] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [7, 11, 41] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [7, 11, 42] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [7, 11, 47] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [7, 11, 62] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [7, 13, 37] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [7, 13, 42] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 62] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [7, 19, 22] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [7, 19, 26] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [7, 19, 37] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [7, 19, 42] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [7, 22, 25] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [7, 22, 26] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [7, 22, 37] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [7, 22, 42] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [7, 22, 47] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [7, 22, 62] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [7, 25, 37] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 25, 41] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [7, 25, 42] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [7, 25, 47] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [7, 25, 62] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [7, 26, 35] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [7, 26, 37] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [7, 26, 42] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [7, 26, 47] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 26, 62] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [7, 31, 37] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [7, 31, 42] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 62] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 35, 41] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 35, 62] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [7, 37, 41] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [7, 37, 47] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 37, 62] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [7, 41, 42] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [7, 41, 47] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 41, 62] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [7, 42, 47] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [7, 42, 62] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [7, 47, 62] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [11, 13, 22] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [11, 19, 22] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [11, 19, 37] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [11, 19, 42] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [11, 19, 62] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [11, 22, 25] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [11, 22, 26] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [11, 22, 31] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [11, 22, 35] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [11, 22, 37] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [11, 22, 42] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [11, 22, 47] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [11, 22, 62] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [11, 25, 62] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [11, 26, 42] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [11, 37, 62] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [11, 42, 62] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [13, 19, 22] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [13, 19, 42] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [13, 22, 25] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [13, 22, 26] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [13, 22, 42] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 22, 62] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [19, 22, 25] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [19, 22, 31] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [19, 22, 37] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [19, 22, 62] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [19, 25, 37] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [19, 26, 37] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [19, 26, 42] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [19, 31, 42] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [19, 37, 62] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [19, 42, 62] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [22, 25, 26] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [22, 25, 31] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [22, 25, 35] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [22, 25, 37] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [22, 25, 41] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [22, 25, 42] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [22, 25, 62] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [22, 26, 35] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [22, 26, 37] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [22, 26, 62] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [22, 31, 35] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [22, 31, 37] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [22, 31, 42] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [22, 31, 62] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [22, 35, 37] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [22, 35, 41] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [22, 35, 42] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [22, 35, 47] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [22, 35, 62] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [22, 37, 41] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [22, 37, 42] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [22, 37, 62] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [22, 41, 62] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [22, 42, 47] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [22, 42, 62] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [31, 42, 62] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [35, 42, 62] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [37, 42, 62] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [60] 0 1 (by decide))
  have Z5958 := (m.poolC false [3, 6] [12] 1 0 (by decide))
  have Z5960 := (m.poolC false [3, 6] [60] 0 1 (by decide))
  have Z5964 := (m.poolC false [3, 9] [60] 0 1 (by decide))
  have Z5968 := (m.poolC false [3, 10] [60] 0 1 (by decide))
  have Z5970 := (m.poolC false [3, 15] [12] 1 0 (by decide))
  have Z5972 := (m.poolC false [3, 15] [60] 0 1 (by decide))
  have Z5974 := (m.poolC false [3, 17] [12] 1 0 (by decide))
  have Z5976 := (m.poolC false [3, 17] [60] 0 1 (by decide))
  have Z5978 := (m.poolC false [3, 18] [12] 1 0 (by decide))
  have Z5980 := (m.poolC false [3, 18] [60] 0 1 (by decide))
  have Z5986 := (m.poolC false [3, 27] [12] 1 0 (by decide))
  have Z5988 := (m.poolC false [3, 27] [60] 0 1 (by decide))
  have Z5992 := (m.poolC false [3, 33] [60] 0 1 (by decide))
  have Z5994 := (m.poolC false [3, 34] [12] 1 0 (by decide))
  have Z5996 := (m.poolC false [3, 34] [60] 0 1 (by decide))
  have Z5998 := (m.poolC false [3, 39] [12] 1 0 (by decide))
  have Z6000 := (m.poolC false [3, 39] [60] 0 1 (by decide))
  have Z6006 := (m.poolC false [3, 51] [12] 1 0 (by decide))
  have Z6008 := (m.poolC false [3, 51] [60] 0 1 (by decide))
  have Z6012 := (m.poolC false [3, 53] [60] 0 1 (by decide))
  have Z6014 := (m.poolC false [3, 54] [12] 1 0 (by decide))
  have Z6016 := (m.poolC false [3, 54] [60] 0 1 (by decide))
  have Z6020 := (m.poolC false [3, 57] [60] 0 1 (by decide))
  have Z6024 := (m.poolC false [3, 58] [60] 0 1 (by decide))
  have Z6028 := (m.poolC false [3, 63] [60] 0 1 (by decide))
  have Z6032 := (m.poolC false [5, 6] [60] 0 1 (by decide))
  have Z6036 := (m.poolC false [5, 9] [60] 0 1 (by decide))
  have Z6040 := (m.poolC false [5, 10] [60] 0 1 (by decide))
  have Z6042 := (m.poolC false [5, 15] [12] 1 0 (by decide))
  have Z6044 := (m.poolC false [5, 15] [60] 0 1 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6060 := (m.poolC false [5, 27] [60] 0 1 (by decide))
  have Z6062 := (m.poolC false [5, 33] [12] 1 0 (by decide))
  have Z6068 := (m.poolC false [5, 34] [60] 0 1 (by decide))
  have Z6070 := (m.poolC false [5, 39] [12] 1 0 (by decide))
  have Z6072 := (m.poolC false [5, 39] [60] 0 1 (by decide))
  have Z6080 := (m.poolC false [5, 51] [60] 0 1 (by decide))
  have Z6084 := (m.poolC false [5, 53] [60] 0 1 (by decide))
  have Z6088 := (m.poolC false [5, 54] [60] 0 1 (by decide))
  have Z6092 := (m.poolC false [5, 57] [60] 0 1 (by decide))
  have Z6096 := (m.poolC false [5, 58] [60] 0 1 (by decide))
  have Z6098 := (m.poolC false [5, 63] [12] 1 0 (by decide))
  have Z6100 := (m.poolC false [5, 63] [60] 0 1 (by decide))
  have Z6104 := (m.poolC false [6, 9] [60] 0 1 (by decide))
  have Z6110 := (m.poolC false [6, 15] [12] 1 0 (by decide))
  have Z6112 := (m.poolC false [6, 15] [60] 0 1 (by decide))
  have Z6114 := (m.poolC false [6, 17] [12] 1 0 (by decide))
  have Z6120 := (m.poolC false [6, 18] [60] 0 1 (by decide))
  have Z6126 := (m.poolC false [6, 27] [12] 1 0 (by decide))
  have Z6132 := (m.poolC false [6, 33] [60] 0 1 (by decide))
  have Z6136 := (m.poolC false [6, 34] [60] 0 1 (by decide))
  have Z6140 := (m.poolC false [6, 39] [60] 0 1 (by decide))
  have Z6146 := (m.poolC false [6, 51] [12] 1 0 (by decide))
  have Z6148 := (m.poolC false [6, 51] [60] 0 1 (by decide))
  have Z6152 := (m.poolC false [6, 53] [60] 0 1 (by decide))
  have Z6156 := (m.poolC false [6, 54] [60] 0 1 (by decide))
  have Z6172 := (m.poolC false [9, 10] [60] 0 1 (by decide))
  have Z6174 := (m.poolC false [9, 15] [12] 1 0 (by decide))
  have Z6176 := (m.poolC false [9, 15] [60] 0 1 (by decide))
  have Z6180 := (m.poolC false [9, 17] [60] 0 1 (by decide))
  have Z6184 := (m.poolC false [9, 18] [60] 0 1 (by decide))
  have Z6192 := (m.poolC false [9, 27] [60] 0 1 (by decide))
  have Z6200 := (m.poolC false [9, 34] [60] 0 1 (by decide))
  have Z6204 := (m.poolC false [9, 39] [60] 0 1 (by decide))
  have Z6212 := (m.poolC false [9, 51] [60] 0 1 (by decide))
  have Z6216 := (m.poolC false [9, 53] [60] 0 1 (by decide))
  have Z6220 := (m.poolC false [9, 54] [60] 0 1 (by decide))
  have Z6224 := (m.poolC false [9, 57] [60] 0 1 (by decide))
  have Z6228 := (m.poolC false [9, 58] [60] 0 1 (by decide))
  have Z6232 := (m.poolC false [9, 63] [60] 0 1 (by decide))
  have Z6234 := (m.poolC false [10, 15] [12] 1 0 (by decide))
  have Z6236 := (m.poolC false [10, 15] [60] 0 1 (by decide))
  have Z6244 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6252 := (m.poolC false [10, 27] [60] 0 1 (by decide))
  have Z6256 := (m.poolC false [10, 33] [60] 0 1 (by decide))
  have Z6260 := (m.poolC false [10, 34] [60] 0 1 (by decide))
  have Z6272 := (m.poolC false [10, 51] [60] 0 1 (by decide))
  have Z6276 := (m.poolC false [10, 53] [60] 0 1 (by decide))
  have Z6280 := (m.poolC false [10, 54] [60] 0 1 (by decide))
  have Z6284 := (m.poolC false [10, 57] [60] 0 1 (by decide))
  have Z6288 := (m.poolC false [10, 58] [60] 0 1 (by decide))
  have Z6292 := (m.poolC false [10, 63] [60] 0 1 (by decide))
  have Z6294 := (m.poolC false [15, 17] [12] 1 0 (by decide))
  have Z6296 := (m.poolC false [15, 17] [60] 0 1 (by decide))
  have Z6298 := (m.poolC false [15, 18] [12] 1 0 (by decide))
  have Z6300 := (m.poolC false [15, 18] [60] 0 1 (by decide))
  have Z6306 := (m.poolC false [15, 27] [12] 1 0 (by decide))
  have Z6308 := (m.poolC false [15, 27] [60] 0 1 (by decide))
  have Z6310 := (m.poolC false [15, 33] [12] 1 0 (by decide))
  have Z6312 := (m.poolC false [15, 33] [60] 0 1 (by decide))
  have Z6314 := (m.poolC false [15, 34] [12] 1 0 (by decide))
  have Z6316 := (m.poolC false [15, 34] [60] 0 1 (by decide))
  have Z6318 := (m.poolC false [15, 39] [12] 1 0 (by decide))
  have Z6320 := (m.poolC false [15, 39] [60] 0 1 (by decide))
  have Z6326 := (m.poolC false [15, 51] [12] 1 0 (by decide))
  have Z6328 := (m.poolC false [15, 51] [60] 0 1 (by decide))
  have Z6330 := (m.poolC false [15, 53] [12] 1 0 (by decide))
  have Z6332 := (m.poolC false [15, 53] [60] 0 1 (by decide))
  have Z6334 := (m.poolC false [15, 54] [12] 1 0 (by decide))
  have Z6336 := (m.poolC false [15, 54] [60] 0 1 (by decide))
  have Z6338 := (m.poolC false [15, 57] [12] 1 0 (by decide))
  have Z6340 := (m.poolC false [15, 57] [60] 0 1 (by decide))
  have Z6342 := (m.poolC false [15, 58] [12] 1 0 (by decide))
  have Z6344 := (m.poolC false [15, 58] [60] 0 1 (by decide))
  have Z6346 := (m.poolC false [15, 63] [12] 1 0 (by decide))
  have Z6348 := (m.poolC false [15, 63] [60] 0 1 (by decide))
  have Z6350 := (m.poolC false [17, 18] [12] 1 0 (by decide))
  have Z6352 := (m.poolC false [17, 18] [60] 0 1 (by decide))
  have Z6358 := (m.poolC false [17, 27] [12] 1 0 (by decide))
  have Z6360 := (m.poolC false [17, 27] [60] 0 1 (by decide))
  have Z6366 := (m.poolC false [17, 34] [12] 1 0 (by decide))
  have Z6368 := (m.poolC false [17, 34] [60] 0 1 (by decide))
  have Z6378 := (m.poolC false [17, 51] [12] 1 0 (by decide))
  have Z6386 := (m.poolC false [17, 54] [12] 1 0 (by decide))
  have Z6388 := (m.poolC false [17, 54] [60] 0 1 (by decide))
  have Z6392 := (m.poolC false [17, 57] [60] 0 1 (by decide))
  have Z6400 := (m.poolC false [17, 63] [60] 0 1 (by decide))
  have Z6406 := (m.poolC false [18, 27] [12] 1 0 (by decide))
  have Z6408 := (m.poolC false [18, 27] [60] 0 1 (by decide))
  have Z6412 := (m.poolC false [18, 33] [60] 0 1 (by decide))
  have Z6416 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6420 := (m.poolC false [18, 39] [60] 0 1 (by decide))
  have Z6426 := (m.poolC false [18, 51] [12] 1 0 (by decide))
  have Z6428 := (m.poolC false [18, 51] [60] 0 1 (by decide))
  have Z6432 := (m.poolC false [18, 53] [60] 0 1 (by decide))
  have Z6434 := (m.poolC false [18, 54] [12] 1 0 (by decide))
  have Z6436 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6440 := (m.poolC false [18, 57] [60] 0 1 (by decide))
  have Z6444 := (m.poolC false [18, 58] [60] 0 1 (by decide))
  have Z6448 := (m.poolC false [18, 63] [60] 0 1 (by decide))
  have Z6496 := (m.poolC false [27, 33] [60] 0 1 (by decide))
  have Z6498 := (m.poolC false [27, 34] [12] 1 0 (by decide))
  have Z6500 := (m.poolC false [27, 34] [60] 0 1 (by decide))
  have Z6502 := (m.poolC false [27, 39] [12] 1 0 (by decide))
  have Z6504 := (m.poolC false [27, 39] [60] 0 1 (by decide))
  have Z6510 := (m.poolC false [27, 51] [12] 1 0 (by decide))
  have Z6512 := (m.poolC false [27, 51] [60] 0 1 (by decide))
  have Z6516 := (m.poolC false [27, 53] [60] 0 1 (by decide))
  have Z6518 := (m.poolC false [27, 54] [12] 1 0 (by decide))
  have Z6520 := (m.poolC false [27, 54] [60] 0 1 (by decide))
  have Z6524 := (m.poolC false [27, 57] [60] 0 1 (by decide))
  have Z6528 := (m.poolC false [27, 58] [60] 0 1 (by decide))
  have Z6532 := (m.poolC false [27, 63] [60] 0 1 (by decide))
  have Z6536 := (m.poolC false [33, 34] [60] 0 1 (by decide))
  have Z6538 := (m.poolC false [33, 39] [12] 1 0 (by decide))
  have Z6540 := (m.poolC false [33, 39] [60] 0 1 (by decide))
  have Z6548 := (m.poolC false [33, 51] [60] 0 1 (by decide))
  have Z6552 := (m.poolC false [33, 53] [60] 0 1 (by decide))
  have Z6556 := (m.poolC false [33, 54] [60] 0 1 (by decide))
  have Z6560 := (m.poolC false [33, 57] [60] 0 1 (by decide))
  have Z6564 := (m.poolC false [33, 58] [60] 0 1 (by decide))
  have Z6568 := (m.poolC false [33, 63] [60] 0 1 (by decide))
  have Z6572 := (m.poolC false [34, 39] [60] 0 1 (by decide))
  have Z6578 := (m.poolC false [34, 51] [12] 1 0 (by decide))
  have Z6580 := (m.poolC false [34, 51] [60] 0 1 (by decide))
  have Z6584 := (m.poolC false [34, 53] [60] 0 1 (by decide))
  have Z6588 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6592 := (m.poolC false [34, 57] [60] 0 1 (by decide))
  have Z6596 := (m.poolC false [34, 58] [60] 0 1 (by decide))
  have Z6600 := (m.poolC false [34, 63] [60] 0 1 (by decide))
  have Z6606 := (m.poolC false [39, 51] [12] 1 0 (by decide))
  have Z6608 := (m.poolC false [39, 51] [60] 0 1 (by decide))
  have Z6612 := (m.poolC false [39, 53] [60] 0 1 (by decide))
  have Z6616 := (m.poolC false [39, 54] [60] 0 1 (by decide))
  have Z6620 := (m.poolC false [39, 57] [60] 0 1 (by decide))
  have Z6624 := (m.poolC false [39, 58] [60] 0 1 (by decide))
  have Z6628 := (m.poolC false [39, 63] [60] 0 1 (by decide))
  have Z6656 := (m.poolC false [51, 53] [60] 0 1 (by decide))
  have Z6658 := (m.poolC false [51, 54] [12] 1 0 (by decide))
  have Z6660 := (m.poolC false [51, 54] [60] 0 1 (by decide))
  have Z6664 := (m.poolC false [51, 57] [60] 0 1 (by decide))
  have Z6668 := (m.poolC false [51, 58] [60] 0 1 (by decide))
  have Z6672 := (m.poolC false [51, 63] [60] 0 1 (by decide))
  have Z6676 := (m.poolC false [53, 54] [60] 0 1 (by decide))
  have Z6680 := (m.poolC false [53, 57] [60] 0 1 (by decide))
  have Z6688 := (m.poolC false [53, 63] [60] 0 1 (by decide))
  have Z6692 := (m.poolC false [54, 57] [60] 0 1 (by decide))
  have Z6696 := (m.poolC false [54, 58] [60] 0 1 (by decide))
  have Z6700 := (m.poolC false [54, 63] [60] 0 1 (by decide))
  have Z6704 := (m.poolC false [57, 58] [60] 0 1 (by decide))
  have Z6712 := (m.poolC false [58, 63] [60] 0 1 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 6, 15] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 6, 63] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 9, 63] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 10, 63] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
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
  have Z6795 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 63] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 63] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 27, 57] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 27, 63] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 63] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 63] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 39, 63] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 51, 57] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 51, 63] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 53, 63] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 54, 63] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 6, 17] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 10, 27] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 15, 18] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 15, 53] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 15, 54] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 15, 58] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 15, 63] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 63] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [6, 9, 17] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [6, 10, 15] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [6, 10, 17] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [6, 10, 63] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [6, 15, 17] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [6, 15, 18] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [6, 15, 27] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [6, 15, 33] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [6, 15, 34] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [6, 15, 51] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [6, 15, 53] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [6, 15, 54] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [6, 15, 58] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [6, 15, 63] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [6, 17, 18] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [6, 17, 27] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [6, 17, 33] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 17, 34] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [6, 17, 51] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [6, 17, 53] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [6, 17, 54] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [6, 17, 57] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [6, 17, 63] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [6, 18, 63] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [6, 27, 63] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [6, 34, 39] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [6, 39, 54] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [6, 39, 63] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [6, 51, 53] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [6, 51, 63] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [6, 54, 63] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [9, 10, 63] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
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
  have Z7204 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [9, 27, 63] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [9, 39, 53] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [9, 39, 63] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [9, 51, 53] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [9, 53, 63] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [9, 57, 63] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [10, 15, 18] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [10, 15, 33] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [10, 15, 53] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [10, 15, 54] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [10, 15, 57] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [10, 15, 58] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [10, 15, 63] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [10, 17, 18] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [10, 17, 27] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [10, 17, 33] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [10, 17, 34] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [10, 17, 51] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [10, 17, 58] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [10, 27, 33] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [10, 27, 63] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [10, 33, 51] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [10, 33, 63] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [10, 34, 63] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [10, 39, 51] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [10, 39, 53] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [10, 39, 63] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [10, 51, 53] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [10, 51, 63] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [15, 17, 33] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [15, 17, 34] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [15, 17, 53] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [15, 17, 54] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [15, 17, 58] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [15, 17, 63] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 33] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [15, 18, 34] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [15, 18, 53] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [15, 18, 54] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 18, 58] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [15, 18, 63] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 27, 53] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 27, 54] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [15, 27, 57] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 27, 58] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [15, 27, 63] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 33, 53] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 33, 54] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 33, 57] [] 0 0 (by decide))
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
  have Z7475 := (m.poolC false [15, 51, 54] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [15, 51, 57] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [15, 51, 58] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [15, 51, 63] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [15, 53, 54] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [15, 53, 57] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 53, 58] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [15, 53, 63] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 54, 58] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [15, 54, 63] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [15, 57, 58] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [15, 57, 63] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [15, 58, 63] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [17, 18, 54] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 63] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 27, 58] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 27, 63] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 34, 54] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 34, 63] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [17, 51, 54] [] 0 0 (by decide))
  have Z7554 := (m.poolC false [17, 51, 57] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [18, 27, 53] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [18, 27, 57] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 27, 63] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 33, 63] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [18, 39, 53] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [18, 51, 53] [] 0 0 (by decide))
  have Z7620 := (m.poolC false [18, 51, 57] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [18, 54, 63] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [27, 33, 63] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [27, 34, 57] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [27, 34, 63] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [27, 39, 53] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [27, 39, 54] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [27, 39, 63] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [27, 51, 54] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [27, 51, 57] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [27, 51, 63] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [27, 53, 54] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 63] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 51, 63] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [33, 53, 63] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [34, 39, 53] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [34, 39, 54] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 39, 63] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [34, 51, 53] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [34, 51, 57] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [34, 51, 63] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [34, 53, 63] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [39, 51, 54] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [39, 51, 57] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [39, 51, 63] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [51, 53, 54] [] 0 0 (by decide))
  intro h15 h16 h39 h56 h62 h64 h79 h80 h86 h88 h103 h108 h120 h124 h126
  have u15 := posOk (f:=f) (i:=15) ((cell (p:=z) (x:=14) (s:=0) (by decide) (by decide)).mpr h15)
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u39 := posOk (f:=f) (i:=39) ((cell (p:=z) (x:=38) (s:=0) (by decide) (by decide)).mpr h39)
  have u56 := posOk (f:=f) (i:=56) ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mpr h56)
  have u62 := posOk (f:=f) (i:=62) ((cell (p:=z) (x:=61) (s:=0) (by decide) (by decide)).mpr h62)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u79 := negOk (f:=f) (i:=79) (fun eq => h79 ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mp eq))
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u86 := posOk (f:=f) (i:=86) ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mpr h86)
  have u88 := posOk (f:=f) (i:=88) ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mpr h88)
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := posOk (f:=f) (i:=108) ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mpr h108)
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := posOk (f:=f) (i:=124) ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mpr h124)
  have u126 := negOk (f:=f) (i:=126) (fun eq => h126 ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u22 := (R u86 Z1095 86)
  have u24 := (R u88 Z1201 88)
  have u29 := Z1466
  have u93 := Z1467
  have u44 := (R u108 Z2242 108)
  have u45 := Z2295
  have u109 := Z2296
  have u47 := (R u45 (R u39 (R u15 Z2397 15) 39) 45)
  have u49 := Z2488
  have u113 := Z2489
  have u60 := (R u124 Z3052 124)
  have u61 := (R u62 (R u45 (R u29 Z3115 29) 45) 62)
  have u13 := (R u45 (R u29 (R u15 Z634 15) 29) 45)
  have good : Claims4 f s28346 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3619,Z7699,(R u1 Z3 1)⟩,⟨(R u86 Z926 86),Z4526,(R u86 Z926 86),(R u86 Z926 86)⟩,⟨Z1723,Z5553,Z1723,Z1723⟩,⟨(R u113 Z2518 113),Z6756,(R u113 Z2518 113),(R u113 Z2518 113)⟩⟩,⟨⟨Z139,Z3848,Z139,Z139⟩,⟨(R u88 (R u86 Z1133 86) 88),Z4763,(R u88 (R u86 Z1133 86) 88),(R u88 (R u86 Z1133 86) 88)⟩,⟨Z1924,Z5806,Z1924,Z1924⟩,⟨(R (R Z2781 u120 120) u126 126),(R (R Z6940 u16 16) u80 80),(R (R Z2781 u120 120) u126 126),(R (R Z2781 u120 120) u126 126)⟩⟩,⟨⟨(R (R Z350 u79 79) u103 103),Z4047,(R (R Z350 u79 79) u103 103),(R (R Z350 u79 79) u103 103)⟩,⟨Z1359,Z4967,Z1359,Z1359⟩,⟨(R (R Z2080 u103 103) u120 120),(R (R Z6176 u16 16) u80 80),(R (R Z2080 u103 103) u120 120),(R (R Z2080 u103 103) u120 120)⟩,⟨(R u124 Z3032 124),Z7278,(R u124 Z3032 124),(R u124 Z3032 124)⟩⟩,⟨⟨(R u15 Z529 15),Z4270,(R u15 Z529 15),(R u15 Z529 15)⟩,⟨(R u93 Z1488 93),Z5151,(R u93 Z1488 93),(R u93 Z1488 93)⟩,⟨(R (R (R u45 (R Z2312 u13 13) 45) u47 47) u61 61),Z6426,(R (R (R u45 (R Z2312 u13 13) 45) u47 47) u61 61),(R (R (R u45 (R Z2312 u13 13) 45) u47 47) u61 61)⟩,⟨Z3351,(R (R Z7448 u16 16) u80 80),Z3351,Z3351⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3677,Z7742,(R u65 Z27 65)⟩,⟨Z980,Z4565,Z980,Z980⟩,⟨(R u39 Z1770 39),Z5610,(R u39 Z1770 39),(R u39 Z1770 39)⟩,⟨(R u113 Z2552 113),(R (R Z6787 u16 16) u80 80),(R u113 Z2552 113),(R u113 Z2552 113)⟩⟩,⟨⟨Z177,Z3878,Z177,Z177⟩,⟨(R u88 Z1179 88),Z4827,(R u88 Z1179 88),(R u88 Z1179 88)⟩,⟨Z1957,Z5986,Z1957,Z1957⟩,⟨(R (R Z2836 u103 103) u120 120),(R (R Z7072 u16 16) u80 80),(R (R Z2836 u103 103) u120 120),(R (R Z2836 u103 103) u120 120)⟩⟩,⟨⟨Z386,Z4079,Z386,Z386⟩,⟨Z1406,Z4993,Z1406,Z1406⟩,⟨Z2156,Z6256,Z2156,Z2156⟩,⟨(R u124 Z3089 124),Z7310,(R u124 Z3089 124),(R u124 Z3089 124)⟩⟩,⟨⟨Z573,Z4386,Z573,Z573⟩,⟨(R u62 (R u29 Z1507 29) 62),Z5343,(R u62 (R u29 Z1507 29) 62),(R u62 (R u29 Z1507 29) 62)⟩,⟨(R u45 Z2330 45),Z6518,(R u45 Z2330 45),(R u45 Z2330 45)⟩,⟨Z3427,(R (R Z7466 u16 16) u80 80),Z3427,Z3427⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3737,Z7805,(R u1 Z44 1)⟩,⟨Z1005,Z4652,Z1005,Z1005⟩,⟨Z1825,Z5666,Z1825,Z1825⟩,⟨(R u49 Z2591 49),Z6829,(R u49 Z2591 49),(R u49 Z2591 49)⟩⟩,⟨⟨Z247,Z3976,Z247,Z247⟩,⟨(R u88 (R u86 Z1239 86) 88),Z4854,(R u88 (R u86 Z1239 86) 88),(R u88 (R u86 Z1239 86) 88)⟩,⟨(R u39 Z1989 39),Z6036,(R u39 Z1989 39),(R u39 Z1989 39)⟩,⟨(R u49 Z2907 49),(R Z7094 u64 64),(R u49 Z2907 49),(R u49 Z2907 49)⟩⟩,⟨⟨Z459,Z4120,Z459,Z459⟩,⟨Z1427,Z5037,Z1427,Z1427⟩,⟨Z2209,(R (R Z6314 u16 16) u80 80),Z2209,Z2209⟩,⟨Z3211,(R Z7387 u64 64),Z3211,Z3211⟩⟩,⟨⟨(R u109 (R u93 Z654 93) 109),Z4435,(R u109 (R u93 Z654 93) 109),(R u109 (R u93 Z654 93) 109)⟩,⟨(R u29 (R u15 Z1567 15) 29),Z5383,(R u29 (R u15 Z1567 15) 29),(R u29 (R u15 Z1567 15) 29)⟩,⟨(R u109 Z2409 109),Z6580,(R u109 Z2409 109),(R u109 Z2409 109)⟩,⟨Z3488,Z7490,Z3488,Z3488⟩⟩⟩,⟨⟨⟨(R u1 Z99 1),Z3793,(R u1 Z99 1),(R u1 Z99 1)⟩,⟨(R u88 Z1034 88),Z4737,(R u88 Z1034 88),(R u88 Z1034 88)⟩,⟨Z1854,Z5724,Z1854,Z1854⟩,⟨(R u124 Z2662 124),Z6859,(R u124 Z2662 124),(R u124 Z2662 124)⟩⟩,⟨⟨(R u86 Z292 86),Z4012,(R u86 Z292 86),(R u86 Z292 86)⟩,⟨Z1323,Z4907,Z1323,Z1323⟩,⟨(R u39 Z2039 39),(R Z6100 u64 64),(R u39 Z2039 39),(R u39 Z2039 39)⟩,⟨(R Z2997 u126 126),(R (R Z7194 u16 16) u80 80),(R Z2997 u126 126),(R Z2997 u126 126)⟩⟩,⟨⟨Z499,Z4155,Z499,Z499⟩,⟨(R u124 Z1454 124),Z5109,(R u124 Z1454 124),(R u124 Z1454 124)⟩,⟨(R u124 (R u108 Z2274 108) 124),Z6350,(R u124 (R u108 Z2274 108) 124),(R u124 (R u108 Z2274 108) 124)⟩,⟨(R u124 Z3309 124),(R (R Z7418 u16 16) u80 80),(R u124 Z3309 124),(R u124 Z3309 124)⟩⟩,⟨⟨(R (R u15 (R Z750 u13 13) 15) u47 47),Z4476,(R (R u15 (R Z750 u13 13) 15) u47 47),(R (R u15 (R Z750 u13 13) 15) u47 47)⟩,⟨(R u88 Z1637 88),Z5523,(R u88 Z1637 88),(R u88 Z1637 88)⟩,⟨(R u49 Z2496 49),Z6664,(R u49 Z2496 49),(R u49 Z2496 49)⟩,⟨Z3543,Z7552,Z3543,Z3543⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z3635,Z7707,(R u1 Z14 1)⟩,⟨Z941,Z4531,Z941,Z941⟩,⟨Z1736,Z5572,Z1736,Z1736⟩,⟨(R u49 Z2523 49),Z6766,(R u49 Z2523 49),(R u49 Z2523 49)⟩⟩,⟨⟨Z157,Z3854,Z157,Z157⟩,⟨(R u88 (R u86 Z1137 86) 88),Z4789,(R u88 (R u86 Z1137 86) 88),(R u88 (R u86 Z1137 86) 88)⟩,⟨Z1937,Z5856,Z1937,Z1937⟩,⟨(R u56 (R u39 Z2793 39) 56),(R (R (R Z6945 u16 16) u64 64) u80 80),(R u56 (R u39 Z2793 39) 56),(R u56 (R u39 Z2793 39) 56)⟩⟩,⟨⟨Z354,Z4052,Z354,Z354⟩,⟨Z1369,Z4973,Z1369,Z1369⟩,⟨(R u45 Z2084 45),Z6200,(R u45 Z2084 45),(R u45 Z2084 45)⟩,⟨Z3038,(R (R Z7296 u16 16) u80 80),Z3038,Z3038⟩⟩,⟨⟨Z541,Z4280,Z541,Z541⟩,⟨(R u93 Z1492 93),Z5173,(R u93 Z1492 93),(R u93 Z1492 93)⟩,⟨(R u109 Z2316 109),Z6436,(R u109 Z2316 109),(R u109 Z2316 109)⟩,⟨Z3359,(R (R (R Z7452 u16 16) u64 64) u80 80),Z3359,Z3359⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3686,(R Z7758 u64 64),(R u65 Z31 65)⟩,⟨Z985,Z4572,Z985,Z985⟩,⟨Z1789,Z5620,Z1789,Z1789⟩,⟨(R u113 Z2556 113),(R (R Z6791 u16 16) u80 80),(R u113 Z2556 113),(R u113 Z2556 113)⟩⟩,⟨⟨Z190,Z3882,Z190,Z190⟩,⟨(R u88 Z1184 88),Z4833,(R u88 Z1184 88),(R u88 Z1184 88)⟩,⟨Z1966,Z5996,Z1966,Z1966⟩,⟨(R u56 Z2841 56),(R (R Z7077 u16 16) u80 80),(R u56 Z2841 56),(R u56 Z2841 56)⟩⟩,⟨⟨(R u88 Z395 88),Z4084,(R u88 Z395 88),(R u88 Z395 88)⟩,⟨Z1410,Z5002,Z1410,Z1410⟩,⟨(R Z2162 u44 44),Z6280,(R Z2162 u44 44),(R Z2162 u44 44)⟩,⟨(R u124 (R u108 Z3095 108) 124),Z7323,(R u124 (R u108 Z3095 108) 124),(R u124 (R u108 Z3095 108) 124)⟩⟩,⟨⟨(R (R Z588 u16 16) u44 44),Z4403,(R (R Z588 u16 16) u44 44),(R (R Z588 u16 16) u44 44)⟩,⟨(R u93 Z1529 93),Z5354,(R u93 Z1529 93),(R u93 Z1529 93)⟩,⟨(R u45 Z2334 45),(R Z6532 u64 64),(R u45 Z2334 45),(R u45 Z2334 45)⟩,⟨Z3451,(R (R Z7476 u16 16) u80 80),Z3451,Z3451⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3758,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨Z1018,Z4670,Z1018,Z1018⟩,⟨Z1834,Z5675,Z1834,Z1834⟩,⟨(R u113 Z2605 113),Z6834,(R u113 Z2605 113),(R u113 Z2605 113)⟩⟩,⟨⟨(R Z270 u22 22),Z3994,(R Z270 u22 22),(R Z270 u22 22)⟩,⟨Z1254,Z4863,Z1254,Z1254⟩,⟨(R (R u39 Z1998 39) u47 47),Z6052,(R (R u39 Z1998 39) u47 47),(R (R u39 Z1998 39) u47 47)⟩,⟨(R u113 Z2934 113),Z7148,(R u113 Z2934 113),(R u113 Z2934 113)⟩⟩,⟨⟨Z470,Z4135,Z470,Z470⟩,⟨(R Z1437 u60 60),Z5074,(R Z1437 u60 60),(R Z1437 u60 60)⟩,⟨(R u108 Z2217 108),(R (R Z6326 u16 16) u80 80),(R u108 Z2217 108),(R u108 Z2217 108)⟩,⟨(R (R Z3237 u47 47) u61 61),(R (R Z7402 u16 16) u80 80),(R (R Z3237 u47 47) u61 61),(R (R Z3237 u47 47) u61 61)⟩⟩,⟨⟨(R (R Z694 u13 13) u16 16),Z4446,(R (R Z694 u13 13) u16 16),(R (R Z694 u13 13) u16 16)⟩,⟨(R u93 Z1581 93),Z5407,(R u93 Z1581 93),(R u93 Z1581 93)⟩,⟨(R (R (R Z2456 u44 44) u47 47) u64 64),Z6596,(R (R (R Z2456 u44 44) u47 47) u64 64),(R (R (R Z2456 u44 44) u47 47) u64 64)⟩,⟨Z3496,Z7497,Z3496,Z3496⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3800,(R u1 Z103 1),(R u1 Z103 1)⟩,⟨(R u29 Z1057 29),Z4741,(R u29 Z1057 29),(R u29 Z1057 29)⟩,⟨(R u108 Z1859 108),Z5738,(R u108 Z1859 108),(R u108 Z1859 108)⟩,⟨(R u49 Z2687 49),(R Z6873 u64 64),(R u49 Z2687 49),(R u49 Z2687 49)⟩⟩,⟨⟨(R u39 Z307 39),Z4016,(R u39 Z307 39),(R u39 Z307 39)⟩,⟨Z1335,Z4915,Z1335,Z1335⟩,⟨(R u56 Z2044 56),Z6114,(R u56 Z2044 56),(R u56 Z2044 56)⟩,⟨Z3015,(R (R Z7199 u16 16) u80 80),Z3015,Z3015⟩⟩,⟨⟨Z506,Z4164,Z506,Z506⟩,⟨(R u124 Z1459 124),Z5117,(R u124 Z1459 124),(R u124 Z1459 124)⟩,⟨(R u124 (R u108 Z2278 108) 124),Z6366,(R u124 (R u108 Z2278 108) 124),(R u124 (R u108 Z2278 108) 124)⟩,⟨Z3319,(R (R Z7434 u16 16) u80 80),Z3319,Z3319⟩⟩,⟨⟨(R u49 (R u1 Z849 1) 49),Z4488,(R u49 (R u1 Z849 1) 49),(R u49 (R u1 Z849 1) 49)⟩,⟨(R u88 Z1650 88),Z5532,(R u88 Z1650 88),(R u88 Z1650 88)⟩,⟨(R u113 Z2506 113),Z6680,(R u113 Z2506 113),(R u113 Z2506 113)⟩,⟨Z3581,Z7583,Z3581,Z3581⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3642,Z7719,(R u65 Z19 65)⟩,⟨Z957,Z4535,Z957,Z957⟩,⟨Z1755,Z5589,Z1755,Z1755⟩,⟨(R u49 Z2527 49),Z6773,(R u49 Z2527 49),(R u49 Z2527 49)⟩⟩,⟨⟨Z161,Z3861,Z161,Z161⟩,⟨Z1160,Z4813,Z1160,Z1160⟩,⟨Z1946,Z5964,Z1946,Z1946⟩,⟨(R u56 (R u39 Z2797 39) 56),Z7022,(R u56 (R u39 Z2797 39) 56),(R u56 (R u39 Z2797 39) 56)⟩⟩,⟨⟨(R (R Z374 u16 16) u24 24),Z4070,(R (R Z374 u16 16) u24 24),(R (R Z374 u16 16) u24 24)⟩,⟨Z1383,Z4980,Z1383,Z1383⟩,⟨(R u109 Z2121 109),Z6220,(R u109 Z2121 109),(R u109 Z2121 109)⟩,⟨Z3051,(R (R Z7301 u16 16) u80 80),Z3051,Z3051⟩⟩,⟨⟨(R Z560 u79 79),Z4296,(R Z560 u79 79),(R Z560 u79 79)⟩,⟨(R u93 Z1497 93),Z5186,(R u93 Z1497 93),(R u93 Z1497 93)⟩,⟨(R u109 Z2321 109),Z6496,(R u109 Z2321 109),(R u109 Z2321 109)⟩,⟨Z3392,(R (R Z7457 u16 16) u80 80),Z3392,Z3392⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3708,Z7772,(R u1 Z36 1)⟩,⟨Z991,Z4595,Z991,Z991⟩,⟨(R Z1814 u103 103),Z5642,(R Z1814 u103 103),(R Z1814 u103 103)⟩,⟨(R u49 Z2576 49),Z6800,(R u49 Z2576 49),(R u49 Z2576 49)⟩⟩,⟨⟨Z194,Z3886,Z194,Z194⟩,⟨Z1200,Z4840,Z1200,Z1200⟩,⟨Z1972,Z6008,Z1972,Z1972⟩,⟨(R (R u56 (R Z2862 u24 24) 56) u64 64),Z7082,(R (R u56 (R Z2862 u24 24) 56) u64 64),(R (R u56 (R Z2862 u24 24) 56) u64 64)⟩⟩,⟨⟨(R u1 Z408 1),Z4095,(R u1 Z408 1),(R u1 Z408 1)⟩,⟨Z1414,Z5007,Z1414,Z1414⟩,⟨(R u108 Z2175 108),(R (R Z6294 u16 16) u80 80),(R u108 Z2175 108),(R u108 Z2175 108)⟩,⟨(R u124 Z3100 124),Z7354,(R u124 Z3100 124),(R u124 Z3100 124)⟩⟩,⟨⟨Z599,Z4422,Z599,Z599⟩,⟨Z1553,Z5363,Z1553,Z1553⟩,⟨(R u45 Z2338 45),Z6548,(R u45 Z2338 45),(R u45 Z2338 45)⟩,⟨Z3456,(R (R Z7480 u16 16) u80 80),Z3456,Z3456⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3762,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z1023,Z4676,Z1023,Z1023⟩,⟨(R Z1843 u44 44),Z5708,(R Z1843 u44 44),(R Z1843 u44 44)⟩,⟨(R u113 Z2615 113),Z6843,(R u113 Z2615 113),(R u113 Z2615 113)⟩⟩,⟨⟨Z282,Z3999,Z282,Z282⟩,⟨(R u93 Z1287 93),Z4875,(R u93 Z1287 93),(R u93 Z1287 93)⟩,⟨Z2030,Z6070,Z2030,Z2030⟩,⟨(R u62 Z2953 62),(R Z7169 u64 64),(R u62 Z2953 62),(R u62 Z2953 62)⟩⟩,⟨⟨Z476,Z4142,Z476,Z476⟩,⟨Z1442,Z5078,Z1442,Z1442⟩,⟨(R u108 Z2223 108),(R (R Z6334 u16 16) u80 80),(R u108 Z2223 108),(R u108 Z2223 108)⟩,⟨Z3258,(R (R Z7407 u16 16) u80 80),Z3258,Z3258⟩⟩,⟨⟨(R Z718 u80 80),Z4451,(R Z718 u80 80),(R Z718 u80 80)⟩,⟨(R u93 Z1594 93),Z5511,(R u93 Z1594 93),(R u93 Z1594 93)⟩,⟨(R (R (R (R Z2460 u16 16) u44 44) u47 47) u64 64),Z6612,(R (R (R (R Z2460 u16 16) u44 44) u47 47) u64 64),(R (R (R (R Z2460 u16 16) u44 44) u47 47) u64 64)⟩,⟨Z3505,Z7516,Z3505,Z3505⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3829,(R u65 Z117 65),(R u65 Z117 65)⟩,⟨(R u93 (R u86 Z1077 86) 93),Z4746,(R u93 (R u86 Z1077 86) 93),(R u93 (R u86 Z1077 86) 93)⟩,⟨Z1863,Z5760,Z1863,Z1863⟩,⟨Z2731,Z6887,Z2731,Z2731⟩⟩,⟨⟨(R u15 Z314 15),Z4025,(R u15 Z314 15),(R u15 Z314 15)⟩,⟨Z1347,Z4939,Z1347,Z1347⟩,⟨Z2048,Z6136,Z2048,Z2048⟩,⟨(R Z3022 u60 60),Z7216,(R Z3022 u60 60),(R Z3022 u60 60)⟩⟩,⟨⟨Z510,Z4170,Z510,Z510⟩,⟨(R u29 Z1470 29),Z5138,(R u29 Z1470 29),(R u29 Z1470 29)⟩,⟨(R u124 (R u108 Z2282 108) 124),Z6388,(R u124 (R u108 Z2282 108) 124),(R u124 (R u108 Z2282 108) 124)⟩,⟨Z3326,(R (R Z7439 u16 16) u80 80),Z3326,Z3326⟩⟩,⟨⟨(R u113 (R u65 Z875 65) 113),Z4495,(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨(R u49 (R u1 Z1675 1) 49),Z5537,(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u113 Z2510 113),(R Z6700 u64 64),(R u113 Z2510 113),(R u113 Z2510 113)⟩,⟨Z3589,Z7607,Z3589,Z3589⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3671,Z7733,(R u65 Z23 65)⟩,⟨Z962,Z4556,Z962,Z962⟩,⟨Z1761,Z5599,Z1761,Z1761⟩,⟨(R u49 Z2531 49),(R (R Z6782 u16 16) u80 80),(R u49 Z2531 49),(R u49 Z2531 49)⟩⟩,⟨⟨Z166,Z3874,Z166,Z166⟩,⟨(R Z1172 u24 24),Z4817,(R Z1172 u24 24),(R Z1172 u24 24)⟩,⟨Z1951,Z5974,Z1951,Z1951⟩,⟨Z2828,(R Z7067 u64 64),Z2828,Z2828⟩⟩,⟨⟨(R (R Z379 u16 16) u24 24),Z4075,(R (R Z379 u16 16) u24 24),(R (R Z379 u16 16) u24 24)⟩,⟨Z1394,Z4986,Z1394,Z1394⟩,⟨Z2144,(R (R Z6234 u16 16) u80 80),Z2144,Z2144⟩,⟨(R u124 Z3083 124),(R (R Z7305 u16 16) u80 80),(R u124 Z3083 124),(R u124 Z3083 124)⟩⟩,⟨⟨(R Z564 u79 79),Z4374,(R Z564 u79 79),(R Z564 u79 79)⟩,⟨(R u29 Z1501 29),Z5331,(R u29 Z1501 29),(R u29 Z1501 29)⟩,⟨(R u109 Z2325 109),Z6504,(R u109 Z2325 109),(R u109 Z2325 109)⟩,⟨Z3412,(R (R Z7462 u16 16) u80 80),Z3412,Z3412⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3719,(R Z7786 u64 64),(R u1 Z40 1)⟩,⟨Z998,Z4602,Z998,Z998⟩,⟨Z1819,Z5656,Z1819,Z1819⟩,⟨(R u49 Z2586 49),Z6809,(R u49 Z2586 49),(R u49 Z2586 49)⟩⟩,⟨⟨(R u65 Z227 65),Z3938,(R u65 Z227 65),(R u65 Z227 65)⟩,⟨(R u88 Z1232 88),Z4849,(R u88 Z1232 88),(R u88 Z1232 88)⟩,⟨Z1976,Z6020,Z1976,Z1976⟩,⟨(R (R u56 (R Z2866 u24 24) 56) u64 64),Z7089,(R (R u56 (R Z2866 u24 24) 56) u64 64),(R (R u56 (R Z2866 u24 24) 56) u64 64)⟩⟩,⟨⟨(R u65 Z441 65),Z4103,(R u65 Z441 65),(R u65 Z441 65)⟩,⟨Z1419,Z5016,Z1419,Z1419⟩,⟨Z2187,(R (R Z6306 u16 16) u80 80),Z2187,Z2187⟩,⟨(R (R u62 (R Z3179 u61 61) 62) u64 64),Z7371,(R (R u62 (R Z3179 u61 61) 62) u64 64),(R (R u62 (R Z3179 u61 61) 62) u64 64)⟩⟩,⟨⟨(R u108 Z606 108),Z4428,(R u108 Z606 108),(R u108 Z606 108)⟩,⟨(R u29 Z1557 29),Z5373,(R u29 Z1557 29),(R u29 Z1557 29)⟩,⟨(R u109 Z2359 109),Z6564,(R u109 Z2359 109),(R u109 Z2359 109)⟩,⟨Z3463,(R (R (R Z7485 u16 16) u64 64) u80 80),Z3463,Z3463⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3767,(R u1 Z89 1),(R u1 Z89 1)⟩,⟨(R u88 Z1028 88),Z4707,(R u88 Z1028 88),(R u88 Z1028 88)⟩,⟨(R u108 Z1849 108),Z5716,(R u108 Z1849 108),(R u108 Z1849 108)⟩,⟨Z2628,Z6851,Z2628,Z2628⟩⟩,⟨⟨Z288,Z4006,Z288,Z288⟩,⟨Z1307,Z4889,Z1307,Z1307⟩,⟨(R u39 Z2035 39),Z6088,(R u39 Z2035 39),(R u39 Z2035 39)⟩,⟨(R Z2970 u60 60),(R (R Z7189 u16 16) u80 80),(R Z2970 u60 60),(R Z2970 u60 60)⟩⟩,⟨⟨Z491,Z4148,Z491,Z491⟩,⟨(R u124 Z1448 124),Z5083,(R u124 Z1448 124),(R u124 Z1448 124)⟩,⟨Z2241,(R (R Z6342 u16 16) u80 80),Z2241,Z2241⟩,⟨Z3263,(R (R Z7413 u16 16) u80 80),Z3263,Z3263⟩⟩,⟨⟨Z722,Z4468,Z722,Z722⟩,⟨(R (R Z1629 u16 16) u64 64),Z5516,(R (R Z1629 u16 16) u64 64),(R (R Z1629 u16 16) u64 64)⟩,⟨(R u108 Z2473 108),(R Z6628 u64 64),(R u108 Z2473 108),(R u108 Z2473 108)⟩,⟨Z3536,Z7533,Z3536,Z3536⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3842,(R u65 Z127 65),(R u65 Z127 65)⟩,⟨(R u88 (R u86 Z1124 86) 88),Z4757,(R u88 (R u86 Z1124 86) 88),(R u88 (R u86 Z1124 86) 88)⟩,⟨(R u45 (R u39 Z1873 39) 45),Z5778,(R u45 (R u39 Z1873 39) 45),(R u45 (R u39 Z1873 39) 45)⟩,⟨(R u62 (R u56 Z2745 56) 62),(R (R Z6935 u16 16) u80 80),(R u62 (R u56 Z2745 56) 62),(R u62 (R u56 Z2745 56) 62)⟩⟩,⟨⟨(R u39 (R u15 Z320 15) 39),Z4030,(R u39 (R u15 Z320 15) 39),(R u39 (R u15 Z320 15) 39)⟩,⟨Z1355,Z4946,Z1355,Z1355⟩,⟨Z2071,Z6152,Z2071,Z2071⟩,⟨(R u124 Z3028 124),Z7259,(R u124 Z3028 124),(R u124 Z3028 124)⟩⟩,⟨⟨(R u15 Z519 15),Z4187,(R u15 Z519 15),(R u15 Z519 15)⟩,⟨(R u93 Z1484 93),Z5143,(R u93 Z1484 93),(R u93 Z1484 93)⟩,⟨(R u124 (R u108 Z2287 108) 124),Z6408,(R u124 (R u108 Z2287 108) 124),(R u124 (R u108 Z2287 108) 124)⟩,⟨Z3333,(R (R (R Z7443 u16 16) u64 64) u80 80),Z3333,Z3333⟩⟩,⟨⟨Z907,Z4513,Z907,Z907⟩,⟨(R u113 (R u65 Z1701 65) 113),Z5545,(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u113 Z2514 113),(R (R Z6733 u16 16) u80 80),(R u113 Z2514 113),(R u113 Z2514 113)⟩,⟨Z3614,Z7688,Z3614,Z3614⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3620,Z7702,(R u1 Z5 1)⟩,⟨(R u86 Z927 86),Z4527,(R u86 Z927 86),(R u86 Z927 86)⟩,⟨Z1729,Z5554,Z1729,Z1729⟩,⟨(R u113 Z2519 113),Z6758,(R u113 Z2519 113),(R u113 Z2519 113)⟩⟩,⟨⟨Z141,Z3849,Z141,Z141⟩,⟨(R u88 (R u86 Z1134 86) 88),Z4767,(R u88 (R u86 Z1134 86) 88),(R u88 (R u86 Z1134 86) 88)⟩,⟨Z1931,Z5810,Z1931,Z1931⟩,⟨Z2787,(R (R Z6941 u16 16) u80 80),Z2787,Z2787⟩⟩,⟨⟨(R (R Z351 u79 79) u103 103),Z4048,(R (R Z351 u79 79) u103 103),(R (R Z351 u79 79) u103 103)⟩,⟨Z1360,Z4968,Z1360,Z1360⟩,⟨(R (R Z2081 u103 103) u120 120),Z6180,(R (R Z2081 u103 103) u120 120),(R (R Z2081 u103 103) u120 120)⟩,⟨(R u124 Z3034 124),(R Z7286 u64 64),(R u124 Z3034 124),(R u124 Z3034 124)⟩⟩,⟨⟨(R u15 Z530 15),Z4275,(R u15 Z530 15),(R u15 Z530 15)⟩,⟨(R u93 Z1489 93),Z5152,(R u93 Z1489 93),(R u93 Z1489 93)⟩,⟨(R u109 Z2313 109),Z6428,(R u109 Z2313 109),(R u109 Z2313 109)⟩,⟨Z3352,(R (R Z7449 u16 16) u80 80),Z3352,Z3352⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3680,Z7743,(R u65 Z28 65)⟩,⟨Z982,Z4567,Z982,Z982⟩,⟨(R u39 Z1782 39),Z5612,(R u39 Z1782 39),(R u39 Z1782 39)⟩,⟨(R u113 Z2553 113),(R (R Z6788 u16 16) u80 80),(R u113 Z2553 113),(R u113 Z2553 113)⟩⟩,⟨⟨Z187,Z3879,Z187,Z187⟩,⟨(R u88 Z1180 88),Z4829,(R u88 Z1180 88),(R u88 Z1180 88)⟩,⟨Z1961,Z5988,Z1961,Z1961⟩,⟨(R (R Z2837 u103 103) u120 120),(R (R Z7073 u16 16) u80 80),(R (R Z2837 u103 103) u120 120),(R (R Z2837 u103 103) u120 120)⟩⟩,⟨⟨(R u88 Z389 88),Z4080,(R u88 Z389 88),(R u88 Z389 88)⟩,⟨Z1407,Z4996,Z1407,Z1407⟩,⟨(R Z2157 u44 44),Z6260,(R Z2157 u44 44),(R Z2157 u44 44)⟩,⟨(R u124 (R u108 Z3090 108) 124),Z7311,(R u124 (R u108 Z3090 108) 124),(R u124 (R u108 Z3090 108) 124)⟩⟩,⟨⟨Z579,Z4396,Z579,Z579⟩,⟨(R u62 (R u29 Z1510 29) 62),Z5345,(R u62 (R u29 Z1510 29) 62),(R u62 (R u29 Z1510 29) 62)⟩,⟨(R u45 Z2331 45),Z6520,(R u45 Z2331 45),(R u45 Z2331 45)⟩,⟨Z3430,(R (R (R Z7467 u16 16) u64 64) u80 80),Z3430,Z3430⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3738,(R Z7807 u64 64),(R u1 Z45 1)⟩,⟨Z1009,Z4654,Z1009,Z1009⟩,⟨Z1828,Z5667,Z1828,Z1828⟩,⟨(R u113 Z2602 113),Z6830,(R u113 Z2602 113),(R u113 Z2602 113)⟩⟩,⟨⟨Z249,Z3978,Z249,Z249⟩,⟨(R u88 (R u86 Z1241 86) 88),Z4858,(R u88 (R u86 Z1241 86) 88),(R u88 (R u86 Z1241 86) 88)⟩,⟨(R u39 Z1990 39),Z6040,(R u39 Z1990 39),(R u39 Z1990 39)⟩,⟨(R Z2916 u61 61),(R Z7106 u64 64),(R Z2916 u61 61),(R Z2916 u61 61)⟩⟩,⟨⟨Z460,Z4126,Z460,Z460⟩,⟨Z1430,Z5042,Z1430,Z1430⟩,⟨(R (R Z2210 u44 44) u47 47),(R (R Z6316 u16 16) u80 80),(R (R Z2210 u44 44) u47 47),(R (R Z2210 u44 44) u47 47)⟩,⟨(R (R (R Z3232 u47 47) u61 61) u64 64),(R (R Z7398 u16 16) u80 80),(R (R (R Z3232 u47 47) u61 61) u64 64),(R (R (R Z3232 u47 47) u61 61) u64 64)⟩⟩,⟨⟨(R u109 (R u93 Z663 93) 109),Z4436,(R u109 (R u93 Z663 93) 109),(R u109 (R u93 Z663 93) 109)⟩,⟨(R u29 Z1568 29),Z5385,(R u29 Z1568 29),(R u29 Z1568 29)⟩,⟨(R u109 Z2411 109),Z6584,(R u109 Z2411 109),(R u109 Z2411 109)⟩,⟨Z3489,Z7492,Z3489,Z3489⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3794,(R u1 Z100 1),(R u1 Z100 1)⟩,⟨Z1039,Z4738,Z1039,Z1039⟩,⟨(R u108 Z1855 108),Z5732,(R u108 Z1855 108),(R u108 Z1855 108)⟩,⟨(R u124 Z2674 124),(R Z6862 u64 64),(R u124 Z2674 124),(R u124 Z2674 124)⟩⟩,⟨⟨(R u86 Z293 86),Z4013,(R u86 Z293 86),(R u86 Z293 86)⟩,⟨Z1327,Z4908,Z1327,Z1327⟩,⟨(R u56 (R u39 Z2040 39) 56),Z6104,(R u56 (R u39 Z2040 39) 56),(R u56 (R u39 Z2040 39) 56)⟩,⟨Z2999,(R (R Z7196 u16 16) u80 80),Z2999,Z2999⟩⟩,⟨⟨Z501,Z4156,Z501,Z501⟩,⟨(R u124 Z1455 124),Z5110,(R u124 Z1455 124),(R u124 Z1455 124)⟩,⟨(R u108 Z2275 108),Z6352,(R u108 Z2275 108),(R u108 Z2275 108)⟩,⟨(R (R Z3314 u120 120) u126 126),(R (R Z7419 u16 16) u80 80),(R (R Z3314 u120 120) u126 126),(R (R Z3314 u120 120) u126 126)⟩⟩,⟨⟨Z830,Z4478,Z830,Z830⟩,⟨(R u88 Z1641 88),Z5526,(R u88 Z1641 88),(R u88 Z1641 88)⟩,⟨(R u49 Z2497 49),Z6668,(R u49 Z2497 49),(R u49 Z2497 49)⟩,⟨Z3564,Z7553,Z3564,Z3564⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3637,Z7708,(R u1 Z15 1)⟩,⟨Z942,Z4532,Z942,Z942⟩,⟨Z1737,Z5576,Z1737,Z1737⟩,⟨(R u49 Z2524 49),Z6769,(R u49 Z2524 49),(R u49 Z2524 49)⟩⟩,⟨⟨Z158,Z3855,Z158,Z158⟩,⟨(R u86 Z1140 86),Z4790,(R u86 Z1140 86),(R u86 Z1140 86)⟩,⟨Z1940,Z5956,Z1940,Z1940⟩,⟨(R u56 Z2794 56),Z6950,(R u56 Z2794 56),(R u56 Z2794 56)⟩⟩,⟨⟨Z357,Z4058,Z357,Z357⟩,⟨Z1370,Z4974,Z1370,Z1370⟩,⟨(R u45 Z2095 45),Z6204,(R u45 Z2095 45),(R u45 Z2095 45)⟩,⟨Z3042,(R (R Z7297 u16 16) u80 80),Z3042,Z3042⟩⟩,⟨⟨Z546,Z4288,Z546,Z546⟩,⟨(R u93 Z1493 93),Z5177,(R u93 Z1493 93),(R u93 Z1493 93)⟩,⟨(R u109 Z2317 109),Z6440,(R u109 Z2317 109),(R u109 Z2317 109)⟩,⟨Z3372,(R (R Z7453 u16 16) u80 80),Z3372,Z3372⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3688,(R Z7762 u64 64),(R u65 Z32 65)⟩,⟨Z986,Z4587,Z986,Z986⟩,⟨Z1811,Z5633,Z1811,Z1811⟩,⟨(R u113 Z2557 113),(R (R (R Z6792 u16 16) u64 64) u80 80),(R u113 Z2557 113),(R u113 Z2557 113)⟩⟩,⟨⟨Z191,Z3883,Z191,Z191⟩,⟨Z1186,Z4837,Z1186,Z1186⟩,⟨Z1968,Z5998,Z1968,Z1968⟩,⟨(R u56 Z2843 56),(R (R Z7078 u16 16) u80 80),(R u56 Z2843 56),(R u56 Z2843 56)⟩⟩,⟨⟨(R u88 Z398 88),Z4087,(R u88 Z398 88),(R u88 Z398 88)⟩,⟨Z1411,Z5003,Z1411,Z1411⟩,⟨(R u108 Z2164 108),Z6284,(R u108 Z2164 108),(R u108 Z2164 108)⟩,⟨(R u124 Z3096 124),Z7343,(R u124 Z3096 124),(R u124 Z3096 124)⟩⟩,⟨⟨(R (R Z590 u16 16) u44 44),Z4404,(R (R Z590 u16 16) u44 44),(R (R Z590 u16 16) u44 44)⟩,⟨(R u93 (R u86 Z1531 86) 93),Z5356,(R u93 (R u86 Z1531 86) 93),(R u93 (R u86 Z1531 86) 93)⟩,⟨(R u62 (R u45 Z2335 45) 62),Z6536,(R u62 (R u45 Z2335 45) 62),(R u62 (R u45 Z2335 45) 62)⟩,⟨Z3452,(R (R Z7477 u16 16) u80 80),Z3452,Z3452⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3759,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R u88 Z1020 88),Z4671,(R u88 Z1020 88),(R u88 Z1020 88)⟩,⟨Z1837,Z5693,Z1837,Z1837⟩,⟨(R u113 Z2612 113),Z6836,(R u113 Z2612 113),(R u113 Z2612 113)⟩⟩,⟨⟨Z275,Z3995,Z275,Z275⟩,⟨(R u29 Z1255 29),Z4867,(R u29 Z1255 29),(R u29 Z1255 29)⟩,⟨(R (R u39 Z1999 39) u47 47),Z6060,(R (R u39 Z1999 39) u47 47),(R (R u39 Z1999 39) u47 47)⟩,⟨Z2942,(R Z7151 u64 64),Z2942,Z2942⟩⟩,⟨⟨Z471,Z4136,Z471,Z471⟩,⟨(R Z1438 u60 60),Z5075,(R Z1438 u60 60),(R Z1438 u60 60)⟩,⟨(R u108 Z2219 108),(R (R Z6328 u16 16) u80 80),(R u108 Z2219 108),(R u108 Z2219 108)⟩,⟨Z3244,(R (R Z7403 u16 16) u80 80),Z3244,Z3244⟩⟩,⟨⟨(R (R Z695 u13 13) u16 16),Z4447,(R (R Z695 u13 13) u16 16),(R (R Z695 u13 13) u16 16)⟩,⟨(R u93 Z1583 93),Z5411,(R u93 Z1583 93),(R u93 Z1583 93)⟩,⟨(R (R (R Z2457 u16 16) u44 44) u47 47),(R Z6600 u64 64),(R (R (R Z2457 u16 16) u44 44) u47 47),(R (R (R Z2457 u16 16) u44 44) u47 47)⟩,⟨Z3498,(R Z7500 u64 64),Z3498,Z3498⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3823,(R u1 Z104 1),(R u1 Z104 1)⟩,⟨(R Z1065 u22 22),Z4742,(R Z1065 u22 22),(R Z1065 u22 22)⟩,⟨Z1860,Z5742,Z1860,Z1860⟩,⟨(R u113 Z2708 113),(R Z6877 u64 64),(R u113 Z2708 113),(R u113 Z2708 113)⟩⟩,⟨⟨(R u15 Z308 15),Z4022,(R u15 Z308 15),(R u15 Z308 15)⟩,⟨Z1336,Z4916,Z1336,Z1336⟩,⟨Z2045,Z6120,Z2045,Z2045⟩,⟨Z3017,(R (R Z7200 u16 16) u80 80),Z3017,Z3017⟩⟩,⟨⟨Z507,Z4166,Z507,Z507⟩,⟨Z1460,Z5122,Z1460,Z1460⟩,⟨(R u108 Z2279 108),Z6368,(R u108 Z2279 108),(R u108 Z2279 108)⟩,⟨Z3320,(R (R Z7435 u16 16) u80 80),Z3320,Z3320⟩⟩,⟨⟨(R u49 (R u1 Z850 1) 49),Z4490,(R u49 (R u1 Z850 1) 49),(R u49 (R u1 Z850 1) 49)⟩,⟨(R Z1655 u80 80),Z5533,(R Z1655 u80 80),(R Z1655 u80 80)⟩,⟨(R u113 Z2507 113),(R Z6688 u64 64),(R u113 Z2507 113),(R u113 Z2507 113)⟩,⟨Z3582,Z7585,Z3582,Z3582⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3649,Z7720,(R u65 Z20 65)⟩,⟨Z958,Z4536,Z958,Z958⟩,⟨Z1757,Z5592,Z1757,Z1757⟩,⟨(R u49 Z2528 49),(R Z6778 u64 64),(R u49 Z2528 49),(R u49 Z2528 49)⟩⟩,⟨⟨Z162,Z3866,Z162,Z162⟩,⟨Z1167,Z4814,Z1167,Z1167⟩,⟨Z1947,Z5968,Z1947,Z1947⟩,⟨(R u39 Z2801 39),Z7039,(R u39 Z2801 39),(R u39 Z2801 39)⟩⟩,⟨⟨(R Z376 u24 24),Z4071,(R Z376 u24 24),(R Z376 u24 24)⟩,⟨Z1388,Z4981,Z1388,Z1388⟩,⟨(R u109 Z2122 109),Z6224,(R u109 Z2122 109),(R u109 Z2122 109)⟩,⟨(R u124 Z3079 124),(R (R Z7302 u16 16) u80 80),(R u124 Z3079 124),(R u124 Z3079 124)⟩⟩,⟨⟨(R Z561 u79 79),Z4310,(R Z561 u79 79),(R Z561 u79 79)⟩,⟨(R u93 Z1498 93),Z5327,(R u93 Z1498 93),(R u93 Z1498 93)⟩,⟨(R u109 Z2322 109),Z6498,(R u109 Z2322 109),(R u109 Z2322 109)⟩,⟨Z3393,(R (R Z7458 u16 16) u80 80),Z3393,Z3393⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3710,(R Z7775 u64 64),(R u1 Z37 1)⟩,⟨Z992,Z4596,Z992,Z992⟩,⟨Z1815,Z5646,Z1815,Z1815⟩,⟨(R u49 Z2577 49),Z6801,(R u49 Z2577 49),(R u49 Z2577 49)⟩⟩,⟨⟨(R u1 Z195 1),Z3902,(R u1 Z195 1),(R u1 Z195 1)⟩,⟨(R u88 (R u86 Z1228 86) 88),Z4843,(R u88 (R u86 Z1228 86) 88),(R u88 (R u86 Z1228 86) 88)⟩,⟨Z1973,Z6012,Z1973,Z1973⟩,⟨(R u56 (R Z2863 u24 24) 56),Z7084,(R u56 (R Z2863 u24 24) 56),(R u56 (R Z2863 u24 24) 56)⟩⟩,⟨⟨(R u1 Z421 1),Z4096,(R u1 Z421 1),(R u1 Z421 1)⟩,⟨Z1415,Z5011,Z1415,Z1415⟩,⟨(R u108 Z2176 108),(R (R Z6296 u16 16) u80 80),(R u108 Z2176 108),(R u108 Z2176 108)⟩,⟨(R u109 (R u93 Z3147 93) 109),Z7356,(R u109 (R u93 Z3147 93) 109),(R u109 (R u93 Z3147 93) 109)⟩⟩,⟨⟨(R u108 Z600 108),Z4425,(R u108 Z600 108),(R u108 Z600 108)⟩,⟨(R u29 Z1554 29),Z5366,(R u29 Z1554 29),(R u29 Z1554 29)⟩,⟨(R u62 (R u45 Z2339 45) 62),Z6552,(R u62 (R u45 Z2339 45) 62),(R u62 (R u45 Z2339 45) 62)⟩,⟨Z3458,(R (R Z7481 u16 16) u80 80),Z3458,Z3458⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3763,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z1025,Z4690,Z1025,Z1025⟩,⟨Z1845,Z5710,Z1845,Z1845⟩,⟨(R u113 Z2616 113),(R Z6847 u64 64),(R u113 Z2616 113),(R u113 Z2616 113)⟩⟩,⟨⟨(R u86 Z283 86),Z4002,(R u86 Z283 86),(R u86 Z283 86)⟩,⟨(R u93 Z1292 93),Z4883,(R u93 Z1292 93),(R u93 Z1292 93)⟩,⟨(R u39 Z2032 39),Z6072,(R u39 Z2032 39),(R u39 Z2032 39)⟩,⟨(R u62 Z2963 62),(R (R Z7173 u16 16) u80 80),(R u62 Z2963 62),(R u62 Z2963 62)⟩⟩,⟨⟨Z478,Z4144,Z478,Z478⟩,⟨(R u124 Z1443 124),Z5079,(R u124 Z1443 124),(R u124 Z1443 124)⟩,⟨(R u108 Z2224 108),(R (R Z6336 u16 16) u80 80),(R u108 Z2224 108),(R u108 Z2224 108)⟩,⟨Z3259,(R (R Z7409 u16 16) u80 80),Z3259,Z3259⟩⟩,⟨⟨(R Z719 u80 80),Z4452,(R Z719 u80 80),(R Z719 u80 80)⟩,⟨Z1606,Z5512,Z1606,Z1606⟩,⟨(R u108 Z2466 108),Z6616,(R u108 Z2466 108),(R u108 Z2466 108)⟩,⟨Z3506,Z7520,Z3506,Z3506⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3830,(R u65 Z118 65),(R u65 Z118 65)⟩,⟨(R u93 Z1082 93),Z4750,(R u93 Z1082 93),(R u93 Z1082 93)⟩,⟨(R u108 Z1864 108),Z5769,(R u108 Z1864 108),(R u108 Z1864 108)⟩,⟨Z2734,Z6921,Z2734,Z2734⟩⟩,⟨⟨(R u39 (R u15 Z315 15) 39),Z4026,(R u39 (R u15 Z315 15) 39),(R u39 (R u15 Z315 15) 39)⟩,⟨Z1348,Z4940,Z1348,Z1348⟩,⟨(R u56 Z2050 56),Z6140,(R u56 Z2050 56),(R u56 Z2050 56)⟩,⟨(R Z3023 u60 60),Z7242,(R Z3023 u60 60),(R Z3023 u60 60)⟩⟩,⟨⟨Z511,Z4171,Z511,Z511⟩,⟨(R u29 Z1474 29),Z5139,(R u29 Z1474 29),(R u29 Z1474 29)⟩,⟨(R u124 (R u108 Z2284 108) 124),Z6392,(R u124 (R u108 Z2284 108) 124),(R u124 (R u108 Z2284 108) 124)⟩,⟨Z3327,(R (R Z7440 u16 16) u80 80),Z3327,Z3327⟩⟩,⟨⟨(R u113 (R u65 Z876 65) 113),Z4496,(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨(R u49 (R u1 Z1678 1) 49),Z5541,(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u113 Z2511 113),Z6704,(R u113 Z2511 113),(R u113 Z2511 113)⟩,⟨Z3591,Z7618,Z3591,Z3591⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3672,Z7735,(R u65 Z24 65)⟩,⟨Z967,Z4562,Z967,Z967⟩,⟨Z1762,Z5602,Z1762,Z1762⟩,⟨(R u49 Z2532 49),(R (R Z6783 u16 16) u80 80),(R u49 Z2532 49),(R u49 Z2532 49)⟩⟩,⟨⟨Z167,Z3875,Z167,Z167⟩,⟨(R Z1173 u24 24),Z4820,(R Z1173 u24 24),(R Z1173 u24 24)⟩,⟨Z1953,Z5976,Z1953,Z1953⟩,⟨Z2831,(R (R Z7068 u16 16) u80 80),Z2831,Z2831⟩⟩,⟨⟨Z380,Z4076,Z380,Z380⟩,⟨Z1395,Z4990,Z1395,Z1395⟩,⟨Z2145,(R (R Z6236 u16 16) u80 80),Z2145,Z2145⟩,⟨(R u124 (R u108 Z3084 108) 124),(R (R (R Z7306 u16 16) u64 64) u80 80),(R u124 (R u108 Z3084 108) 124),(R u124 (R u108 Z3084 108) 124)⟩⟩,⟨⟨Z565,Z4377,Z565,Z565⟩,⟨(R u29 Z1503 29),Z5335,(R u29 Z1503 29),(R u29 Z1503 29)⟩,⟨(R u109 Z2326 109),Z6510,(R u109 Z2326 109),(R u109 Z2326 109)⟩,⟨Z3417,(R (R Z7463 u16 16) u80 80),Z3417,Z3417⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3724,(R Z7790 u64 64),(R u1 Z41 1)⟩,⟨Z999,Z4603,Z999,Z999⟩,⟨Z1821,Z5657,Z1821,Z1821⟩,⟨(R u49 Z2588 49),Z6812,(R u49 Z2588 49),(R u49 Z2588 49)⟩⟩,⟨⟨(R u65 Z232 65),Z3946,(R u65 Z232 65),(R u65 Z232 65)⟩,⟨(R u88 Z1233 88),Z4850,(R u88 Z1233 88),(R u88 Z1233 88)⟩,⟨(R u39 Z1983 39),Z6024,(R u39 Z1983 39),(R u39 Z1983 39)⟩,⟨(R u49 Z2895 49),Z7090,(R u49 Z2895 49),(R u49 Z2895 49)⟩⟩,⟨⟨(R u65 Z446 65),Z4104,(R u65 Z446 65),(R u65 Z446 65)⟩,⟨Z1421,Z5020,Z1421,Z1421⟩,⟨Z2189,(R (R Z6308 u16 16) u80 80),Z2189,Z2189⟩,⟨(R (R u62 (R Z3180 u61 61) 62) u64 64),Z7372,(R (R u62 (R Z3180 u61 61) 62) u64 64),(R (R u62 (R Z3180 u61 61) 62) u64 64)⟩⟩,⟨⟨(R u108 Z607 108),Z4430,(R u108 Z607 108),(R u108 Z607 108)⟩,⟨(R u29 Z1564 29),Z5375,(R u29 Z1564 29),(R u29 Z1564 29)⟩,⟨(R u109 Z2360 109),(R Z6568 u64 64),(R u109 Z2360 109),(R u109 Z2360 109)⟩,⟨Z3464,(R (R Z7486 u16 16) u80 80),Z3464,Z3464⟩⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3771,(R u1 Z90 1),(R u1 Z90 1)⟩,⟨Z1030,Z4708,Z1030,Z1030⟩,⟨Z1851,Z5718,Z1851,Z1851⟩,⟨(R u56 Z2635 56),(R Z6855 u64 64),(R u56 Z2635 56),(R u56 Z2635 56)⟩⟩,⟨⟨(R u86 Z289 86),Z4008,(R u86 Z289 86),(R u86 Z289 86)⟩,⟨Z1317,Z4893,Z1317,Z1317⟩,⟨(R u56 (R u39 Z2036 39) 56),Z6092,(R u56 (R u39 Z2036 39) 56),(R u56 (R u39 Z2036 39) 56)⟩,⟨(R u124 Z2976 124),(R (R Z7191 u16 16) u80 80),(R u124 Z2976 124),(R u124 Z2976 124)⟩⟩,⟨⟨Z495,Z4151,Z495,Z495⟩,⟨(R u124 Z1449 124),Z5102,(R u124 Z1449 124),(R u124 Z1449 124)⟩,⟨(R u108 Z2269 108),(R (R Z6344 u16 16) u80 80),(R u108 Z2269 108),(R u108 Z2269 108)⟩,⟨(R u124 Z3296 124),(R (R Z7414 u16 16) u80 80),(R u124 Z3296 124),(R u124 Z3296 124)⟩⟩,⟨⟨(R (R (R u15 (R Z746 u13 13) 15) u16 16) u47 47),Z4470,(R (R (R u15 (R Z746 u13 13) 15) u16 16) u47 47),(R (R (R u15 (R Z746 u13 13) 15) u16 16) u47 47)⟩,⟨(R (R (R Z1630 u16 16) u24 24) u64 64),Z5520,(R (R (R Z1630 u16 16) u24 24) u64 64),(R (R (R Z1630 u16 16) u24 24) u64 64)⟩,⟨(R u108 Z2478 108),Z6656,(R u108 Z2478 108),(R u108 Z2478 108)⟩,⟨Z3538,Z7534,Z3538,Z3538⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3843,(R u65 Z128 65),(R u65 Z128 65)⟩,⟨(R u88 (R u86 Z1125 86) 88),Z4759,(R u88 (R u86 Z1125 86) 88),(R u88 (R u86 Z1125 86) 88)⟩,⟨(R u109 Z1905 109),Z5782,(R u109 Z1905 109),(R u109 Z1905 109)⟩,⟨(R u62 (R u56 Z2748 56) 62),(R (R Z6936 u16 16) u80 80),(R u62 (R u56 Z2748 56) 62),(R u62 (R u56 Z2748 56) 62)⟩⟩,⟨⟨(R Z347 u79 79),Z4031,(R Z347 u79 79),(R Z347 u79 79)⟩,⟨Z1356,Z4947,Z1356,Z1356⟩,⟨Z2074,Z6156,Z2074,Z2074⟩,⟨(R u124 Z3029 124),Z7266,(R u124 Z3029 124),(R u124 Z3029 124)⟩⟩,⟨⟨Z522,Z4188,Z522,Z522⟩,⟨(R u93 Z1485 93),Z5147,(R u93 Z1485 93),(R u93 Z1485 93)⟩,⟨(R u124 (R u108 Z2288 108) 124),Z6412,(R u124 (R u108 Z2288 108) 124),(R u124 (R u108 Z2288 108) 124)⟩,⟨Z3335,(R (R Z7444 u16 16) u80 80),Z3335,Z3335⟩⟩,⟨⟨(R Z908 u22 22),Z4516,(R Z908 u22 22),(R Z908 u22 22)⟩,⟨(R u113 (R u65 Z1704 65) 113),Z5546,(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u113 Z2515 113),(R Z6747 u64 64),(R u113 Z2515 113),(R u113 Z2515 113)⟩,⟨Z3615,Z7689,Z3615,Z3615⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z3632,(R Z7704 u64 64),(R u1 Z8 1)⟩,⟨Z933,Z4528,Z933,Z933⟩,⟨Z1730,Z5558,Z1730,Z1730⟩,⟨(R u113 Z2521 113),(R Z6763 u64 64),(R u113 Z2521 113),(R u113 Z2521 113)⟩⟩,⟨⟨Z147,Z3850,Z147,Z147⟩,⟨(R u88 (R u86 Z1135 86) 88),Z4785,(R u88 (R u86 Z1135 86) 88),(R u88 (R u86 Z1135 86) 88)⟩,⟨Z1934,Z5842,Z1934,Z1934⟩,⟨(R u56 Z2789 56),(R (R Z6942 u16 16) u80 80),(R u56 Z2789 56),(R u56 Z2789 56)⟩⟩,⟨⟨(R (R Z352 u79 79) u103 103),Z4050,(R (R Z352 u79 79) u103 103),(R (R Z352 u79 79) u103 103)⟩,⟨Z1362,Z4969,Z1362,Z1362⟩,⟨(R Z2082 u120 120),Z6184,(R Z2082 u120 120),(R Z2082 u120 120)⟩,⟨(R u124 Z3035 124),(R Z7291 u64 64),(R u124 Z3035 124),(R u124 Z3035 124)⟩⟩,⟨⟨(R u15 Z531 15),Z4277,(R u15 Z531 15),(R u15 Z531 15)⟩,⟨(R u93 Z1490 93),Z5156,(R u93 Z1490 93),(R u93 Z1490 93)⟩,⟨(R u109 Z2314 109),Z6432,(R u109 Z2314 109),(R u109 Z2314 109)⟩,⟨Z3353,(R (R Z7450 u16 16) u80 80),Z3353,Z3353⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3682,(R Z7747 u64 64),(R u65 Z29 65)⟩,⟨Z983,Z4568,Z983,Z983⟩,⟨(R u39 Z1783 39),Z5616,(R u39 Z1783 39),(R u39 Z1783 39)⟩,⟨(R u113 Z2554 113),(R (R Z6789 u16 16) u80 80),(R u113 Z2554 113),(R u113 Z2554 113)⟩⟩,⟨⟨Z188,Z3880,Z188,Z188⟩,⟨(R u88 Z1181 88),Z4831,(R u88 Z1181 88),(R u88 Z1181 88)⟩,⟨Z1962,Z5992,Z1962,Z1962⟩,⟨(R (R Z2838 u103 103) u120 120),(R (R Z7074 u16 16) u80 80),(R (R Z2838 u103 103) u120 120),(R (R Z2838 u103 103) u120 120)⟩⟩,⟨⟨(R u88 Z391 88),Z4082,(R u88 Z391 88),(R u88 Z391 88)⟩,⟨Z1408,Z4997,Z1408,Z1408⟩,⟨(R Z2158 u44 44),Z6272,(R Z2158 u44 44),(R Z2158 u44 44)⟩,⟨(R u124 (R u108 Z3092 108) 124),Z7314,(R u124 (R u108 Z3092 108) 124),(R u124 (R u108 Z3092 108) 124)⟩⟩,⟨⟨(R Z586 u16 16),Z4398,(R Z586 u16 16),(R Z586 u16 16)⟩,⟨(R u93 Z1527 93),Z5347,(R u93 Z1527 93),(R u93 Z1527 93)⟩,⟨(R u62 (R u45 Z2332 45) 62),Z6524,(R u62 (R u45 Z2332 45) 62),(R u62 (R u45 Z2332 45) 62)⟩,⟨Z3433,(R (R Z7474 u16 16) u80 80),Z3433,Z3433⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3741,Z7833,(R u65 Z62 65)⟩,⟨(R u88 Z1016 88),Z4655,(R u88 Z1016 88),(R u88 Z1016 88)⟩,⟨Z1830,Z5671,Z1830,Z1830⟩,⟨(R u113 Z2603 113),Z6831,(R u113 Z2603 113),(R u113 Z2603 113)⟩⟩,⟨⟨Z258,Z3979,Z258,Z258⟩,⟨(R u88 Z1244 88),Z4859,(R u88 Z1244 88),(R u88 Z1244 88)⟩,⟨(R u39 Z1993 39),(R (R Z6042 u16 16) u80 80),(R u39 Z1993 39),(R u39 Z1993 39)⟩,⟨(R u113 Z2927 113),(R Z7127 u64 64),(R u113 Z2927 113),(R u113 Z2927 113)⟩⟩,⟨⟨Z465,Z4128,Z465,Z465⟩,⟨(R Z1435 u60 60),Z5046,(R Z1435 u60 60),(R Z1435 u60 60)⟩,⟨(R (R Z2211 u44 44) u47 47),(R (R Z6318 u16 16) u80 80),(R (R Z2211 u44 44) u47 47),(R (R Z2211 u44 44) u47 47)⟩,⟨(R (R (R Z3234 u47 47) u61 61) u64 64),(R (R Z7400 u16 16) u80 80),(R (R (R Z3234 u47 47) u61 61) u64 64),(R (R (R Z3234 u47 47) u61 61) u64 64)⟩⟩,⟨⟨(R u109 (R u93 Z664 93) 109),Z4442,(R u109 (R u93 Z664 93) 109),(R u109 (R u93 Z664 93) 109)⟩,⟨(R u29 (R u15 Z1569 15) 29),Z5389,(R u29 (R u15 Z1569 15) 29),(R u29 (R u15 Z1569 15) 29)⟩,⟨(R u109 Z2420 109),Z6588,(R u109 Z2420 109),(R u109 Z2420 109)⟩,⟨Z3493,Z7495,Z3493,Z3493⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3797,(R u1 Z101 1),(R u1 Z101 1)⟩,⟨Z1042,Z4739,Z1042,Z1042⟩,⟨Z1856,Z5733,Z1856,Z1856⟩,⟨(R Z2677 u120 120),Z6869,(R Z2677 u120 120),(R Z2677 u120 120)⟩⟩,⟨⟨Z295,Z4014,Z295,Z295⟩,⟨Z1328,Z4910,Z1328,Z1328⟩,⟨Z2041,(R (R Z6110 u16 16) u80 80),Z2041,Z2041⟩,⟨Z3011,(R (R Z7197 u16 16) u80 80),Z3011,Z3011⟩⟩,⟨⟨Z502,Z4162,Z502,Z502⟩,⟨(R u124 Z1457 124),Z5114,(R u124 Z1457 124),(R u124 Z1457 124)⟩,⟨(R u124 (R u108 Z2276 108) 124),Z6358,(R u124 (R u108 Z2276 108) 124),(R u124 (R u108 Z2276 108) 124)⟩,⟨Z3317,(R (R Z7421 u16 16) u80 80),Z3317,Z3317⟩⟩,⟨⟨(R u49 (R u1 Z840 1) 49),Z4486,(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨(R u88 Z1643 88),Z5527,(R u88 Z1643 88),(R u88 Z1643 88)⟩,⟨(R u49 Z2502 49),(R Z6672 u64 64),(R u49 Z2502 49),(R u49 Z2502 49)⟩,⟨Z3566,Z7554,Z3566,Z3566⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3639,(R Z7711 u64 64),(R u1 Z16 1)⟩,⟨Z943,Z4533,Z943,Z943⟩,⟨Z1749,Z5580,Z1749,Z1749⟩,⟨(R u49 Z2525 49),Z6770,(R u49 Z2525 49),(R u49 Z2525 49)⟩⟩,⟨⟨Z159,Z3856,Z159,Z159⟩,⟨(R u86 Z1146 86),Z4793,(R u86 Z1146 86),(R u86 Z1146 86)⟩,⟨Z1943,Z5958,Z1943,Z1943⟩,⟨(R u56 (R u39 Z2795 39) 56),(R Z7000 u64 64),(R u56 (R u39 Z2795 39) 56),(R u56 (R u39 Z2795 39) 56)⟩⟩,⟨⟨Z360,Z4060,Z360,Z360⟩,⟨Z1380,Z4978,Z1380,Z1380⟩,⟨Z2107,Z6212,Z2107,Z2107⟩,⟨Z3043,(R (R Z7298 u16 16) u80 80),Z3043,Z3043⟩⟩,⟨⟨Z548,Z4294,Z548,Z548⟩,⟨(R u93 Z1494 93),Z5178,(R u93 Z1494 93),(R u93 Z1494 93)⟩,⟨(R u109 Z2319 109),Z6444,(R u109 Z2319 109),(R u109 Z2319 109)⟩,⟨Z3375,(R (R Z7455 u16 16) u80 80),Z3375,Z3375⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3706,Z7770,(R u65 Z34 65)⟩,⟨Z988,Z4588,Z988,Z988⟩,⟨(R Z1812 u103 103),Z5637,(R Z1812 u103 103),(R Z1812 u103 103)⟩,⟨(R u113 Z2558 113),Z6793,(R u113 Z2558 113),(R u113 Z2558 113)⟩⟩,⟨⟨Z192,Z3884,Z192,Z192⟩,⟨Z1187,Z4838,Z1187,Z1187⟩,⟨Z1969,Z6000,Z1969,Z1969⟩,⟨(R u56 Z2846 56),(R (R Z7080 u16 16) u80 80),(R u56 Z2846 56),(R u56 Z2846 56)⟩⟩,⟨⟨(R Z401 u80 80),Z4088,(R Z401 u80 80),(R Z401 u80 80)⟩,⟨Z1412,Z5005,Z1412,Z1412⟩,⟨(R u108 Z2166 108),Z6288,(R u108 Z2166 108),(R u108 Z2166 108)⟩,⟨(R u124 (R u108 Z3097 108) 124),Z7345,(R u124 (R u108 Z3097 108) 124),(R u124 (R u108 Z3097 108) 124)⟩⟩,⟨⟨Z593,Z4418,Z593,Z593⟩,⟨(R u93 Z1532 93),Z5357,(R u93 Z1532 93),(R u93 Z1532 93)⟩,⟨(R u45 Z2336 45),Z6538,(R u45 Z2336 45),(R u45 Z2336 45)⟩,⟨Z3454,(R (R (R Z7478 u16 16) u64 64) u80 80),Z3454,Z3454⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3760,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R u88 Z1021 88),Z4672,(R u88 Z1021 88),(R u88 Z1021 88)⟩,⟨(R Z1839 u44 44),Z5697,(R Z1839 u44 44),(R Z1839 u44 44)⟩,⟨(R u113 Z2613 113),(R Z6838 u64 64),(R u113 Z2613 113),(R u113 Z2613 113)⟩⟩,⟨⟨(R u86 Z276 86),Z3996,(R u86 Z276 86),(R u86 Z276 86)⟩,⟨(R u93 Z1281 93),Z4869,(R u93 Z1281 93),(R u93 Z1281 93)⟩,⟨(R (R u39 Z2001 39) u47 47),Z6062,(R (R u39 Z2001 39) u47 47),(R (R u39 Z2001 39) u47 47)⟩,⟨Z2946,Z7158,Z2946,Z2946⟩⟩,⟨⟨Z472,Z4138,Z472,Z472⟩,⟨Z1440,Z5076,Z1440,Z1440⟩,⟨(R u108 Z2220 108),(R (R Z6330 u16 16) u80 80),(R u108 Z2220 108),(R u108 Z2220 108)⟩,⟨Z3246,(R (R Z7405 u16 16) u80 80),Z3246,Z3246⟩⟩,⟨⟨(R Z696 u13 13),Z4449,(R Z696 u13 13),(R Z696 u13 13)⟩,⟨(R u93 Z1590 93),Z5509,(R u93 Z1590 93),(R u93 Z1590 93)⟩,⟨(R (R (R (R Z2458 u16 16) u44 44) u47 47) u64 64),Z6606,(R (R (R (R Z2458 u16 16) u44 44) u47 47) u64 64),(R (R (R (R Z2458 u16 16) u44 44) u47 47) u64 64)⟩,⟨Z3500,Z7512,Z3500,Z3500⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3826,(R u65 Z115 65),(R u65 Z115 65)⟩,⟨(R u93 (R u86 Z1070 86) 93),Z4744,(R u93 (R u86 Z1070 86) 93),(R u93 (R u86 Z1070 86) 93)⟩,⟨(R u108 Z1861 108),Z5746,(R u108 Z1861 108),(R u108 Z1861 108)⟩,⟨(R u113 Z2719 113),(R Z6880 u64 64),(R u113 Z2719 113),(R u113 Z2719 113)⟩⟩,⟨⟨(R u39 (R u15 Z309 15) 39),Z4023,(R u39 (R u15 Z309 15) 39),(R u39 (R u15 Z309 15) 39)⟩,⟨Z1341,Z4920,Z1341,Z1341⟩,⟨(R u56 Z2046 56),Z6126,(R u56 Z2046 56),(R u56 Z2046 56)⟩,⟨Z3018,(R (R (R Z7201 u16 16) u64 64) u80 80),Z3018,Z3018⟩⟩,⟨⟨Z508,Z4167,Z508,Z508⟩,⟨(R u29 Z1468 29),Z5126,(R u29 Z1468 29),(R u29 Z1468 29)⟩,⟨(R u124 (R u108 Z2280 108) 124),Z6378,(R u124 (R u108 Z2280 108) 124),(R u124 (R u108 Z2280 108) 124)⟩,⟨Z3323,(R (R Z7436 u16 16) u80 80),Z3323,Z3323⟩⟩,⟨⟨(R u113 (R u65 Z866 65) 113),Z4492,(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨Z1659,Z5535,Z1659,Z1659⟩,⟨(R u113 Z2508 113),Z6692,(R u113 Z2508 113),(R u113 Z2508 113)⟩,⟨Z3585,(R Z7587 u64 64),Z3585,Z3585⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3652,(R Z7722 u64 64),(R u65 Z21 65)⟩,⟨Z959,Z4550,Z959,Z959⟩,⟨Z1759,Z5593,Z1759,Z1759⟩,⟨(R u49 Z2529 49),(R (R Z6779 u16 16) u80 80),(R u49 Z2529 49),(R u49 Z2529 49)⟩⟩,⟨⟨Z164,Z3868,Z164,Z164⟩,⟨(R Z1169 u24 24),Z4815,(R Z1169 u24 24),(R Z1169 u24 24)⟩,⟨Z1948,(R (R Z5970 u16 16) u80 80),Z1948,Z1948⟩,⟨(R u39 Z2803 39),(R (R Z7053 u16 16) u80 80),(R u39 Z2803 39),(R u39 Z2803 39)⟩⟩,⟨⟨(R (R Z377 u16 16) u24 24),Z4072,(R (R Z377 u16 16) u24 24),(R (R Z377 u16 16) u24 24)⟩,⟨Z1391,Z4982,Z1391,Z1391⟩,⟨Z2133,Z6228,Z2133,Z2133⟩,⟨(R u124 Z3080 124),(R (R Z7303 u16 16) u80 80),(R u124 Z3080 124),(R u124 Z3080 124)⟩⟩,⟨⟨Z562,Z4369,Z562,Z562⟩,⟨(R u93 Z1499 93),Z5329,(R u93 Z1499 93),(R u93 Z1499 93)⟩,⟨(R u109 Z2323 109),Z6500,(R u109 Z2323 109),(R u109 Z2323 109)⟩,⟨Z3395,(R (R Z7459 u16 16) u80 80),Z3395,Z3395⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3716,Z7782,(R u1 Z38 1)⟩,⟨Z993,Z4599,Z993,Z993⟩,⟨(R Z1817 u103 103),Z5653,(R Z1817 u103 103),(R Z1817 u103 103)⟩,⟨(R u49 Z2578 49),(R Z6805 u64 64),(R u49 Z2578 49),(R u49 Z2578 49)⟩⟩,⟨⟨(R u1 Z200 1),Z3919,(R u1 Z200 1),(R u1 Z200 1)⟩,⟨(R u88 (R u86 Z1229 86) 88),Z4844,(R u88 (R u86 Z1229 86) 88),(R u88 (R u86 Z1229 86) 88)⟩,⟨Z1974,Z6014,Z1974,Z1974⟩,⟨(R (R u56 (R Z2864 u24 24) 56) u64 64),Z7085,(R (R u56 (R Z2864 u24 24) 56) u64 64),(R (R u56 (R Z2864 u24 24) 56) u64 64)⟩⟩,⟨⟨(R Z429 u13 13),Z4100,(R Z429 u13 13),(R Z429 u13 13)⟩,⟨Z1416,Z5014,Z1416,Z1416⟩,⟨(R u108 Z2177 108),(R (R Z6298 u16 16) u80 80),(R u108 Z2177 108),(R u108 Z2177 108)⟩,⟨(R u109 (R u93 Z3150 93) 109),(R Z7361 u64 64),(R u109 (R u93 Z3150 93) 109),(R u109 (R u93 Z3150 93) 109)⟩⟩,⟨⟨(R u108 Z601 108),Z4426,(R u108 Z601 108),(R u108 Z601 108)⟩,⟨(R u29 Z1555 29),Z5367,(R u29 Z1555 29),(R u29 Z1555 29)⟩,⟨(R u109 Z2356 109),Z6556,(R u109 Z2356 109),(R u109 Z2356 109)⟩,⟨Z3460,(R (R (R Z7482 u16 16) u64 64) u80 80),Z3460,Z3460⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3764,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R u88 Z1026 88),Z4691,(R u88 Z1026 88),(R u88 Z1026 88)⟩,⟨(R u108 Z1846 108),Z5711,(R u108 Z1846 108),(R u108 Z1846 108)⟩,⟨(R u113 Z2617 113),Z6848,(R u113 Z2617 113),(R u113 Z2617 113)⟩⟩,⟨⟨(R u86 Z285 86),Z4003,(R u86 Z285 86),(R u86 Z285 86)⟩,⟨(R u93 Z1293 93),Z4884,(R u93 Z1293 93),(R u93 Z1293 93)⟩,⟨(R u56 (R u39 Z2033 39) 56),Z6080,(R u56 (R u39 Z2033 39) 56),(R u56 (R u39 Z2033 39) 56)⟩,⟨(R u62 Z2964 62),(R Z7187 u64 64),(R u62 Z2964 62),(R u62 Z2964 62)⟩⟩,⟨⟨Z483,Z4146,Z483,Z483⟩,⟨Z1445,Z5081,Z1445,Z1445⟩,⟨(R u108 Z2225 108),(R (R Z6338 u16 16) u80 80),(R u108 Z2225 108),(R u108 Z2225 108)⟩,⟨Z3260,(R (R (R Z7410 u16 16) u64 64) u80 80),Z3260,Z3260⟩⟩,⟨⟨(R Z720 u80 80),Z4465,(R Z720 u80 80),(R Z720 u80 80)⟩,⟨(R (R Z1627 u16 16) u24 24),Z5514,(R (R Z1627 u16 16) u24 24),(R (R Z1627 u16 16) u24 24)⟩,⟨(R u108 Z2467 108),Z6620,(R u108 Z2467 108),(R u108 Z2467 108)⟩,⟨Z3517,(R Z7521 u64 64),Z3517,Z3517⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3831,(R u65 Z125 65),(R u65 Z125 65)⟩,⟨(R u93 Z1083 93),Z4754,(R u93 Z1083 93),(R u93 Z1083 93)⟩,⟨Z1867,Z5773,Z1867,Z1867⟩,⟨(R u62 (R u56 Z2736 56) 62),(R (R Z6932 u16 16) u80 80),(R u62 (R u56 Z2736 56) 62),(R u62 (R u56 Z2736 56) 62)⟩⟩,⟨⟨(R u15 Z317 15),Z4028,(R u15 Z317 15),(R u15 Z317 15)⟩,⟨Z1353,Z4941,Z1353,Z1353⟩,⟨Z2067,Z6146,Z2067,Z2067⟩,⟨(R Z3024 u60 60),(R Z7247 u64 64),(R Z3024 u60 60),(R Z3024 u60 60)⟩⟩,⟨⟨Z512,Z4172,Z512,Z512⟩,⟨(R u29 Z1477 29),Z5141,(R u29 Z1477 29),(R u29 Z1477 29)⟩,⟨(R u124 (R u108 Z2285 108) 124),(R Z6400 u64 64),(R u124 (R u108 Z2285 108) 124),(R u124 (R u108 Z2285 108) 124)⟩,⟨Z3328,(R (R Z7441 u16 16) u80 80),Z3328,Z3328⟩⟩,⟨⟨(R Z905 u22 22),Z4510,(R Z905 u22 22),(R Z905 u22 22)⟩,⟨(R u49 (R u1 Z1679 1) 49),Z5542,(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u113 Z2512 113),(R Z6712 u64 64),(R u113 Z2512 113),(R u113 Z2512 113)⟩,⟨Z3596,Z7620,Z3596,Z3596⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3674,Z7736,(R u65 Z25 65)⟩,⟨Z971,Z4563,Z971,Z971⟩,⟨Z1763,Z5603,Z1763,Z1763⟩,⟨(R u113 Z2549 113),(R (R Z6784 u16 16) u80 80),(R u113 Z2549 113),(R u113 Z2549 113)⟩⟩,⟨⟨Z172,Z3876,Z172,Z172⟩,⟨(R u88 Z1175 88),Z4821,(R u88 Z1175 88),(R u88 Z1175 88)⟩,⟨Z1954,Z5978,Z1954,Z1954⟩,⟨(R (R Z2834 u103 103) u120 120),(R (R Z7069 u16 16) u80 80),(R (R Z2834 u103 103) u120 120),(R (R Z2834 u103 103) u120 120)⟩⟩,⟨⟨(R u88 Z382 88),Z4077,(R u88 Z382 88),(R u88 Z382 88)⟩,⟨Z1400,Z4991,Z1400,Z1400⟩,⟨Z2146,Z6244,Z2146,Z2146⟩,⟨(R u124 (R u108 Z3086 108) 124),Z7307,(R u124 (R u108 Z3086 108) 124),(R u124 (R u108 Z3086 108) 124)⟩⟩,⟨⟨Z567,Z4378,Z567,Z567⟩,⟨(R u62 (R u29 Z1504 29) 62),Z5339,(R u62 (R u29 Z1504 29) 62),(R u62 (R u29 Z1504 29) 62)⟩,⟨(R u109 Z2328 109),Z6512,(R u109 Z2328 109),(R u109 Z2328 109)⟩,⟨Z3420,(R (R Z7464 u16 16) u80 80),Z3420,Z3420⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3733,Z7803,(R u1 Z42 1)⟩,⟨Z1003,Z4604,Z1003,Z1003⟩,⟨Z1822,Z5658,Z1822,Z1822⟩,⟨(R u49 Z2589 49),Z6813,(R u49 Z2589 49),(R u49 Z2589 49)⟩⟩,⟨⟨(R u65 Z233 65),Z3974,(R u65 Z233 65),(R u65 Z233 65)⟩,⟨(R u88 Z1235 88),Z4852,(R u88 Z1235 88),(R u88 Z1235 88)⟩,⟨(R u39 Z1984 39),(R Z6028 u64 64),(R u39 Z1984 39),(R u39 Z1984 39)⟩,⟨(R u49 Z2901 49),Z7091,(R u49 Z2901 49),(R u49 Z2901 49)⟩⟩,⟨⟨(R u65 Z447 65),Z4118,(R u65 Z447 65),(R u65 Z447 65)⟩,⟨Z1424,Z5024,Z1424,Z1424⟩,⟨Z2204,(R (R Z6310 u16 16) u80 80),Z2204,Z2204⟩,⟨(R (R u62 (R Z3181 u61 61) 62) u64 64),(R Z7376 u64 64),(R (R u62 (R Z3181 u61 61) 62) u64 64),(R (R u62 (R Z3181 u61 61) 62) u64 64)⟩⟩,⟨⟨(R u108 Z611 108),Z4431,(R u108 Z611 108),(R u108 Z611 108)⟩,⟨(R u29 (R u15 Z1565 15) 29),Z5377,(R u29 (R u15 Z1565 15) 29),(R u29 (R u15 Z1565 15) 29)⟩,⟨(R u109 Z2362 109),Z6572,(R u109 Z2362 109),(R u109 Z2362 109)⟩,⟨Z3465,(R (R (R Z7487 u16 16) u64 64) u80 80),Z3465,Z3465⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3773,(R u1 Z91 1),(R u1 Z91 1)⟩,⟨Z1031,Z4733,Z1031,Z1031⟩,⟨(R u108 Z1852 108),Z5719,(R u108 Z1852 108),(R u108 Z1852 108)⟩,⟨(R u56 Z2647 56),Z6857,(R u56 Z2647 56),(R u56 Z2647 56)⟩⟩,⟨⟨(R u86 Z290 86),Z4009,(R u86 Z290 86),(R u86 Z290 86)⟩,⟨Z1321,Z4897,Z1321,Z1321⟩,⟨(R u39 Z2037 39),Z6096,(R u39 Z2037 39),(R u39 Z2037 39)⟩,⟨(R u124 Z2987 124),(R (R Z7192 u16 16) u80 80),(R u124 Z2987 124),(R u124 Z2987 124)⟩⟩,⟨⟨Z497,Z4152,Z497,Z497⟩,⟨Z1451,Z5103,Z1451,Z1451⟩,⟨(R u124 (R u108 Z2271 108) 124),(R (R (R Z6346 u16 16) u64 64) u80 80),(R u124 (R u108 Z2271 108) 124),(R u124 (R u108 Z2271 108) 124)⟩,⟨(R u124 Z3297 124),(R (R Z7415 u16 16) u80 80),(R u124 Z3297 124),(R u124 Z3297 124)⟩⟩,⟨⟨(R (R (R u15 (R Z747 u13 13) 15) u16 16) u47 47),Z4472,(R (R (R u15 (R Z747 u13 13) 15) u16 16) u47 47),(R (R (R u15 (R Z747 u13 13) 15) u16 16) u47 47)⟩,⟨(R (R (R Z1631 u16 16) u24 24) u64 64),Z5521,(R (R (R Z1631 u16 16) u24 24) u64 64),(R (R (R Z1631 u16 16) u24 24) u64 64)⟩,⟨(R Z2485 u80 80),Z6658,(R Z2485 u80 80),(R Z2485 u80 80)⟩,⟨Z3540,Z7535,Z3540,Z3540⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3845,(R u65 Z129 65),(R u65 Z129 65)⟩,⟨(R u86 Z1127 86),Z4761,(R u86 Z1127 86),(R u86 Z1127 86)⟩,⟨(R u109 Z1906 109),Z5797,(R u109 Z1906 109),(R u109 Z1906 109)⟩,⟨(R u86 Z2770 86),(R (R Z6937 u16 16) u80 80),(R u86 Z2770 86),(R u86 Z2770 86)⟩⟩,⟨⟨(R (R Z348 u79 79) u103 103),Z4032,(R (R Z348 u79 79) u103 103),(R (R Z348 u79 79) u103 103)⟩,⟨Z1357,Z4951,Z1357,Z1357⟩,⟨(R Z2078 u103 103),Z6172,(R Z2078 u103 103),(R Z2078 u103 103)⟩,⟨(R u124 Z3030 124),Z7267,(R u124 Z3030 124),(R u124 Z3030 124)⟩⟩,⟨⟨(R u15 Z524 15),Z4258,(R u15 Z524 15),(R u15 Z524 15)⟩,⟨(R u93 Z1486 93),Z5148,(R u93 Z1486 93),(R u93 Z1486 93)⟩,⟨(R u108 Z2290 108),Z6416,(R u108 Z2290 108),(R u108 Z2290 108)⟩,⟨Z3337,(R (R Z7445 u16 16) u80 80),Z3337,Z3337⟩⟩,⟨⟨(R u86 Z920 86),Z4518,(R u86 Z920 86),(R u86 Z920 86)⟩,⟨(R u113 (R u65 Z1705 65) 113),Z5550,(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u113 Z2516 113),(R (R Z6749 u16 16) u80 80),(R u113 Z2516 113),(R u113 Z2516 113)⟩,⟨Z3617,Z7691,Z3617,Z3617⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z10 1),Z3633,Z7706,(R u1 Z10 1)⟩,⟨Z936,Z4529,Z936,Z936⟩,⟨Z1735,Z5571,Z1735,Z1735⟩,⟨Z2522,(R (R Z6764 u16 16) u80 80),Z2522,Z2522⟩⟩,⟨⟨Z148,Z3852,Z148,Z148⟩,⟨(R u88 (R u86 Z1136 86) 88),Z4787,(R u88 (R u86 Z1136 86) 88),(R u88 (R u86 Z1136 86) 88)⟩,⟨Z1936,Z5846,Z1936,Z1936⟩,⟨(R u56 Z2792 56),(R (R Z6944 u16 16) u80 80),(R u56 Z2792 56),(R u56 Z2792 56)⟩⟩,⟨⟨Z353,Z4051,Z353,Z353⟩,⟨Z1368,Z4970,Z1368,Z1368⟩,⟨Z2083,Z6192,Z2083,Z2083⟩,⟨Z3037,(R (R Z7294 u16 16) u80 80),Z3037,Z3037⟩⟩,⟨⟨Z536,Z4278,Z536,Z536⟩,⟨(R u93 Z1491 93),Z5159,(R u93 Z1491 93),(R u93 Z1491 93)⟩,⟨(R u109 Z2315 109),Z6434,(R u109 Z2315 109),(R u109 Z2315 109)⟩,⟨Z3357,(R (R Z7451 u16 16) u80 80),Z3357,Z3357⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3684,Z7754,(R u65 Z30 65)⟩,⟨Z984,Z4569,Z984,Z984⟩,⟨(R u39 Z1784 39),Z5619,(R u39 Z1784 39),(R u39 Z1784 39)⟩,⟨(R u113 Z2555 113),(R (R Z6790 u16 16) u80 80),(R u113 Z2555 113),(R u113 Z2555 113)⟩⟩,⟨⟨Z189,Z3881,Z189,Z189⟩,⟨(R u88 Z1183 88),Z4832,(R u88 Z1183 88),(R u88 Z1183 88)⟩,⟨Z1963,Z5994,Z1963,Z1963⟩,⟨(R Z2839 u103 103),(R (R Z7076 u16 16) u80 80),(R Z2839 u103 103),(R Z2839 u103 103)⟩⟩,⟨⟨Z392,Z4083,Z392,Z392⟩,⟨Z1409,Z5001,Z1409,Z1409⟩,⟨(R Z2159 u44 44),Z6276,(R Z2159 u44 44),(R Z2159 u44 44)⟩,⟨(R u124 (R u108 Z3094 108) 124),Z7318,(R u124 (R u108 Z3094 108) 124),(R u124 (R u108 Z3094 108) 124)⟩⟩,⟨⟨(R (R Z587 u16 16) u44 44),Z4402,(R (R Z587 u16 16) u44 44),(R (R Z587 u16 16) u44 44)⟩,⟨(R u93 (R u86 Z1528 86) 93),Z5353,(R u93 (R u86 Z1528 86) 93),(R u93 (R u86 Z1528 86) 93)⟩,⟨(R u45 Z2333 45),Z6528,(R u45 Z2333 45),(R u45 Z2333 45)⟩,⟨Z3434,(R (R Z7475 u16 16) u80 80),Z3434,Z3434⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3756,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨Z1017,Z4656,Z1017,Z1017⟩,⟨Z1831,Z5674,Z1831,Z1831⟩,⟨(R u113 Z2604 113),Z6833,(R u113 Z2604 113),(R u113 Z2604 113)⟩⟩,⟨⟨Z262,Z3986,Z262,Z262⟩,⟨(R (R u88 Z1252 88) u120 120),Z4861,(R (R u88 Z1252 88) u120 120),(R (R u88 Z1252 88) u120 120)⟩,⟨(R u39 Z1996 39),(R (R Z6044 u16 16) u80 80),(R u39 Z1996 39),(R u39 Z1996 39)⟩,⟨(R u113 Z2933 113),Z7137,(R u113 Z2933 113),(R u113 Z2933 113)⟩⟩,⟨⟨Z466,Z4134,Z466,Z466⟩,⟨(R Z1436 u60 60),Z5050,(R Z1436 u60 60),(R Z1436 u60 60)⟩,⟨(R (R Z2212 u44 44) u47 47),(R (R Z6320 u16 16) u80 80),(R (R Z2212 u44 44) u47 47),(R (R Z2212 u44 44) u47 47)⟩,⟨(R (R (R Z3235 u47 47) u61 61) u64 64),(R (R Z7401 u16 16) u80 80),(R (R (R Z3235 u47 47) u61 61) u64 64),(R (R (R Z3235 u47 47) u61 61) u64 64)⟩⟩,⟨⟨Z671,Z4444,Z671,Z671⟩,⟨(R u93 Z1580 93),Z5398,(R u93 Z1580 93),(R u93 Z1580 93)⟩,⟨Z2435,Z6592,Z2435,Z2435⟩,⟨Z3495,Z7496,Z3495,Z3495⟩⟩⟩,⟨⟨⟨(R u1 Z102 1),Z3799,(R u1 Z102 1),(R u1 Z102 1)⟩,⟨(R u29 Z1056 29),Z4740,(R u29 Z1056 29),(R u29 Z1056 29)⟩,⟨(R u108 Z1858 108),Z5737,(R u108 Z1858 108),(R u108 Z1858 108)⟩,⟨(R u49 Z2682 49),Z6871,(R u49 Z2682 49),(R u49 Z2682 49)⟩⟩,⟨⟨Z300,Z4015,Z300,Z300⟩,⟨Z1330,Z4911,Z1330,Z1330⟩,⟨(R u56 Z2042 56),(R (R Z6112 u16 16) u80 80),(R u56 Z2042 56),(R u56 Z2042 56)⟩,⟨Z3012,(R (R Z7198 u16 16) u80 80),Z3012,Z3012⟩⟩,⟨⟨Z504,Z4163,Z504,Z504⟩,⟨(R u124 Z1458 124),Z5116,(R u124 Z1458 124),(R u124 Z1458 124)⟩,⟨(R u108 Z2277 108),Z6360,(R u108 Z2277 108),(R u108 Z2277 108)⟩,⟨Z3318,(R (R (R Z7422 u16 16) u64 64) u80 80),Z3318,Z3318⟩⟩,⟨⟨(R u49 (R u1 Z846 1) 49),Z4487,(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨(R u88 Z1647 88),Z5531,(R u88 Z1647 88),(R u88 Z1647 88)⟩,⟨(R u49 Z2505 49),Z6676,(R u49 Z2505 49),(R u49 Z2505 49)⟩,⟨Z3575,Z7582,Z3575,Z3575⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3641,Z7718,(R u1 Z18 1)⟩,⟨Z955,Z4534,Z955,Z955⟩,⟨Z1750,Z5587,Z1750,Z1750⟩,⟨(R u49 Z2526 49),Z6771,(R u49 Z2526 49),(R u49 Z2526 49)⟩⟩,⟨⟨Z160,Z3857,Z160,Z160⟩,⟨Z1148,Z4794,Z1148,Z1148⟩,⟨Z1945,Z5960,Z1945,Z1945⟩,⟨(R u56 Z2796 56),(R Z7015 u64 64),(R u56 Z2796 56),(R u56 Z2796 56)⟩⟩,⟨⟨Z366,Z4066,Z366,Z366⟩,⟨Z1381,Z4979,Z1381,Z1381⟩,⟨(R u109 Z2116 109),Z6216,(R u109 Z2116 109),(R u109 Z2116 109)⟩,⟨Z3044,(R (R Z7299 u16 16) u80 80),Z3044,Z3044⟩⟩,⟨⟨(R Z559 u79 79),Z4295,(R Z559 u79 79),(R Z559 u79 79)⟩,⟨(R u93 Z1495 93),Z5182,(R u93 Z1495 93),(R u93 Z1495 93)⟩,⟨(R u109 Z2320 109),(R Z6448 u64 64),(R u109 Z2320 109),(R u109 Z2320 109)⟩,⟨Z3376,(R (R Z7456 u16 16) u80 80),Z3376,Z3376⟩⟩⟩,⟨⟨⟨Z35,Z3707,Z7771,Z35⟩,⟨Z989,Z4594,Z989,Z989⟩,⟨(R Z1813 u103 103),Z5638,(R Z1813 u103 103),(R Z1813 u103 103)⟩,⟨Z2575,Z6795,Z2575,Z2575⟩⟩,⟨⟨Z193,Z3885,Z193,Z193⟩,⟨Z1193,Z4839,Z1193,Z1193⟩,⟨Z1971,Z6006,Z1971,Z1971⟩,⟨(R u56 Z2852 56),(R (R (R Z7081 u16 16) u64 64) u80 80),(R u56 Z2852 56),(R u56 Z2852 56)⟩⟩,⟨⟨Z406,Z4094,Z406,Z406⟩,⟨Z1413,Z5006,Z1413,Z1413⟩,⟨(R u108 Z2173 108),(R Z6292 u64 64),(R u108 Z2173 108),(R u108 Z2173 108)⟩,⟨(R u124 (R u108 Z3098 108) 124),(R Z7352 u64 64),(R u124 (R u108 Z3098 108) 124),(R u124 (R u108 Z3098 108) 124)⟩⟩,⟨⟨(R u108 Z595 108),Z4420,(R u108 Z595 108),(R u108 Z595 108)⟩,⟨(R u93 (R u86 Z1534 86) 93),Z5358,(R u93 (R u86 Z1534 86) 93),(R u93 (R u86 Z1534 86) 93)⟩,⟨(R u62 (R u45 Z2337 45) 62),Z6540,(R u62 (R u45 Z2337 45) 62),(R u62 (R u45 Z2337 45) 62)⟩,⟨Z3455,(R (R Z7479 u16 16) u80 80),Z3455,Z3455⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3761,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R u88 Z1022 88),Z4675,(R u88 Z1022 88),(R u88 Z1022 88)⟩,⟨(R Z1840 u44 44),Z5701,(R Z1840 u44 44),(R Z1840 u44 44)⟩,⟨(R u113 Z2614 113),Z6840,(R u113 Z2614 113),(R u113 Z2614 113)⟩⟩,⟨⟨(R u86 Z281 86),Z3998,(R u86 Z281 86),(R u86 Z281 86)⟩,⟨(R u93 Z1286 93),Z4871,(R u93 Z1286 93),(R u93 Z1286 93)⟩,⟨(R (R u39 Z2002 39) u47 47),Z6068,(R (R u39 Z2002 39) u47 47),(R (R u39 Z2002 39) u47 47)⟩,⟨(R u62 Z2952 62),(R Z7162 u64 64),(R u62 Z2952 62),(R u62 Z2952 62)⟩⟩,⟨⟨Z475,Z4140,Z475,Z475⟩,⟨Z1441,Z5077,Z1441,Z1441⟩,⟨(R u108 Z2222 108),(R (R Z6332 u16 16) u80 80),(R u108 Z2222 108),(R u108 Z2222 108)⟩,⟨Z3255,(R (R Z7406 u16 16) u80 80),Z3255,Z3255⟩⟩,⟨⟨Z715,Z4450,Z715,Z715⟩,⟨(R u93 Z1592 93),Z5510,(R u93 Z1592 93),(R u93 Z1592 93)⟩,⟨(R (R (R Z2459 u16 16) u47 47) u64 64),Z6608,(R (R (R Z2459 u16 16) u47 47) u64 64),(R (R (R Z2459 u16 16) u47 47) u64 64)⟩,⟨Z3503,Z7513,Z3503,Z3503⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3827,(R u65 Z116 65),(R u65 Z116 65)⟩,⟨(R u93 (R u86 Z1076 86) 93),Z4745,(R u93 (R u86 Z1076 86) 93),(R u93 (R u86 Z1076 86) 93)⟩,⟨(R u108 Z1862 108),Z5756,(R u108 Z1862 108),(R u108 Z1862 108)⟩,⟨(R u113 Z2720 113),(R (R Z6886 u16 16) u80 80),(R u113 Z2720 113),(R u113 Z2720 113)⟩⟩,⟨⟨(R u39 Z310 39),Z4024,(R u39 Z310 39),(R u39 Z310 39)⟩,⟨Z1345,Z4938,Z1345,Z1345⟩,⟨(R u56 Z2047 56),Z6132,(R u56 Z2047 56),(R u56 Z2047 56)⟩,⟨(R Z3020 u60 60),Z7204,(R Z3020 u60 60),(R Z3020 u60 60)⟩⟩,⟨⟨Z509,Z4168,Z509,Z509⟩,⟨(R u29 Z1469 29),Z5127,(R u29 Z1469 29),(R u29 Z1469 29)⟩,⟨(R u108 Z2281 108),Z6386,(R u108 Z2281 108),(R u108 Z2281 108)⟩,⟨Z3325,(R (R Z7438 u16 16) u80 80),Z3325,Z3325⟩⟩,⟨⟨(R u113 (R u65 Z872 65) 113),Z4494,(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨(R u49 (R u1 Z1669 1) 49),Z5536,(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u113 Z2509 113),Z6696,(R u113 Z2509 113),(R u113 Z2509 113)⟩,⟨Z3587,(R Z7596 u64 64),Z3587,Z3587⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3656,Z7723,(R u65 Z22 65)⟩,⟨Z960,Z4552,Z960,Z960⟩,⟨Z1760,Z5598,Z1760,Z1760⟩,⟨(R u49 Z2530 49),(R (R Z6780 u16 16) u80 80),(R u49 Z2530 49),(R u49 Z2530 49)⟩⟩,⟨⟨Z165,Z3873,Z165,Z165⟩,⟨(R Z1171 u24 24),Z4816,(R Z1171 u24 24),(R Z1171 u24 24)⟩,⟨Z1950,(R (R Z5972 u16 16) u80 80),Z1950,Z1950⟩,⟨(R u39 Z2807 39),Z7054,(R u39 Z2807 39),(R u39 Z2807 39)⟩⟩,⟨⟨(R (R Z378 u16 16) u24 24),Z4074,(R (R Z378 u16 16) u24 24),(R (R Z378 u16 16) u24 24)⟩,⟨Z1392,Z4985,Z1392,Z1392⟩,⟨Z2136,(R Z6232 u64 64),Z2136,Z2136⟩,⟨(R u124 (R u108 Z3081 108) 124),(R (R Z7304 u16 16) u80 80),(R u124 (R u108 Z3081 108) 124),(R u124 (R u108 Z3081 108) 124)⟩⟩,⟨⟨(R Z563 u79 79),Z4370,(R Z563 u79 79),(R Z563 u79 79)⟩,⟨Z1500,Z5330,Z1500,Z1500⟩,⟨(R u109 Z2324 109),Z6502,(R u109 Z2324 109),(R u109 Z2324 109)⟩,⟨Z3410,(R (R (R Z7460 u16 16) u64 64) u80 80),Z3410,Z3410⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3718,Z7784,(R u1 Z39 1)⟩,⟨Z997,Z4600,Z997,Z997⟩,⟨Z1818,Z5654,Z1818,Z1818⟩,⟨(R u49 Z2579 49),Z6807,(R u49 Z2579 49),(R u49 Z2579 49)⟩⟩,⟨⟨(R u65 Z221 65),Z3923,(R u65 Z221 65),(R u65 Z221 65)⟩,⟨(R u88 (R u86 Z1230 86) 88),Z4848,(R u88 (R u86 Z1230 86) 88),(R u88 (R u86 Z1230 86) 88)⟩,⟨Z1975,Z6016,Z1975,Z1975⟩,⟨(R (R u56 (R Z2865 u24 24) 56) u64 64),Z7086,(R (R u56 (R Z2865 u24 24) 56) u64 64),(R (R u56 (R Z2865 u24 24) 56) u64 64)⟩⟩,⟨⟨(R u65 Z434 65),Z4102,(R u65 Z434 65),(R u65 Z434 65)⟩,⟨Z1418,Z5015,Z1418,Z1418⟩,⟨Z2182,(R (R Z6300 u16 16) u80 80),Z2182,Z2182⟩,⟨(R u109 (R u93 Z3151 93) 109),(R Z7369 u64 64),(R u109 (R u93 Z3151 93) 109),(R u109 (R u93 Z3151 93) 109)⟩⟩,⟨⟨Z605,Z4427,Z605,Z605⟩,⟨(R u29 (R u15 Z1556 15) 29),Z5368,(R u29 (R u15 Z1556 15) 29),(R u29 (R u15 Z1556 15) 29)⟩,⟨(R u109 Z2357 109),Z6560,(R u109 Z2357 109),(R u109 Z2357 109)⟩,⟨Z3462,(R (R Z7484 u16 16) u80 80),Z3462,Z3462⟩⟩⟩,⟨⟨⟨Z88,Z3765,Z88,Z88⟩,⟨(R u88 Z1027 88),Z4692,(R u88 Z1027 88),(R u88 Z1027 88)⟩,⟨Z1848,Z5712,Z1848,Z1848⟩,⟨Z2626,Z6850,Z2626,Z2626⟩⟩,⟨⟨(R u86 Z287 86),Z4004,(R u86 Z287 86),(R u86 Z287 86)⟩,⟨Z1304,Z4888,Z1304,Z1304⟩,⟨(R u39 Z2034 39),Z6084,(R u39 Z2034 39),(R u39 Z2034 39)⟩,⟨(R u62 Z2965 62),(R (R Z7188 u16 16) u80 80),(R u62 Z2965 62),(R u62 Z2965 62)⟩⟩,⟨⟨Z488,Z4147,Z488,Z488⟩,⟨(R u124 Z1446 124),Z5082,(R u124 Z1446 124),(R u124 Z1446 124)⟩,⟨Z2235,(R (R Z6340 u16 16) u80 80),Z2235,Z2235⟩,⟨Z3261,(R (R Z7412 u16 16) u80 80),Z3261,Z3261⟩⟩,⟨⟨(R Z721 u80 80),Z4466,(R Z721 u80 80),(R Z721 u80 80)⟩,⟨(R (R Z1628 u24 24) u64 64),Z5515,(R (R Z1628 u24 24) u64 64),(R (R Z1628 u24 24) u64 64)⟩,⟨(R u108 Z2472 108),Z6624,(R u108 Z2472 108),(R u108 Z2472 108)⟩,⟨Z3524,Z7522,Z3524,Z3524⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3837,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨(R u88 (R u86 Z1122 86) 88),Z4755,(R u88 (R u86 Z1122 86) 88),(R u88 (R u86 Z1122 86) 88)⟩,⟨Z1871,Z5774,Z1871,Z1871⟩,⟨(R u62 Z2742 62),(R (R Z6933 u16 16) u80 80),(R u62 Z2742 62),(R u62 Z2742 62)⟩⟩,⟨⟨(R u39 (R u15 Z318 15) 39),Z4029,(R u39 (R u15 Z318 15) 39),(R u39 (R u15 Z318 15) 39)⟩,⟨Z1354,Z4943,Z1354,Z1354⟩,⟨Z2069,Z6148,Z2069,Z2069⟩,⟨(R u124 Z3026 124),Z7257,(R u124 Z3026 124),(R u124 Z3026 124)⟩⟩,⟨⟨(R u15 Z518 15),Z4186,(R u15 Z518 15),(R u15 Z518 15)⟩,⟨(R (R u29 (R Z1483 u13 13) 29) u61 61),Z5142,(R (R u29 (R Z1483 u13 13) 29) u61 61),(R (R u29 (R Z1483 u13 13) 29) u61 61)⟩,⟨(R u108 Z2286 108),Z6406,(R u108 Z2286 108),(R u108 Z2286 108)⟩,⟨Z3331,(R (R Z7442 u16 16) u80 80),Z3331,Z3331⟩⟩,⟨⟨(R Z906 u22 22),Z4511,(R Z906 u22 22),(R Z906 u22 22)⟩,⟨(R u113 (R u65 Z1695 65) 113),Z5544,(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u113 Z2513 113),(R (R Z6716 u16 16) u80 80),(R u113 Z2513 113),(R u113 Z2513 113)⟩,⟨Z3613,(R Z7629 u64 64),Z3613,Z3613⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3675,(R Z7740 u64 64),(R u65 Z26 65)⟩,⟨Z979,Z4564,Z979,Z979⟩,⟨Z1765,Z5607,Z1765,Z1765⟩,⟨(R u113 Z2551 113),(R (R Z6785 u16 16) u80 80),(R u113 Z2551 113),(R u113 Z2551 113)⟩⟩,⟨⟨Z174,Z3877,Z174,Z174⟩,⟨(R u88 Z1177 88),Z4825,(R u88 Z1177 88),(R u88 Z1177 88)⟩,⟨Z1956,Z5980,Z1956,Z1956⟩,⟨(R Z2835 u120 120),(R (R Z7071 u16 16) u80 80),(R Z2835 u120 120),(R Z2835 u120 120)⟩⟩,⟨⟨(R u88 Z385 88),Z4078,(R u88 Z385 88),(R u88 Z385 88)⟩,⟨Z1403,Z4992,Z1403,Z1403⟩,⟨Z2154,Z6252,Z2154,Z2154⟩,⟨(R u124 (R u108 Z3088 108) 124),Z7309,(R u124 (R u108 Z3088 108) 124),(R u124 (R u108 Z3088 108) 124)⟩⟩,⟨⟨Z568,Z4384,Z568,Z568⟩,⟨(R u29 Z1506 29),Z5342,(R u29 Z1506 29),(R u29 Z1506 29)⟩,⟨Z2329,Z6516,Z2329,Z2329⟩,⟨Z3422,(R (R Z7465 u16 16) u80 80),Z3422,Z3422⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3735,Z7804,(R u1 Z43 1)⟩,⟨Z1004,Z4651,Z1004,Z1004⟩,⟨Z1824,Z5662,Z1824,Z1824⟩,⟨(R u49 Z2590 49),(R Z6817 u64 64),(R u49 Z2590 49),(R u49 Z2590 49)⟩⟩,⟨⟨Z244,Z3975,Z244,Z244⟩,⟨(R u88 (R u86 Z1238 86) 88),Z4853,(R u88 (R u86 Z1238 86) 88),(R u88 (R u86 Z1238 86) 88)⟩,⟨(R u39 Z1987 39),Z6032,(R u39 Z1987 39),(R u39 Z1987 39)⟩,⟨(R u49 Z2902 49),Z7092,(R u49 Z2902 49),(R u49 Z2902 49)⟩⟩,⟨⟨Z455,Z4119,Z455,Z455⟩,⟨Z1425,Z5028,Z1425,Z1425⟩,⟨Z2205,(R (R Z6312 u16 16) u80 80),Z2205,Z2205⟩,⟨(R (R u62 (R Z3182 u61 61) 62) u64 64),Z7383,(R (R u62 (R Z3182 u61 61) 62) u64 64),(R (R u62 (R Z3182 u61 61) 62) u64 64)⟩⟩,⟨⟨(R Z612 u80 80),Z4432,(R Z612 u80 80),(R Z612 u80 80)⟩,⟨(R u29 Z1566 29),Z5381,(R u29 Z1566 29),(R u29 Z1566 29)⟩,⟨(R u109 Z2364 109),Z6578,(R u109 Z2364 109),(R u109 Z2364 109)⟩,⟨Z3467,(R (R (R Z7488 u16 16) u64 64) u80 80),Z3467,Z3467⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3774,(R u1 Z92 1),(R u1 Z92 1)⟩,⟨(R u88 Z1032 88),Z4735,(R u88 Z1032 88),(R u88 Z1032 88)⟩,⟨(R u108 Z1853 108),Z5720,(R u108 Z1853 108),(R u108 Z1853 108)⟩,⟨(R Z2652 u60 60),Z6858,(R Z2652 u60 60),(R Z2652 u60 60)⟩⟩,⟨⟨Z291,Z4011,Z291,Z291⟩,⟨Z1322,Z4905,Z1322,Z1322⟩,⟨(R u56 (R u39 Z2038 39) 56),(R Z6098 u64 64),(R u56 (R u39 Z2038 39) 56),(R u56 (R u39 Z2038 39) 56)⟩,⟨(R u124 Z2988 124),(R (R Z7193 u16 16) u80 80),(R u124 Z2988 124),(R u124 Z2988 124)⟩⟩,⟨⟨Z498,Z4154,Z498,Z498⟩,⟨(R u124 Z1452 124),Z5104,(R u124 Z1452 124),(R u124 Z1452 124)⟩,⟨(R u108 Z2272 108),(R (R (R Z6348 u16 16) u64 64) u80 80),(R u108 Z2272 108),(R u108 Z2272 108)⟩,⟨Z3300,(R (R Z7417 u16 16) u80 80),Z3300,Z3300⟩⟩,⟨⟨(R (R (R u15 (R Z748 u13 13) 15) u16 16) u47 47),Z4475,(R (R (R u15 (R Z748 u13 13) 15) u16 16) u47 47),(R (R (R u15 (R Z748 u13 13) 15) u16 16) u47 47)⟩,⟨(R (R (R Z1632 u16 16) u24 24) u64 64),Z5522,(R (R (R Z1632 u16 16) u24 24) u64 64),(R (R (R Z1632 u16 16) u24 24) u64 64)⟩,⟨(R u49 Z2492 49),Z6660,(R u49 Z2492 49),(R u49 Z2492 49)⟩,⟨Z3542,(R Z7538 u64 64),Z3542,Z3542⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3847,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨(R u88 (R u86 Z1132 86) 88),Z4762,(R u88 (R u86 Z1132 86) 88),(R u88 (R u86 Z1132 86) 88)⟩,⟨(R Z1920 u103 103),Z5801,(R Z1920 u103 103),(R Z1920 u103 103)⟩,⟨(R u86 Z2779 86),(R (R Z6938 u16 16) u80 80),(R u86 Z2779 86),(R u86 Z2779 86)⟩⟩,⟨⟨(R Z349 u103 103),Z4046,(R Z349 u103 103),(R Z349 u103 103)⟩,⟨Z1358,Z4966,Z1358,Z1358⟩,⟨(R (R Z2079 u103 103) u120 120),(R (R Z6174 u16 16) u80 80),(R (R Z2079 u103 103) u120 120),(R (R Z2079 u103 103) u120 120)⟩,⟨(R u124 Z3031 124),(R Z7271 u64 64),(R u124 Z3031 124),(R u124 Z3031 124)⟩⟩,⟨⟨(R u15 Z525 15),Z4264,(R u15 Z525 15),(R u15 Z525 15)⟩,⟨(R u93 Z1487 93),Z5150,(R u93 Z1487 93),(R u93 Z1487 93)⟩,⟨(R u45 Z2299 45),Z6420,(R u45 Z2299 45),(R u45 Z2299 45)⟩,⟨Z3339,(R (R Z7447 u16 16) u80 80),Z3339,Z3339⟩⟩,⟨⟨Z924,Z4520,Z924,Z924⟩,⟨Z1712,Z5552,Z1712,Z1712⟩,⟨(R u113 Z2517 113),Z6755,(R u113 Z2517 113),(R u113 Z2517 113)⟩,⟨Z3618,(R Z7696 u64 64),Z3618,Z3618⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p28346 ok28346)
