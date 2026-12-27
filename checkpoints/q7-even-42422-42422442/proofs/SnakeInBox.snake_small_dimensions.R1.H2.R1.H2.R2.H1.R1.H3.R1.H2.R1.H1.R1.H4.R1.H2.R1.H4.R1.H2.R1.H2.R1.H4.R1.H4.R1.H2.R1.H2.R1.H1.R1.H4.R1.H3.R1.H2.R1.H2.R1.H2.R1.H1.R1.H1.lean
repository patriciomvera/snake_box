import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H4_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1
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
private def s33853 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 810737552788455440) (lf 130855843250256) (lf 57349)) (node (lf 1302559) (lf 963862689435271192) (lf 1302559) (lf 1302559)) (node (lf 57729796874309) (lf 1130517864806744072) (lf 57729796874309) (lf 57729796874309)) (node (lf 7449927727) (lf 8559919828922833928200) (lf 7449927727) (lf 7449927727))) (node (node (lf 9740205143287027277830) (lf 774706001822973982) (lf 1107994373138595908) (lf 9740205143287027277830)) (node (lf 11611234443) (lf 7822203199355556839452) (lf 11611234443) (lf 11611234443)) (node (lf 9002984002601856041108) (lf 16845537300) (lf 9002984002601856041108) (lf 9002984002601856041108)) (node (lf 17248887001) (lf 1107994369112064008) (lf 17248887001) (lf 17248887001))) (node (node (lf 9346855575561) (lf 963877534721294388) (lf 9346855575561) (lf 9346855575561)) (node (lf 93091568025198314593337380) (lf 864785697729937452) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 1826971) (lf 17181139072) (lf 1826971) (lf 1826971)) (node (lf 3359007) (lf 8560262105793049591822) (lf 3359007) (lf 3359007))) (node (node (lf 2080563219) (lf 711647910793822224) (lf 2080563219) (lf 2080563219)) (node (lf 2056363) (lf 105564793733166) (lf 2056363) (lf 2056363)) (node (lf 7047258181) (lf 1130517868027969592) (lf 7047258181) (lf 7047258181)) (node (lf 3539287) (lf 9445615753738217619478) (lf 3539287) (lf 3539287)))) (node (node (node (lf 1597579) (lf 702645109250031640) (lf 140753461313646) (lf 1597579)) (node (lf 1400995) (lf 810731500642664472) (lf 1400995) (lf 1400995)) (node (lf 7449747471) (lf 1130493675819008012) (lf 7449747471) (lf 7449747471)) (node (lf 140753462198504) (lf 891795198718427144) (lf 140753462198504) (lf 140753462198504))) (node (node (lf 2885787659) (lf 1008913529518686238) (lf 1107999870830952528) (lf 2885787659)) (node (lf 130303739125925) (lf 963856087936204828) (lf 130303739125925) (lf 130303739125925)) (node (lf 135804250415303) (lf 1130537656821645332) (lf 135804250415303) (lf 135804250415303)) (node (lf 1711431637323710524) (lf 9003074032256896827400) (lf 1711431637323710524) (lf 1711431637323710524))) (node (node (lf 114908697043081) (lf 1008911876090257472) (lf 114908697043081) (lf 114908697043081)) (node (lf 9002839869819446395028) (lf 963869287578779700) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 14832803997) (lf 1062939682415673380) (lf 14832803997) (lf 14832803997)) (node (lf 3326247) (lf 134150351650836) (lf 3326247) (lf 3326247))) (node (node (lf 13745439023113) (lf 94567664025616) (lf 13745439023113) (lf 13745439023113)) (node (lf 12953559197) (lf 8265006135112823734324) (lf 12953559197) (lf 12953559197)) (node (lf 16443547813) (lf 1130533261996294212) (lf 16443547813) (lf 16443547813)) (node (lf 3162467) (lf 129753378816036) (lf 3162467) (lf 3162467)))) (node (node (node (lf 10000343173) (lf 10939990040) (lf 9445615762534310641702) (lf 10000343173)) (node (lf 8412490009117514285188) (lf 7896161310237346398232) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 14430150867) (lf 1062934733606715404) (lf 14430150867) (lf 14430150867)) (node (lf 7852564533) (lf 135249057988616) (lf 7852564533) (lf 7852564533))) (node (node (lf 95117487743115) (lf 810742501865848876) (lf 9445777915210640457808) (lf 95117487743115)) (node (lf 61026049810471) (lf 7084324430306089467934) (lf 61026049810471) (lf 61026049810471)) (node (lf 53332287348761) (lf 972862741730230294) (lf 53332287348761) (lf 53332287348761)) (node (lf 3162371) (lf 135249326424076) (lf 3162371) (lf 3162371))) (node (node (lf 29139004497941) (lf 15033720928) (lf 29139004497941) (lf 29139004497941)) (node (lf 1515577) (lf 1008923975550238806) (lf 1515577) (lf 1515577)) (node (lf 141302345474257) (lf 936839992360697894) (lf 141302345474257) (lf 141302345474257)) (node (lf 3506487) (lf 9076626827968315326484) (lf 3506487) (lf 3506487))) (node (node (lf 101715094462613) (lf 7822284257551779889168) (lf 101715094462613) (lf 101715094462613)) (node (lf 141300197744825) (lf 123158187999296) (lf 141300197744825) (lf 141300197744825)) (node (lf 16577781927) (lf 138004682817646) (lf 16577781927) (lf 16577781927)) (node (lf 3285391) (lf 14496235568) (lf 3285391) (lf 3285391)))) (node (node (node (lf 2617434119) (lf 85766739353628) (lf 1044953867785797680) (lf 2617434119)) (node (lf 128105521160359) (lf 11275567132) (lf 128105521160359) (lf 128105521160359)) (node (lf 102762974726248130400632852) (lf 108862054187022) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 135805928259798) (lf 7969822176946659196936) (lf 135805928259798) (lf 135805928259798))) (node (node (lf 3154370575) (lf 11677319203) (lf 3154370575) (lf 3154370575)) (node (lf 35737416605713) (lf 8264952079822667284510) (lf 35737416605713) (lf 35737416605713)) (node (lf 14564368537) (lf 13153894427) (lf 14564368537) (lf 14564368537)) (node (lf 3326217) (lf 107761669537806) (lf 3326217) (lf 3326217))) (node (node (lf 117108257235077) (lf 684626313029550096) (lf 117108257235077) (lf 117108257235077)) (node (lf 499739) (lf 11543314476) (lf 499739) (lf 499739)) (node (lf 1892581) (lf 16845946928) (lf 1892581) (lf 1892581)) (node (lf 3342661) (lf 135249997512726) (lf 3342661) (lf 3342661))) (node (node (lf 253979) (lf 756691609017630744) (lf 253979) (lf 253979)) (node (lf 11953868501719538221060) (lf 698140414741495816) (lf 11953868501719538221060) (lf 11953868501719538221060)) (node (lf 7449976939) (lf 1130534362850115672) (lf 7449976939) (lf 7449976939)) (node (lf 3359103) (lf 118760409858116) (lf 3359103) (lf 3359103))))) (node (node (node (node (lf 77978150488493595035746308) (lf 79169669324816) (lf 127557845188696) (lf 77978150488493595035746308)) (node (lf 105014031999119) (lf 94568200896536) (lf 105014031999119) (lf 105014031999119)) (node (lf 57729259970569) (lf 1130533257969762312) (lf 57729259970569) (lf 57729259970569)) (node (lf 131407344877742) (lf 7231763262812585050120) (lf 131407344877742) (lf 131407344877742))) (node (node (lf 92919001325703) (lf 864780749256523806) (lf 9076734940747651481668) (lf 92919001325703)) (node (lf 15771984011) (lf 810733699665920028) (lf 15771984011) (lf 15771984011)) (node (lf 65426915254355) (lf 1130494775867523092) (lf 65426915254355) (lf 65426915254355)) (node (lf 1153056760913527000) (lf 8707800026287440527368) (lf 1153056760913527000) (lf 1153056760913527000))) (node (node (lf 44531361898505) (lf 105557948653632) (lf 44531361898505) (lf 44531361898505)) (node (lf 101716973740181) (lf 1008900885806055468) (lf 101716973740181) (lf 101716973740181)) (node (lf 2056395) (lf 90170355744804) (lf 2056395) (lf 2056395)) (node (lf 3490079) (lf 6789077440436839301140) (lf 3490079) (lf 3490079))) (node (node (lf 87421443301511) (lf 774711504548495376) (lf 87421443301511) (lf 87421443301511)) (node (lf 4362575925) (lf 11677532206) (lf 4362575925) (lf 4362575925)) (node (lf 7315693605) (lf 1130537659237564472) (lf 7315693605) (lf 7315693605)) (node (lf 3391835) (lf 8560226081394077073430) (lf 3391835) (lf 3391835)))) (node (node (node (lf 1089541) (lf 107213659242520) (lf 8781397866791225835556) (lf 1089541)) (node (lf 10773348927599370608674) (lf 8264952076524132401176) (lf 10773348927599370608674) (lf 10773348927599370608674)) (node (lf 183625824469006) (lf 137998104920076) (lf 183625824469006) (lf 183625824469006)) (node (lf 140753327947984) (lf 9445408580458776805384) (lf 140753327947984) (lf 140753327947984))) (node (node (lf 11476787339) (lf 98967322124340) (lf 1098997069622706264) (lf 11476787339)) (node (lf 1062952877763674276) (lf 7896161312436369653788) (lf 1062952877763674276) (lf 1062952877763674276)) (node (lf 135804116066455) (lf 16845553686) (lf 135804116066455) (lf 135804116066455)) (node (lf 25636634742) (lf 7231763265011608305676) (lf 25636634742) (lf 25636634742))) (node (node (lf 114358941237384) (lf 1597512) (lf 114358941237384) (lf 114358941237384)) (node (lf 3825623063) (lf 954868685393788992) (lf 3825623063) (lf 3825623063)) (node (lf 14967038111) (lf 1098968479434702884) (lf 14967038111) (lf 14967038111)) (node (lf 3457327) (lf 738671705970737172) (lf 3457327) (lf 3457327))) (node (node (lf 48929945346057) (lf 7084333429808762830864) (lf 48929945346057) (lf 48929945346057)) (node (lf 12953575599) (lf 116560312827956) (lf 12953575599) (lf 12953575599)) (node (lf 7449944167) (lf 1130537660042870852) (lf 7449944167) (lf 7449944167)) (node (lf 3342691) (lf 101166210285606) (lf 3342691) (lf 3342691)))) (node (node (node (lf 11074117765) (lf 954846689523949592) (lf 8560262118987189125158) (lf 11074117765)) (node (lf 10847144907794593103878) (lf 6346391615862070296604) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 14430134419) (lf 1098963530625744908) (lf 14430134419) (lf 14430134419)) (node (lf 16443662517) (lf 8707601867903835865096) (lf 16443662517) (lf 16443662517))) (node (node (lf 95118293082253) (lf 11544059948) (lf 9445777919608686968920) (lf 95118293082253)) (node (lf 11142328842871013457934) (lf 7895981169550786134046) (lf 11142328842871013457934) (lf 11142328842871013457934)) (node (lf 48933972287513) (lf 1098963531296833558) (lf 48933972287513) (lf 48933972287513)) (node (lf 3227907) (lf 7674674273965792755724) (lf 3227907) (lf 3227907))) (node (node (lf 46732801187861) (lf 963886881576763476) (lf 46732801187861) (lf 46732801187861)) (node (lf 35737953542169) (lf 7822203208151649861676) (lf 35737953542169) (lf 35737953542169)) (node (lf 1153045214564942032) (lf 1044926383417786406) (lf 1153045214564942032) (lf 1153045214564942032)) (node (lf 3506491) (lf 972886381096009748) (lf 3506491) (lf 3506491))) (node (node (lf 101715094446217) (lf 116557896908816) (lf 101715094446217) (lf 101715094446217)) (node (lf 140750441922748) (lf 14227767368) (lf 140750441922748) (lf 140750441922748)) (node (lf 197919140266084) (lf 972891879123910736) (lf 197919140266084) (lf 197919140266084)) (node (lf 3228021) (lf 17180917808) (lf 3228021) (lf 3228021)))) (node (node (node (lf 13355786375) (lf 13087506460) (lf 8560172056890246201400) (lf 13355786375)) (node (lf 128104447385737) (lf 6420241642551826022428) (lf 128104447385737) (lf 128104447385737)) (node (lf 134704470319301) (lf 972862741193359374) (lf 134704470319301) (lf 134704470319301)) (node (lf 17249001705) (lf 7969876220142187741192) (lf 17249001705) (lf 17249001705))) (node (node (lf 87420906365063) (lf 954858784151855150) (lf 87420906365063) (lf 87420906365063)) (node (lf 12148170899) (lf 8265006123018195828766) (lf 12148170899) (lf 12148170899)) (node (lf 761883) (lf 1622171) (lf 761883) (lf 761883)) (node (lf 3326221) (lf 127552879132686) (lf 3326221) (lf 3326221))) (node (node (lf 117110136348821) (lf 6346382602065745772560) (lf 117110136348821) (lf 117110136348821)) (node (lf 1548467) (lf 117659287601196) (lf 1548467) (lf 1548467)) (node (lf 1876131) (lf 127553751547952) (lf 1876131) (lf 1876131)) (node (lf 3408207) (lf 7969732112650693017622) (lf 3408207) (lf 3408207))) (node (node (lf 1269899) (lf 7084261376612771282968) (lf 1269899) (lf 1269899)) (node (lf 125358554259650) (lf 738675560167014408) (lf 125358554259650) (lf 125358554259650)) (node (lf 16040943819) (lf 1071984265065775208) (lf 16040943819) (lf 16040943819)) (node (lf 3473791) (lf 135253084520516) (lf 3473791) (lf 3473791))))) (node (node (node (node (lf 1335429) (lf 10939924496) (lf 140751984918616) (lf 1335429)) (node (lf 999903581552459918) (lf 6641611576436974796824) (lf 999903581552459918) (lf 999903581552459918)) (node (lf 57730333745161) (lf 1130537656016338952) (lf 57730333745161) (lf 57730333745161)) (node (lf 17248936169) (lf 8781289765007005958152) (lf 17248936169) (lf 17248936169))) (node (node (lf 92919001391241) (lf 10940039198) (lf 9445705851019532632132) (lf 92919001391241)) (node (lf 59926672416811) (lf 8264952078723155656732) (lf 59926672416811) (lf 59926672416811)) (node (lf 1540279456911474710) (lf 108862054236180) (lf 1540279456911474710) (lf 1540279456911474710)) (node (lf 1153056760108089528) (lf 8707836055084459556872) (lf 1153056760108089528) (lf 1153056760108089528))) (node (node (lf 44533509398541) (lf 13087801408) (lf 44533509398541) (lf 44533509398541)) (node (lf 101716973625493) (lf 11678318638) (lf 101716973625493) (lf 101716973625493)) (node (lf 6510321749) (lf 882795697320525860) (lf 6510321749) (lf 6510321749)) (node (lf 3227941) (lf 9932505108) (lf 3227941) (lf 3227941))) (node (node (lf 118208171532423) (lf 92368640999440) (lf 118208171532423) (lf 118208171532423)) (node (lf 4094074925) (lf 123156980039726) (lf 4094074925) (lf 4094074925)) (node (lf 15906709733) (lf 108864805756996) (lf 15906709733) (lf 15906709733)) (node (lf 3318163) (lf 9445777883324803252246) (lf 3318163) (lf 3318163)))) (node (node (node (lf 4630585349) (lf 810737553325326360) (lf 9076626836764408348708) (lf 4630585349)) (node (lf 95119098552453) (lf 7896071238244798824472) (lf 95119098552453) (lf 95119098552453)) (node (lf 5436416017) (lf 108862054170636) (lf 5436416017) (lf 5436416017)) (node (lf 16443662515) (lf 107761266884616) (lf 16443662515) (lf 16443662515))) (node (node (lf 15944059559947) (lf 1376419) (lf 1108013064970485864) (lf 15944059559947)) (node (lf 1062952877763625100) (lf 810740302507048990) (lf 1062952877763625100) (lf 1062952877763625100)) (node (lf 9076770979996205891734) (lf 1130494776001740822) (lf 9076770979996205891734) (lf 9076770979996205891734)) (node (lf 1056865) (lf 7969669056758351577100) (lf 1056865) (lf 1056865))) (node (node (lf 12013707411) (lf 117653516124227) (lf 12013707411) (lf 12013707411)) (node (lf 7986421783) (lf 116559507521608) (lf 7986421783) (lf 7986421783)) (node (lf 1585337444088905816) (lf 1153011673150554139) (lf 1585337444088905816) (lf 1585337444088905816)) (node (lf 3309873) (lf 6789149498030877360148) (lf 3309873) (lf 3309873))) (node (node (lf 48932092846101) (lf 8264925050528321617936) (lf 48932092846101) (lf 48932092846101)) (node (lf 1581121) (lf 8265096207105371308084) (lf 1581121) (lf 1581121)) (node (lf 7449927719) (lf 138002669551696) (lf 7449927719) (lf 7449927719)) (node (lf 3309929) (lf 127554489745446) (lf 3309929) (lf 3309929)))) (node (node (node (lf 13221798021) (lf 1008889885857701912) (lf 108863999639600) (lf 13221798021)) (node (lf 1035923583082487970) (lf 711654507863588892) (lf 1035923583082487970) (lf 1035923583082487970)) (node (lf 64327403610195) (lf 698140415144149006) (lf 64327403610195) (lf 64327403610195)) (node (lf 1103514964915290292) (lf 882780298319101960) (lf 1103514964915290292) (lf 1103514964915290292))) (node (node (lf 774698310208405636) (lf 1008900880973791267) (lf 9445840978799563292776) (lf 774698310208405636)) (node (lf 855780147877691534) (lf 783713201413275678) (lf 855780147877691534) (lf 855780147877691534)) (node (lf 123709622509781) (lf 16845668388) (lf 123709622509781) (lf 123709622509781)) (node (lf 3449251) (lf 972886380559138828) (lf 3449251) (lf 3449251))) (node (node (lf 117108257235091) (lf 1008923977362178134) (lf 117108257235091) (lf 117108257235091)) (node (lf 101716973658265) (lf 810742495758942252) (lf 101716973658265) (lf 101716973658265)) (node (lf 827459) (lf 1098969578946330662) (lf 827459) (lf 827459)) (node (lf 3408193) (lf 9445705824631253565460) (lf 3408193) (lf 3408193))) (node (node (lf 828746454143238280) (lf 5829873772398985314328) (lf 828746454143238280) (lf 828746454143238280)) (node (lf 614467) (lf 123159530176596) (lf 614467) (lf 614467)) (node (lf 197919140249672) (lf 1130533262801600592) (lf 197919140249672) (lf 197919140249672)) (node (lf 3187075) (lf 118759604551736) (lf 3187075) (lf 3187075)))) (node (node (node (lf 11208417415) (lf 963856087936163868) (lf 1107994372333289528) (lf 11208417415)) (node (lf 1044928033423917192) (lf 94568469331996) (lf 1044928033423917192) (lf 1044928033423917192)) (node (lf 119311307415701) (lf 1071941932995690510) (lf 119311307415701) (lf 119311307415701)) (node (lf 16577798329) (lf 9076680864566774104072) (lf 16577798329) (lf 16577798329))) (node (node (lf 96217938911367) (lf 878307492533633076) (lf 96217938911367) (lf 96217938911367)) (node (lf 1482805) (lf 1008893184392626206) (lf 1482805) (lf 1482805)) (node (lf 1827037) (lf 16846094424) (lf 1827037) (lf 1827037)) (node (lf 3408153) (lf 140747018862606) (lf 3408153) (lf 3408153))) (node (node (lf 7822230220957885309074) (lf 702640711539064848) (lf 7822230220957885309074) (lf 7822230220957885309074)) (node (lf 1564851) (lf 8265105209906579554348) (lf 1564851) (lf 1564851)) (node (lf 1892515) (lf 134150821412912) (lf 1892515) (lf 1892515)) (node (lf 3391829) (lf 9445480645749396258838) (lf 3391829) (lf 3391829))) (node (node (lf 10478164998020038606860) (lf 7895918115857467949080) (lf 10478164998020038606860) (lf 10478164998020038606860)) (node (lf 1026937276495052932) (lf 137997836484616) (lf 1026937276495052932) (lf 1026937276495052932)) (node (lf 1639370194860933164) (lf 1108016360619688046) (lf 1639370194860933164) (lf 1639370194860933164)) (node (lf 684626312694005776) (lf 15570878568) (lf 684626312694005776) (lf 684626312694005776))))) (node (node (node (node (lf 1335431) (lf 963859940119330832) (lf 140753058660456) (lf 1335431)) (node (lf 352291) (lf 7822203197156533583896) (lf 352291) (lf 352291)) (node (lf 15772246155) (lf 698139315498287116) (lf 15772246155) (lf 15772246155)) (node (lf 15906709713) (lf 8707529810309797806088) (lf 15906709713) (lf 15906709713))) (node (node (lf 756688309476966532) (lf 963857187447791646) (lf 9445795923012080205892) (lf 756688309476966532)) (node (lf 59926672416781) (lf 7896071240443822080028) (lf 59926672416781) (lf 59926672416781)) (node (lf 119311441748167) (lf 1130522263658627092) (lf 119311441748167) (lf 119311441748167)) (node (lf 8658002029) (lf 8707908112678497615880) (lf 8658002029) (lf 8658002029))) (node (node (lf 10035389090457605750792) (lf 963875884313002048) (lf 10035389090457605750792) (lf 10035389090457605750792)) (node (lf 134702322458773) (lf 864790095776448564) (lf 134702322458773) (lf 134702322458773)) (node (lf 6241820701) (lf 972867689868099620) (lf 6241820701) (lf 6241820701)) (node (lf 3162407) (lf 114359142055956) (lf 3162407) (lf 3162407))) (node (node (lf 963853893275631750) (lf 6420241635954756255760) (lf 963853893275631750) (lf 963853893275631750)) (node (lf 499757) (lf 864790089333997620) (lf 499757) (lf 499757)) (node (lf 16443613413) (lf 972885282054144068) (lf 16443613413) (lf 16443613413)) (node (lf 3473761) (lf 13288898596) (lf 3473761) (lf 3473761)))) (node (node (node (lf 2483200005) (lf 878307490654584856) (lf 1153030367264899108) (lf 2483200005)) (node (lf 99517413499013) (lf 963853888912949272) (lf 99517413499013) (lf 99517413499013)) (node (lf 15101206673) (lf 972862741059141644) (lf 15101206673) (lf 15101206673)) (node (lf 9224480056519836713138) (lf 127552476479496) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 80999653353768227677749252) (lf 123158389915744) (lf 9076770976141740277840) (lf 80999653353768227677749252)) (node (lf 26941189316623) (lf 954855490583167006) (lf 26941189316623) (lf 26941189316623)) (node (lf 53332287348821) (lf 108862054252566) (lf 53332287348821) (lf 53332287348821)) (node (lf 2105569) (lf 13288701964) (lf 2105569) (lf 2105569))) (node (node (lf 7748434236364146507923) (lf 14227767363) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 1396146674166186006) (lf 14362673238) (lf 1396146674166186006) (lf 1396146674166186006)) (node (lf 141302345490649) (lf 1130504672680280102) (lf 141302345490649) (lf 141302345490649)) (node (lf 3506485) (lf 7231952420594004721684) (lf 3506485) (lf 3506485))) (node (node (lf 10330573028832560988180) (lf 7822230214356251344912) (lf 10330573028832560988180) (lf 10330573028832560988180)) (node (lf 11806492703664571351088) (lf 963875879145504832) (lf 11806492703664571351088) (lf 11806492703664571351088)) (node (lf 16577847527) (lf 138004280164456) (lf 16577847527) (lf 16577847527)) (node (lf 3244397) (lf 140748629475366) (lf 3244397) (lf 3244397)))) (node (node (node (lf 1543577607) (lf 810737553593761820) (lf 1044942872669356080) (lf 1543577607)) (node (lf 101716168335525) (lf 8264852999531353325596) (lf 101716168335525) (lf 101716168335525)) (node (lf 64327403610133) (lf 1130493675953225742) (lf 64327403610133) (lf 64327403610133)) (node (lf 974951) (lf 1152996279987863560) (lf 974951) (lf 974951))) (node (node (lf 1171471) (lf 810743601377476654) (lf 1171471) (lf 1171471)) (node (lf 1071961176664227982) (lf 8264925058224903012382) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 123709622509721) (lf 1269808) (lf 123709622509721) (lf 123709622509721)) (node (lf 3178761) (lf 891795199121080334) (lf 3178761) (lf 3178761))) (node (node (lf 86321931657349) (lf 6346364587667236257808) (lf 86321931657349) (lf 86321931657349)) (node (lf 12953526441) (lf 105564659515436) (lf 12953526441) (lf 12953526441)) (node (lf 876611) (lf 138001057775664) (lf 876611) (lf 876611)) (node (lf 3522881) (lf 13288783894) (lf 3522881) (lf 3522881))) (node (node (lf 972878684850667656) (lf 702645109585575960) (lf 972878684850667656) (lf 972878684850667656)) (node (lf 1663171) (lf 1130480481410842632) (lf 1663171) (lf 1663171)) (node (lf 1908965) (lf 1130538760359821392) (lf 1908965) (lf 1908965)) (node (lf 3416479) (lf 135252279214136) (lf 3416479) (lf 3416479)))) (node (node (node (lf 40133852274697) (lf 1008913529384468508) (lf 936857587298205764) (lf 40133852274697)) (node (lf 3154485291) (lf 6641611578635998052380) (lf 3154485291) (lf 3154485291)) (node (lf 134704470204565) (lf 698140415546802196) (lf 134704470204565) (lf 134704470204565)) (node (lf 17248985273) (lf 1044943974328762376) (lf 17248985273) (lf 17248985273))) (node (node (lf 783713206245908618) (lf 12080144436) (lf 783713206245908618) (lf 783713206245908618)) (node (lf 64325255864357) (lf 8265096195010743402526) (lf 64325255864357) (lf 64325255864357)) (node (lf 1810587) (lf 15973179502) (lf 1810587) (lf 1810587)) (node (lf 3391773) (lf 8560172033800502018062) (lf 3391773) (lf 3391773))) (node (node (lf 1237015) (lf 6346391609265000529936) (lf 1237015) (lf 1237015)) (node (lf 1466539) (lf 7822230230848925761582) (lf 1466539) (lf 1466539)) (node (lf 1990819) (lf 882806692436803640) (lf 1990819) (lf 1990819)) (node (lf 3408215) (lf 891813891355901974) (lf 3408215) (lf 3408215))) (node (node (lf 990878240020267148) (lf 864783497632940056) (lf 990878240020267148) (lf 990878240020267148)) (node (lf 126457193447558) (lf 1130511267736879112) (lf 126457193447558) (lf 126457193447558)) (node (lf 1957999) (lf 6789032397843495747592) (lf 1957999) (lf 1957999)) (node (lf 734173610343907344) (lf 16510402678) (lf 734173610343907344) (lf 734173610343907344)))))) (node (node (node (node (node (lf 548869) (lf 810727102260609040) (lf 134154378182736) (lf 548869)) (node (lf 1288046537603203086) (lf 1008898685709058072) (lf 1288046537603203086) (lf 1288046537603203086)) (node (lf 44535120437257) (lf 972862740790706184) (lf 44535120437257) (lf 44535120437257)) (node (lf 909359) (lf 78074452492296) (lf 909359) (lf 909359))) (node (node (lf 9740205143287027277828) (lf 783715955963707422) (lf 1153030369412382788) (lf 9740205143287027277828)) (node (lf 15772000427) (lf 7895990175650529263644) (lf 15772000427) (lf 15772000427)) (node (lf 9003002017000365523092) (lf 738675560972320788) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 17248886969) (lf 1153030365385850888) (lf 17248886969) (lf 17248886969))) (node (node (lf 26939175854093) (lf 1008905279020367907) (lf 26939175854093) (lf 26939175854093)) (node (lf 93091568025198314593337364) (lf 94569274867756) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 1728715) (lf 17181925504) (lf 1728715) (lf 1728715)) (node (lf 3408159) (lf 82473304375316) (lf 3408159) (lf 3408159))) (node (node (lf 5838725143) (lf 86871082516496) (lf 5838725143) (lf 5838725143)) (node (lf 2056347) (lf 7822284274044454305838) (lf 2056347) (lf 2056347)) (node (lf 7047258149) (lf 972878684984377400) (lf 7047258149) (lf 7047258149)) (node (lf 3211609) (lf 972886381230227478) (lf 3211609) (lf 3211609)))) (node (node (node (lf 1335443) (lf 734173610880778264) (lf 135256305746036) (lf 1335443)) (node (lf 1466531) (lf 98966247473176) (lf 1466531) (lf 1466531)) (node (lf 7449698319) (lf 747682759690207244) (lf 7449698319) (lf 7449698319)) (node (lf 130857723298000) (lf 7674521149379438624776) (lf 130857723298000) (lf 130857723298000))) (node (node (lf 5033271307) (lf 94569275613228) (lf 1153035867104739408) (lf 5033271307)) (node (lf 130304812884133) (lf 116558702215196) (lf 130304812884133) (lf 130304812884133)) (node (lf 119311441649815) (lf 1130538756333289492) (lf 119311441649815) (lf 119311441649815)) (node (lf 8658018415) (lf 9445795890026731372552) (lf 8658018415) (lf 8658018415))) (node (node (lf 79724123619464) (lf 1008913531800387648) (lf 79724123619464) (lf 79724123619464)) (node (lf 9002857884217955877012) (lf 1008905283852566580) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 123160135106716) (lf 1130533259848810532) (lf 123160135106716) (lf 123160135106716)) (node (lf 3326251) (lf 135249863294996) (lf 3326251) (lf 3326251))) (node (node (lf 31337759301653) (lf 7822194185559232315408) (lf 31337759301653) (lf 31337759301653)) (node (lf 12685058221) (lf 12080185396) (lf 12685058221) (lf 12685058221)) (node (lf 15369543845) (lf 1071964473856475204) (lf 15369543845) (lf 15369543845)) (node (lf 3195235) (lf 135250937036836) (lf 3195235) (lf 3195235)))) (node (node (node (lf 11074084997) (lf 10201096216) (lf 972886382303969318) (lf 11074084997)) (node (lf 8412526037914533249156) (lf 8265096191712208519192) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 16309199059) (lf 1130533258238197772) (lf 16309199059) (lf 16309199059)) (node (lf 7852433461) (lf 140746616209416) (lf 7852433461) (lf 7852433461))) (node (node (lf 95118293049483) (lf 864785697394393132) (lf 9445831958406169002064) (lf 95118293049483)) (node (lf 61026049810447) (lf 774706002158518302) (lf 61026049810447) (lf 61026049810447)) (node (lf 48934106505241) (lf 1044920335768289302) (lf 48934106505241) (lf 48934106505241)) (node (lf 3187075) (lf 140746884644876) (lf 3187075) (lf 3187075))) (node (node (lf 46731190542357) (lf 15033172035) (lf 46731190542357) (lf 46731190542357)) (node (lf 4362543157) (lf 6641611587432091074604) (lf 4362543157) (lf 4362543157)) (node (lf 141302345441489) (lf 1130517866820010022) (lf 141302345441489) (lf 141302345441489)) (node (lf 3522871) (lf 891820488291549204) (lf 3522871) (lf 3522871))) (node (node (lf 119307280507029) (lf 8265006115321614434320) (lf 119307280507029) (lf 119307280507029)) (node (lf 106115624304824) (lf 7896161332227578953792) (lf 106115624304824) (lf 106115624304824)) (node (lf 15503777959) (lf 134153707413620) (lf 15503777959) (lf 15503777959)) (node (lf 3482023) (lf 15838576688) (lf 3482023) (lf 3482023)))) (node (node (node (lf 9597689991) (lf 107212853280796) (lf 1153049056546455600) (lf 9597689991)) (node (lf 128104447402121) (lf 954855490448949276) (lf 128104447402121) (lf 128104447402121)) (node (lf 102762974726246480931749908) (lf 138001998004238) (lf 102762974726246480931749908) (lf 102762974726246480931749908)) (node (lf 17249001717) (lf 8560117987306438590472) (lf 17249001717) (lf 17249001717))) (node (node (lf 81604190059559036492267526) (lf 11678277678) (lf 81604190059559036492267526) (lf 81604190059559036492267526)) (node (lf 1369121227842879504) (lf 864777994706092062) (lf 1369121227842879504) (lf 1369121227842879504)) (node (lf 15101272217) (lf 13154607172) (lf 15101272217) (lf 15101272217)) (node (lf 3178765) (lf 13288718350) (lf 3178765) (lf 3178765))) (node (node (lf 117110136316053) (lf 83572547584016) (lf 117110136316053) (lf 117110136316053)) (node (lf 417835) (lf 954857684640268332) (lf 417835) (lf 417835)) (node (lf 1925349) (lf 114359611818032) (lf 1925349) (lf 1925349)) (node (lf 3408201) (lf 140747555733526) (lf 3408201) (lf 3408201))) (node (node (lf 1286299) (lf 6346391613663047041048) (lf 1286299) (lf 1286299)) (node (lf 11953940559313576148996) (lf 1130485978969063432) (lf 11953940559313576148996) (lf 11953940559313576148996)) (node (lf 7315742763) (lf 1130537661385048152) (lf 7315742763) (lf 7315742763)) (node (lf 3383707) (lf 127556503011396) (lf 3383707) (lf 3383707))))) (node (node (node (node (lf 1106053) (lf 89619861930000) (lf 129756868477016) (lf 1106053)) (node (lf 855771350710796430) (lf 7822194189957278826520) (lf 855771350710796430) (lf 855771350710796430)) (node (lf 57730333810761) (lf 1071941932593037320) (lf 57730333810761) (lf 57730333810761)) (node (lf 16040960233) (lf 891790800671850504) (lf 16040960233) (lf 16040960233))) (node (node (lf 84122371432581) (lf 864777994370547742) (lf 9445669822222513602628) (lf 84122371432581)) (node (lf 1417261) (lf 98966515908636) (lf 1417261) (lf 1417261)) (node (lf 65426915254295) (lf 828747553519894548) (lf 65426915254295) (lf 65426915254295)) (node (lf 1153056760913526968) (lf 9076734907762302648328) (lf 1153056760913526968) (lf 1153056760913526968))) (node (node (lf 44533509398543) (lf 107215269199936) (lf 44533509398543) (lf 44533509398543)) (node (lf 134702591025331) (lf 810743601713020974) (lf 134702591025331) (lf 134702591025331)) (node (lf 1663131) (lf 137999715532836) (lf 1663131) (lf 1663131)) (node (lf 3522847) (lf 9002686729286012026900) (lf 3522847) (lf 3522847))) (node (node (lf 118208171548823) (lf 783718703803252752) (lf 118208171548823) (lf 118208171548823)) (node (lf 4362575917) (lf 963865983540854830) (lf 4362575917) (lf 4362575917)) (node (lf 7852564549) (lf 1107986673805738040) (lf 7852564549) (lf 7852564549)) (node (lf 3440987) (lf 8560262110191096102934) (lf 3440987) (lf 3440987)))) (node (node (node (lf 872488965) (lf 774708756306296856) (lf 9002758795676143108132) (lf 872488965)) (node (lf 10773348923200854310916) (lf 864774696171208728) (lf 10773348923200854310916) (lf 10773348923200854310916)) (node (lf 183625824419854) (lf 828747552983023628) (lf 183625824419854) (lf 183625824419854)) (node (lf 7986913395) (lf 90169080578056) (lf 7986913395) (lf 7986913395))) (node (node (lf 13624270987) (lf 105564391891008) (lf 1153040265151250520) (lf 13624270987)) (node (lf 1062944631225090188) (lf 8265096193911231774748) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 9076798002144061571270) (lf 738675561106538518) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 25636634734) (lf 7969633027961332547596) (lf 25636634734) (lf 25636634734))) (node (node (lf 114358941221000) (lf 116559171977288) (lf 114358941221000) (lf 114358941221000)) (node (lf 7986421811) (lf 963875884648546368) (lf 7986421811) (lf 7986421811)) (node (lf 1843297) (lf 1130537657895387172) (lf 1843297) (lf 1843297)) (node (lf 3178801) (lf 7231862348601457147924) (lf 3178801) (lf 3178801))) (node (node (lf 48932092846103) (lf 783705504831881232) (lf 48932092846103) (lf 48932092846103)) (node (lf 12953575583) (lf 117659824472116) (lf 12953575583) (lf 12953575583)) (node (lf 7986815079) (lf 1107993270875504708) (lf 7986815079) (lf 7986815079)) (node (lf 3178857) (lf 107763280150566) (lf 3178857) (lf 3178857)))) (node (node (node (lf 13221601413) (lf 963859940656201752) (lf 8707836071577133973542) (lf 13221601413)) (node (lf 96218610196615) (lf 6420178592157042720796) (lf 96218610196615) (lf 96218610196615)) (node (lf 16309182611) (lf 1107970729880502284) (lf 16309182611) (lf 16309182611)) (node (lf 16443547861) (lf 9445471630853560107016) (lf 16443547861) (lf 16443547861))) (node (node (lf 95118293049477) (lf 11543273516) (lf 9445795934007196483672) (lf 95118293049477)) (node (lf 11142328842320922066958) (lf 8264916051025648255006) (lf 11142328842320922066958) (lf 11142328842320922066958)) (node (lf 53332287234073) (lf 1130538756467507222) (lf 53332287234073) (lf 53332287234073)) (node (lf 3260675) (lf 891820487754678284) (lf 3260675) (lf 3260675))) (node (node (lf 83418980840614172431630340) (lf 1008922871206674467) (lf 83418980840614172431630340) (lf 83418980840614172431630340)) (node (lf 106115288703145) (lf 7895990184446622285868) (lf 106115288703145) (lf 106115288703145)) (node (lf 1153045214564909264) (lf 1130531060959739942) (lf 1153045214564909264) (lf 1153045214564909264)) (node (lf 3522875) (lf 1044943975134068756) (lf 3522875) (lf 3522875))) (node (node (lf 119307280490633) (lf 117657408552976) (lf 119307280490633) (lf 119307280490633)) (node (lf 140750441922744) (lf 14362001480) (lf 140750441922744) (lf 140750441922744)) (node (lf 1621353597059760200) (lf 1130522267685158992) (lf 1621353597059760200) (lf 1621353597059760200)) (node (lf 3277173) (lf 107764488110136) (lf 3277173) (lf 3277173)))) (node (node (node (lf 10134610055) (lf 954852741669879836) (lf 936857586492899384) (lf 10134610055)) (node (lf 128105521160329) (lf 6641602571436743295004) (lf 128105521160329) (lf 128105521160329)) (node (lf 117112149942421) (lf 1130522263255973902) (lf 117112149942421) (lf 117112149942421)) (node (lf 17249001689) (lf 8560172030501967134728) (lf 17249001689) (lf 17249001689))) (node (node (lf 96216999387271) (lf 1008901984982138926) (lf 96216999387271) (lf 96216999387271)) (node (lf 16308936883) (lf 10603790366) (lf 16308936883) (lf 16308936883)) (node (lf 680011) (lf 2056390) (lf 680011) (lf 680011)) (node (lf 3162383) (lf 129751902421006) (lf 3162383) (lf 3162383))) (node (node (lf 117110136283269) (lf 6420169578360718196752) (lf 117110136283269) (lf 117110136283269)) (node (lf 1548459) (lf 123156845821996) (lf 1548459) (lf 1548459)) (node (lf 1925351) (lf 129752774836272) (lf 1925351) (lf 1925351)) (node (lf 3457359) (lf 9002749780780306956310) (lf 3457359) (lf 3457359))) (node (node (lf 1286173) (lf 711652308840333336) (lf 1286173) (lf 1286173)) (node (lf 116561454579844) (lf 1130493675550572552) (lf 116561454579844) (lf 116561454579844)) (node (lf 16040943787) (lf 1130534364192292972) (lf 16040943787) (lf 16040943787)) (node (lf 3506559) (lf 140750642741316) (lf 3506559) (lf 3506559))))) (node (node (node (node (lf 1597573) (lf 9664225296) (lf 129757942218856) (lf 1597573)) (node (lf 8191210140077751713934) (lf 7084333434206809341976) (lf 8191210140077751713934) (lf 8191210140077751713934)) (node (lf 12101460473106039078920) (lf 1107970729612066824) (lf 12101460473106039078920) (lf 12101460473106039078920)) (node (lf 16040927441) (lf 81372987424776) (lf 16040927441) (lf 16040927441))) (node (node (lf 6198790635083801870468) (lf 10603749406) (lf 8707908145663846449220) (lf 6198790635083801870468)) (node (lf 59926403964941) (lf 864776895194464284) (lf 59926403964941) (lf 59926403964941)) (node (lf 12618104419557713788950) (lf 138001998053396) (lf 12618104419557713788950) (lf 12618104419557713788950)) (node (lf 1153055660596461752) (lf 9002983960264349253640) (lf 1153055660596461752) (lf 1153055660596461752))) (node (node (lf 44533509398537) (lf 954868685058244672) (lf 44533509398537) (lf 44533509398537)) (node (lf 134702591025317) (lf 954858789789138990) (lf 134702591025317) (lf 134702591025317)) (node (lf 794717) (lf 1130511269615927332) (lf 794717) (lf 794717)) (node (lf 3260709) (lf 101165002326036) (lf 3260709) (lf 3260709))) (node (node (lf 711652314142883974) (lf 11275468816) (lf 711652314142883974) (lf 711652314142883974)) (node (lf 4094074909) (lf 7896161322331974303790) (lf 4094074909) (lf 4094074909)) (node (lf 16443580645) (lf 138001998446660) (lf 16443580645) (lf 16443580645)) (node (lf 3375457) (lf 11006246948) (lf 3375457) (lf 3375457)))) (node (node (node (lf 1409392645) (lf 878300893584719896) (lf 972886382169751588) (lf 1409392645)) (node (lf 125905692598437) (lf 8265006119719660945432) (lf 125905692598437) (lf 125905692598437)) (node (lf 6510223377) (lf 138001997987852) (lf 6510223377) (lf 6510223377)) (node (lf 16577880275) (lf 13288669192) (lf 16577880275) (lf 16577880275))) (node (node (lf 24740957888523) (lf 116559508168788) (lf 1153049061244272744) (lf 24740957888523)) (node (lf 1433647) (lf 864783498035593246) (lf 1433647) (lf 1433647)) (node (lf 9076798002144061472918) (lf 85222217875478) (lf 9076798002144061472918) (lf 9076798002144061472918)) (node (lf 1056833) (lf 90169349013516) (lf 1056833) (lf 1056833))) (node (node (lf 14161191059) (lf 117660831105096) (lf 14161191059) (lf 14161191059)) (node (lf 3422871575) (lf 117659019165768) (lf 3422871575) (lf 3422871575)) (node (lf 1585337444088905808) (lf 91262686642203) (lf 1585337444088905808) (lf 1585337444088905808)) (node (lf 3375413) (lf 9002758786880050085908) (lf 3375413) (lf 3375413))) (node (node (lf 48932092846089) (lf 7084360451406527102992) (lf 48932092846089) (lf 48932092846089)) (node (lf 35738222010417) (lf 8265105214304626065460) (lf 35738222010417) (lf 35738222010417)) (node (lf 16577798375) (lf 118760544624728) (lf 16577798375) (lf 16577798375)) (node (lf 3342697) (lf 129753513033766) (lf 3342697) (lf 3342697)))) (node (node (node (lf 7231862348606289805445) (lf 711654507528044572) (lf 936849882931986480) (lf 7231862348606289805445)) (node (lf 8486285992611741450374) (lf 86871887822876) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 64327135158293) (lf 10403037198) (lf 64327135158293) (lf 64327135158293)) (node (lf 2023543) (lf 108860778348552) (lf 2023543) (lf 2023543))) (node (node (lf 774704907479523466) (lf 1008900885470511148) (lf 9445831973799331790956) (lf 774704907479523466)) (node (lf 1071961176664260774) (lf 95668115193886) (lf 1071961176664260774) (lf 1071961176664260774)) (node (lf 14564384981) (lf 11141341222) (lf 14564384981) (lf 14564384981)) (node (lf 3482023) (lf 1153030365654286348) (lf 3482023) (lf 3482023))) (node (node (lf 99516339626131) (lf 5756068777307456864272) (lf 99516339626131) (lf 99516339626131)) (node (lf 12416622761) (lf 98967589650476) (lf 12416622761) (lf 12416622761)) (node (lf 827427) (lf 1107976778201088038) (lf 827427) (lf 827427)) (node (lf 3440961) (lf 9445831925420820168724) (lf 3440961) (lf 3440961))) (node (node (lf 972861642219094152) (lf 756690509505986584) (lf 972861642219094152) (lf 972861642219094152)) (node (lf 680003) (lf 123159664394326) (lf 680003) (lf 680003)) (node (lf 1908967) (lf 1071971070926241872) (lf 1908967) (lf 1908967)) (node (lf 3219847) (lf 127555697705016) (lf 3219847) (lf 3219847)))) (node (node (node (lf 13355901063) (lf 963877533110681628) (lf 7969930289725995352120) (lf 13355901063)) (node (lf 1044936279962468488) (lf 7822194192156302082076) (lf 1044936279962468488) (lf 1044936279962468488)) (node (lf 134704738771093) (lf 1130534357884059662) (lf 134704738771093) (lf 134704738771093)) (node (lf 16577667257) (lf 9445615746041636225032) (lf 16577667257) (lf 16577667257))) (node (node (lf 6420178585566483398790) (lf 98966985834548) (lf 6420178585566483398790) (lf 6420178585566483398790)) (node (lf 31339638579221) (lf 116558836432926) (lf 31339638579221) (lf 31339638579221)) (node (lf 1810643) (lf 15570526312) (lf 1810643) (lf 1810643)) (node (lf 3424537) (lf 828740400520232974) (lf 3424537) (lf 3424537))) (node (node (lf 7822230218758660702340) (lf 85771570872336) (lf 7822230218758660702340) (lf 7822230218758660702340)) (node (lf 1564843) (lf 7084360467899201519662) (lf 1564843) (lf 1564843)) (node (lf 1990891) (lf 138005084799024) (lf 1990891) (lf 1990891)) (node (lf 3424597) (lf 828744798566744086) (lf 3424597) (lf 3424597))) (node (node (lf 85837127663780156267462668) (lf 8264852997332330070040) (lf 85837127663780156267462668) (lf 85837127663780156267462668)) (node (lf 127008023044231) (lf 828747552714588168) (lf 127008023044231) (lf 127008023044231)) (node (lf 15906726061) (lf 1130538762373087342) (lf 15906726061) (lf 15906726061)) (node (lf 878285499884830736) (lf 15839314028) (lf 878285499884830736) (lf 878285499884830736))))) (node (node (node (node (lf 1597575) (lf 963849490866397200) (lf 134156257230956) (lf 1597575)) (node (lf 417827) (lf 7895990173451506008088) (lf 417827) (lf 417827)) (node (lf 128656485138570) (lf 698140415009931276) (lf 128656485138570) (lf 128656485138570)) (node (lf 17248919761) (lf 9445399573259522048008) (lf 17248919761) (lf 17248919761))) (node (node (lf 756688309946753158) (lf 1008893184392323102) (lf 972891882009591888) (lf 756688309946753158)) (node (lf 59926403915789) (lf 8265006121918684200988) (lf 59926403915789) (lf 59926403915789)) (node (lf 119311441748119) (lf 1044920335634071572) (lf 119311441748119) (lf 119311441748119)) (node (lf 1711438234930479164) (lf 8781695088973470040072) (lf 1711438234930479164) (lf 1711438234930479164))) (node (node (lf 79724190736521) (lf 963875879145463872) (lf 79724190736521) (lf 79724190736521)) (node (lf 6936804533563976614036) (lf 98967321378868) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 761885) (lf 1130522264732368932) (lf 761885) (lf 761885)) (node (lf 3211559) (lf 118757188632596) (lf 3211559) (lf 3211559))) (node (node (lf 963857191877664902) (lf 6641602564839673528336) (lf 963857191877664902) (lf 963857191877664902)) (node (lf 499741) (lf 105565196386356) (lf 499741) (lf 499741)) (node (lf 15906676933) (lf 1130522266879852612) (lf 15906676933) (lf 15906676933)) (node (lf 3490145) (lf 114360215797796) (lf 3490145) (lf 3490145)))) (node (node (node (lf 4630683653) (lf 89620398800920) (lf 1153012772662280230) (lf 4630683653)) (node (lf 125906229502117) (lf 116558433779736) (lf 125906229502117) (lf 125906229502117)) (node (lf 15034097808) (lf 1130522263121756172) (lf 15034097808) (lf 15034097808)) (node (lf 2007157) (lf 129751499767816) (lf 2007157) (lf 2007157))) (node (node (lf 9887652990688889487364) (lf 783720896249823267) (lf 9445705857616602398800) (lf 9887652990688889487364)) (node (lf 61026184060967) (lf 963862689837924382) (lf 61026184060967) (lf 61026184060967)) (node (lf 48934106603593) (lf 138001998069782) (lf 48934106603593) (lf 48934106603593)) (node (lf 2105537) (lf 114358605185036) (lf 2105537) (lf 2105537))) (node (node (lf 1220629) (lf 14228676692) (lf 1220629) (lf 1220629)) (node (lf 1396180759429398566) (lf 15033761888) (lf 1396180759429398566) (lf 1396180759429398566)) (node (lf 141302345490641) (lf 882796796832153638) (lf 141302345490641) (lf 141302345490641)) (node (lf 3522869) (lf 891813891221684244) (lf 3522869) (lf 3522869))) (node (node (lf 10330573028832560988168) (lf 8264952072126085890064) (lf 10330573028832560988168) (lf 10330573028832560988168)) (node (lf 1441222253865304120) (lf 1008911876090298432) (lf 1441222253865304120) (lf 1441222253865304120)) (node (lf 16040911047) (lf 129755660902508) (lf 16040911047) (lf 16040911047)) (node (lf 3260781) (lf 12348489776) (lf 3260781) (lf 3260781)))) (node (node (node (lf 2617319431) (lf 864780749122306076) (lf 118760544075824) (lf 2617319431)) (node (lf 92919941079177) (lf 783718704608559132) (lf 92919941079177) (lf 92919941079177)) (node (lf 64327135043605) (lf 747682759824424974) (lf 64327135043605) (lf 64327135043605)) (node (lf 974935) (lf 7231952413996934955016) (lf 974935) (lf 974935))) (node (node (lf 25840603766799) (lf 864786790463569966) (lf 25840603766799) (lf 25840603766799)) (node (lf 35737416622125) (lf 810734799177547806) (lf 35737416622125) (lf 35737416622125)) (node (lf 14564384921) (lf 2056240) (lf 14564384921) (lf 14564384921)) (node (lf 3211529) (lf 91268994875406) (lf 3211529) (lf 3211529))) (node (node (lf 99516339658901) (lf 6420151563962208682000) (lf 99516339658901) (lf 99516339658901)) (node (lf 12953526425) (lf 7822284272944942678060) (lf 12953526425) (lf 12953526425)) (node (lf 942147) (lf 107762541953072) (lf 942147) (lf 942147)) (node (lf 3547567) (lf 114359276273686) (lf 3547567) (lf 3547567))) (node (node (lf 972878684850651272) (lf 85772107743256) (lf 972878684850651272) (lf 972878684850651272)) (node (lf 1728707) (lf 698136016694919176) (lf 1728707) (lf 1728707)) (node (lf 15638241449) (lf 1044953871208480856) (lf 15638241449) (lf 15638241449)) (node (lf 3441021) (lf 140749837434936) (lf 3441021) (lf 3441021)))) (node (node (node (lf 9739988966106397196292) (lf 92369916772382) (lf 972886384317235268) (lf 9739988966106397196292)) (node (lf 7181033515) (lf 7084333436405832597532) (lf 7181033515) (lf 7181033515)) (node (lf 9003002018649834406084) (lf 1130485979774369812) (lf 9003002018649834406084) (lf 9003002018649834406084)) (node (lf 16443580633) (lf 1062958372838277128) (lf 16443580633) (lf 16443580633))) (node (node (lf 783713206245908614) (lf 954862087988478004) (lf 783713206245908614) (lf 783713206245908614)) (node (lf 64325255864341) (lf 8265105202209998159902) (lf 64325255864341) (lf 64325255864341)) (node (lf 1827027) (lf 16846274670) (lf 1827027) (lf 1827027)) (node (lf 3440925) (lf 972886380693356558) (lf 3440925) (lf 3440925))) (node (node (lf 2080579607) (lf 6420178585559972954128) (lf 2080579607) (lf 2080579607)) (node (lf 1466523) (lf 7896017207143898185774) (lf 1466523) (lf 1466523)) (node (lf 8929278100447367282850) (lf 1130511270958104632) (lf 8929278100447367282850) (lf 8929278100447367282850)) (node (lf 3424599) (lf 891820488425766934) (lf 3424599) (lf 3424599))) (node (node (lf 990895282651873428) (lf 92369177870360) (lf 990895282651873428) (lf 990895282651873428)) (node (lf 1035945575395639430) (lf 108862054137864) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 909419) (lf 7231754255613330292744) (lf 909419) (lf 909419)) (node (lf 711647910458277904) (lf 17181491328) (lf 711647910458277904) (lf 711647910458277904)))))) (node (node (node (node (node (lf 90119) (lf 864780748316999696) (lf 135253889826896) (lf 90119)) (node (lf 157232243359766) (lf 6420241640352802766872) (lf 157232243359766) (lf 157232243359766)) (node (lf 57730333745221) (lf 1130522262853320712) (lf 57730333745221) (lf 57730333745221)) (node (lf 16040943791) (lf 6124958618387998687240) (lf 16040943791) (lf 16040943791))) (node (node (lf 84122371432583) (lf 810737553727979550) (lf 7969930296323065118788) (lf 84122371432583)) (node (lf 11745452171) (lf 8264925057125391384604) (lf 11745452171) (lf 11745452171)) (node (lf 9003002018649834291348) (lf 1130493676355878932) (lf 9003002018649834291348) (lf 9003002018649834291348)) (node (lf 17248755897) (lf 7969930263337716285448) (lf 17248755897) (lf 17248755897))) (node (node (lf 44531361898509) (lf 1008905283517022260) (lf 44531361898509) (lf 44531361898509)) (node (lf 93091568025196665124454420) (lf 11544100908) (lf 93091568025196665124454420) (lf 93091568025196665124454420)) (node (lf 2056403) (lf 747687708499165220) (lf 2056403) (lf 2056403)) (node (lf 3440927) (lf 6051207677487115059220) (lf 3440927) (lf 3440927))) (node (node (lf 87421443301523) (lf 7822131135164449013776) (lf 87421443301523) (lf 87421443301523)) (node (lf 9224227824150015983770) (lf 7896071250339426730030) (lf 9224227824150015983770) (lf 9224227824150015983770)) (node (lf 7852630117) (lf 1130522266074546232) (lf 7852630117) (lf 7852630117)) (node (lf 3277145) (lf 1044943975268286486) (lf 3277145) (lf 3277145)))) (node (node (node (lf 1597587) (lf 711652308504789016) (lf 140753863966836) (lf 1597587)) (node (lf 1351717) (lf 7822230218754297856024) (lf 1351717) (lf 1351717)) (node (lf 183623811153934) (lf 1130494775330652172) (lf 183623811153934) (lf 183623811153934)) (node (lf 140753462198480) (lf 7969669054559328321544) (lf 140753462198480) (lf 140753462198480))) (node (node (lf 9597722763) (lf 95668787241006) (lf 1044953874094162008) (lf 9597722763)) (node (lf 130303739076749) (lf 117658213859356) (lf 130303739076749) (lf 130303739076749)) (node (lf 135804116164759) (lf 10066550806) (lf 135804116164759) (lf 135804116164759)) (node (lf 210015311806574) (lf 9445831918823750402056) (lf 210015311806574) (lf 210015311806574))) (node (node (lf 936828446616682632) (lf 1335368) (lf 936828446616682632) (lf 936828446616682632)) (node (lf 9002857885867424645268) (lf 105564391145536) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 15101321431) (lf 1071946881670430756) (lf 15101321431) (lf 15101321431)) (node (lf 3375405) (lf 140747421515796) (lf 3375405) (lf 3375405))) (node (node (lf 48929945346069) (lf 8264916043329066860560) (lf 48929945346069) (lf 48929945346069)) (node (lf 12685058205) (lf 954862082686779444) (lf 12685058205) (lf 12685058205)) (node (lf 9003074085041038983332) (lf 1130534361507938372) (lf 9003074085041038983332) (lf 9003074085041038983332)) (node (lf 3228003) (lf 140748495257636) (lf 3228003) (lf 3228003)))) (node (node (node (lf 13221568645) (lf 13087473688) (lf 1153030367399116838) (lf 13221568645)) (node (lf 8412526040113556504708) (lf 8265105198911463276568) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 14295916691) (lf 1071941932861472780) (lf 14295916691) (lf 14295916691)) (node (lf 13724904574675183108148) (lf 891802895299936264) (lf 13724904574675183108148) (lf 13724904574675183108148))) (node (node (lf 86321394720901) (lf 878307491996762156) (lf 8707908156658962727000) (lf 86321394720901)) (node (lf 61026049777679) (lf 94568603549726) (lf 61026049777679) (lf 61026049777679)) (node (lf 53332287332425) (lf 1130533258909286422) (lf 53332287332425) (lf 53332287332425)) (node (lf 3195139) (lf 7674584201973245181964) (lf 3195139) (lf 3195139))) (node (node (lf 46732801155093) (lf 15033983072) (lf 46732801155093) (lf 46732801155093)) (node (lf 3825639449) (lf 783720897994670124) (lf 3825639449) (lf 3825639449)) (node (lf 1013431976714764496) (lf 972868789379727398) (lf 1013431976714764496) (lf 1013431976714764496)) (node (lf 3359035) (lf 7969876226739257507860) (lf 3359035) (lf 3359035))) (node (node (lf 101715094462601) (lf 9664266256) (lf 101715094462601) (lf 101715094462601)) (node (lf 1153027620231151800) (lf 8265096213702441074752) (lf 1153027620231151800) (lf 1153027620231151800)) (node (lf 9076870068535266164902) (lf 138005085470836) (lf 9076870068535266164902) (lf 9076870068535266164902)) (node (lf 3178869) (lf 15972810800) (lf 3178869) (lf 3178869)))) (node (node (node (lf 10134560903) (lf 10940022812) (lf 891820490707468344) (lf 10134560903)) (node (lf 101716168319113) (lf 963862689703706652) (lf 101716168319113) (lf 101716168319113)) (node (lf 119311307530437) (lf 936833944174329870) (lf 119311307530437) (lf 119311307530437)) (node (lf 16577896681) (lf 891820487486242824) (lf 16577896681) (lf 16577896681))) (node (node (lf 87420906365067) (lf 11677491246) (lf 87420906365067) (lf 87420906365067)) (node (lf 1466419) (lf 105563719991326) (lf 1466419) (lf 1466419)) (node (lf 1008925627905638552) (lf 16845930564) (lf 1008925627905638552) (lf 1008925627905638552)) (node (lf 3195149) (lf 114358739402766) (lf 3195149) (lf 3195149))) (node (node (lf 99516339626117) (lf 7822104113566684741648) (lf 99516339626117) (lf 99516339626117)) (node (lf 1414163271698956314) (lf 963864884029227052) (lf 1414163271698956314) (lf 1414163271698956314)) (node (lf 1990885) (lf 138002668585008) (lf 1990885) (lf 1990885)) (node (lf 3457353) (lf 6125057705276382412822) (lf 3457353) (lf 3457353))) (node (node (lf 1302683) (lf 6420178589958019465240) (lf 1302683) (lf 1302683)) (node (lf 97926681115941660810297348) (lf 10402988040) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 16040960235) (lf 1130538760896692312) (lf 16040960235) (lf 16040960235)) (node (lf 3408255) (lf 129755526299716) (lf 3408255) (lf 3408255))))) (node (node (node (node (lf 1138821) (lf 79169669586960) (lf 130856380121176) (lf 1138821)) (node (lf 999886538786652302) (lf 7895981166252251250712) (lf 999886538786652302) (lf 999886538786652302)) (node (lf 48933703852041) (lf 1130534357481406472) (lf 48933703852041) (lf 48933703852041)) (node (lf 17248936173) (lf 7969633025762309292040) (lf 17248936173) (lf 17248936173))) (node (node (lf 92918464454789) (lf 86866250981406) (lf 8560262135479863541828) (lf 92918464454789)) (node (lf 26941055131685) (lf 7822230220953321111580) (lf 26941055131685) (lf 26941055131685)) (node (lf 65426781003799) (lf 1130504671472320532) (lf 65426781003799) (lf 65426781003799)) (node (lf 1153056760913395896) (lf 9445669789237164769288) (lf 1153056760913395896) (lf 1153056760913395896))) (node (node (lf 26939175837705) (lf 12886237248) (lf 26939175837705) (lf 26939175837705)) (node (lf 99517816152213) (lf 864786797241565230) (lf 99517816152213) (lf 99517816152213)) (node (lf 9224371956932425629850) (lf 828752501791981604) (lf 9224371956932425629850) (lf 9224371956932425629850)) (node (lf 3178789) (lf 9076473705580984451092) (lf 3178789) (lf 3178789))) (node (node (lf 118207768879239) (lf 810740301567524880) (lf 118207768879239) (lf 118207768879239)) (node (lf 4362575901) (lf 116559910174766) (lf 4362575901) (lf 4362575901)) (node (lf 7852564517) (lf 1130538758749208632) (lf 7852564517) (lf 7852564517)) (node (lf 3490139) (lf 8707836062781040951318) (lf 3490139) (lf 3490139)))) (node (node (node (lf 1409359877) (lf 878296495538143256) (lf 9076545771971115532324) (lf 1409359877)) (node (lf 10773348927598900822020) (lf 105563317338136) (lf 10773348927598900822020) (lf 10773348927598900822020)) (node (lf 1712209) (lf 882790748511567884) (lf 1712209) (lf 1712209)) (node (lf 16577896691) (lf 9127198728) (lf 16577896691) (lf 16577896691))) (node (node (lf 7453250302387237781643) (lf 107215269986368) (lf 1062977068696698984) (lf 7453250302387237781643)) (node (lf 1062952877763674252) (lf 8265105201110486532124) (lf 1062952877763674252) (lf 1062952877763674252)) (node (lf 8191327264458147414166) (lf 1130493676490096662) (lf 8191327264458147414166) (lf 8191327264458147414166)) (node (lf 25636552814) (lf 81373255860236) (lf 25636552814) (lf 25636552814))) (node (node (lf 1543675923) (lf 116553870278723) (lf 1543675923) (lf 1543675923)) (node (lf 3825524759) (lf 1008911880922333248) (lf 3825524759) (lf 3825524759)) (node (lf 12987084341976316444752) (lf 1107975678689460260) (lf 12987084341976316444752) (lf 12987084341976316444752)) (node (lf 3211569) (lf 7969732111551181389844) (lf 3211569) (lf 3211569))) (node (node (lf 31337759285257) (lf 95667175669776) (lf 31337759285257) (lf 31337759285257)) (node (lf 12819226783) (lf 123157382692916) (lf 12819226783) (lf 12819226783)) (node (lf 7047274535) (lf 1153029267149291588) (lf 7047274535) (lf 7047274535)) (node (lf 3211625) (lf 13288914982) (lf 3211625) (lf 3211625)))) (node (node (node (lf 11074183301) (lf 963853888912908312) (lf 9445705834526858215462) (lf 11074183301)) (node (lf 127005338443943) (lf 6641539521041959993372) (lf 127005338443943) (lf 127005338443943)) (node (lf 8929188018558074372242) (lf 1130538755796418572) (lf 8929188018558074372242) (lf 8929188018558074372242)) (node (lf 16443547829) (lf 9445480638052814864392) (lf 16443547829) (lf 16443547829))) (node (node (lf 6346382602072256233604) (lf 13087637548) (lf 9445840970003470270552) (lf 6346382602072256233604)) (node (lf 131404458746023) (lf 6641611579735509680158) (lf 131404458746023) (lf 131404458746023)) (node (lf 12691792317210438565912) (lf 11006148635) (lf 12691792317210438565912) (lf 12691792317210438565912)) (node (lf 3350935) (lf 7969876222341210996748) (lf 3350935) (lf 3350935))) (node (node (lf 86321931657363) (lf 1008922871206674499) (lf 86321931657363) (lf 86321931657363)) (node (lf 106115288703129) (lf 8264925065921484406828) (lf 106115288703129) (lf 106115288703129)) (node (lf 1153045214430691536) (lf 1130533259983028262) (lf 1153045214430691536) (lf 1153045214430691536)) (node (lf 3350935) (lf 8560262109091584475156) (lf 3350935) (lf 3350935))) (node (node (lf 119309428007061) (lf 123154966773776) (lf 119309428007061) (lf 119309428007061)) (node (lf 140750441906360) (lf 15033172040) (lf 140750441906360) (lf 140750441906360)) (node (lf 1621353597059760200) (lf 1044949473161969744) (lf 1621353597059760200) (lf 1621353597059760200)) (node (lf 3252619) (lf 13289062456) (lf 3252619) (lf 3252619)))) (node (node (node (lf 11208351879) (lf 954848888547205148) (lf 972886383511928888) (lf 11208351879)) (node (lf 828755251310133384) (lf 7084324429206577840156) (lf 828755251310133384) (lf 828755251310133384)) (node (lf 121510599237781) (lf 1044920335231418382) (lf 121510599237781) (lf 121510599237781)) (node (lf 17249001657) (lf 8707745983091911983112) (lf 17249001657) (lf 17249001657))) (node (node (lf 96217938927759) (lf 864790095440904244) (lf 96217938927759) (lf 96217938927759)) (node (lf 16308920467) (lf 954849988058873886) (lf 16308920467) (lf 16308920467)) (node (lf 614427) (lf 13959913552) (lf 614427) (lf 614427)) (node (lf 3457297) (lf 130851414065166) (lf 3457297) (lf 3457297))) (node (node (lf 6641530511650192507012) (lf 6641530507245635469328) (lf 6641530511650192507012) (lf 6641530511650192507012)) (node (lf 1548443) (lf 7896161321232462676012) (lf 1548443) (lf 1548443)) (node (lf 1990887) (lf 138004547862576) (lf 1990887) (lf 1990887)) (node (lf 3293521) (lf 9076536757075279380502) (lf 3293521) (lf 3293521))) (node (node (lf 10478020865789331144716) (lf 86871619387416) (lf 10478020865789331144716) (lf 10478020865789331144716)) (node (lf 125357547602052) (lf 747682759421771784) (lf 125357547602052) (lf 125357547602052)) (node (lf 9224444023324234301610) (lf 1130537662727225452) (lf 9224444023324234301610) (lf 9224444023324234301610)) (node (lf 3539327) (lf 13960265808) (lf 3539327) (lf 3539327))))) (node (node (node (node (lf 1138823) (lf 13087408144) (lf 130857453863016) (lf 1138823)) (node (lf 303139) (lf 783709902878392344) (lf 303139) (lf 303139)) (node (lf 876619) (lf 1130538755527983112) (lf 876619) (lf 876619)) (node (lf 17248936145) (lf 891794099206782984) (lf 17248936145) (lf 17248936145))) (node (node (lf 684626317392527492) (lf 13087522846) (lf 9076843027138708570180) (lf 684626317392527492)) (node (lf 26941055082509) (lf 105563585773596) (lf 26941055082509) (lf 26941055082509)) (node (lf 1540295949653041174) (lf 936833944576983060) (lf 1540295949653041174) (lf 1540295949653041174)) (node (lf 2056435) (lf 9076770936559321677832) (lf 2056435) (lf 2056435))) (node (node (lf 10035244958226898321416) (lf 954868679756505152) (lf 10035244958226898321416) (lf 10035244958226898321416)) (node (lf 134702591025301) (lf 963865989043896366) (lf 134702591025301) (lf 134702591025301)) (node (lf 6510321693) (lf 108862658273316) (lf 6510321693) (lf 6510321693)) (node (lf 3309861) (lf 107762072190996) (lf 3309861) (lf 3309861))) (node (node (lf 7895918115861830975622) (lf 954855489643642896) (lf 7895918115861830975622) (lf 7895918115861830975622)) (node (lf 499765) (lf 8265096203806836424750) (lf 499765) (lf 499765)) (node (lf 15638241477) (lf 936856485035114564) (lf 15638241477) (lf 15638241477)) (node (lf 3408225) (lf 101166076067876) (lf 3408225) (lf 3408225)))) (node (node (node (lf 2483134469) (lf 864780748853870616) (lf 1044943976207810596) (lf 2483134469)) (node (lf 99517145063557) (lf 10201137176) (lf 99517145063557) (lf 99517145063557)) (node (lf 53331750363153) (lf 936833944040112140) (lf 53331750363153) (lf 53331750363153)) (node (lf 16577880243) (lf 114358336749576) (lf 16577880243) (lf 16577880243))) (node (node (lf 15944059559941) (lf 116561320149076) (lf 1153052359779156078) (lf 15944059559941)) (node (lf 26941189349415) (lf 92369580523550) (lf 26941189349415) (lf 26941189349415)) (node (lf 9076798001593970114710) (lf 828747553654112278) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 8657838145) (lf 9395634188) (lf 8657838145) (lf 8657838145))) (node (node (lf 12013723795) (lf 14227767331) (lf 12013723795) (lf 12013723795)) (node (lf 7986372631) (lf 123156577386568) (lf 7986372631) (lf 7986372631)) (node (lf 1585337444088873040) (lf 91269867372582) (lf 1585337444088873040) (lf 1585337444088873040)) (node (lf 3391797) (lf 9076545763175022510100) (lf 3391797) (lf 3391797))) (node (node (lf 10330428896601853558792) (lf 810727102596153360) (lf 10330428896601853558792) (lf 10330428896601853558792)) (node (lf 70922862534705) (lf 12885491776) (lf 70922862534705) (lf 70922862534705)) (node (lf 15638257863) (lf 138003206422616) (lf 15638257863) (lf 15638257863)) (node (lf 3178861) (lf 130853024677926) (lf 3178861) (lf 3178861)))) (node (node (node (lf 1105927) (lf 92369916755996) (lf 108864805044272) (lf 1105927)) (node (lf 1035920284480454790) (lf 7822131141761518780444) (lf 1035920284480454790) (lf 1035920284480454790)) (node (lf 64327403610181) (lf 16845488142) (lf 64327403610181) (lf 64327403610181)) (node (lf 7986896983) (lf 972852292208689160) (lf 7986896983) (lf 7986896983))) (node (node (lf 774704907278172292) (lf 1008900880973979692) (lf 774704907278172292) (lf 774704907278172292)) (node (lf 1071952929991475342) (lf 7822203200455068467230) (lf 1071952929991475342) (lf 1071952929991475342)) (node (lf 119311441764505) (lf 16845684774) (lf 119311441764505) (lf 119311441764505)) (node (lf 3514795) (lf 8560262104693537964044) (lf 3514795) (lf 3514795))) (node (node (lf 117108525670547) (lf 5829855753602429288464) (lf 117108525670547) (lf 117108525670547)) (node (lf 12416622745) (lf 7822230229749414133804) (lf 12416622745) (lf 12416622745)) (node (lf 942183) (lf 1130538757541249062) (lf 942183) (lf 942183)) (node (lf 3473729) (lf 10066722838) (lf 3473729) (lf 3473729))) (node (node (lf 972878684850667668) (lf 6420169582758764707864) (lf 972878684850667668) (lf 972878684850667668)) (node (lf 1614019) (lf 8265105231896812109908) (lf 1614019) (lf 1614019)) (node (lf 15638257833) (lf 1130534362313244752) (lf 15638257833) (lf 15638257833)) (node (lf 3375485) (lf 129754720993336) (lf 3375485) (lf 3375485)))) (node (node (node (lf 13356032135) (lf 1008895937198424092) (lf 8560226100085774745656) (lf 13356032135)) (node (lf 1044936279962452104) (lf 7895981168451274506268) (lf 1044936279962452104) (lf 1044936279962452104)) (node (lf 134705007206597) (lf 1098963530759962638) (lf 134705007206597) (lf 134705007206597)) (node (lf 17248985321) (lf 936857583271673864) (lf 17248985321) (lf 17248985321))) (node (node (lf 711647915559436422) (lf 98960878886964) (lf 711647915559436422) (lf 711647915559436422)) (node (lf 64324987412501) (lf 117658348077086) (lf 64324987412501) (lf 64324987412501)) (node (lf 1810635) (lf 16846225512) (lf 1810635) (lf 1810635)) (node (lf 3490073) (lf 891820487888896014) (lf 3490073) (lf 3490073))) (node (node (lf 7822230220957683957892) (lf 7822122127965194256400) (lf 7822230220957683957892) (lf 7822230220957683957892)) (node (lf 1564827) (lf 810743595270570030) (lf 1564827) (lf 1564827)) (node (lf 1925315) (lf 135250333057072) (lf 1925315) (lf 1925315)) (node (lf 3539285) (lf 972859988790083606) (lf 3539285) (lf 3539285))) (node (node (lf 103914386137229) (lf 774711505085366296) (lf 103914386137229) (lf 103914386137229)) (node (lf 126458200121538) (lf 1130504670667014152) (lf 126458200121538) (lf 126458200121538)) (node (lf 15906676909) (lf 5239505895649074839560) (lf 15906676909) (lf 15906676909)) (node (lf 734172510832263184) (lf 15973531758) (lf 734172510832263184) (lf 734172510832263184))))) (node (node (node (node (lf 1204363) (lf 1008895936393117712) (lf 135255768875116) (lf 1204363)) (node (lf 1351843) (lf 8264925054926368129048) (lf 1351843) (lf 1351843)) (node (lf 7449747531) (lf 10403020812) (lf 7449747531) (lf 7449747531)) (node (lf 17248886993) (lf 82472499068936) (lf 17248886993) (lf 17248886993))) (node (node (lf 756688309946753156) (lf 1008895937332641822) (lf 1044949476047650896) (lf 756688309946753156)) (node (lf 90671650296583557193433100) (lf 10469572636) (lf 90671650296583557193433100) (lf 90671650296583557193433100)) (node (lf 122610110881991) (lf 1071941933398343700) (lf 122610110881991) (lf 122610110881991)) (node (lf 1711438234930348092) (lf 9076842994153359736840) (lf 1711438234930348092) (lf 1711438234930348092))) (node (node (lf 114908697059469) (lf 963877535526600768) (lf 114908697059469) (lf 114908697059469)) (node (lf 9002857885867424759972) (lf 12080971828) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 15101305045) (lf 1044925283906158628) (lf 15101305045) (lf 15101305045)) (node (lf 3227943) (lf 127553281785876) (lf 3227943) (lf 3227943))) (node (node (lf 963857191810515078) (lf 7084324422609508073488) (lf 963857191810515078) (lf 963857191810515078)) (node (lf 12953559221) (lf 7822284277342989189172) (lf 12953559221) (lf 12953559221)) (node (lf 15906676901) (lf 1044942876092203076) (lf 15906676901) (lf 15906676901)) (node (lf 3514795) (lf 118758262374436) (lf 3514795) (lf 3514795)))) (node (node (node (lf 4630814725) (lf 83567716098072) (lf 9002839861568947552294) (lf 4630814725)) (node (lf 6641602578041397330052) (lf 117657945423896) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 1728595) (lf 1044920335097200652) (lf 1728595) (lf 1728595)) (node (lf 7852679253) (lf 130851011411976) (lf 7852679253) (lf 7852679253))) (node (node (lf 9887652997286160605188) (lf 783720904101576748) (lf 8707908152260916215888) (lf 9887652997286160605188)) (node (lf 61026184060943) (lf 1008898686111711262) (lf 61026184060943) (lf 61026184060943)) (node (lf 48934106603545) (lf 936833944711200790) (lf 48934106603545) (lf 48934106603545)) (node (lf 17248821441) (lf 118756651761676) (lf 17248821441) (lf 17248821441))) (node (node (lf 29139004465171) (lf 14362001443) (lf 29139004465171) (lf 29139004465171)) (node (lf 1396180759429398550) (lf 963886879764824148) (lf 1396180759429398550) (lf 1396180759429398550)) (node (lf 123709890961617) (lf 108862792491046) (lf 123709890961617) (lf 123709890961617)) (node (lf 3359031) (lf 7969822183543728963604) (lf 3359031) (lf 3359031))) (node (node (lf 10330573028832560971784) (lf 864770298124697616) (lf 10330573028832560971784) (lf 10330573028832560971784)) (node (lf 1441222253865304112) (lf 116561118134336) (lf 1441222253865304112) (lf 1441222253865304112)) (node (lf 16040911015) (lf 138004548599916) (lf 16040911015) (lf 16040911015)) (node (lf 3309933) (lf 1622064) (lf 3309933) (lf 3309933)))) (node (node (node (lf 1543626759) (lf 864776894858919964) (lf 127556637229104) (lf 1543626759)) (node (lf 128104447402149) (lf 810740302372831260) (lf 128104447402149) (lf 128104447402149)) (node (lf 102762974726248130400632900) (lf 85221681004558) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (node (lf 16577880279) (lf 891813890416377864) (lf 16577880279) (lf 16577880279))) (node (node (lf 2080514063) (lf 95662343831587) (lf 2080514063) (lf 2080514063)) (node (lf 26941189365777) (lf 98966650126366) (lf 26941189365777) (lf 26941189365777)) (node (lf 15101272277) (lf 12349300792) (lf 15101272277) (lf 15101272277)) (node (lf 3227913) (lf 9529851918) (lf 3227913) (lf 3227913))) (node (node (lf 117108525703317) (lf 6641512492847125954576) (lf 117108525703317) (lf 117108525703317)) (node (lf 12416524441) (lf 7896071249239915102252) (lf 12416524441) (lf 12416524441)) (node (lf 548899) (lf 138001863180336) (lf 548899) (lf 548899)) (node (lf 3195205) (lf 118757322850326) (lf 3195205) (lf 3195205))) (node (node (lf 1269787) (lf 7895909108658213191704) (lf 1269787) (lf 1269787)) (node (lf 1613893) (lf 1130481580922486792) (lf 1613893) (lf 1613893)) (node (lf 15638241449) (lf 1130533263338471512) (lf 15638241449) (lf 15638241449)) (node (lf 3506557) (lf 13289160772) (lf 3506557) (lf 3506557)))) (node (node (node (lf 9740205138888510980100) (lf 92369580482590) (lf 1044943978355294276) (lf 9740205138888510980100)) (node (lf 90068884478223274941366282) (lf 783712101901647900) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 8117540287063797563540) (lf 9932333076) (lf 8117540287063797563540) (lf 8117540287063797563540)) (node (lf 16443580601) (lf 1071965572093034504) (lf 16443580601) (lf 16443580601))) (node (node (lf 783713206178758790) (lf 954862082686738484) (lf 783713206178758790) (lf 783713206178758790)) (node (lf 64324987297813) (lf 783720904437121068) (lf 64324987297813) (lf 64324987297813)) (node (lf 1827019) (lf 16846323828) (lf 1827019) (lf 1827019)) (node (lf 3490077) (lf 1044943974731415566) (lf 3490077) (lf 3490077))) (node (node (lf 47830836387863) (lf 6641539514444890226704) (lf 47830836387863) (lf 47830836387863)) (node (lf 2056371) (lf 8264952088618760306734) (lf 2056371) (lf 2056371)) (node (lf 7315726437) (lf 108864000450616) (lf 7315726437) (lf 7315726437)) (node (lf 3473751) (lf 7674728322658879438870) (lf 3473751) (lf 3473751))) (node (node (lf 990895282651873420) (lf 11275534360) (lf 990895282651873420) (lf 990895282651873420)) (node (lf 1035945575395639430) (lf 138001997955080) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 7449960495) (lf 891789701160206344) (lf 7449960495) (lf 7449960495)) (node (lf 92368640696336) (lf 118761215164496) (lf 92368640696336) (lf 92368640696336)))))) (node (node (node (node (node (lf 548875) (lf 878307490117713936) (lf 140751448047696) (lf 548875)) (node (lf 157232243359758) (lf 774702703623634968) (lf 157232243359758) (lf 157232243359758)) (node (lf 48933166948361) (lf 1130531058946473992) (lf 48933166948361) (lf 48933166948361)) (node (lf 16040911023) (lf 639585917098639368) (lf 16040911023) (lf 16040911023))) (node (node (lf 92918464454791) (lf 810734798842003486) (lf 8560226106682844512324) (lf 92918464454791)) (node (lf 15772016811) (lf 7084360458003596869660) (lf 15772016811) (lf 15772016811)) (node (lf 1761367) (lf 747682760227078164) (lf 1761367) (lf 1761367)) (node (lf 15638143161) (lf 8560226073697495678984) (lf 15638143161) (lf 15638143161))) (node (node (lf 26939175854089) (lf 1008905279020490804) (lf 26939175854089) (lf 26939175854089)) (node (lf 101716973740197) (lf 963864889532268588) (lf 101716973740197) (lf 101716973740197)) (node (lf 1728667) (lf 1130494776941264932) (lf 1728667) (lf 1728667)) (node (lf 3473695) (lf 6124994653782087483412) (lf 3473695) (lf 3473695))) (node (node (lf 118207768879251) (lf 8264852992934283558928) (lf 118207768879251) (lf 118207768879251)) (node (lf 1548349) (lf 8265006131814288850990) (lf 1548349) (lf 1548349)) (node (lf 7315693637) (lf 1098979474550980664) (lf 7315693637) (lf 7315693637)) (node (lf 3359067) (lf 7969930271034297679894) (lf 3359067) (lf 3359067)))) (node (node (node (lf 7158066364012550996100) (lf 92369916723224) (lf 6789149506826970382372) (lf 7158066364012550996100)) (node (lf 10773132750418740527108) (lf 7896017195049270280216) (lf 10773132750418740527108) (lf 10773132750418740527108)) (node (lf 1504262754050588686) (lf 85221546786828) (lf 1504262754050588686) (lf 1504262754050588686)) (node (lf 140753462165712) (lf 8559964864919107715080) (lf 140753462165712) (lf 140753462165712))) (node (node (lf 13624254603) (lf 95668786454574) (lf 1062968272603676760) (lf 13624254603)) (node (lf 846771849111306380) (lf 123155772080156) (lf 846771849111306380) (lf 846771849111306380)) (node (lf 135804653068487) (lf 10403102742) (lf 135804653068487) (lf 135804653068487)) (node (lf 210015311806574) (lf 78074720927756) (lf 210015311806574) (lf 210015311806574))) (node (node (lf 114358941237388) (lf 589891) (lf 114358941237388) (lf 114358941237388)) (node (lf 3825623079) (lf 12886278208) (lf 3825623079) (lf 3825623079)) (node (lf 15101321375) (lf 1130534359360454692) (lf 15101321375) (lf 15101321375)) (node (lf 3457325) (lf 6125057704176870785044) (lf 3457325) (lf 3457325))) (node (node (lf 31337759301641) (lf 6641611572038928285712) (lf 31337759301641) (lf 31337759301641)) (node (lf 12684992669) (lf 963869282075738164) (lf 12684992669) (lf 12684992669)) (node (lf 1892455) (lf 1098986071620747332) (lf 1892455) (lf 1892455)) (node (lf 3260771) (lf 11140464678) (lf 3260771) (lf 3260771)))) (node (node (node (lf 10000375941) (lf 954852741401444376) (lf 7969930279830390702118) (lf 10000375941)) (node (lf 1368103) (lf 756691609286066204) (lf 1368103) (lf 1368103)) (node (lf 16309215443) (lf 1130534357749841932) (lf 16309215443) (lf 16309215443)) (node (lf 16443662549) (lf 7969732104954111623176) (lf 16443662549) (lf 16443662549))) (node (node (lf 95117487743109) (lf 94568939323436) (lf 8781695132953935151192) (lf 95117487743109)) (node (lf 11142328842871013457958) (lf 7822194193255813709854) (lf 11142328842871013457958) (lf 11142328842871013457958)) (node (lf 53332287332377) (lf 1130534358420930582) (lf 53332287332377) (lf 53332287332377)) (node (lf 3219847) (lf 828739301008605196) (lf 3219847) (lf 3219847))) (node (node (lf 46731190509573) (lf 963886874261880899) (lf 46731190509573) (lf 46731190509573)) (node (lf 4362543129) (lf 95669054717996) (lf 4362543129) (lf 4362543129)) (node (lf 1153045214564942040) (lf 1130522264866586662) (lf 1153045214564942040) (lf 1153045214564942040)) (node (lf 3391803) (lf 936857584076980244) (lf 3391803) (lf 3391803))) (node (node (lf 119307280507017) (lf 954842291477479440) (lf 119307280507017) (lf 119307280507017)) (node (lf 1153027620231151800) (lf 8265105220901695832128) (lf 1153027620231151800) (lf 1153027620231151800)) (node (lf 1908841) (lf 138005219688566) (lf 1908841) (lf 1908841)) (node (lf 3195253) (lf 16509747248) (lf 3195253) (lf 3195253)))) (node (node (node (lf 11208302727) (lf 10469531676) (lf 7674728341350577111096) (lf 11208302727)) (node (lf 128105521160357) (lf 1008898685977493532) (lf 128105521160357) (lf 128105521160357)) (node (lf 119311307530389) (lf 1130517865209397262) (lf 119311307530389) (lf 119311307530389)) (node (lf 16577896633) (lf 7674728314962298044424) (lf 16577896633) (lf 16577896633))) (node (node (lf 96216999387275) (lf 13087653934) (lf 96216999387275) (lf 96216999387275)) (node (lf 434227) (lf 7822284265248361283614) (lf 434227) (lf 434227)) (node (lf 761931) (lf 1622043) (lf 761931) (lf 761931)) (node (lf 3244301) (lf 118756785979406) (lf 3244301) (lf 3244301))) (node (node (lf 117108525670533) (lf 756690508969115664) (lf 117108525670533) (lf 117108525670533)) (node (lf 1564861) (lf 116559775957036) (lf 1564861) (lf 1564861)) (node (lf 1876163) (lf 138003205521456) (lf 1876163) (lf 1876163)) (node (lf 3359055) (lf 891802896239460374) (lf 3359055) (lf 3359055))) (node (node (lf 1269907) (lf 6641539518842936737816) (lf 1269907) (lf 1269907)) (node (lf 11953940565910645915652) (lf 16845438984) (lf 11953940565910645915652) (lf 11953940565910645915652)) (node (lf 15906726091) (lf 1130533264412213352) (lf 15906726091) (lf 15906726091)) (node (lf 3441023) (lf 134153572876356) (lf 3441023) (lf 3441023))))) (node (node (node (node (lf 1204357) (lf 9663963152) (lf 135254426697816) (lf 1204357)) (node (lf 999903581552459926) (lf 8264916047727113371672) (lf 999903581552459926) (lf 999903581552459926)) (node (lf 57729796874249) (lf 1098963530357309448) (lf 57729796874249) (lf 57729796874249)) (node (lf 16040960209) (lf 8559928836122088685576) (lf 16040960209) (lf 16040960209))) (node (node (lf 92919001325701) (lf 107212987498526) (lf 8707836088069808390212) (lf 92919001325701)) (node (lf 26941055131661) (lf 7896017197248293535772) (lf 26941055131661) (lf 26941055131661)) (node (lf 1540295949653041234) (lf 882790749048438804) (lf 1540295949653041234) (lf 1540295949653041234)) (node (lf 1108019664322756792) (lf 8560262102494514708488) (lf 1108019664322756792) (lf 1108019664322756792))) (node (node (lf 44531361882121) (lf 12885450816) (lf 44531361882121) (lf 44531361882121)) (node (lf 103916265447589) (lf 95668786495534) (lf 103916265447589) (lf 103916265447589)) (node (lf 1810525) (lf 1130504672546062372) (lf 1810525) (lf 1810525)) (node (lf 3195173) (lf 90169885884436) (lf 3195173) (lf 3195173))) (node (node (lf 118208171532435) (lf 864783497096069136) (lf 118208171532435) (lf 118208171532435)) (node (lf 532541) (lf 117659421818926) (lf 532541) (lf 532541)) (node (lf 6778560549) (lf 1153059505665212472) (lf 6778560549) (lf 6778560549)) (node (lf 3539291) (lf 9445705825730765193238) (lf 3539291) (lf 3539291)))) (node (node (node (lf 2483101701) (lf 783715955561054232) (lf 9445480653445977653284) (lf 2483101701)) (node (lf 99517413531813) (lf 7822284261949826400280) (lf 99517413531813) (lf 99517413531813)) (node (lf 6510223433) (lf 1130511268005314572) (lf 6510223433) (lf 6510223433)) (node (lf 16443662547) (lf 101164197019656) (lf 16443662547) (lf 16443662547))) (node (node (lf 1155085) (lf 11275624520) (lf 1099005865715728488) (lf 1155085)) (node (lf 8707709974640019669132) (lf 783718704742776862) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 9076798002144061571222) (lf 747682760361295894) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 2105473) (lf 666609713886167052) (lf 2105473) (lf 2105473))) (node (node (lf 10134659219) (lf 116561319460936) (lf 10134659219) (lf 10134659219)) (node (lf 7986421799) (lf 1376328) (lf 7986421799) (lf 7986421799)) (node (lf 1585320401323098192) (lf 1130538757407031332) (lf 1585320401323098192) (lf 1585320401323098192)) (node (lf 3244337) (lf 8560027921910960783380) (lf 3244337) (lf 3244337))) (node (node (lf 48929945329673) (lf 7822203192758487072784) (lf 48929945329673) (lf 48929945329673)) (node (lf 105565935485086) (lf 7896161325630509187124) (lf 105565935485086) (lf 105565935485086)) (node (lf 7986864231) (lf 114362498113616) (lf 7986864231) (lf 7986864231)) (node (lf 3228009) (lf 118758396592166) (lf 3228009) (lf 3228009)))) (node (node (node (lf 13221666949) (lf 1008895936929988632) (lf 9445777892120896274470) (lf 13221666949)) (node (lf 783718705347707014) (lf 7084261378811794538524) (lf 783718705347707014) (lf 783718705347707014)) (node (lf 1744981) (lf 698139315632504846) (lf 1744981) (lf 1744981)) (node (lf 16443416757) (lf 828737101985349640) (lf 16443416757) (lf 16443416757))) (node (node (lf 702640716170477700) (lf 963864884028997667) (lf 9445804950002544263272) (lf 702640716170477700)) (node (lf 131403384938639) (lf 7084333437505344225310) (lf 131403384938639) (lf 131403384938639)) (node (lf 12691760790363645214744) (lf 11007123492) (lf 12691760790363645214744) (lf 12691760790363645214744)) (node (lf 3416479) (lf 8560172032700990390284) (lf 3416479) (lf 3416479))) (node (node (lf 99516071190675) (lf 1008922877850550356) (lf 99516071190675) (lf 99516071190675)) (node (lf 12953526453) (lf 7084360466799689891884) (lf 12953526453) (lf 12953526453)) (node (lf 843877) (lf 1071947981182058534) (lf 843877) (lf 843877)) (node (lf 3375425) (lf 9002983966861419020308) (lf 3375425) (lf 3375425))) (node (node (lf 119309428007049) (lf 8265096187314162008080) (lf 119309428007049) (lf 119309428007049)) (node (lf 565315) (lf 117661971955796) (lf 565315) (lf 565315)) (node (lf 197919140266056) (lf 1130531063778312272) (lf 197919140266056) (lf 197919140266056)) (node (lf 3449251) (lf 114361557975096) (lf 3449251) (lf 3449251)))) (node (node (node (lf 13355835527) (lf 954870333855924252) (lf 1044943977549987896) (lf 13355835527)) (node (lf 1044936279962468516) (lf 774704902646890524) (lf 1044936279962468516) (lf 1044936279962468516)) (node (lf 134704738771141) (lf 1130531059349127182) (lf 134704738771141) (lf 134704738771141)) (node (lf 16577798361) (lf 8781532959386884407304) (lf 16577798361) (lf 16577798361))) (node (node (lf 96217938911371) (lf 864790088998453300) (lf 96217938911371) (lf 96217938911371)) (node (lf 1089970077883973778) (lf 963857187447832606) (lf 1089970077883973778) (lf 1089970077883973778)) (node (lf 1558296054108602394) (lf 14496235547) (lf 1558296054108602394) (lf 1558296054108602394)) (node (lf 3277077) (lf 135249460641806) (lf 3277077) (lf 3277077))) (node (node (lf 7822122132367603810436) (lf 7084252365015470014480) (lf 7822122132367603810436) (lf 7822122132367603810436)) (node (lf 2056381) (lf 8265096202707324796972) (lf 2056381) (lf 2056381)) (node (lf 1892547) (lf 130852286480432) (lf 1892547) (lf 1892547)) (node (lf 3375445) (lf 7969741119849947774998) (lf 3375445) (lf 3375445))) (node (node (lf 10478164998020038606868) (lf 7822131139562495524888) (lf 10478164998020038606868) (lf 10478164998020038606868)) (node (lf 1026937276495052932) (lf 1130494775062216712) (lf 1026937276495052932) (lf 1026937276495052932)) (node (lf 1941613) (lf 1130537662861443182) (lf 1941613) (lf 1941613)) (node (lf 734170311808974864) (lf 14497136728) (lf 734170311808974864) (lf 734170311808974864))))) (node (node (node (node (lf 1204359) (lf 954852740864573456) (lf 135255500439656) (lf 1204359)) (node (lf 319523) (lf 95667712540696) (lf 319523) (lf 319523)) (node (lf 614411) (lf 698136016963354636) (lf 614411) (lf 614411)) (node (lf 17248919785) (lf 7674512142180183867400) (lf 17248919785) (lf 17248919785))) (node (node (lf 756683911430455428) (lf 954849988058832926) (lf 9445777908613570691140) (lf 756683911430455428)) (node (lf 59926672416805) (lf 7822284264148849655836) (lf 59926672416805) (lf 59926672416805)) (node (lf 1540295949585891350) (lf 972862741596012564) (lf 1540295949585891350) (lf 1540295949585891350)) (node (lf 2056427) (lf 9445705818034183798792) (lf 2056427) (lf 2056427))) (node (node (lf 10035389073414974177288) (lf 954870336271843392) (lf 10035389073414974177288) (lf 10035389073414974177288)) (node (lf 103915996881045) (lf 1008901985317683246) (lf 103915996881045) (lf 103915996881045)) (node (lf 761941) (lf 138001998184484) (lf 761941) (lf 761941)) (node (lf 3326245) (lf 13288767508) (lf 3326245) (lf 3326245))) (node (node (lf 963857191877664914) (lf 1008898685172187152) (lf 963857191877664914) (lf 963857191877664914)) (node (lf 4094009373) (lf 8265105211006091182126) (lf 4094009373) (lf 4094009373)) (node (lf 15638241445) (lf 1130517868833275972) (lf 15638241445) (lf 15638241445)) (node (lf 3440993) (lf 107763145932836) (lf 3440993) (lf 3440993)))) (node (node (node (lf 4630618117) (lf 864774695835664408) (lf 1107994370991112228) (lf 4630618117)) (node (lf 125906229469349) (lf 954846689523990552) (lf 125906229469349) (lf 125906229469349)) (node (lf 1513262256791027728) (lf 1130517865075179532) (lf 1513262256791027728) (lf 1513262256791027728)) (node (lf 16309182643) (lf 118756383326216) (lf 16309182643) (lf 16309182643))) (node (node (lf 24740957921293) (lf 123156577935456) (lf 8560262142076933308496) (lf 24740957921293)) (node (lf 61026184060971) (lf 11275583518) (lf 61026184060971) (lf 61026184060971)) (node (lf 1777753) (lf 882790749182656534) (lf 1777753) (lf 1777753)) (node (lf 8657838145) (lf 101164465455116) (lf 8657838145) (lf 8657838145))) (node (node (lf 14161207443) (lf 14228414548) (lf 14161207443) (lf 14161207443)) (node (lf 7986274327) (lf 14228455508) (lf 7986274327) (lf 7986274327)) (node (lf 123710025179345) (lf 828753601303609382) (lf 123710025179345) (lf 123710025179345)) (node (lf 3424565) (lf 1062930883168043028) (lf 3424565) (lf 3424565))) (node (node (lf 10330573011789929414664) (lf 98965710602256) (lf 10330573011789929414664) (lf 10330573011789929414664)) (node (lf 1441187618913452080) (lf 954868679756546112) (lf 1441187618913452080) (lf 1441187618913452080)) (node (lf 15638257831) (lf 127556637646952) (lf 15638257831) (lf 15638257831)) (node (lf 3195245) (lf 135251071254566) (lf 3195245) (lf 3195245)))) (node (node (node (lf 1006706695) (lf 783712101566103580) (lf 972885277557686320) (lf 1006706695)) (node (lf 1035923583015338118) (lf 7895918118056491204636) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 48933972254741) (lf 738675560569667598) (lf 48933972254741) (lf 48933972254741)) (node (lf 974963) (lf 1044909887320358920) (lf 974963) (lf 974963))) (node (node (lf 774704907479523460) (lf 1008913530458210348) (lf 774704907479523460) (lf 774704907479523460)) (node (lf 1071961176664260750) (lf 7895990176750040891422) (lf 1071961176664260750) (lf 1071961176664260750)) (node (lf 15101272279) (lf 393243) (lf 15101272279) (lf 15101272279)) (node (lf 3547567) (lf 82472901722126) (lf 3547567) (lf 3547567))) (node (node (lf 117110136283283) (lf 756688309945827344) (lf 117110136283283) (lf 117110136283283)) (node (lf 106115288604825) (lf 7896017206044386557996) (lf 106115288604825) (lf 106115288604825)) (node (lf 843843) (lf 1153012772662198299) (lf 843843) (lf 843843)) (node (lf 3506497) (lf 101165136543766) (lf 3506497) (lf 3506497))) (node (node (lf 7969822186296669536392) (lf 7084252369413516525592) (lf 7969822186296669536392) (lf 7969822186296669536392)) (node (lf 1630403) (lf 698134917183275016) (lf 1630403) (lf 1630403)) (node (lf 15638257833) (lf 1130537660848177232) (lf 15638257833) (lf 15638257833)) (node (lf 3391869) (lf 130854232637496) (lf 3391869) (lf 3391869)))) (node (node (node (lf 1122313) (lf 1008892084880957468) (lf 9445669815625443835960) (lf 1122313)) (node (lf 1400875) (lf 8264916049926136627228) (lf 1400875) (lf 1400875)) (node (lf 121510330671253) (lf 1107970730014720014) (lf 121510330671253) (lf 121510330671253)) (node (lf 17248985305) (lf 972886380290703368) (lf 17248985305) (lf 17248985305))) (node (node (lf 783705509597364358) (lf 12080930868) (lf 783705509597364358) (lf 783705509597364358)) (node (lf 31339638464533) (lf 123155906297886) (lf 31339638464533) (lf 31339638464533)) (node (lf 2056413) (lf 15838961772) (lf 2056413) (lf 2056413)) (node (lf 3375389) (lf 7969876223440722624526) (lf 3375389) (lf 3375389))) (node (node (lf 7822230220957885309060) (lf 756691608480759824) (lf 7822230220957885309060) (lf 7822230220957885309060)) (node (lf 2056383) (lf 98967723868206) (lf 2056383) (lf 2056383)) (node (lf 1925283) (lf 140746078683163) (lf 1925283) (lf 1925283)) (node (lf 3359063) (lf 1153003976569258006) (lf 3359063) (lf 3359063))) (node (node (lf 846763051944411276) (lf 810740302104395800) (lf 846763051944411276) (lf 846763051944411276)) (node (lf 117661100425350) (lf 882790748243132424) (lf 117661100425350) (lf 117661100425350)) (node (lf 130307833233580) (lf 76974940848136) (lf 130307833233580) (lf 130307833233580)) (node (lf 702640711203520528) (lf 16376184948) (lf 702640711203520528) (lf 702640711203520528))))) (node (node (node (node (lf 1335435) (lf 734172511369134104) (lf 135255903092846) (lf 1335435)) (node (lf 1368227) (lf 7084360455804573614104) (lf 1368227) (lf 1368227)) (node (lf 5436432399) (lf 738675560435449868) (lf 5436432399) (lf 5436432399)) (node (lf 1153052362330144976) (lf 7231799291609604079624) (lf 1153052362330144976) (lf 1153052362330144976))) (node (node (lf 1006739467) (lf 1008893184392585246) (lf 1098992671576195152) (lf 1006739467)) (node (lf 90673421238059478307651596) (lf 954848888547246108) (lf 90673421238059478307651596) (lf 90673421238059478307651596)) (node (lf 122610110881943) (lf 1130534358286712852) (lf 122610110881943) (lf 122610110881943)) (node (lf 1711438234393477180) (lf 9445777875628221857800) (lf 1711438234393477180) (lf 1711438234393477180))) (node (node (lf 114908697059465) (lf 1008911880586788928) (lf 114908697059465) (lf 114908697059465)) (node (lf 9002857885867424759956) (lf 954862088324022324) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 15101304989) (lf 1130531060825522212) (lf 15101304989) (lf 15101304989)) (node (lf 3309863) (lf 129752305074196) (lf 3309863) (lf 3309863))) (node (node (lf 1253401) (lf 774698305577123856) (lf 1253401) (lf 1253401)) (node (lf 12953559213) (lf 7896071253637961613364) (lf 12953559213) (lf 12953559213)) (node (lf 16443547845) (lf 1130531062973005892) (lf 16443547845) (lf 16443547845)) (node (lf 3539297) (lf 127554355527716) (lf 3539297) (lf 3539297)))) (node (node (node (lf 9463472261) (lf 107212584845336) (lf 9076626837863919976486) (lf 9463472261)) (node (lf 8412526040113757855906) (lf 123155503644696) (lf 8412526040113757855906) (lf 8412526040113757855906)) (node (lf 5839167571) (lf 1130531059214909452) (lf 5839167571) (lf 5839167571)) (node (lf 7852679221) (lf 134149546344456) (lf 7852679221) (lf 7852679221))) (node (node (lf 86321394720907) (lf 783720897659125804) (lf 9076843033735778336848) (lf 86321394720907)) (node (lf 25841409253391) (lf 6420241643651337650206) (lf 25841409253391) (lf 25841409253391)) (node (lf 53332287348809) (lf 1130517865746268182) (lf 53332287348809) (lf 53332287348809)) (node (lf 17248821441) (lf 129751768203276) (lf 17248821441) (lf 17248821441))) (node (node (lf 46731190509587) (lf 14362001475) (lf 46731190509587) (lf 46731190509587)) (node (lf 1396180759026647062) (lf 1008922876038611028) (lf 1396180759026647062) (lf 1396180759026647062)) (node (lf 141302345474265) (lf 138001998200870) (lf 141302345474265) (lf 141302345474265)) (node (lf 3424567) (lf 8560117993903508357140) (lf 3424567) (lf 3424567))) (node (node (lf 84122774184073) (lf 105562780467216) (lf 84122774184073) (lf 84122774184073)) (node (lf 1441222253865271344) (lf 117660629778496) (lf 1441222253865271344) (lf 1441222253865271344)) (node (lf 16577781959) (lf 130855172530286) (lf 16577781959) (lf 16577781959)) (node (lf 3342701) (lf 13959299120) (lf 3342701) (lf 3342701)))) (node (node (node (lf 2617368583) (lf 878307490923020316) (lf 140750776959024) (lf 2617368583)) (node (lf 101716168335497) (lf 92369446305820) (lf 101716168335497) (lf 101716168335497)) (node (lf 102762089264516544363790356) (lf 882790748645785614) (lf 102762089264516544363790356) (lf 102762089264516544363790356)) (node (lf 16577781975) (lf 7674674271766769500168) (lf 16577781975) (lf 16577781975))) (node (node (lf 3154255887) (lf 107214061240366) (lf 3154255887) (lf 3154255887)) (node (lf 35737416622097) (lf 7822230222052832739358) (lf 35737416622097) (lf 35737416622097)) (node (lf 123709622493337) (lf 16845832248) (lf 123709622493337) (lf 123709622493337)) (node (lf 3293449) (lf 101164599672846) (lf 3293449) (lf 3293449))) (node (node (lf 99516071190661) (lf 7084234350616960499728) (lf 99516071190661) (lf 99516071190661)) (node (lf 864792845361676440) (lf 8265006130714777223212) (lf 864792845361676440) (lf 864792845361676440)) (node (lf 106994141370981130044981282) (lf 13288824880) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 3293509) (lf 129752439291926) (lf 3293509) (lf 3293509))) (node (node (lf 237595) (lf 8264843990133075312664) (lf 237595) (lf 237595)) (node (lf 11953940565910847266882) (lf 698139315229851656) (lf 11953940565910847266882) (lf 11953940565910847266882)) (node (lf 1908905) (lf 1071975468972752984) (lf 1908905) (lf 1908905)) (node (lf 3539325) (lf 114362363281476) (lf 3539325) (lf 3539325)))) (node (node (node (lf 9740205143286557491204) (lf 774708756708950046) (lf 1098987173883838532) (lf 9740205143286557491204)) (node (lf 11745468587) (lf 95667980976156) (lf 11745468587) (lf 11745468587)) (node (lf 9003002018649834406036) (lf 10403086356) (lf 9003002018649834406036) (lf 9003002018649834406036)) (node (lf 16443449529) (lf 1098987169857306632) (lf 16443449529) (lf 16443449529))) (node (node (lf 1187857) (lf 963869287243235380) (lf 1187857) (lf 1187857)) (node (lf 93089501971846011145191444) (lf 810742502201393196) (lf 93089501971846011145191444) (lf 93089501971846011145191444)) (node (lf 2056415) (lf 16846340214) (lf 2056415) (lf 2056415)) (node (lf 3522845) (lf 1107994369514717198) (lf 3522845) (lf 3522845))) (node (node (lf 5838675991) (lf 7084261372214724771856) (lf 5838675991) (lf 5838675991)) (node (lf 1400987) (lf 864786790799114286) (lf 1400987) (lf 1400987)) (node (lf 7852597349) (lf 138001998348344) (lf 7852597349) (lf 7852597349)) (node (lf 3490135) (lf 8560172038198548529174) (lf 3490135) (lf 3490135))) (node (node (lf 8117414155484147122316) (lf 954855490180513816) (lf 8117414155484147122316) (lf 8117414155484147122316)) (node (lf 48933703852101) (lf 936833943771676680) (lf 48933703852101) (lf 48933703852101)) (node (lf 909415) (lf 7969624018563054534664) (lf 909415) (lf 909415)) (node (lf 810727101253836816) (lf 127557308317776) (lf 810727101253836816) (lf 810727101253836816)))))))
set_option maxRecDepth 524288 in
private def p33853 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x48ee29081f8a473140c27e84aa8e570de416847198e561c62916c3d5245948de2f085f0a46b0c540b852338b6a0fea918c56f0ae2009a917c3d70b2248b602583ec8f471f4c3d1855e8107087c12a408181020004041522b879e00c41f25229838245fa913c3d5244d1f3637c87028ebb1f343ae5227809e0fba8c4c5b72311489615c8248a4470acc07e47b38f56172a390c7b30e4148862be85cca43f16e4330849f8ae6182224dc49f0936143290ec2bb049112ce1e7858b08aa0f92258c4b109f612ca90dc07522b9486626a9217888212ba90ac62d0b3e15ea909c45707c944062cf846f23693b161ea91008f671d343d985c88f2300bc0158ec48dbf1e4436f5211838e019404c520f807e046c8f351a9842a46a2906c00f0016064a905c00b03290fd61eb83f4a41309ac04d520780de0fe2192c23502d60c8619283690641481628e85250a89451603a9144a407062c29484aea4030574290847ea3ff12841fa51fd871e0e645a7419b83363c4c0d78fd0833706b40d98f1a832f066c00b8196a3f740947d282fd1e4938ae7098e3f05fa38aa8fcc12f02d91c9e3e18726a3ef168c12251f588d61432108c36d06ce149c10850fb825e0652164d0fb059147ce3a687b28457085401a829b045547c60978172a3df0d648f6c6bb013947ae3048622a3d3029407951e7814a034212bc21f0b82095a8f2c6bd0a95478e1d4915087e30f5428e83f08a9b0d6404e454b8a9a13c42a551e18fda1d2e1b2875b0e95477e22485290955477619e91db8fce1cfe3e7873ea3b30aa41588281019d07f60f181fca3af0d641e151d58a4e15128e9c0a5019d47460f481e3019d110e22186388f8f1eb43e987c6a39f029407a51cd84420a0401351cb87520f0a3e5c7130f831f043e551c986da0dfc15351c7843e16f42bd51c581f61b628e1c137093611328e0c07d0e1f1c3c3e6c7d30db51ebe3d7872f8f9a1cba8dfc5cb049246f607d87aa8edb1e443b6472b8fa21caa8ddc40f17f946e613f82d09943362417b8ca0a36f11743ed87738f9e1dca8dac3d5008a0fba3ebc57b0d2a18cc28646cf8fae1b3c3ca8530a3670e341dd43e3879e0f8a8d8c215045546be0328094a35b09bc13a824b012918be34a862ea3570f3c2c0840107c518be317850ca3530bdc2c180390459469e2c084050b9946968d2811102063b928d2cea702163aea8d1c12f02dd035e0c585290425034e069800d01ad466e8cd8530840b07840bd8204a34307840708206a33f0e3c289919d8a66466e1de91998f361e743ab420f83ca083a1e6c6d10e090f2e27c84f1042105de0ef853108b207ba0b8c171001e05da04ec3cd06ce0f2a04dc09d0016026a8cbc04f07d51b1e2248025002e12bc25685bf07f11b1600486c70d8946562f4841aa327029c06843fd80e60ff28c8c533231f1aac8c6c7e10f251bce3e786f287fb0f5c25485bf07f9462e2ca83e8a313087c130825488eb043423a8fbca30f160c11543fb87ae0fea23ac10d00b601548ae8fa688d311a423a850ca30b16a42e751838c9e1a3a8c0c38f077945fe097819887ef0f5c1fb517d87aa08740288026a2f745d42e6517984fe0a9a8bbcc7318e214328bad1710f5945ce2d1805107d91d7e3c8875ea2e31f4c387516f868627da1fbc4a307ed45b62da916887f7128c1fd4717809a0c640b946cd8d9a1c5a056c1e901591e163e08784a2d70f5c1fb516987ae0fe28b3c5bb22cb170c169515d87ae45728b1d13518b9454e11880268e03454c38051618bf20b5a8afc4250da61c1a87ec7930a651dae87e876aa2bb170c1fc515b8b8209528acc21f04ad455e0978192a1bf147c86f5155874e07ea8a9c7e30f2505560b38155004d05860a88161004d454613f82d683f714840fd514f82b2009a8a6c3d707f9452e1eb85c307f9452610f85c304ad44fe1d083c88dcf1f3437347b983c644fa3b3c7e30ecd1bbe3e086ee8e771f343dc46d78dae1cea8a3c7d30eb945162e182548eef1f8c3bb51438df21e52369c6d30ed51dfe87987948ef71e743bf46d18da21dea8a0c77f0f3a1d0289fc3a103f944f63af87910e291e0e1cf9124899f133c3ae87d30f0544ee39b87cf0df544e60c581d8a26f1d743e987aca26b07940f480f4a1cb157c87287b4a2671cdc3e787daa26309fc169512f8daa1f72896c0af0bde4492895c7e10fa944a61cf83c2869b0d3487451278442088c1c2512584fe0ab2891c063012e003407a5121a21e0eea88fc7510df31f6437c511da21e0ee288dc22f07460a9a88cc0f104211cd63ec8734a22f0f641ed850ca22b10fc249511384fe0e8c1c2511183be146c0f7510fa1e61d42886c3a52217056c86d510981c22602883c1fd03f20e940b9510585ce0cf2881c51b0d3944062cf83eea1ff1c3407dc7d10e3103e607c801501f51e863f683b90eb31b5c3ac46c38d861e842af50fba1f61aaa87ec7c30fd143ee3f487298f861ca287cc12f004d43de0f28210a1eb110423f50f38fb21f5a878c74f21df1f8c38050ed8fd61c263ce87088fc31f8c3f050eb815e0ab2874c39d0785439e1d182a8a1cb1f443d050e3877a43863f087e30e9d437e1d381fca1bb0e340ef82db077a02dc3ab81f10dab1b5437e41fb83c605740fd50db83c607ea86cc1df0a2a0e340f750d783c2081286ac347077d) (ReplayFast.packedGroup 6 0x11d4040533180de49b23aec75d09654cbe0958992a547116c951532da28e00c4987532b8b4648b2882c06d22094ca62d685cc8e4b0e841e1429f8b0600bc02b86db0db245c407d879b045a1e9c94182e707220afc3a28725053d4c9e016840725ad4c9602482408e1f163417e807b0e1e08b2984c04d26114c8e29490f6a64304a4069531f8ef2123a98ec04b07d54c6e2c18034a3e7168c8f95319a55201f298bc75107754c562c1849ca5531b7c954517b8b0616a48bd8034a4bf00ac02b925ea62704bc1888172a62309648a2514b8946452a8f9c05107dd12768f9807c8933127424c850ca61f16041f1530d88e2465a985c595245911e60278478a5a30974968521d8b624872984c2670b2e0c44121530780ea45b2982c5b10f494bfe17c92fea60701cc8b653018b6a481a97dc5b10056040497d52ff8b1a08b297ec5b100b6042497dc2c525f301f48e28248a5ef170c12952f580ce02628d7c1c7235d00d601a829523614bce01d82f704594bc6021826924214bbe251928ca5db1dcc3c352eba2ea173a3d7c2e30f5e173a974c4f1095d4b9e2b09168a5cb0e8c89252e3830e04e2970d26d0c454b7e03281c501314b762cb8240a5b749b48b68622a5b300f42c792d705ee1d84366822ca5af115c1f252d58c9e1202969d17b0f354b462db8082a59f0b6c4ac52cd86e60ab2965c5a304814b260348096a58f46a4962d1710f5a1722961c045012d4b0601e85830b961eb48b891b10516483a95fc5830b9946f62d691bca57b00740cc5287859e16f48ac5105859e4412236d2872355119e2368466a57714c495cc6cb0f294ace143857aa06f072c9594f67a06e3d9a95bc3ab07914ad6327847aa567113c0b752b186d607f2957c3a9078d46f68de925a8ba3174492d52ada28e4aae3d685cea5531ec42e745d181f617428d3d1470f5a469a3b6c76d0b9d4a9e0ab8138a54b15fc2e651ab806e46aa951c58b07c94a860bf817b15dd4a7e2c087cea53b011494dc59507d94a661d090daa52f0eac105529585d204e281bc48b206d4a4e1f683eb0b3e11fa2e8c7ab0b9f17442a785cea523149c106528fa51a3e6223cc4791d894a36034916aa51701a43f152899a2a345c2864f6d865a0cbc7b65287a26e4a028ded1bd25014a16940858100761eb48a383e4a4b7017c92d52838b5a09223b6c76d0f614a062c085caa4ff16ec8a65225851e0bcc1b252158d2618b434852138b360fb28dfc5dd0cde19ec31c857a8f8f16ac31585c90f8e19128cfc0bf004d461e29390f6a2ff1af404e51198a3e07e2883c4fb08fd44162de82528ddf15f42e440098dde00223f1c5b5229905de28a81768c5f445c31747d980c645a23e9c6b7233d1f460f191068f9f16b48df47c38b5a173a3d4c07122fd1e9e02b925a8f4b016c912479d87aa48523cdc215230d07be0ef81ee840f07841034229842a08a2113c215044d08b610a822c83e3077c0f841f383be07ca0f6c1df03d90f7e1e783de87c30f3c1f043e7879e0f9a3c7c3432209080e0f082028493085c124478d875a44623adc40524251d0e3ad87428e171d6c38546ff8eb61bfa391c79d0e451d363ce879a8deb1e7437a427d8e9a09f2374c74d0dd11b863a686e08ecb1f0c3b246ed8f861bb239bc7cf0e6d1b2e3ec86ca86cb1f641b247478fc61d1a39ec7e30e791b963e986e48d831f44360455f8f52157a3c5c7a70abd1e263d2855e89df1e3c27747878f1613ba3a3c78709dd1c8e3c684ee8d971e2427743658e8e0d9213ec72304f9002636580088d931b2400446c18d82002291dc1e3247549f62dd83f4a3ab147c8ea520589a24812904c1cf2411481e1eb9206a3ef08748fb44438d2a110a115c5890455470e1ed91c281af079406b519587b246528cbc3d5232d49ee1d4912887ef01cc1fb518b87aa462a1fdc07307f5437e0f190de8273079c09c46398d2a18e2129c21f04a5094610f825088370f6420d41f783c607da0fcc1e303f107fe0f181fe848b08741224243843a090a11fc21d047d090610e8240849f087c12743eb87aa0faa2f6c6970bd90bbe11182ee889b0f6c226423d843a08f2106c1e50419084e0f282128417079410551038736440a1f6c3d507d90fa61ea83e8a4f301c48ad518980e246228a4c075229145ce1ea9172a4ef06140135267880a499a93ac52102e50ac6316866085570aac1b582b0a4e704ec0ea52138076484a938c16d003a0332937c06924db16ec8b447498b3648b237ec6fd06ca1e743a4526b80ce095610f85bd04a949a627984aaa37f085c15d91bea4cf00ec8d39137242549968de85cca2b7087c8ad51ff8b7e47fa3b8c7d90ee1484e1e785812425498e88f83b68c5f18bc28681370899498603a914aa3eb04cc286447788ee47d21f2c3cf07c9497e080807ca4bb01c412b521d842e487292dc5ad24494966053850ca4af01bc8a652558b0216a42e55253821a01f28f9c6e123e6172a928d1f30dc11d763ae807ea4870724921524fa38a01ea919c0732465119e233850ca49b16d41fcc3d700d20fe23dbc7d30f6d492e2c5845b0c891bae3e886eaa4930a642c39236a48f1c6417152458396490e0208098a483165491fc471244d1d163f1874506c9489610b9224a47b072c0208094a28b087c8a24485837e0262240c48109e612121f7c3d507dd)) (q (ReplayFast.packedGroup 6 0x16248d887110e5e0b8c1bf837518560b5a3dbc37f06ea08ac16982d703d207943db80ff01e91ede15987b6a89b483465b47b783d2079c8be945b0f6e51346df545ba89a30c23dbc29905c61cb43db92491b2251362e19206a64f142c28084f90a0e4c9ca26545983ce07940cf81a1047f064c655422b847e08ac667544da40e4a22993c5c31a2908ae993823f19f2310411587110e5e4cec0f481e501fa314a993d327119a08fc67c8c410052307c5eb858923621c3407d944d1846515e02d921ca89b45246185327a64e3072a24c1e903ca5132993c8cd06da0dfc156823f19f2178462093270b1208ac388873b0be14cee15e810305c54c9e0f481e5168e2c1415e808d01e6315a690c0fd22ed08fe67c81e903ce45f4466804d008600a41b6837f055a4c9c99d8c2d17ae30642c38d211846094c2d385b7047e30f299dc2990c062d1a993c04d008607a40f3917d005208d4993829926762fdc08694491a76514e15d85b100b60b8c38c8248a89307a40f3917d2292364299dc29903c6161c9248b4714e22d4c3de82bb0ebe0f8c1f38149190e2f7c12e840919354c9e026804303d2079c8be8029185a2f5c60c85871a42308c12e8c3d0b5208fa690c1e903ca0aec2d8805b04921c6c38f91470dbe4c9c61c80fd182e4cec61881a107ee306a620cd2128923102690c295053234826ddcdbb057a0ae46a74dbb8a16140427c850718b60aec8bb4d6b83d2079407e48cd86da0dfc1568dbb1ad6309ca298d0905362332a29c1e703d2087401383d71abd514669d82b918bd511e0f381e928a536ee6dd81e703d2514414b8299183e0874a2352f983d2079407e9135056603fc97c5455a38a01f2a29c241043a159c013545186da0dfc15688cd83ce07a446688c9004d513e08f91349b77079c0f4944f004e15c48b48dbaa89f0f5c6dd544d823e03ca24ec5810939512e962879aa8930a5c60f5447804e0f5c6184c2b81fe44d211fc1e903ce45f46168029008601345eb8c1908124a142e5845b0f62312436f85a1288a06b46158259047d51160f481e501024cec07f80f5182d08fe189823ea887058c1a881d6a883181c8b4543f86ba177c0eb804d04e950f635b851322421a7aa1dc339077650e639f8752a86f088410f82d0a86b148405580a50a1a0dbc0fe54338a2a4dea96ac16b25a950c60c78191004d50be0ef85150d9550b618c9404a8570a1416b542584f2037ca1254298a52062c106477d884a1b4c3be54278a52062c107542585ba0b2630182c8a8471454a0a91430a615086219941f8a2a5054a0ed1430a65506e28184fd095d506610394178e0214c2a00c4d5280150561cb80b703e1504e20184011d3d422e8458e73081e425aa08c0af01b2049aa07c5e70835503626b93bea817149426b8544a81313742a5540782b60c82a02c5a104890b662ef869085ab0b641b982d4a807057491d53f1874a4fc2a00c15d08f94ffe28f910ca7fb1f9c35453fba1c21aa29fcc6b90a8d4fde1d482d2a7eb190c18153f3889204e29f4c3a907420d6c35e83c6a7cb0d6c9f247db8cb64fa2127c06d049d1dce3b987daa7e3056c0fb53ef82764e729f6c3a906994fae0389156a7d3060c35690ed0405458606c9160a7cf0d3c1e353558a3a4d529f2c3a1078d4f8e32193b8a29f02441ae81d90246076c097806b01ce453a9f0c09106ba4f7e2ef8274a7bb145c34e53db89c6151a9ecc5f90d551dce3b98460a7af17d42f9857aa7ab18ec88153d389ba4efa9b9c6bb26e54f461ca86430d394f3e9a88492a7570e9c06481f7029a05640428091239a4eaa939c17924e54f2606393c8a79b138c9df53cb845e0c6a9e4c0c1004d4f1e21c812aa78b166c1f753c3a21e1a7a9e0c33d23b7476c35453bf8d724e529dec16308fd4eee28f90df21b6011c061814d004d4ee61ca91330d394ede39f8704a76b167c1f653b38a3e436a9d6c3a727594ec62228138a75f1bfc3ba53ad8a3e4d229d5c0c903ee0ab415381592753167412153a78736146c2f7869ea74b056c18f53a3845e0c729d0c39f26d54e7e22084aca73b18ec18f539b819207da9ccc6bb27154e5e1ad917ea72b10e42a541f38a3607ca9c9c52509b2151a9c8c163063d4e3e0368026a71b022413a538b86b602729c4c6bb07914e1e3ee874d0a594e160708202a6db196c173936ca6b70eb49ad53838d5243b410353818b7e0fd20f9c2e7072a190c0a483030e721cdc36a87db03e61a8405785ef05594dfe30186aaa6fb060c8af8202a6f705040f75133a2660c0a213c6ab0ed6109a9bcc37905514dde35e9372a6eb05a486d5373869e02729b8c7230fd511763b9845ca6df149426b8546a6db4784356536b87520f229b4c3a905ad4d9e28f9298a6cb196c35453638d7a4d729b0c2e70e894d562929354a6bf05240f9535d89ba4d629adc0ed230d4d6628e8546a6af0d5c04e535589a2151a9a9c0ed05ad09462db8250a6a31dec3f5534f8b7e0fe29a6c6530d514d2e20d850ca69303240fe46f18df21bc29a3c04f24254cd602693348f73147c3dc53458a3e07f29a1c07322d54d063768706a67f163c01a533d92b603844aa533b80ae041c03d5339807a4bfc89e84b2a1f301ac87c5337825e45f2098c13105dd1c5e036928688e711cc38b5335826605b2999c02f021a470498d447580fe) (ReplayFast.packedGroup 6 0x336414a802b0456014c5f48db717ee451c14a828b03ce078c0f48d1522fa364430583cf07c636fc2a9858b243a370c69e80b904ba324453080b3027d2fde66c88e117e6014c5f48db700b634f468a825d265d0f8666c8295051623845f9805317d236dc1f0805b00b234f468a8cb904ba511c8c4804d1afa32440d6808087c3336401588e117e601f209fd1470d8a04fc1f04be980a645b46794be19af206cc6cc4bdf80fa471490e4bdb80b6493c90e4bd79ba6100c6d148e58246262a470c05328c233ca0e6c1e703c6013418881cd02d922ee1698d6a8f2300ac0188c2c8e1f00bc0158c1e81730134a164053845602e4307805288df49b45fd840928b5014e11580b90bca014c1bf81e706da07a423a859b22fa0a9c2fb40b980a6079c0f480b908de45f423ac4750812103c6ca447597fe10045fb446f8172014c66c81e903ca11bc5eb8c0b17d22ffc14a931b02221c44397933b05c62f6c159812b01e511be0f381e9082210242078bf31b2a372461a87911ba63e6c6d783d5052a4c6c38887150e5e1b7c17182bb1a82087c8a58027197a013ca2e8c948173014c66c822b06fe0db45f082a71806104420480b91872307c6168c31005e166c9a383e9192e30642378bdf182e312402b870f033e068460d40b997da33e464b88bb0172346423a8c689177344423a8c5e8173325c1b6837b0b36484c02783e908de0c8c05c8c83189e11d614a931b0f6e4cea05cc37f06ea325c16b810d0056171c0f180b9052a315c04f8057057a11d45bb88bb0282312a23ac47514b522ee09e88e111ca1b1205cc10d0056304c37291712636315c04f8057057a02e445d88bf168604f43624c13821a00ac36d872d28ba4cec1718c51229636ea5f6c50b0a0213e4283928917da36fa601cbe119b22f5c6058be917db16a42c192c526352f8602981e703d245f46648bf7080a2fec60183d723fe0fdc8b48c1317c2170c19b8bec999307a40f3917d045610442048d991b46364430d8dad07ae47fc3518daa992f0dfc1ba81e903ca03f48b2920698971b6c03d4c0f80ae016463483fb18a111d68ae8270863351ac65b423fa6620492029ccd917ca014c1158319181e08fc23a850b0a0213e42839289266645ec02d80571b7e34f49438c6088eb079c0f4917d1b2236bc10e802b03ce078c0f491ab0ec224a45978a9d0dc2009c11a8475009a2e8c0a08c90847f2f941158cd900a60c64607802b03ce078c27c850703d20f5c11f8dc91896346410e917d004e366402691ab08fa325c3b08a9d1792050c370847498974ccc8bd805b00ae377c6a282cf18d108fe1158cd900a62f9418c8c0f17e6312c6678319045633645f28053181e33245f98c4b07ae079c0f4821d22fa009c026823f1b46323c8c2802b0f5a1ec48a386df08ea51740cf946b246908fe1eb802b047e1eb43d891470dbe499c8d5847528ba067ca358cbc847f495494085a70b5608fc6f84cc997e64aa4664526783ce07a410e917d004e013464a91ab191d48d60f381e9195632f48be91ab196d3326015847524be01f40cf805b00b251ac65782cf18a1312e015829526364ccc388871500ae016439786df05c611d4159819f28d635ac6284c0f97e630e46188c0f183e00bc954944500fa067c02c8c1a981f30c41eb81e703d208742ce917d004e30b4014804d1832303ca22945d033e306ea358c1a981f1b6c36f91470f624a8c92a9281189231142d585ad0bca312c611862d238d2fce089810d18690c66674822b0c1e0c6466c4bdf820e043460b431983ca0dfc1ba81e922d2170c16980fd1b762e2211fc4a12299014e66c81e703d2014c11f8bd717ee45f418c8be8847f336411f8c2d0b9e043401587ad0f6245c436f931b08ea01f468881b300b635e46c893111a7508fe66c81e703c607a48be823f183e160c01785cf0f5a1ec48b886df045a5114178819f035206bc60d8c19009e47e211fc31903d2079c8be92a90056079c0f28475033e06a411f4319a5d64c6a029ccd925522f7c18c92ad006216041ee875b07ca12cc2278cdd1992043423a807d033e014c02d81e31aa248d46434053999211d40d4819f03ce07a410f8bf304b2303c648805328dd303e0f181e5181d33260f18c1918920c540b8819f038201fc02c8c1a97e7078c0f28475033e06a45f98c0fa7d605c418a8cc897e745146484bdf86322f5c5f98bdf0b4e16a42d585ad1816304c5f6915b22b21c5c12c82b317b62fa408182950f5d2f7e01b858103ce078c2e692670f5a2f7c8a3917107ca12cc99f844f181e2fa418a804d02e90c662c081e703c64aac2e692670f5a1ec48a391710dbe51b45eb8bdf006e4cfc1f284b317d2113c607804d063205d2955d2ab0b5a079c0f4914722e21d6c2e787b10dbe51b45eb8bfb17da2f7c99f821f17d20134a37c3d7004d51b601881b308ea5112a35c1e703ca128c0ca54698b561732a33c239054d11b6200846ca8cb06cc03f523183ce07a491854638ad617daa30c6190455157e366855e845708ac66c545f82222682115c22b19ed517602c81a100f5516e9368d90a64f027c08180ba84574c9c11554418b7a51041295327a4da33a26d9cb05185702344d0811119d923366d7840d1b650b3e0f481e5059e03f23dbd1710e5908ae1bf837504560b4c16b82b3119a00a43db8c41264e))) (q (q (ReplayFast.packedGroup 6 0x1b6436f80fb0f6223343d393051bd123366a48d4f24aa34ea0e6d1730f221e7446684090e6234ec65b81cd0f4e323c38f86df28b923363ce8791187a330c6a488cd1b3a027c2038c168f3b31b42048c5e81c701dc002807511ca09cc1ba806f06fe0b440398055001602e4092879d17e6038c636840f18c9038e03b8cf71836103c23a8411197a30d46a093c51b9200ac04f82b908e2038c64a86d928b9306e61e8cc31a9223346e6802b013e103460bc0e31bb61b640e6945d19352fce037807300ea015460b8c3d198631b46a488cd17e5305e03a806f182e36ec4d5499b98ca32f461a8d41183200ac04f82b91335305e00c8cf70bca167400d85bb0af601bc039807500aa306c62d8c51182e16b4015807d0dbe1ec419b85cb18ee15fc3168c74983701d460c86d901f6496c6694c19a4be30723cec00500de01d4039801919ee34d462e8d69184e32cc6b185ad0056103c97e925f1ade1b6c36f85e50b76451c3d891ab066e356c6ba879d254a35c2472c8e51ad2309c002806f18ba01d469a805500ee306c97d8c191add306e20491731ab52396002837500de0dfc03a82d1017201dc60c8dbb11c93066002806f19ee183c092837a9827183c6b14bff80922ffa605c7c10c89300e0df809297ff1674152824097f7046c0024bf7801600fc0024bf38056497c04f899b81c61b62473c37f06da078c0f480cf01a6012415448c5824200fc04b46eb83ce07a410f8075004d06062c7803d238246c2071c2170dd603ec12480e30aae060436048bb881e16b498a481580de35aa24ec475093a36523ecc51b07361a7a3dbd0f107751cc620484111b311b363668c608e5b01d497b47278ea20eda38cc6b30d3d1b9639387548d9b10846df437b8c1a02e41b6837506f6265c68083c90d6e263a1bdc60d0a0213e42a4425383ca25dc1bf837505ae262c0708c5d1b7601d4630422ba6361edc171414b85722bf205ec2bb248e4872004c009029502e60028cd9183a040c0868c5300c62f92059c03d0b1e1f6499f4005817208ac1b6837f000a02cc02182a70c1e33641ba8c1d19f202f416b8c9719d102f60218ccf052a51246298103057a1cc2059c22b017218640f481e7017a009c1eb822b000a02e40598cd906da0dd4129860f0c360dec12f825b078a0f8411388c486f70dfc1ba82d3289236ec4734253983a07a40f380bd004e08ac00280b9016633641bf836d05160a9c12d825307ae36da129c3d706fe0dd430782d3289234f46308dbf24b61c6499d40bd8456001405c8cd906fe0dd410f860f05a651246dd88e2816702e40028cd906fe0db4059821d054e228c05e8295289e087c6118375286e305c15c88a4817b15c410e88ba8167001405980bd19b2094c60e829526361c443978ce924da325c67c933b18a5094e0218cce816707a40f380b2817b33cca3080b9817a02e42de8083000a02f410f8253186a33641bf81e706da07a412d82a70dca30ac01383d71b5d094e00280bd043e1cb466c837f03ce0db40f1837b03d23074088825304c6097c12d82a70d9a0f5c0138041011a023c18d89c5102a100409f8c8f12d225640a0899a902b347414a945e8d9b1b346db47d9a27a0f8a366c50b0a0213e42838d9123561d84366931b2511094e00280bd043e1cb41298bf30fb210046c847d983d2079c05e821f0fb2009c66c80b9220a3074088812710291f665f98cd904a602f4002821f0e5a30741bf836d00860a9c3ec91ab0ec21b3498d8d1497e702f4a2080b88fb3010c09f8b0284a708ac05e8005043e02e43058cd9183a0dfc0f3836d03d236dc1eb802700860a9c68e82951b6502e666c8005017a02e412d915d07c2336400280bd043e1cb412980b906da0dfc12d82a717e630d46ca8dd31b9a3e6c99f85a90b024b1205ccced000a02f410f81e703d202e466c8005017a094c3ec821f0e5a0dfc1b682a717e745746c88b61080236da3ecc28b0fb2010ca234be9987a0a5468e47d9a28a0f82372cc35052a3e6a09fc13f1859094e1bf8375017a16dc002826304a60b5c3ec8ce8844f34041da8cdc817b02f411380bd266233a21f0c50b0a0213e42838c31052a4a2205ec0bd19da001466c822b0dca0f846dd860b117a233498d87150ebe23848d5945091c3166c02283ec919b31b415c8d48917b341415c8c5687c33364372837506fe0b441b680bd054e0f842b888bd052a22ee8b48d1487c333b466c86e502220dd41bf82d1000a079c0f4807b07c2009a398c999011a2bf2396c1e703d20f5402280268dcb0dd41bf82d119da001466c8c311846305c08582b907c2154e918916887c326b40468b10844f0dfc1ba88ba827f0a5468840bd83d2079c10e80050173010c059c02700f70f5c674400591c22fa40028dae80a70be457f4005800a2fa45fd40058456336402988e117d236dc28581e70a0213e428381e917e602cc20188cd18623644920917d19224a2414a800500f6182c6df407b83d2079499d82e324463182002c02b0e5a1cc437291710dbe02ec05e8227000a050403d40b397d230c405980b906da0dfc11282a716c102e65f4850b0a0213e42839289016600ac66c88e117e608ac0298be91b6e2cbc12e8d3d00b601f436d86d90dca03ec993921d04ba182c285837f0a020dd427c850703d207941698d2081670f8436c80fb0db6) (ReplayFast.packedGroup 6 0x182c1298181859e11bc0f181e91a4a368c3ce818088df078c0f4879d017a34140c08d3a87c3038c66c800501720f8402a801b1b5e1bac039806f13350f86002801b017233640718cf7010201dc1bf837507c21bac03782d1024a26ac3058dba87c3001402a80b919b2020467b8c31005601f436c80fb0c1601546df921d1a7a01b4366437b805e00c40f181e924261e441298d10859f044c167431999ee1864040429f87c644f48d840e381c633a20eecd91080636ba0e6c58f25e504fe09f895d028625b209fc149028a254a071c00b22da020603b8cf706fe0dd407180810e922fcc679840908ea1cc46c8813f001600a4023846f191e368c64b82d718be041c0e68bdb229234ea0e6c19f03420c6209fc3d719ee078c0f486eb23a2035469d811d05160a942d68c5f1a221e9401790ff0f35020667980e300ee33dc67483d7010200a4018802f005a1bac3a48bec81030dec67480e319ee02040e681dd027e33dc1eb86eb0096183c6ca41dd81c633a404081cd07ae0774375804b008e01246ad8c1701fe041c89a8c5e83bb038c674837b0102073467b87491a76127402d8d5b18be041c03e8d5b1b76142a0e6ccf7015e07740f181e90016015403a806f01aa474415280ff2426344403e8d3b053e317a040c37b19d2038c67b81e303d20f7404081cd0016015403783e10c1e474406a80ff05160a9403e81811a1222f428543e19ac61e9c6a041cd81020dec67b81cd027f183c6a0805b07c216b409f92f90f4f319408394550f4d0f866098cf6839b02042c083dd06f633a41eb80e300ee0dfc1ba82d307c234d46b7805b0f5e01241388c97039a2c3a3d7c1e703c607a48e8802701aa03fc10e828b030234221f0c49d1b760f8402b850b0ba3041c03e450b8db21b7c07d87b1250623321f0cc5b07c2016c3e7449d80ee036489a83e101fe04742d48d4100b61272040c37b19d20f5c07180750dd6011c04080ff19b2041c2859135189d142e2e880ff07ae1bac02485c300ea160408383e10a1616a43d687b1250a45c436f8457183201fc89a8c0e8ba301d493642cf820e3192040c0e319d20f5c3758049008e16041bd8cf71836020464a92550c1e3272040cce907ae1bac07180470092160460d807506f601dc0f180810db645c42e882cf027e3e6c3cd828b2641174603a837f06ea174416b91488ba30364285408187ae1bac02380490b02306c2e1807500fa020402b81af181e0b3c285d25507c3142c28084f90a0e45dc1f08dd286f733a4071837b0ba2002c025804700921ebc45d8bff059e305c2c085cf1837002c0f287ad0f62451c8b886df07ca01f40408059033e30649068c7898333064a2c4c1783ca344464785831b4616a42e587b10dbe0204a2e819f28992ffe005804b1176012402383d719ee305c6888c8f18be160c02b807d0db61b7c8b887b1045a172c17e85ab0b52369c6d58bff1b45305e00588bb0092011c21683d700ee33dc0f18c1b0252034c1458c1d0db61b7c8b887b10f3649549408c830b564a8c60b4c1d80fa015c6294c1b83ca1d84370807d0102015c02c819f241a314260cc1450459305e6928d2d1a522ffe2f2862d0b32471a45dc1e501fe044c08491cf18b91ebe2e8800b0f5e03fc089810922c51ebe07185d1008e002c1bd8ce90f5e01f4040805b00b2067c6438caf28d606bc6a247af81c617440248047009600441bd8ce90dbe1ec43d78bff00b622ea5ffc6df0f621b6c8a383d719ee34ec4668c870bca16ec95192811aa216ac2cc8d530c5a15ea3d7cd111a0a160499445d199d20f5c375837b01c6078c0f480d523a20a2c07f85d10f361c5436f807d0e1f016c66945d1a3a203fc67b81e903c6035415283d70dd63424682805b00fa1b6407d87a70e1e4a0a1bdcce907ae038c67b81e303d200a4017837b0dd6044c06a828b054a34142e887af0e1f1c3c159881497db3444647859d17fe0a94122831104e50dee0f181e906f52fa6005913497bf4954472c7ad228e4c3a3cec28b01a91c3e0f181e904a6315a1bdc02906f50f8608e913486f700bc6848253854a0352071ccf7000a02e4005805501c60dec036870f04a60f84611802b00fa1b7c3d8921311990f86002837b00da1c3c67b80e304a60f843ce802b18611e762d6800500aa002c05c8cf700fa1b6436f80fb0f624a0c3ce82bb24264a046ad479d800a015405c807d0db6002c67b9213265a368a1f0c00500aa02e46b48c3d1a9237a40158bde84a7094c1f08db68e1f33dc00280e300aa02e43078db7186236bc015840f26310dee071837b1b6e318461883e12552497a1f0c40922e636421bdc0e3000a015405c8cf70e1e094c03e86db22e236dc6af83e10f363452129cd5f1b6e30c42078daf0c1e2fb209fc60f19ed038e05c800500ee33dc03a806f01c609c409f812506f6094a09fc077000a01d4071827106ea01bc1bf82d100aa002c67b860f242604fc6a48d051a6a308c3ce8d3a827f001402a813f1ade37a46928c451b461e762049332827f1c3c8e4800500aa02e4472871f0dbe01f43ce82c515fa2fcc09f840917d12fce6b484091ab523962d8921d049207361628c5c81c70014037807500e6015405c807719ee239413980e30c1e45cc0e68d6f1ab634d462e8d69184e102497d41cd839a2fcc6388c6d18b64a7c62f4bf39832)) (q (ReplayFast.packedGroup 6 0x1f543ef82c397f6344208ac38f05be46043a890f3022a056c13dd1651675045616f91810ea243cc3a787e1022a0e8c145838f1ba6036c542889b113e146c17291030d3e09ec16185850d4e17c432b865921c9374e16f91810ea21be43a790ef071e374c09d91112211374e16f91810ea243cc1c7874f21de44f434e863b1ba645943f080ff2382136c8ae4115822a2e42555c18924ed045608a80d907460e3c16f91810ea243cc555815b221613c428790f70d3a0dc49ce4aab85be46043a886f90e9e1f8408a80d9071e46f409d911126ca50a4556411595562e441d1910b0a1e4fc406580c3015e056c1c782df23021d443aa90f30dda1a748b281150c7601dc63281d104460ba40c488b9004d2aae5558b908143146c1d1828b0ea20b9437c90f308ea440c34f80a10b0a09f2555c38f05be46043a886f921e646f409d816322222aac28b8d750d3e17bc24e8a66a37b0b7c8c0875121e61d3c3f083a3071e03fc8b28d751ba60c7c1b891bd23834d945a051bd81ae062c26d81d72357018c04b5165874608bc8b24a8594b2036c542423b8476193419044eba2f613ac24b51a5997a2dc28c6cacb197a29628c2c185276145ee2188424a2ef10ec313516586360c84366863b0bde1a6a8b1c5df045e09ba8aec1db03aa019404b514b89aa1104900513d8a3644261038a58a20b146c34f427d8bc609f43df85f085cb1d443a781df18260b943a2436386c60b0419d50ffa1e61a7a6f8d0f70092479a6f4c1e705d2444a6efc51b073637240f74ddb8c9a1a3a6ccc0f11b31374e11c815f06413736137806704e922ee1bc88ba9b9344bc8814dc38472474a6dfcc130e0536ee0a98165004d36de6808af69b6743c41034dafa862083a6d6c63b0c9e35ac34e4daba3021d3c87791a09b4f0de41b5837f1ab5368e522818313e536761bc836b0639366607780269b2b053c0134d9182fe3d5a6c1c2eb0c7135f618e831f009a09026bcc347141d35d631d864f0d3a440c28b8aaa9ae3146c5534d6f85d2009a6b5c51717a135a63818d6915350cce19982029ad31be465e4d63849603c416a4d5f85c22c226a8c2d31aa20b5a6a7d0db1a9e07f26add12725660e123cec0dd0f39354e16f82e11699354603680829a9f011c0684d4983fa436c02391e69a8b447c1df4d41845e09c269ed1a51d6a3efc0828edc9a77043c75a4d3585d60e12696c0db040d34a606f80dd15b134963db82049a430b7c58b4d1d8c6615ea183c307070934660b481fe9a2b0b7c8c04c198a423062688c7590775342631d84809a0303741034cf38df233b63a883bc99c71f7c3ac83bc99b305e40ea4cd3850617b2627c3a5189d333e0c190d69993058c2404cc3868e3eea660c23704e932f628d9414997309fc8734cb78ac21982659cc950c4132be2dc8660993b0e9486d4c9b874608ec64bc27f0551325630286070af5324640a93aa991f16b49104c8383c650d263bc38f287931d602d946498e310048de4c6d8b3e0fa25f0c52117c10b3e2c682ce98d31104a004c65874a4e92630c39326f5317e1d193a2807700ec96b427d843209f236ec4e10db911d61cd8474918b01a44624c5d80e651aa62dc51727a1315e0e093ea98a30e9c9a44c4f8a424dd2624c3d723fd31161d591868f1b07943c64c35874207ea1e2c59d078930c602892ca985701448fb4c27a1de1f8460f4c238756509a60fc6a921ae194c0bc84ae983b149c26f8546983745cc3a482a69833436c0fe80a502a9305e0b381fe98270e6c28d86f921e607bc9f79102981f145c0a1839b03dd2ffe1c582e1076d2fee87787e117ef435c5f9c3310d512fb635a853097c305a45ebc64f08fd266e1d393ba919b092c137826d0c16018c16a48bd8f5e15ec34a82eb222522ee1748552902b03249f847af849a181c898463182b60d44190831b0c620ba42bd86070aa51e9e28a85308f4b0dcc1b382a88f3b081c9a081188f230e940fd4009813e00cc004477d82fa435a398c5310e1f463435446eb8972445236ec4f109f6193c9de46cd86f20da411782a88aa70b4c16b80a5271d142e1d19379063912761d18353045e4de49d144758a3607c2237c06d04ad0f861178274878b0124152824486f710fc3be849086eb016c941431980ca04bc0df8198859f0bf4116429fa4ca0922129c581080a1f3a113c06317f5038e2c780e280ab0154674806917ee154a0eec095012e073c1374181a21226aa071c03d053d015602a8be4810300f42c791b080ab33dc04080e300aa060430c921303b906061eb80e30dd606040028cf7010201cc02a9213044e34ec65784071a8a19bc3438d53066234da113c08119b201541eb80e30dd6060405c800500e601bc67b837506fe0b44305921306f616d46dd85010a0e089c1298671095e0fd2129c253080e368c5f08bda84a733041968d82844f02e403b836d06ea1a0434383c50246089c4d4418181024c0467b80810c16015467b874906322f5c67684030842317a02accf70102186467483e119b2038c0408cf707ae1bac9178055030244d407f870f19c607a40f1803100fa1b7439788150566035414582e283030f5c07186eb0302016c02b8c5a83030f5c07186eb19b207a40f38055004e08741f0808119ee48bc305818080ab0f840408cf7245e0f5c07186eb19b2078c0f4805500de) (q (ReplayFast.packedGroup 6 0x954168434b84f6354c999934906960d4c43c5265801603da43cc0ff24ca21e45015333a69202841a88b2c9aa70d3c9a4434ba6660d2c6a95437889214326e9c3a502ca374a6bccd7916bd501e87093aaa8030cc40db53ab87160ef20dcc7050de606e29a4d3ab28024d24a03543592822514013542d8cb64d9425e843f02fe4f3a0b4c64f0a4205a2992d3ef264a0c6aa03d40104f64eac35786bb1aa646045af540184f64eac35d8d53170e02846618a1ca7df0c6c2d0831ea7574eac13d809d1aa64a0c9f75181a50246029f7c09d17814fae1d28165064201240fb53ab84f602746a9925f170d354e6a993ab170d05a60b4937aa7bb0a4c1b253d18e0a1bcc0da53bd8fd61ab29ddc26f04ea019c8ac53ab85be0b745af53a58fc21aa29d1c15f1b6d4e7635983bca71f01ac0c943638fc21cf41b18744853b09e414e537b89a643d29bcc529042549ae9358a32a6eb443c88153498d5e5092874c3ab21d137266e48cbca68f177c314533b87560d3297cc6ff25f10ca61948744a6672c5c16e8b089b9b030c6e68026a65f447c1dd46f18de206f2993c519264d4cb628c838d264f050c0f7532180c6019c1684d219a422cb298cc3a304724a1a8d6c3a3047246b298ac013004a05ba1e3c3ab078d4c46294819104254c3e27e80c3015909ee13d937317814c161cd91109b07111c32e86491b05228645086aaa5fb136c2584df1873637c297dd0ef04094be63ef86a0a5ef033c15352f3841e01ac87b52eb8746059406581f6a5af024c965804103ed3f163ea8fa78fc24d92162cfa71dba0b147e252cb807e024a959c065032517562ea857aa55b00fc04a52aba41a019404952a58d520cdc7d452a3a6ca060c450430d861a0e1294fc13b03ad49ae03c8bbaa3bf01940cc51ad807e0a9a5f0cbe1040d45de0078198a2cb0eac1e1511385ae49ac1684dad80ce020a6b5c27504de326e033825697c343b435548b9875a444a38cc5f5193509ee8b2827f0e32028407f827b045e446c06583530bbe46b213dd1650e32028492386b3071e02841dd874f0ea21d4c87787e121e61bcc9ec88b71172280c13f80ff26ca08145a08abd075a0b5c1698d51228a174c32f8be1166a45dc03c868504f52f8613f83a317c2477c6b582391b3109ee6d68a030d1e12dc0de813b04f535ae15485ef1ad61a7a943c0cb054d445625e9114a50b05ec19e5165a2ca08bc38c83a3014203fc1a985df22c609d403380950196010488d837906354a0e1c792829a33148468c52838d660ef4940c74f24cf1f849bf4be188822f828b2c0a11a42491c1c783b70e9e1f84359937f162d21e603c8b348e33499c13f9165074602841c787190d664a04154822f10f2491c98b5281871e17bc6b8869f0fbe1d6493bc34707751c661c7827f0746277c501851b045e446c15480af0bde11d437f87df0e31499e8b282df1721499604d8e2ca4bf1acc7e4524f832208328b2d16524630d4c59d51658d663f2405086af24621d4487986f9071e493c8b28fbb02764444917524f9f76491e1a38a028f971f2c322523585d204bc18d5231877e0ef41c6922f868e277a353c38f0d390d8e1b186a6a447136c0c581d4a3ff17bc65951f78c9e058c19051c9845e0aaa8e0c64d046e0c82885c7cd1a01374e11a831a9b6f08d41904b6f86e60aba050c355014121e61c78d5f1be2299a1e5c04b08f9045668887ec81431acc43c80a1022a0e3c07f8db70796374c1708acb0bbe0b9406e93830ca6196c5b884db23062dbc3474dd381fe045405088791b6e0f2c359838f077a1d3c3a890ef0fc243cc9b285df1a021aa457d865309b6460c347910b15f10f2e0ad83cb011e08d40ed94070cf609d26dbc6b3071e03fc6af83bd0e9e1d4487790f31ba636da8ded14509612dbe5b7910b8c764f721e5c3a5075a4fc488591e7079546962ef8626a31b1d3c6bad0ef1a0122ee1b888ba90f31acc43c48a1a1da435a43cc0a110f222841708b6a91430e3c1de875121e635d44505161875a035a450c38f077a1d4437c874f0fc24d9445086a90ca6177c26d868e90f3028443c513d8df20b846764a858bbe1882450d1a5155921e66af8a8481431acc0504631844635ba050c1150142056c13f83a3071e2cec117911b22ca501c154831b01961f543ef85990be6088c1b887e10eb218c41dd8bfb26ca2284a13895090eb1aac8b08206814309fc1d1838f014208bc88d82a9015e17bc2f985f500aa35c434f87d50fba1f7c36a875908ea0eec43c887517f622f41d68a5881430acc1c78a67014237c41dd87e50e064d945a0913d17ee2af289ec4db075a062c35486ab0ca617e425891452261442689784749be343cc37c851b08ea1a7c05785ef25c934a6287910c94ef1a5c1418384822b1acc5c881151aa60e3c1de875121e603fc53b8dd31a52354c1c783bd0e9e43bc10394251595374e1d293f1221613c4287869d0c763194a0383711be129de08a8d53071e0ef43a886f90e9e43bc53b8d2d231929de06f8dd3022a354c1c783bd0ea21be4884813b222229da884c38f077a1d448798d750e9e1f849b287550dda1be48848a77a84a29da884c5df0a3632f434f8b710bde062c26d81d70d1e01dc32981190d4e10b4872c5f90c45374e08a8d53150b0e3c1de87510df22c2465e8a66822b1acc08a8b9085cb) (ReplayFast.packedGroup 6 0x25e44bf5501aa023aec0868e34aa0304440898df69a773efc69d8e2ca9ff012c15554fd935a0b6c4d054e785ba2e12580d4e7160153c68b98313090152fea5f847c9adf449c6b783849f6b01a40944b0d857a0ae47da497f95822b3c16e897e96032c34a788b00a9cf53b4a7354fb80d6018c0eb4ce3871e338c3534ab392ee2acc16f8aae92f353ec55f82df12f153ee16d82e112f553e62998701040d53de052803f01a153d63db820697b704345ed54f3886a2e22a78c2dd131d53be2798138a9cf539c4c554ed85c20b7c57e54eb898e271aa74c4cb00f210d42094a0585be0b8450252bd802a4af2a73c2db131153962908c509abf005c00581748c8f191c6af549f812204a2882c39b0df243cc23a9105015e527aa71c441184d538617394b298d31484634545b80e24562079c0f3271d368ea2d8da2a9bf2c8c1a18b2ca3830d4c8e0528784624a1aa6ec52108f9536e065815903ed536675a8e2d02023b72932c00d24c9535e0e2820ea9ab003400580f481e7007400b80f29a3b445c68e850c848b091402681daa9a718d4177535f87264d7aa68c35d03b14d7e28c935ea99f166432847a18f424d9288ec38f0686447462d53918c9e4e42a66c18323b9532e0c6806303b136be2948daea8a306d4a288202a7eb0e7c1d493f4982f14841d380cb182d53262949216a7a305ec9e890d6a8ff0b9ca3f54c787120c0aa62c04d054d530e1e28274a9830e3c34f54bf8096479a899d133296152f632e8447095552ee32e865f27ad52e60db92aca96f0ad419c54b589a619423ebc5bf0fad4a16382873f250952ce13c839106c94ade1d092b6a50b0b9c1a29284a9630e5435054af8ac216749dd449f8ada127aa56c7030e6a0c0aa55c345060535161a48d4518c150e617383bb28720cea888d333222152a611982aa8bab176c2ea54a786ba52962ef8272a8ff0e4ca3f926aa947007c00c80f2a943007400b80f6867b0d1419e549f8bde0aaaa4ecc6105ce1bf2a4dc39324d644ec9a646378c6e1124177430185ce0c02a4cc44b0c71525e3359496a8770b9ca1d42b18d220ac434954978cee18e2a4ac47d08fe192c1f654939a221aaaa1dc3432875524634a82ed0709523e00e800f019d21d687787e110e952363218517028a4ee217fc34505fd522e1d4947ca7d74fac9c1545da222440c09d945ca91349ac8978c5aa8f314a4a3c4d1187363442a43c349265e3182a42c231011e09d2688c7e50fda4edc6885483843a087c137548184661942a3fc1491ad151f61cf91d6a8f705fc8ee547989a6485aa3bc7d50dee0e4c88882f5220551d61d59473873e0f22a38c4e103ad51be1498744a8db0524756540584de501413941eda27607b2a30c5b50af5517e357854ca8bb18ec9bd5271808e49c29dbc39b276d50160219404a3bb196c8ee936480930aa4024944d8b2e090a221c64708854fd613f912d0fca1c0c43a53eb8ca61a429dbc6f921e6444417d9102a69b05249fa533385fa440a97cc64b0d2549ae1c98519029207ba918c51b02924f8a896c39b0a361be48798475225a1a7a917c7e1269945de2d986609f2b060c19e93b721ad35e603180f69ad344ec1814d5f8c9615ea6a9c51b07364be423a4cc3803e00440674bff87b60f5423d49238092011c18d48d789363f0246ac1091c5923460db917701a122ee005816e8abf468c9f7434b863e013418e427b85ae0b4c03691ce836f005400580d0814348c499981b7069609ec05088bb0abe4ccc4688fbb05c22f02468cbc1068e28fa2afc3ad11ae235446888d316be35e4a2e944d071e0eec2fd85ff0e9e177c3f08fd326ca1aa45b886570a5243dc10780ef286200a411a8f950f36160c2af48bb81424ccc13d8d5f28d9028699980a0869b4fbc021831a836f06dc1a0834d04f60d4c6af88bb15ee0d04596918d17fd22ee13d8b5f15960e3c8c683b6869b0d3c0dbc27b069a4ccc0db8acb15d2330c4f941b784f60d34999946f1ad251c40db827b28e20e646b48c4f03c222ec0bd82050e061c1487787090de61d3c3f586a912464e745e049238ca643cc1cc82e1178a177c28b869f0d3a0a4431d83650d1e0cac25b926b037522ee519945f1f764e745fd874e836f0e64a309445124605ec2ef86af189e0d2c3598205178a1c0c38287090a2e43cc37987eb1aa61a2c3498653096e1ab42fc88bb027649ac0db48bba7d60e940fb88bb063d35a6a389473245e3eeca2f82e11ad20812917cbfb0dee32f49178a9aa8e751cca304cc385c2330aa39c2050d6635a2a38cb5f1af2283ca2e838f1a4951be13d93331abe0d34a36cfbb248f491c596533386960e748e5434d869a02860508bc0869b0d341d291cb06950d3613d9333069a0d2c13d83a9266702845af8ae926662a6aa35c4210d5551962618bc6a8c31acc519545f94660b84507545d8d662d7a6afcd5f1659516e0bf817b15f551662fc80d905a951569a08202a8a31bcc382544f80e20b52a26cb5f1af20e3ca24c6b3288f045435549238d66248aa22c6b3123d5106110821f05a54fbe18d93ef048150f603191cea7b3093416a53498cb61ab2999d10b197909de3f093d903c243bc3f08207066a03643a2827705ad47fe12a807105a1354e2ef863b0c9a19248ff86a0866b1aa419a90d69a6b1a5469a4879808e0124190425585ae))))) (q (q (q (ReplayFast.packedGroup 6 0xf140528deb22fa323c09787b1193e1b7c016807ca66f55fc99590b50b7216ec92d8c631b8e36c419b811319764aa4035805b005601f4619802d014a4cdc649532b80b64874ac387b10dbe00acac4957d07020dbc307932b055a0d4c61555898b4648b462355878b9e55faac2c5bb1b71560e34b838106ee16ec99882d10c1156069959213055955feabe826719e9518634b869507ae5182abed56f294912862508660a1971acc865557baaf6366c2008dcaaaf710142058d96aadf55bc132825b1953337c654832d19a955e632f84aaaaef36c42008d92aaeb36d42028d92aae723846f655718b7e481aab7d56f07fa33aaab7c25b04ca335466f93bd865e33fa983c5bb0c1142d634b8695043a0f542d1857a87bf161422a83dea13316b469f507791c236f2753c5810afe36a261dc06704be025a616cc2d0872034c61d8df6987f0a5c8d84c3d8e42496a14fc05f05720a7a61dd26f0872034c75c4c3980ce010c12d8096985b10e40698eb50872034c3098ea71d7216ec93683f5002a002c2929195185a30fc61e8c2f1daa101c83b8ece985f14f424c4c2d8812104461c853d09a20fac6178c2d093130e62928ecd187630e483bc3eb07da11dc82fc59f21e93a9e21c80d3138a041c75c93311d4d413635a86a8a08b1aec1a792aea0730e840fb429f8b5a0a7a7c7d1a10c061c249de4f818d6a3d465f6919907753b4e1cf912c9d4b037421994f89d471d443ab8e598df243cc3a68e4d82ee440a725c5270756083a242c06500821212714ce4d1d052f6e2ef8bda894f129c9c04bdb8b663e0400580830cd219bcab38f811c52013c0228f510cca19c40288321009600a40058e4b0c32184c1558f8f20722f6c7528ea31cb20be414b8afe97b7417c8228ed317b642d2725cf51064241041fe81d713ee41dc826840d1d4a0be472550419d0642ac20690a29ea33d4474b81b11c353d460d981ad1ea138a67c0800b0b6619bc3348e2922d23d4e851908307fe42aa714cf811c5200fc30c8043055619943388041064219bc240800b2ace19a47c7903920be410417b82f91ea5410658f8aff052e42627c7c5b322d138a62d98f81001619bc3348e2922d239327c0c6690cde55bc94d95671c5239348a283fd1f1e41041968f809f1f101c7c74e4da106101c8554e298cd23a0c98386691c9a559c1fe832d1c5155be2d9866907f23feaab6c8ab068622a2929c063012900ae0159252aad700bc03e556980b601f2ab3c6690ce23f6aab2ccf321b1434e36a90d8a1974fec9ce504da1560ff48a28f8f9f1e0cb482650c38a4a4e7a84cd09921a541de7cd90c305f241da45dc0171175426686584552131558e7488e970d323a4aab0c51d08f613ec2a34daf875636baaafc17b12fd43d628e84d121e9479627191e48f9b4c143e690d6aabb31843e6877ca8f70b9ca3d555b871e14cc3c987950f3e1f8487987590d521a741dd86530c760d04347555986860ee2aabc5b507e91dce62d86430ee54e8e1c981eea2c70d4c8b1518586a24e8a1e3c3a1078d05460a891849ae3144c6b84c1d8a3a3072167c039059d50ce1c99432a9330bb4a4c437f86fe01542f7836d0559154ea208552a37f175c8df543f811e50faaaac3a51b7618c41915553aaa62edc2638a2aaaa7132c2628a2ea5c70e34971549183ce52428c7d18f0a61554659284bf165527ee4fd84cb098e2cc24fdc9ff098a27ea734ce6908023a3aaa7c31d08f20c6aaa6c3990d39552e1cb81f0aa93551449984b9125d43fe1c790fea3ef0d548fb5547802a002c06a5545897e13144a452e3a65e07c2875c14f25c5304e609847506f243aaa9dc4791b3954ae00a800b01991c063808532aa1b170c2bd54d98dee1be48778795040e042c2994ebba9b23aec701810d1d4d3aaea9d8e0d021a3aaaa75d52b29d549e626584c514753b9693c84aa91ab2354a868e0302263b92144c2890bd9525e1759496aa87550c59884b91665550e26284bf1679550683d8e76aa7f0e348ce553d80e60832a9dc103020e37fa387c70f0a6554e60ad81daaa6f007400780d0826704cc0b7552d843a54b26e1c3a30552370c15652a7a2e6120243cc87923a534661d28d18888b1114953553580f206ea842c409210953aea758960aa6736ec86d5531815e54be1c681f0a0f741ec852552d84420aa283dc40920f54e761c7939caa57132c2628964aa53131c5e4552790f2479aa92c1790961548e2f78054a5c71124971552185be2d1aa8fd51f14da0b7c534551f85c20b7453d551da2e60fa48cb859f0641164e2c9859706395406a8083eaa3b716541f7433fa3b60cfaa8dd51b145e13045e1551b898e12e451855198a2a14445514df99bf2393c0888e5eaa030e940b2804b03ed34eea808d3aaa2f0e94318831f063a08746dd5515871e0eeaa89c17912fd542610e9508aa230fb4008857aaa1f248c06a52a785d24a9a971c2e925c5518e2b09462a9e30c44a78550d91aa041c0858e34914b229416d88a2aa173f047fe8faf20123b9c6388fe09b2b011c6ca5509843e09b2a82c01101a9505e2cd83e89d77041c0818df68213505c08495051d75541e0c1897eaa0b040471a4109820a04246fb550380d2010c04b47018e02435aa0bcee51d4e043c70148d59dba23547df497fa82e435a187c0b714a50c1e187830692f3) (ReplayFast.packedGroup 6 0x10eaad3c5f90a26464229dc0ed0a75569601582a8a827504c84555a3872e0a640f855a180560e041b782a897ff14845ff559f871e466aabfc7b70ef94c9e993883eaa7f55fc1eb8feca64f130449952b98a2a54fa45ac3a7116921be28a851110dd14be95c852e8de34c9c0a186f0ab3b1adc012559b8a5e56663cf95978eb249daacac5132b271adc353448389e2120aac8c6710c51201e2198806925310bc49453af832612c2664c64f09c2332245ac0c922490f560ae84e107a90f6e1eb83db09b614a445a4461a4d64ebc230558f8c863c82ac6c4e12a89561e0bd8f029fcf3f9c78d54dda2561aaa8b2c39d069e45926c9c3711b250f561ea83db29b9447e88f81eea4ef0e3c93b53e787564f9a49dc93b02862112ac1c7d518b521ce9b28872aa931e548798c5aa3a3552429842698ca64132121c2690485140628085468027006c00991d1000956060128862aa8b22b449453238ca21a4a81bc525095933a61ab917e929f0eac99148b5831612b2456c8ad19d222d44a79544915b33a481b85df1159551630e809c99d30f541eb8ce91fb946e61d491b899d3563c67448b599d2560445a524386ba025281bc3d5206e0f5c7ee5037a4861abc674840507fe0f5cac38ff0929f40dc135894ea48733a4aa2958d2486253cac15243ab1e22d24a7d0370036490c00992df012e33a41eb83d50cfa19c421c84810962253aac7c40507ae3fc2ac6cce9206e0f5cac1826b116a10147f85583ab0655f2ac5c5272b13147c2a3558387ae3f341da83d71f79551667495452b030f5c1ff8fecaa8b0f5c1ea8f5319d240dcac095832a8a004c00d903719d20f5c1ea92df248619f433884b10902152c4a75583ab020f5c1ea826b2a8b55141da9054ab030f5c1ea907d081641e2aa2c3d707aa419297fc3ad284d41ee27890da92a341ec208840720f9253eaa289510976253a925c4051cf140de674903707ae0f54922c4071fb940de1eb8e3299d30f5c7f7453f89b6480a29dc3ad21ed14e649483d987ae14e467483d88a730f5c67543d9aafa22d41ec83db0a7640dc29c853f0a1940de1eb95812b0e45f229dc3d907b614ec2a0850c916b0f5c1ea8fdc804b0f5c1ea8fdd12520f5cac18fed2b0e3fc47fd84091c6610147f783d70036004c33586850cee3fe47e68ff7004a026492284e11e2e116c45a40258c5616ac2c081eb07ae00947cc825b1f7a3eb481b83d7002646bc1968f58a06f16041eb811f187a3b8a012c3d7004a004c01e82f925fe1c4c3e0924b0c8a40dc78b558787ae3fb430e8ffaab0724a41eb83d52afa55fc3408fdd2b030ffc7f7557f87ae0f547ee84011fe155f61eb8ffaaadf102473a512fa25e4c12ab4c21904360d92822c39d2089556e3418fceaa1b0eb41075337873a0f22897d12f0fb1377e31d813b1bbd4cae7d38792a21344243ec4d53815e354a447c205111d168e20485a2a62718641555307828a05045314b1f963e29740a189f6a553019c9215251aa1222aa915c3a126d548862938546a3773f0471b81071dcd12862c384a0a2fb45f47f751a79eb2122c7fc4fe79fce3c5422a8f209fcf116422b8fe6987f162461f517d9fda44de2058ff0a16b14742a243e5807a0f92753c5c10d1d37ae1cd91210fb1364e327831e80fb16b4089807c9b03486c6a64cbf8d0a36d264fc33719fd0f7e64f83de980701946014c9fa28e1eb49104c8f85760dd2396c2b305761cb45f74c73a436560a259d1a70965128601b83e2805712840158b2e98171acc6054b258d762c92635cb310c862c6a633c00f00160662605c6b116592f8e8dd8db091cb174c2bd44a1894233aa3ebc40b1b711b9e6c98db507fe36c2250c4a122e63392003c7c50f921b0c373800701751eee3dd862b181512861eb86970a120e0c27f84f7043a239420484a10f621f5c633807300d22f8c5f783371829319e4728409043a12843d884050802319c5f7869707ae13fc27b850907061f5c60a8c0507ee0cdc5f14c67843a1a5434b83d70af616ec3d8802b070214241be85050086540c04c82410516319c9089245039e04e401393c9015a047c6a18cbf065a3602633c0ff1b96378408f8c6b1ace351c05ec05f01791286472840508124b9c039807500d22f8c5f78c05066e128460a48e599ea08742cb946089431a542df84a0805700ac3e1d21b19d51ec634b869507ae54322e2c5132ab50c4e3018b8484cf1704330402d809a4c4a015ccd52ade2f9c01580fb0f561c6c8a3957f2afa099c8b9802d0d2a0c4c2d08651089e17142c08409245517166cd84110f85099e8b9957d0cfe00ac07d87ab2afe00b62d68ea70b9100ae02d957f2afa00ac2048353005901466b2925b243a0142016c267005a3572133d21d005a364cac18da4805b00b461540519baa36c49988c66805b01441c0836f2b0100aeabf957d04ce00ac018802c84cf099c015c05b2afe00ac66d921d06ea0acc6d28d930d2e4c1a133d57f0056099c2d1c03111c9099e7539328805b160434a83130b42194422783e5226e4ca2015ccdb00b655fc2d6957d04ce487499593371baa044c0158313062237bc64f857f005a01f62e592512ad100ae02d921d0b460f5434b8509070613fc27b821d005637cc3eb8dc08057016c90e925b18e642d432983370b8a331c037807d188e4aa4015407d80b6)) (q (ReplayFast.packedGroup 6 0x12cc2d2823f24362f74015838106ee09c4168814b17dd08fe2078113133e188c998812880a301442d2802b1a3e373c6f38c070b12044c01791b10e221cbc1718013009612cc1b783ed07d615a42b0823f18de01bc0528c1901a908fe15982b91a9601d48ac40518b4a12cc47880511b9e301c08989a1047e188a028c5a511e212cc02885f7122e2f622fbc40f022617da48bc8f1022217dc207840b126523c601588f1122e348a478c297052a310a2fbc623047e267a028c02b1f36300461b810d263608ac38682b301f601448a48d4280a3016c02845a589661a5c2cd85f6896700ac1c0836f054e1d2498a43df8d0633d41ef8d0300561a5c4788f9b1b2e00f43068dd50b5224742d285f70b32375c2598944923b00ac7cd8d97007a0e041b7828b054e1e6c38891710e5e1eb492a95772af61024600803f00d2073c48e80951a8603fc15d82e2929319b46ec49458d0a372a478c3df1a0633943068cfb11e224ee0158cd091e316a420085810d2e4afc3d6917101020a2c2fb859911e233f2499c68518092476009803f06fa141410f825f2552019c61d92df02724f22464c09529ae47a21efc6831a060f7c6cf85a50056344c6d0829707020dbc1548b608b4b1a14abd43df8d06340c015891d0b0e24ec2d2893311920f7c7cd8d65007a512a1efc8c9005610044978d2b07be1a1468d48c9802600ac1c0836f05521a5c34a8d1f052e232431195850af524ce009802b07020dbc15486970d2a169c2bd89331a3e0a5c46449338b5624cc492493b8cf2340a499c4012af619cc6ec492f8b0e00f414b92d2923b37446f384010cf2004c6f3802b0d2e1a542d28ded123a169c2d6857b043e353248ec02b1a4600f425986851bb91a0e3418d02922f0a646104901993e331c66282bb052e2bf2478c03d228e45c41f28643045922b62cf87b0912b04849564873820608aa437cb0f00362ad2434c04100ca06fc04a4863871a14540f886f929b233b242fc3492afd20fe68a90f11a5920e600982ad055202948a9483386f20dac18d422b852a08aa416c013018a467a414cf571c5e0684789456fa60e2c7a246c48d0ade2cfc2608b3c8adf131c25e8b40891b27fc50184b914010f56a8d83d487af003c90543d5978a2f1c25e8a32804b056c9e5401ba6fe43b48d04013804a1e4c414801b128a15bc35a801307ae218c1ea892f0a2214c425b954487af15bc00d959d1289009600d89450ade56741eb80130ade006c4a287e1209a194c877802521ae05e497e820703c21ad435588291266218c245848d07aa24bc2888423257520a64148025804a2252414c56f0036251441487930d6a1e7c3ac838f17f60eea414c013115a138426d801b128a15bc35a851323a1201e17093aa804b0094ac6801287b710cc8ce40258026201c1ed801b128a1ac443791d10f261f840128872900f551425b8013003625141ed86b10a2614c43c987950fc243cc403957d0d0a19dc340953f1052252462d9365120120a600d8013221a4fc463284f106e243dc08e843a900f004c00d89450d620f6c9b289328fe7144429cc4b911bd01ee29980219aea1e4a00dd5b9002714e4ae0801300f6147428f886880275514009801b004214dc29380f52b4d14e629c80250fe612dc45688630fe612dc4038bff2b661fca403c63b0fe612dc456883f100e144cac995970fbd201e3f984b7004a24ec41c885f0982131c48e891702d22ffc478863b072a144c34e87dd0e9a14cc009893b100d1fce2b78013105220cc3f94829905220b4acdc2e126a520b641688338a26223a414d5810f3e1d644199277105120ce3ca879f21e61d64acc8513071e1a9c34f83bb0c7617bc1a1849d106556062898beca6a7144cacf5327a4ce1e4a8ccc51517da46648d9511781da0eb48a8492987120d241dd49118c06463a422c3ad26a50f66294853a802724ec488884500260f644a286b1115a24a428984b72b35223eacc8bec8adf24ec48843d9927624441ec80138026251449d856e8027004c49d95ab107e144c49485330f2643bc4474013802614a449d95ab12664c9c28988df8cb61cc2009c1e50a5624ec009853b2b56237cac085130c0633ec8c791170a4256caae4c4f709fe1522586c0d9161957161d49130961b2c34162493b92765712ae3c0c9054d571635d957cab0356044a255b3896e22b4ad955c386b24f7a87ec6bb078d25269b2894890eb21d487e493b927657063588944ab7f1b3c34f55bd8fba1d34addc5132b6f10cc29955a58d764ada213c60301be109aac0c6b12b0135960158f9b052e359249dc6bd12754c561c095a4927724ecaa2853d262956d62078e649277551449d853700f5569e00983d71fda3b8c2108ff49277004c49d954480f70f5c675807b222d4c56009893b8c4e1a1c04e490b89ba05ca29cc539128915d6103810b07790f6635983d88adf56d448545678a2e10fc0a28772802724ec2b395a7128a1afcaa284390a7a14dc009911706ee0dbc1e44567ab4e251449d86bf0aea15bc2b393a10c11159e49d85750ace17dcad389450d7e5514314868722fd24eeadb891090d34c541eb886912763c5aadcc4e32a8956dead389452b6b1ae4359957cab4f1ac449495a6ab6724bc263883eab631aec91555af8122529a392c35b0e4956b635a9190ab571ad448555a98a56) (ReplayFast.packedGroup 6 0x8b401c865b19450f96000808107be11e41f24599a4ce1f521f2cd7f05ee324a028c0511b190f7e009805300021694040821f0b8e1a5c34a83df0b363a9c2bd43df9b7a00041ef802b06fa0dbc000831d00a616ac2e3868f0ca60f9498a8b5087cb16ac68182970d762e64a0386a8810316942ea85ab00a6000468185f7127633946bf858326723714308803d0b061a548a3917107ca0204116844f05e219442cc85cf1b7918463d694690cc6371a2fbd21b0b4916ae2d280530bee340c00080530b4a16ac2ead21b1b6916ae2d5863b005615fc208840b2436345c1ef8bfd1b6223846de86151b8216a437787ad22e208a42e7c2971ac116ae10f85ab1b0a35fc6c484050f62167c6bd45ab8b9e16ac10f85d5080a1c44308872d0fae1ec483b95748faf167c2cc8da08e5b55cc6d44711880a087c38887b10e5a167c6398dee8e5b31cc6d2471180261a5c34a95751b8a37042cf91c68c2300ac2d4921b2aea371468b847919261bbc8ba91a88bab378c2ea85f7a43655d22eac0130056346c2c1821f0d2e1a542cf84790af632642d392c68b9f087c20884091bc636d44568d9a8b57087c6028c11080a2ff44568bf88b4b00046548ceb19aa337c1fe93bc8afb1d64242c34307750f7e6e282f91afd014e67a8d0307be1a0434a8d030002121433a802b0d2e0e041b784f70a0a16ac2ea85950b2211ec15480531ace35cc2e78bf11aba11542038ba480a7141427b847b0056014c2d2857d1a3634ac689840718d5169628284f708f636242d28c6a8afb15f414b8ddd1b4237b420393388afb2c0c57f82f91b52101c6f1405380562fd45f5857d00a630422eac6950d2e16ac242802b07020dbc1bb86110baa510430b86bb055217dc45292508bef55b46ac45d580261a5434b88e48b57004ca8485d48b4b36146bd840717e91216015836f06fa12121efccf50002340c015836f06fa0f7c242c67506390f7e681800119ea16ac340929d00260dbc34a85f700561a5c1c084f70c2e18742ec85df0ba60aa42d284850af60f7c86d801f2a0916ae68180010e2219a42d547118d02340a373c3471a4917de34085f68d070104032812f033248140b945f785e219d4259804109ee141433485f7037e04bc0b9929d08f517de17885aa8b9f00ac6ac8d0b05f235ca2d5c0130a0a13fc257928b06ee0dbc1e1802b0d2e0e0434a86110c2e17642ef85d31aa20aa46d6857b251e3584480956d1a7112ce01584b31a1e34ac17d8c848b4b2d4446094610dcd12ce65082f905fa32321efc02b11e2342c614829b1ad9052e2db82631b5901460158d2f05ee328a000c0010d0633d2000c7c319b6000468186790cda1a141ef80510822173c6f28d4718e616ac6f08721191d014668187c319b600ac341800100ee09c4028861507020ddc1698b0f02962c9214fc05b2ad5052e1b782db1606186c98a40018f86336c02886831a0600040a54217812a01040ff400198e600ac33c866d07be12cc3888001189a355414f8d2e800331cc1ef838106ee0b4c01585ab0b921eb400091710bee341a000c5ab07020dbc01582a700d20f7c63987ad0f5645c407d83370c3623c42d28217263646c462380012439085e10b802b1a4e34ac15d85e10c5622fc3d1471180d223141ae88948b4b00ac6628d23038a4c6c44a8c4289670f7c1c0837705a600ac5f78271182a303460882170b5a1cb431585c9114e1eb43d1861b0bc230220a5ccdb0f860144681814b096619e434283df17fa55d484c802b008a345c69f85c90f5a1eac8b880fb2636496c6198c630242479a259c4b30b49052e66d87c300a2340c33c866d07be371c5fe802b02961eb43d5917101f6345c69f931b24b60cdc6198c631976048401f8063038a02522fbd31b1849173e2088cbe8b4b1a14aba4589a9661d421efc02b0b0615fc695414ba65217342d58d5480a3336c1ef8051008a484c0a5429fa63608fe2d692c48303146c971414b87be0144022814b03020a7c11f825f255202640e78588853f011427f837729ae025487b8013008a12cc34b869509fe0ddc076811b01ca23c410783ed118e2d142b094310c0618245b286610cb637ca11fc14b07be24ec259838106ee08fc16982d10bf2036499885f717c22b0a11fc68307be014449d818102960114259823f053e4b8469f82b90bee2d1214fd2e118c508fe11f88f116c106060a5868300a224ec1c084ff06ee019c032806304260b44437808718aa0a7c0858180853f373c6a18583053d052e681868307be014449d84b3070213fc1bb85a500ce01a403280631a7e084c168814b18c60ae42e785f7852e36f22e7c99901ba2afa0a5c93b00d2019c69f838106ee018c16884b3010e1a140a58afd0572318a2d2cd030d061a14970917c8297052c14b87d71bb9162627b8505252508fe27f837702362322028c3df0d0600ac028823f1a2e36e45f185cf0f5a45c43cd802f17f908fe015823f0e92345c14a8c32847f36f401582971a2d01461ef86831a0600ac2d280510afa08fc68f82971bcd15f60158beb052e302211fcd030d060f7c2d28051029600ac207823f1a46160c017807d1b0108fe0a5840f005615f414b921b1a0e0a7c311933118b1052e6b28dd080a300ac028814b1f3630042c1802f0f3645c43d685c90b5625220a5c5a502964cc4311414b80a2))) (q (q (ReplayFast.packedGroup 6 0x22ac67e880b0d72138c28f80ff0032007c910887b01ea037477848ab99fa1acc9cb88aa9a0b0d0c6684cfd86ba198a405c80b279a4e5c402446186ba1182405d3cd101533b694083b890171acc67687f90a4e138c67e85690022006435c935d1016025c1f78cad1c5133f667687f90a4e138c2b4857906ba1ae42ef935d264533c61ae8cfe99db33c49e6880119fa33b267fc0912a1133c667893cd19fb0d0c4004cf199e233f266cccd921ad33f66568fcc99e30e3c9e6875121e61d3c8778801199e206467887f50a3e4dbc357867918b6452c40b4cf1a1e61be493588170a3a4d54357945c99db0e54675c6b30775334688293169997196c7ca4cb590321fd428d955c99632f8c4354cad8ae200648b44cab9ad24c1219ec65b0679327e04a827099171acc644cc5b221e24a2643d2fb0ded31ee418881f106a31e63218c9e91ff050c0a28858909738547a384031e85208e8d38fee8e4f3d9c81946638bbe520a259c3650e4d0d8e1c99486857f12ac256865302f24f02028c051004600440b7816d18f247b441a82bf224e12cc3598d8f0cea520c41342bfa3da20d440f839303be0b9c0288023002205bc0b688ff10460eb4417836302f20824331874f0e7a1d1419c82bf056a3bca331c6af07750d8e41786af043a198c41383632ace35aa1b1c39303be0b9c10e884b1e820d8c81887d52665212e32d833710963c240a49479108d198e10f821d1e62409c0a482fd108e40f43318677207e532432d884a90471abc41a881f0726087c41183bb0f6e1d3c3f092a491ff47b441a80510d663f6a028c023002205bc0b68c79003223fc0c9819918c60eac8938c7b19120d142598c87104e0cbc6688050991320c442c81b1028623ec2698cf098f7008c008816d1901318e6318345068620d2631c831068e23b247fc023002205bc0b68c79043e088411188ff18c60e1463d8831068e23b41d59587110931ee011801102da087c10e8345104e31ec7838f05065e0be47868cd11e1531ee1a28827043e087419683311e4e3cd417c8cd11e65318e644832d18f523fe0b78c790442088c10e88ff19160cb4655834506860bdc41a8cad18c532ae63c816f11fe322c197832d0ae215e44188859068e06c40a188ed11f60eac7ae912709a619846654c8b843e08841118c8710620d1c0d188ed1962318a643c21f0442088c10e834506860bdc41a8d0718c70eac1c248ff82de087c10e88ff065a0cc40d1883105f60bdc413902b19a240b247fc16f043e08746318f6505ee20c444288590362050c7b788fb09ba23fc28a890498c70874631834505f60bdc4138f6b19a23db2631c16f1062221442c81b1028623ec28d8f5d11ff20c426984dd11fe24143588c6298f3004400c802303ca078c0b7816d032633ac63c8831110a05ec6534c79804600640f28193043e087463c8d371a1a32d4645833705fa362c6688d8698f3087c10e8c7905ee32ac1968d0498f3321c1968c7899d7008c00881e302da209c42a88a902820d14645416f8022008c111821d063a0c6c327816e99bf004400f80d099a31994a414cc7a2d212c2662c1011c8532fe0d58e36997732cc7d082951f8532ce14d82991f2532a60088019012a5422651c8f70c8624da650c81f016e20aa19ec2e70679327e1a1947e99330b5ca2088bc992b005400580ce8f6f1edc86b4c93999245cc8fb4c9184b636b2621c0150016310a647d3630ca1323628b86ca990b0eb48c34c73886210a2637c38d0fca1fac3f686f90e121d640f8820702060ef2635c4350a69318e0be84c112fd31661d680ed0415313609790da988f0eb40094c438a4e2394074820c9877166462d4c37a1ee4bcc4524c338892063c2574c29803a005c4994c2582fa3dd2610c4c10f4d306628a8bec982b477c00791ae98230e3c9e183bc981b0e3405b913d2a95301e28886b10d9f1b3c62d4c058d6a24a25ffc6b50e612ff61aa81d497f30e3488f91b297eb149c3c64bf18c0646425f7c2df250520fe359883e97d743bc86b4be38712146c35994868027149c8c38013041d06e60dc90d697c3147c9b744618122076a151c51902921182150c2a105460e125d3c29901752d96052804700252c9687b8b1f86ce07f22e8c05f2439015e02b85d0961f01bc8b54b038a2214c2004d305001211d257ec6b923492aae21f849094034d7426e91068bcf179c4cdc0a70835004e00990f89293004c6d749458026544249dc0132a6524ce0099516923b004caaa4631802618c248bc0131add24060098d9491e3004c6dd46478026191a472c0131555232600994ba917f004c6e648bd80263662456c0131ab5229e0098da6914b004c60c45538026154a437c01311791f5e009899a8f87004c9eb47b1802632523b9c01319651cb6009943082c3004c0b0415580260552388c01327911846009914e8bef004c64845d5802646fa2e7c013239915ee009857a804f004c01345c7a2d215ac20d45aba2da002c94d4007800e19122d3c11f2355090e021824280a74914719400180021f0c0298d0319aa337c197866b19fd169628995be87cb10fc1efc5170ee5020602283ea80a7169490d802b0a1213fc27b85052512004c00080530b4a02042d5821f00561a5c34a836f09fe0df4282858307be167c23c857b0636169c2e085cd09561eb48b883e5174e) (ReplayFast.packedGroup 6 0x884461885480a3014418e48b3871a341218ec21d10aa087c1108cc305560a9c2f7836705a6182c18e83411bd50c76a4188b080a30e3c1d3952d0bde0c7434d834105ca014234dc21f11650c7618e821f04420eec3a787e10d5617e416983ad11210c762f78341063a1f948798050863b0d0410f82210d5617e416983ad11b1014600880190046088c10e801f0d36530431d8513063a0144a1a48c3874e571a451c8a3019a20ac4614ca3a6623fea650c35300a1327e17394cc858b2c341628c8f9dda0aec76d494580c2487419b901e87e30fc4066493786860b9ca63492b871a4ae41de81051b6524961d483f0920b1ad48ce48ff889a4d2a47dc465238523ce30782d491d71ac49b248d98cc621ea3d3c4bf0f4d20be31d882e91a708841118cf919f60e12460d1050e0522a645488a30a030e8c46044f989f21402463c3230cfe0c6a460c223043a0c746ef831a916f1acc373485599fa2152459c3bb0e9e43bc3f08846915f0d0c442c38f22421a72441c5ef2981213e2f7952c90833e9c3a7482b99fa162240fccbb11063afa2c4c58906a6198a2c4c589103d201628987ee8b1321040668805120a213c1a488d31056209c17382f9107623ac1dd8cd70b11210641588f71082144c10f821d0692177ca41827118ee221446388ab89963e02442c5ef0ad2087c008821d1106048408d83ed124a18a426586852a15220e6598eb3052e3ad243fc2e7291921ae9ba83ba90970e34997932c908f081ca2c86aa9077234c16d88ea906310b4092482f827643d217cc21f04420eb417c482b87120e2c4604827920a213c44e83891a49207e10f80110032087440cc5df193d202e2638b029003144c67147ef8eae1d34adb429b9e523abc14d8f36819b4dcc06647db86b2198a33ac60301c21f6a066c8010d761fbc06686b10cea4e2c1d483ab0032008c0c9882f0f7305ec7b146758fde1ac440086bb0a2603341d58019004619d435486ab0f724e2c0c98395043e0b9c405903b066e3dda405c1e1043e087415d82b7205e3dc43a5817b0fbe20ac14b869e8f73200435d87ef0a264e2c41888f30996557a33ac8010d761fac38487b90fd61c243f281e105ce52cc33a48018d761fbc28980cd07520eac10f821d10fe221444183990d620b9c13c88010faa1a7c30186ab0fca52cc69882971aed20063f087450d5635dc15d8d568ff30b9ca5987f58fca4dfa3f7c0510d76153445b47b9a71608144184675840a4e2c41545778bf21892066c0cd06de4e22066c0cd0d764e2404e83a1073a0d649c588a3004600440b6821d10aa22a441381411e220a5c78742f981da0b42066c055224e1ee4066801100324e6404c40cd87420e741ac821f0022088410e801f290602742bb86750c2e033408d8fc31faa3e847d9901b05a23bac17c82b911b11ee610f821d11620d641364577813a185c10e8ebf1faa02747d08cbb0cea230417c901a87e30884111839f2a5a548c1c24053887e0a8a028c80510160044011805100a6147c94c93d302e5014e40286bd0a9a202c008802302da0fc4029882687e315a4008851d09ba4d8c27d83ed08f9014e011801102da15a42bc8651116622a4983958e80a3014c402880b0ad2004400c80230af201441d0816d07e21374328809510760fbc495857700f21fd22bbc011003e0334011816d10621fbc40f8ca128da211a1f8c023101600444028051074205b435e85690af215dc2938c8f26c6151c1f887b91062207c423814910311ee647f88fb10d6050440c45778032202c40286bd00a6004400f80510742033404e8359012615dc3fc80f51d7515de40286bd013a0d64011880b002205b42b485790a4a4dbc9aa8c8f07e222cc4548827260e3f9a028c80500a6202c2b480110032008c2bc8095195a137426b865102e60fbc41d81991256337c72587b90ff201e4028883080a7201435e880b0ae215a40088019004608741cf85770a3e4eb486d936f02e613748a6809507da570c02988ae8aef20144058011004605b42bb881680a301441ac88268ff3202c40087ef196a1fe240bc39f0022088410e801f25ed15de40286bd101615dc2b88569002200642bc854d277e10e44a2809909ba135c41d914d116622a44138145109520164058d07102e20149e98859906a23b42b48011004615e432881731a16244a40bc80b0ad20044011857911ee205c3288173103221040a289369033328c790481791ee205c1c78d07101613749e987ef1a1a0d2435983bb10be1d3c40c852529c5205e40585690022008c2bc816d1a1e1944455881710b223ec0a186b30d723c9240bc817028a050443548179e42190c65847f590021fd440b81412b1d343e683880b27a620043f78be30fe9343600880231016343426e817309ae147c86d836f0af2008c22681e30aee007c4488527269534369df87f90d72562a683c5690022202c68384dd07de008c0b985790ca203fc00c80950d72087441d892b00f220c441a86b323f524ae10e8e311c2638ac71f845b11f520ee008802302e615a42bc8651107623cc4958d0b828a563a683c0ff0022006404a8cad8aee15c42b48579195a251402988af043e08742ef827080a7014c7f74c7b841e0eb407b48ff91fe3f9a455c80b18f6211a405ccfd115222ac40588550d7215c400c948911664d548a68ffa9017)) (q (ReplayFast.packedGroup 6 0xec03f85a71d8211b48024035805e3fa401890170b02017c3e78034807701a403e8fa3016640747e380430062405c2d6802f1fd21604998901f0f9e495403087ad0f563d848a380fb0ba23b0423692ef200a403c08f803b00ae0252059c07d1f46010c10e8031202e16b40178fe90b02172c3d687ab228e03ec2508ec11ff201fc1328fc71fb2496c1968eef1ec2046c5b291af1e461d6c807407f8062405c0178fe92a06231408d90051f8e31c4777405b838e3052018c10b00623f640178fe904d63edc03f80b31e4606bc02d875d0a9d02ce0188fd904d63edc984837480ff02cc018c26b1f6e016c0178fe900620a7c7d1825303ba1c6c38f91470dbe31d403f900f033e06b40d38f231ec204bc23990230b160f8a129c02f1fd209ac7db84071ff2403c919825283bb09ac7db805b005e3fa401885830ec21b8463a807f201e069c0ee8f608b0709ac7db8583203a182c80f94571f8d160e0178fe90062161c1f1454f8cfa408a1fdc04f25350dd603e8fa285c7486c255429f84d601f47db402f805e3f1a14bd21b1f6d0a563d685a8805f45cc7d1802f1f6e09ae90d8ff884a70cb47b042498e761f220eed2331ff1042e720924d1ff102ce58f8fd880fb00bc7e34057837e3c8a017cff9005e3904926901701663bbc998901f0576015c07f811b04563b0202bc0571fd200bc7208ff901663bbc998901f00fa40149269017008a01a4112824703ba24ec205900e816700bc7208ff900ae3fa4926901700fa401415c925b10e6042c38e8ec10e5e1d241718297203901f60178e411ff2493480b85ad0b0601f461e8eee80fb00bc7208ff900ae3fa4926804500d2089412385a7023e490c1374057805e390402b8eef0166401408f807c8167015c7778ff901664cc480f40b380ae3bbc0178e410b6209240598ec1007e046c960826b202d09267fc802f1c8201a4200824880fb015c777803d005e39047fc930124de405c80f807d0f361c348b880fb0f5a251492a8f61080a4bbc807407d85160a54a7b8ec080af3fe40178e4100d20894123805f00ae3b0401f807d01fe49bc80f916d202e0774129900e80fb00bc7208ff900d201f48028c71049345b480b407d805e390402b8ec1057203647fc824724de048416a89ac80af017c0178e411ff24cfc38680fb243a00d6937901e805f015c80b80351fd200bc7fc807d26023bba03ec107053d015e01a8fe90b1e00bc02d85ad081224bc3e7807d203a407c3079004806b016c7fc8035202e015c90e925b203e4cc47774057805e1c6c8b8931b187e3b043a4901c806b00bc02d837507f63bbc15c80570db61b648b880fb187e092480e854f0e9200d476043fba6023fe21bac375201e1034555900486eb3fe42da83fb1ec20cb43438fd8853f0ae45868c3f203a0dd480b860b0c32407c8028403053d0dd62d6840906ea03ec3d94b1f8d0e403a586c05b0e1a1c5407d86df243a496c02b901f202e100c309900495573fe49808eef249a4c2c75d8ec1052a02f4309901e8f67160c3d9426ba49a2c3403291af012e0254807826b037e2aac7ec4b0d961a09ac904900f0962469c5994b0d9ec20cb47ec4aaba5b23c8a49dc069044a091c9269017012e02542c187cf04de07140308f60853f0a7c8e294568ba3096c1528fc71f6e483c2e88eee924b176497c48f7801645aa471c68d17b61a4a46cc20d041613c458f475d8062101c3ae48d380864bd2468c13b21a61f72460c34317f122fe1c6874f0ea243bc37c90d7034a07ba45cd0f30d4d205e1c48816915b12e455542a180560a8242fc38910bd22a61ce93e6914f079445c48a3880255ba377c34528f516a62d486ee91230104601487b8a5230ca2cbc00f185100b60e0802c84470dcc11142438b2e090a437c39b28b9216e06588be90ab1c644374817868650e2408c39322211a6e95e88d08b230e9449d45798d66338a2b4c389287514062c894ae860f0e6c9a642f7989e5402179c02b060d0ade1aa939084470e04453416fa3ee30c466440518d7e4ada00fc8a3003e05bc1cf952d0442087415382230192238c10f80510756528c15b860d161a323a15bcfb905723bc2111c221043a0e7c15380af2a5a17bc111416f9146088410e816f2a5a439c1d3890d11ee219410e88b282df007c451890d02de0d9c110821d054e02bc2f782b711c60b7c40842b7844208744618223a21221920b7c8e300a20e9c432838d03be17bc10f821d0fb237ac3ea87dd06821b54280930511ee0bcc17b8745056a0adc817860d205101462f78055224e087c66a8d0305761834469401f803e228c10f805102de571449291b92b421834651416f843a088446182f910b6222410f821d220a1f94381884680a3228c10f82210032087402895c5124a0e7c8dc95a1054e473c40b860d256d0146486801f914601440b7801f068232a4458401f844607ac0b780110442087400f856906ce4bda2b4c22303d605bc159821f04420b4c10e8cc30556182c306860f20323e947619007022208aa111c5710ad2087c1108579044621940f183a72a5a1a6c16988ad0c1a340a34dc3ad11220e3c34d431da1fe1d420b7c221043a230c4328855043a088446183b118c60d041d1816e80a3228c10f821d00a20be418e8855068233fc43d88a9118234444234855871a0874668431d843a) (q (ReplayFast.packedGroup 6 0x5f435e854b096e13743e487810da2196c3a187e70d5a0cf430188fd208a23a23f8c6bd281221223edc42d0fb610e4409477d8d7a104c22c8871128e014426e88990a9610b43ed93951035104e209939702091d8e1d48858882704140ef84590826251c4968849109a215444b8e4b02f2146c40c44138d7a13749ae8527272a146c0ef8459079e0f4c1e8877d1132223441287fb00f2130c36587630862104a3bec45907a60f4436587031a02206c3be87f09277196c24749318a3a1b7e35c86de925f1c0c667445989ae116248fc6ab0842081a22cc459020b0414487491d88721fda22cc52508b21abc2a3851f10ce077c9aa89390a1e0f4c1e8939510261e6c27787030dfe3404607886488b31af41e790111fd64d541f491971272167c7928459204922f649c8c351085222628f93f890cb224c6118842905f1af49ca481987a62062413d0f30df24c14417910282ab14940aa4105917a2224413810510c92466385890d89161aa2432c9271026210c49f88650a3a24e425d890c90cb249c35c86df1231041608285250d7256244334105904e219428d838f1026224c08287da90cb149435c88432442062c27984af095a55c49484827923a1ae4ac5892710ce247c49f8865099224e41a3882690cb204c4938079033e219248fc813124e01e435c819f098621963598864923b204c493891988621f6c4494865879e2192489c0010a19209e28d8826921b0f3c7f78fe112030fd48b5856100160fb247bc07322d1213642684c90986251a426c84909762132432ce972122219485548f1868249ca476c6b3125123963ac91b2903b0f4c1e8881c8c8f0e9c86f80c321b6032c32348d387d60fa400592e691930f3c1e98c5b0c8646da461d203095a197c90348bd91124efa3edc0dd0fb522c63cd931e914b1ae42a4488989ba222244ed2ed08bd222626b86b30d720f3c7fd88391fd52196022885b80d2025242cc3d111d203849be936f128d21563e483cd0ef9213e1e983d126e24d9241dc18b126120e647b83ea906b0e341a4926318c120b628f83a721be1b0486d482b8cb600ba413c6b3071e2fe4417886a903b4dc49bf48198f361de424845498a4e147c2a447db87a2457c10347d787a6196c24b470b83c20f4c1e884ef0e16435a3e7c1e107a60f4436587e50e061d4435490d70f970cc41dd410583c20f4c1e884ef0e161bfc103810503e11e1e28d886688bb11743c347c987a605f424847c38a524e7a2edc2330bb609d23bfc77f2b291efe2c18212896709e41c584b2884f1cb427384268f6708bc6b547b19b06193c2a7849c8f574dfc16f87ed0eb243523cdc3d107a61b2a3b9cc5b0fba1d3440547618baa4ac4056475d829a1752397c293052233cc0f8472d88662fc2390ced30f291c7e1c589048e3b122c7bc471b809a5132388c3a703f91c3617393e28dd303b416a46e18cb62ffa36fc4e324411b6e36d86df13b2052451b46df8282051454f46db951228840a18ba4845b0bf43e5822c8db3046c965407f84b6234a008c01100fd1b060088b648cc7004462146478022311a009c011002518460088c368bcb004441c45d5802220b22e8c0111291173600894608b2300442c845cb802224722d8c0111a3916b600889008b53004447845a78022191a2d1c01111c9162e00888c88b13004442d4583802222f22bdc011114915c600888548a9f00443e144a180221ec21f8c0110ee50dd6008872c82c300440b042f980221c4215fc0110c210a7e00887d6844300442ea421f802215ea013c011004d08762f790e4819b07dc0fc8367004713c4107401f887204a200cc38912090046458801f0046033400887db04420874461852b0ae2087c67886630bbe0d041a98271053e20ac41a88ed05ce1bbca468919122614a422084d307f20afa008c8b1043e004400c821d19fa2062066c0231162007c3ed837507e2247c066829f09422072066c221043a230c17c80cc87e3153c45843759162007c2a783748783186415443758fb6247c67e829f044208742c483a705520dd42f78c10819b20ec48f40239162007c10f821d0cc6177c138807700320d7401181930fb6328414f835306820f04066885911da20d4377852127a205ec48c813b1ec619e49bd40cd8b12033441343c1911222742c480cd98ee0e9c427401f9162087c10e8583019a0e7c145952d28be007c66d8fc907e20f0430b826e8b0721942c1890d11620e3410e858b077a1d44882882a8b17007c145882a8b0722c42a7829e8b03149c60e84df0c3a42d22a7cca10cc51286170801e88e71ba43df446da116504c86084091d190f8e93a81f686eb144c4a0429f8d62511214bc513270e316a135c2e706c9094e219900683bb144c35b8c1082ab110426884ae821708cc64b40fb9de2331476140b3871e1b9a03fc52102aa4dea03ed1451dc9017e31385e50c5100ee35c936e806b0cbc0174031825a0174360402f8062405c0178fe91ff200ec2c087210062405c0178fe9006a10247208ff9053e3e8c7e3926f080a403c02f84a31ec225147db85c31921017e0189017005e3fa401a84091c824a347fc4057a0f6083a01ac0351c8200bc7f48031202e168c0178fe90062405c2c085cd1ff200ee01890170b5a0a5a01acff9052e3fe403e8fa31f8e010c01890170b5a00bc7f480351dde) (ReplayFast.packedGroup 6 0x413428a8779071a0e1a2bdc3d307a21d0c082942f0fca1de428a8751071a0ef482681df077610ac37f952f06860cac43e88870e964f84147822f110113be3a18779020a14541e983d1285e1e5429987030fca247c44544598e861de4082851507a60f44a1787950a661164adb842f101911663a18779020a14541e983d1285e1e54299842f03be2074427845911b60f6448d4459820a1d0c28a877903be213c1e983d1257612dc21586ff285e1d441c683bb21b20d0409d883b03a910ae08287430a2a077c1e983d109dd0f1e32f865d043d0d860c187b683eb07d40b3842b0d8215ec03787c2820b04141b0894286f714a41ba8212863b0c7449443618a260d841e38459078e1abc9c5837a878f0d841e3842f10c10f1e1b0870b10e214cc3c98767078e03643f0837b06c20f4c1e8937f0e8e215c0f0916110a51c2e995853286f70d84410837b0996218236bc1fb06ce509a2bac837099624221e7c513071e1adc2ba8532870f0f4c1e881e10e8e1c2c3a787ca86c3144c1bd83cf0d620d8449f84c109721dbc36b8939117a1dd4627915502ba243c1c388f91196338463e82e11856200417e8ccc8eeb24e4449881302a307eca01836906ce031405f81508edf130425f883c8daf0f4c1e881e126e224621c3c6b10a260f4c1e887470f2656ea1b0c3610d62144c1e983d10dae07ec8a58367070e18eca13869d0faa1d1c0f088928daf0d84358837b096e1b5c3b7818b284e50a40668367075a12443ba806f01ee02940fe84f32406194c35487e50fd643cc3a68c5b2b76200a3bac6b107a60f4425886530d521f946738c8c8edf131425b876f221a13c4279888d0d62144c1e983d103c21b2c3f28703183d1dbe3b781e111191dbe358851307a60f443a387d518b623d23b4c15b21d64fc42ea818d010a074a066c0cd285205640a6884c8daf0d84358851307a60f4449686d7122a308c44b81e10e8e1d963c98763885e14ca36bc6b10a260e3c36b87cf112d1b5ea138491075a23f4474834309d3180ca23436186f612dc42184cb06c2131c265892c86c31ac428983d307a20d840f087470d961e4c3f2870308bf247c299436186c2117c446436188821484358851307a60f44274874f0ea21f843a390f30d520d8434e86530c7611fc0b3888d088214a4a64842b19060dd2274cc4f11ea3014484442b8a52110429081e3041a43dc592837506ee49621bdc37b08561d0c49f84e910861ac428983d307a24aec26d8cee8ba30e9c9cd40cd8316509ca1480cd06e20d9c07490db29de1752274c93f0a261ac41e783d307a21e6c2e892bb0a620d843ca90f30d3a338467782f722e6333498684e918fa0bf444345d1921e144c358888e8a5f1aec89f44e98a520f3c4a783ab2072029410785d100963f842518fdc8923062c26d815b17f9117e294876888bb11240c781532529116635b885c8857041443b86b1020a21dc289810510ee0dec43883d307a2116422e842b0f0e214a215c7f710ba0f4429483ab21ee0f6406c842b10ad117622c885d020a21dc1bd8871079e0f4c1e892bb0a6207843cc88530eca308c41094e910c111660828877104a214c1bd887107a60f445ff92bb0efa11641a3882088b3062c1988ca48857180c9bf876b08550f1e1e8842486f71e041bd81050d6221da1bdc491078e117408289430a5e30d449c881308be10cc1e983d106f613a4449437ba53213c41e8845907560dec87b452f8a5e05740ad81051286243c49c885511f114be0ad815d027604144a1893911f21f6c3eb86af03c24adc44944e983c214ba1e3c491078e30d422e445f820a144c4a1445d820a21220a8c151109a168c10543c789221d8c1e3850f09d2144c886845c878f206c0a6815902760f3c1e987c908be1dbc3ba87770dae0f1c44980bf020a21342d19297109321444a143c782b605340ac813b020a212444f890710b21f6c32181c10d5e24dc1e389209093056c0a68159027622b40bc88590d62212242cc84d11b11f2608287c91299206e08289431036214242ac6b70fb5214648786b70f03196c3c0481ba072031405f88930b4611623b1c49103c2206c886850f0ec5206e0f0845d2732206a22ec105129a1174483484d81d20394013484987a6225c1ef888690370784289881b104b1adc3cd481b922a1174477481985c246349d547f1875a160c10547db8a2e232222ec3cf07a60f4428b864308b91f5e1e783d307a2144444e44918922041442887c98cb61ac43c0479b87a60f443c3c1e1257512460bf84908f030f4c24786d127f91df61c78f50892312443bcc6b10e8512463a183d309221b443cb85130a611da61d083ab0c211d0e082894288b30eac011929888271ad41dd4105882611643b481df0a321df408284bb0e8504163cd8779020a223472581790fad1df622c84130ed214640ef879b125d1da63b484590826249c43384bb0a3e1df222cc459127d1df60828413079e0f4c94c813b08be1dbc3bb893a8e87196c3a147698a2e104a1bdc17901b20dea3b1c18310311d0e1e988b08827041420986bd0e86149c028935d10d91d0e3be841307a61d0c446889710a6313c61a8887104a130c0bf833d228212423a1c6bd0e86479421687690a3e30d43b193e48ed310b420983d10ed2109406e891c8ed307843b487870f351d0e3ed877d0fe2)))))) (q (q (q (q (ReplayFast.packedGroup 6 0xc42b8805713962efc5b88b070a261ac443bc4332b6e1e5487994c10bde46442fc85df0876188a02bc3ad04fe0e9c30080570fe2160c2d1930f21ed015e0c2814d00ad15c642489cb0ae20b7c5c74871872607c2431c92b10c521b664a91ce90af0b9c918484990ae00c49cb8857177e1acc4244867a31a4e7242bcbd310ae21944e54601874e536a2fec6010bfa1e263c4923690cb1adc1c78805900a0ef2430c35b21f921768958c5a90af00c442ad399177d21461d0885090a70e7c428c35b2395213e37c8c12907b4e6401848218bbe529c92e86908f9720845e3478d81ba037c56b45718f962f1a06dc3410d2100c651e80db0d6615c401880db07a61e3441e48498d723f223c6c9cb0f1a2a9428d8c0d16d11e361d685270f1a083c0cc869b025e4462421c5850f1719143e0878a8ae3036c35980db0ae220f61c786e715e915c601880db07a61acc0f283ad0c8e1ae4552851b04fe0d8c5d58b3907461c642b88d350bbe17cc1f846478a3e191a40ec5f10f131cec3c447aba5023452018c7ab01b5000e00180308013000c00446c980061b223c4c0030f111e8e00187a28f17000c3c546c380061b0a362c0030d891f6e359857a8f57272c5c786b30f551c865c7883f15e9036e51e8721177e0f4c4e58aa50a36036c822883d17562bd48858c6081b7272c28d8b8f107a2bd406d82070e061be46308c0f260a20745d58bcf02760e7c3ed834f1b2520f635f89cb075620f4a398842907b1afc29383ab115251cc9ae80d302e220f47564843816e2da241ec14102862eba41dc5170c8652c241bc17b02861f32390c3d313961c845df842b01f22bd406e8197103705ec76b4813840e4d0408b4781a63a465c88c472187a601445df43d387a62f4a2bcc51b18c10f4e39083d3139615e4289881314620e3c35b879b143610ccadd879f0eb21e043dd8a0c8f031e0451383430825204e40d86b71026272a40dc721177d1e0613f83a7075a079438c8d352632128416b8c9901e203bc3c08de88ff7132ca9a47cb9042272a3ddc2e10e3d1e0627b85908af31c844e585791462277435b8513181a28343c08a1b2b761e543cf912d0eb20e8c8d993b7144d1e061c7851305be241421a8a388af31c844e587810d62206c2bc88130d621f2cadd94330ff61e522bcc6b10516208441b85131a8a0e6c2bc9353273a55940ee84c70e9e06c42c287e1288e48dc3dd904c906f144c16f8b1517c62dec11791050fca1d443ca904d23662fb44058653068212dc5c988258bbe460a410c6b10a261cb45c247cb8a261be43ca87cb0a61206e358881315311e06358878128421ac45ae8813ab3256ea3c0c513153229d4170871f086a2a82390c7210d761e0404e480da25a1e54add4721901a0f4c4e5881310361ac4a1095bb0e422832409c80d07a65694409481d997a2da2409c9cb08661ac482285130a661e5437c8aa5283e50cc7698b56901b0f4c4e5880d1026286a40dd5a513b9203640689cb22ca0eaca3e95a5103610d4599481b8d62144c29987950df2204c541943316f5204e3588426901b1aec95b89cb22ca10cc35889cb0a2614cc3ca86f9101a32f4a198b56901b1ac428989cb0e5a2a0a3edc6bb266d099e1339404884f10cc21343d387a61f6c5228afb178e200e1c788b68ff737c45cf47f7ab3214ca124d237049219123edc9cb15ea1f5e358807b8866144c03d47cf85c210cc38f47cb89962ee23cdc6b7100a34523ccc86312561e1e081811129f11dd617094e687a7272c1e987750f0e56c4556478795f629140508bb30282368c3e6477593962e5c57d80a117660e543ba8d2c87a71e6c4e587870f320f4cad889dc87a71ac428993f5141a32f4a6c83d28f931aec9d0479b93961e1c35d93a1245627c452b8ac90d62508c2658aee8f0f1e1c3cd8a1b0f731ac400d479b8f0e1e6635886bb032e1ee23c3c6bb013a0d6455d477595f6078452281971b460d1417387751ee61e061ac8b408ef30eb4642820f030a160a3bbc6b926b91dd6381870506ca1cfca5b476f8bbe1ecc348474b828205ec3e64743a50a081211dc35504751c8e28f86de8dff08bc88245758c060d1ca234135826a15d22bdc38b26fe0b6c871421d8a26169410e918e8aeb01c40cc455d851e0cac3a2455b89420b5a2acc6032b59155e16d8daa866b078419a45518ca618ec34744ef8a361bdc3ea95a30fb111661c483bd0e9e1f8435590ef040e10843e9442b8d7e48aa1e9c6bb1f910f4687787e1123d0cd687787e1066a1d121c3c22f27c1041635d9474800f024409240038006001c0cf87430ef204141e983d1285e1f941c3886526ca24fa1c3c10503be0f441e987430a2a1de41c38003000e0d6c21586ff03de04eca1792bb096e1c0c66c438787360412003c84307a60f443a18105285e1f943bc86a90ca614540ef87230fba4f543a181050a2a0f4c1e8877903be4aec265842b0dfe318400184b70d761a341a788f480071d0c3bc81050a2a0f4c1e881df25760e1c2ba87430ef2041428a83d307a250bc3ca853303be1c8c3ee842b0dfe1d442ae855b0006155c2a88559071a0eec86c952f077a0444881869f02ee0becad18006870f1d0c3bc81050a2a0f4c1e8942f0f2a14cc21586ff0ea21164277838d2a5e0ef41c381110af61fea1c3c74307a60f44082942f0fca) (ReplayFast.packedGroup 6 0x2e6a3fdca8713ae0d143fd48358a2620d421a85330f2a1e7c3ac888b071a46cc48282df276e2dda445c5c51a2a218e2ef8a5a906b144c1c7886329e62a7451a8ba305be20d2431c533120a1e5416f86f9142a29f46308b748f0f1c0c877874f11150f3e43183cf29123a8c56d878707790f3e54483cf14a1218e54f8aed0f0e218a53acbb71526295ea448b9894733454a7948c986822322518c5130eae1d342998435153a0e6c7518bc891b705e486b8ae513da236c56e4a2782e23c6c7fe8a19886a1b6a506cfdd1fe2102471949f1806e10145ef49d983ce50da09fc13f12ea25940a089b8929b411c196907292933e1c25890b9066e486c82341ff874e11342e7815903fd251e1a1898c928b0384a0c4943874e436a0dcc17b037124e62f4892d8156106a495c54f115b08bc8734775803626ba026c8ad009a144c49687751256305c48f84d30a4211041c7893912861b9c4b149439302132c4aa4939871e2fb45ff8f510f2a194c1a090f30d4e18ec23d929b0d1d24ae289892b126e24e24a0c7930f3e2fec3ac841292730e3c5f689391ea11dd644b804d0a2622b4496894100ae1dd448d4941871e53ac5f68f510f3e1d6449d493f889a0ab249dd2770686257249ccbfb0f2524de4e484c5138924d64c084c5130922b60b4804d125a22b4493c51329d6249a497c513096e136c493cbed0f3e1d643ca90f3071e1a9ca6083bb0c7617bc24e8926925b01344df445f8faa1f7487787e10e9a117a495c985117a25f2493c34712ad247e48f8c68924313cc974491fa76a452a48ec3c70969246e4c5898f1322144c301842f2b590c36015830c923342744519078921f030c48747bf875a1efa48ac447095d243e0658374921310d45da490789ea02b23f7c27f0fdd23f690d9331226123e600e8449269523d60658231055523261c784128fdf0e9c94347df8186061a1e7cc5b0faa1f743ef90ef0e9a1d641e74485871212120c3c18d030d1136061844c8f570e9c27984490e22436c0658172809b01ec02645fd977a316c5cd404d8fde1eac02688c9189e27b456e85130bf923264f688c915e60e3c477c4c70e5923a63cf87590f2a43cca609595273a34542f7863b1566127456648db91920e241a48f51098e2bca3f7c7ab009a2b92396c3471ea117f63f789288aa70b7c88e404d8aa6225c1d3872d01964bac0fb804d0c820e9c14591790bf91cb639685528c83288c3208ba88e5b225c28988cb0e5a1fbc93b842714311cb628988cb0e5a1906acc880a8bfb0e2428988bd126a2e3451d8343115e0c74a2386410c7e17f2396c72d142d154e2a988db25d62e6a472c095235e018c10648db91962366289872d1701233e1b992f30b9d232e29483ad21ee083c0c785828aa7144c44b88cb0f2a43cc1d383950d3e17bc2a980cb03ee013415548cbaaa614c22a9c433072a14a4299879521e6316c34f85ef23221cb42fc8b83075a09fc892820f031e154a464c51115e51eae3d584db15ca2adc2ef84330b8921263218af28f5722b41d381fb00ae1dd442487ab084e2c2a3d5c5130f562c4c45ec3430c8622120c3c187004d22ce0c3814d03a922b697588ac9163173c1c248ad82b643ac9f880c3004e063444fc4db17f92266321813b05ce0d0c9dc4897874e1484269871103eb07d486d4881818602b427a871090ff0d1443f40a589b61804a14818b25fa21ec901806f09e6009c052871090fb01bc0134849964e1dd626d86012852062c294835d24460764a65814d004e029438884f30e4312b49a784ae804b0e9c01245e58316136c1ae81d9011e50a4a6581d5284e0dcc1b380f7003a02942f2911b0b1653240ba4633849a09c22bec017001605ca09ac13505a111360658026826f18cc09b844c8ae3145455242678f3e0e242be4031909200c44e585710e424e5c3ba887d09c61ae42ef835d04ce485434986910c9a0fc4a31866090fb2c1c1708b2a84cf177c1ae92150d26099c34847758eea21f2390c57100624e5c39085710062272c5df84e30d72220444b889916721ae427185df06ba1a443298af5113b146c3598c6f0d51226652b8a650d6603742ef835d27d5225e14f8b39111b092c04494a69103149c1d68c85041e03bc2d18b39107b177c1ae94848a1717bc2854721939621240188571110220f43908bbe907b1ae42718c1d1079220659582df162920f61ae85df0d221dbc3499215290235aa3c3c51329b21e1c23a4571907a15c243bc5df0b8915c62b889cb177e0e3c43b8afb01422ecc68090ef0e9e0d0c675487793962efc28986b710ee2ce2161c79305861e7a3e5c5ef05ca53022b8c8490062272c2b887cb110222341708a7516e2233c28d86b1086656ec8c887930f2a17fc2fd87e121e64134aca94c10c561e262c28788911b2f1c5ae8a990d625082440c3ad177e22045568b4101421acc5d98d1129121aac5ea85f92262358c8a8824701de05842b488b302f2096c12c947091031ac44468880912756ec447c7950f3e4edc472488d910e144cadb87950f3e1d645d5888ba76e46ca443c3a310192206289838f14ca56ec3ca879f21e61d64aca94c1082618ec2f78343093a2a3a3e5c7750f9621f65a582df16b91f2e3e582df15062e5c58a851b0d6e56dc3ca879f220a1d6411791b3276e2dea2b8c849139615c41708bbe8ae3)) (q (ReplayFast.packedGroup 6 0x1ac400c425385ce0504a5541098822101473340cf86a61dba00cc7750032094a026c39b1019006600c81090efe033c02687b110de26fa3d8c4d304fe14a41d690f711961ec46e141098efe00640678109138201344b78513074644b43ca85310a6b13144de4109819e10cc00c877f0a5610ec5da81090a6a1e4c4088ffd0d0a2b945fd8fce902310ec38c8d83094209fc1d682d711fa3fb23dfc52903161efa406c7e51cb21faa3bfc0cf137e033c46c4775819e26fa37fc80b2286303a2f2c0dd01be2b3a067c0cf0bca00646c18719094256a430bc6270c4a174c2a740cf80321bfc49786ff0eea006428980cf06aa1dfc2c5861723061a3c31d838f2b2a1f743a6853105ca24d23bfc01906aa179438c8d83094209fc026851307464b9445682a91b86325416a808325a2197c311868f085a18ec3bf8532819f1dd42f2801904fe1bfc02680cf0b16185c49391830c9e11041d18c1b29e2120495a82a702ae248464a81928f630e8c44540cf8e32360c250827f07464b9445682a91b86325411c82d5019e020c8a2801d0cbe4eba3bac04d0032179438c8d83094209fc37f83a30a520eb446590f7226208e48d68dc3054e185c2a7804b0b8628344e245e58bca1bfc49780188bcb1dd437f80190bca404464989368bcb00643ba83550dfe179433487b31235179600c87750dfe14ac21d804d12360d5487583a3045e458c2ef85e5107a4e348ec91490d1e03e42e780270bde45f491c863b015a354c4b847758dfe0064406865f0f621dd2406c6ff00321dd44c987ff86a620923bac04d101a1bfc289852b29d614c43ca86f901f210ec7738ffd267a1ffc4c18c0f0ee9203600c86ff101a204432f901129d61ec63d889929023203437f80190cd219b43d98992901b006437f8529101a1104255914922c6246a406d4eb1236458c8a48fee8f3311042558073242d094e295843b04a51bfe4088019009a1bfc3cc83a3101a144c64995b70f3e1d64752927713a11e664088019009a1bfc1788513110e1e6446446ff9022134c00c83a3009a14a437f827f075a232c87b8dc31117306c96a46ff8a26221c1c684332b6e467437f8794910f144c26995b70f3e1d64219888a902322ac40888870031232647495b69157204428a95b70f2a1e7c3ac838d00320ef437fc2df0dfd21de31d849c8dff1bfc5884811809a5464adb879521e63a9400c88110d4e530431d85ef093a291a408c0191b060134a8c95b70f2a43cc408827f075a1c6425082d71106370a408d5192b6e1e7c3ac84271156222c93b84db13a9028e13395b68033013429580190a26028c4de89b312de10bc29987950df249aca1989c112be135437c926b13824e8c09d90f30726204434e863b090210ec8b98f9a814700640518835885e27123ffc42f12e11e5e21789b48147013400c80a30a2614cc3c990ef21ae1e7c3ac87950df212140bc896d071a43641dd813b0ffe0d040d181d512b9028e02680190f2e028c1d9c51307651ffe26984db027d028e0ef851312fa14cc3ca86f92a5e436409d80af0a2614cc3ca90f3136a1a9ca60863b0b0a17bc43b80a309a61b8e24080bba2e60aaa051c0330ffe26d4289828b1372114c31e92bb082a028c05d88350dc617fc36148778a5212dc26284cb137225740c5921917b617123cbc51312da0ece1338532803310cc1d9804d00321e5c437c5131d4a2b923e1c4f110dd1e5e26985131d4a14cc3cf87590f2a1e5c8d993b715b91e5e2e285df148d11be28a8511152d0ece219804d00320eccad490070d0a3f3c26d81711e3212dc29a879321de236c7ad81a300f627b21d9c04d0a56006421d83b2879f4edc20943b39ffa11bc7df8ffd0a2628c44648fcf07660f3c26288771d4a2ae2237ca75021313145de40198866013400c844109a6042400c84d308de11042948797075a43dc47e84ab0a5610ec5da8bdb22f911be00c8441009a134c23781098316230c90187c30cbe4d3c8b48015001614ac21d80cf021111be22084d30a521e5c1d690f711fa12ac2c5852b0876144c803866908de188a3cbc04d0f2d0066219852b087600623fdc5d30c263542320d1f3055511be2fc95ac8033013400c846f09b605c43fd8f190cee1a148018fcf05f62e745438143143d11be00c8641009a0064a13846e8c830eb446c446faaa6289a00cc04d0032136c0b887fb1e3219dc34290031f9e0bec32040198a5201344a487fb031600644a680d71186112423787bf11fa254a237c04d12921fec4a6846f01ad25364a4804d0ff6006485d84c5075a28924a4c04d143250a497f846f809a00640c58a25098a14d47c3879f0eb223244a4846f129928962898ba9071228c4299841311164edc3ca40198316144c1c780192b5a14cc16f85f90f261e7c3f087590d52104c32984b1243628941d69130944b0d0c5ba4a1982e2289c78c86db098a132c51283432ab61712461c18b0a52230a4a9d041008a3d4a484c56d0ac2197c482c6510d1100664828019071a2a22455ca31147120d628986ab231e13144ba8d1113711fee0b8900714323c923cbc797137e144c3fd8835071a22ac1b189629157257426583471f0120d64b6895306920e2445547fb92c225c45f189b48f2f144c269883512122ed429987930f2a1e5c3f086f90de61aa432994c902f21fec9828a2d0282) (ReplayFast.packedGroup 6 0x2722312c1b1049e0f642d4c513071e0d1c1dd94470efa31dc3a787570bf212dc2f787e10e9a41342998653085a188c2d485df163d16a65569580836309dc0d88a3904ee093c0d889770a2600645ac81ab0a66464438787950bf2194c879954d0c7600442fe845d0c4a03bc07885830b522c9c1a98db68c4b2cc459340118a520eb429084d326f621ec3cc81670022160ca1541b184ee093c0d8827702f6144c450870083630f6457241ab83621ad40d881ab106a25cc00c8a7105c21894402483583621ad40d581b1106a006460c84cb157506c613b81ab003226fc5ac86b128422a520d5c6b1049e09dc0d5851303620e3c4fd83471ea2132c54e49fb875a03b41b1883517da14cc25b84cb085a2e8c1a3944725c617e4057942b024a0dec02292d5148d20d63cf875913f506c62898a950dfe2ef40d888a10a6506c6269844101da0eb49bc85290f261e543f086f90d561aa463085f90ca62e6c37487ff00f906ae2898977071e20d40d884cb03562baa0d8cbed0e62194c0d849778a2609dc572955f09962ed20d8c7950f3e1be43ac90d9236606c44bb48358dce294a312c38b071a29c213bc2770c4a12ae2178a3484ef09dcad8824e84ef093c13b83d90c4a10cc41a42778d62093c3129045075210bc575842f153a0e6c13b86f709551896358824f07521aec89f824f208a144c31289db1446077c1c985330f2a1be48798871274602bc3ec91030bde0bd43c193dd1411189682286bb0a262dd41ec80190a661e5437c90f3159246442fc85130a560e643124b758a661e4c3ca90ef0df208145298c6115b92b265648a7096cb12a4251868896630d4c5984b4b8876087211ac23504e92cc61d682d728560de46e9837a8c4b1a7c2f7843b0c490a1e49c828708352cae30393d8963f1f8487790d7108e05e48de4287850e0b4a2bbc0e701d6009a18bd4470bde15da0d5c38d163e0c5c1dd86f703562faa58fd0d9071a0c5c0d883ba961b185416a4b07824e04a401f80d495df131414b46fd83be50541cb86fc849f1ac41274ac998c22d4a55dca9d138a50845b04aab884e260a255d4331745093e255824f0d761534588424f955612ac35d8abb049e4adc7e4854d0d561f842778a609577144c00d860313da463c556c4cb15d52aae2558aab142e2d1c28986bb28ea2b4caaf84cb17112aae2558aab0d7651d42a68b049557144c00d8aeb1543180c2179190951f518c4434a83887a1d1a53ac3c50c45253e4f284cb15a1093e35d894f1f92153412782bb1f71296e90d9524948f132ca94497786924cb40f781a312fe2bcc56e8977156d28e621989be8f63173c3d848bf8d6a1c3a400c6b710010c5e28a88be84a70e4c129430d862e0c32518c51f27b500961a880248acf12e458144bd897a159a513c6b52331289600c80308db3018c36c480d81fe20322e2c6b70b8921ae1c6886a8d0706fc3414a0187363a8a2c4c2a50b110cf60bf833c93a3147450045a58d6216922b7c6b726a515660cf856e8957274435b855913a210bc51a8b890956006c57544ab971214a49bf857b0fd61fb45b0874d0eb2202c4948bc917462cbc22084d306a6177c255450b86a608bc2854a198a261df24ffc43312c508761c7821c93f70d1c8d949d18ab222862178bb485830784102817b05ce0d14381870511420d9439f82c0926f05043e647f784b60aaa2acc9370d6e24dc2ac85130fee285a2acc5130ab125de26987fe90ef17bc43b496d8746213a4a9c341109d253616d93aa926f144c49b8b809293050c5ce49378c061ac48c8493586ea083a497c2f9024d249e0208122867314a422e8339018a02fc426837504190ce6294845d124e21641ba884d08310b061608338924f0e940b281f6920f180c4d64419a1ee0dcc4838b248513106414448e9872a47f231bc66d0d0a12c2079c66d0d0a12ba00cc01901e618dc9d047b380aa1ecc1bf40f38032249c31b80f30a9a1ac447449278c6e51d400c491b8f2a213e879884e9213180c4c548e99316006c4bb484fa74e213a458d4d31161239e8b98c1b0551236e93291d291030d5c139481184fe0e7c8f191b90c1a0964154480d80aa02e43d9c5ef11cd1dd61bc81390b9d111e8f9953a8783110422383c1012912ae11787b304de452425540ad850202b2223c045008211f21e0c06500d24e7a119c23304e103ce00c8637274203cc26d84d3096e18dc4408019013a0d3c1ac809b101a1ac40b888110ade01e470d40f3803218dc04e801906b60d641a78637073e14ac04d80f30bb2174c338844707921dd407c8373289a0f0446a4447873e079429483ab088e236646c84ae81e70d6c1ac809b069e236c48484410876197c31385bb2af212c429480f311a9236e21d88868093012415645a18d22168434948d9a60612aa465c1a71c2518de35d80188337066c7098e2f036238da283c5070c6d232638190ef0df243cc3c98e4c915708bc6ce911a84af452412b84b09117325495648878c4e017c304488180321aec04e80190d764e2c1ac95a5274203e404d852b10df10ec46a4825a42a4c8a408cb1b180e2cc2406c9f713fe27ec60345a18b420f1a2cec2ad0b3a0a9a3d5c4410f5518de282863707091ec6013844d01591dfe1408880888f111c31b8a77043d1dd6005920d198d1dbe8a486810cd216dca2d84b08033))) (q (q (ReplayFast.packedGroup 6 0x2374361407d910201f41a0876f127620042b7863b096e0f4c134493b85be4b3a3b7c6b70a2628949b2865b0fca1fb486590f30eb20b7c49d895684d31adc4ac89f51a2a177c3a7868f0fc209a21e9c341071e1adc295894d05b609e43a787e111d641341e98653065e0cac347868d0e8a1dbc699407d871e1adc29583bb0e9e1f84475807d07a5220635b92770e9e1f844404927899631aa440c6b726fd0d5e8fc8047124d09161ab888104da1774340824497c3035409147a38a3612ac6f5946f25c516a61d586bb07920dac2d445ff8bf617fc3d14bd582122f521ffc00f00160672084c3ff021227ea1ffc3ff081610347354bdfa01638ec0d78f1e97b73c6c78181a91c252f567348e849777013c1f647998f324d449a44775a8ca2eea2dcc5b9043d16b6005816c855f505c157428185560ab411c83730502168c107820b09f603a449a8774866750a4875884c8597168c27984f1041e08341b880e9109a16b409c40e184f2180c070836506660b2a58fc39104f22c7a0b0d54702c10f2e408916882c303540b083ca81cf039ca154bb3a7f646ca5d7c2db162d2e961738b22973b02440e943cd879a081a5ccc8c328512c7e301936c93a709fc4e948598192213442c81890f6107e60ac81f895070b9c1a194cc947f053c0e849fda45e2c7a4e9cc59075a03b40c281890b520be404881228d8b1b146254935829e057c013421b82f24a7a10cc21904361d12497c6bf17c124ae28f803a859309e416d82c88093174c2a780488fb714a449a45bb831e24ba06dc0db147e45fc1ac89fc862f149c9b140db947e1f6c2dd8a2d062e1ecc35c80db13da191c4ed851b13fa0eb413f87af13a60d0c51183a31a6a24aa06dc31712c627f435c86b30bbe037468092a3270643bc51e86530e9e135c06d9514862f4d6c9d689ed13b6146c18b49d38d660e3c1dd94470ea217e48798883150922ae0f08a83184d0c5e35993ad087222ac18b834113a645bc1d1884f0fca25de3818bf6862f1acc1c786b9062e0eec3db94470e9e060c2fc89dd0c2e135c32e8b1e8e5b1cb466745bb947e28b450b85bb17de258a2ddca1708721ae4359860320423fec2dd897696f717642fa86288547190c1514b03a6ca00c2455c6b30d724d1c57e85ef0bf222aa49dc38f0d3e1a741dd85ef0c76127449d43178d660e3c18b8dea91575374a604833845e446c4558ddf10651f6e51f87db145a2c0c35c8a0912c60b8492f4b7586d60a146a74b318cb600c2586d4d524a52c0e516940d0d661ae47fd88ef91de0fd2564c2e719952aee1d28c9d02a617540fe47db945a28243ed8a168c4b0ce43124aad9a224dfa259c2db06860b9c2594115822a1aa2523c60326fe511c4a987e4855f47cc15749fba10e42dc2038e8692ef45a49038fb491df2c3c40848b592a2399241ac9d7145e052450f48118b76486c16a426b872a09aa004c12d001120161a095148c230e9c30847cb889a437a3c5c17902a91c061ca8365170209e45ac46ff885e2e8a116c58d04591ba628994c0832b54dc0db8194873b0e74545814515450e760a08143175106ae28981aa85834d940bf86e883571ac40d5839d00220b04380838f189e23bc5e742c18e0200445d5838f06921f2c7a841ab873a0b0400881ab26e62efa160c01103562efc5d583952b621aec5c792b705822bd21cec513073a1adc1ce80110dfe1c0455246ff871e130449e8be30dfe0d1c93b8885288e37ac3a785850bc21f8482686570cb21e2a1cec5130d6206ac1ce47d3850a009a1cec39d00222efc3588011154a1f4c630916517551f4e37c87950a621f2e2658bca873b1ac41ce851303550e760088aa5177e1ac40088af50d761d2c5d5839d069e4cdc1b88dbf040906e61a381b88b2f05fc018434b874a0d2c2cb89330baa21340fe84f108311e660bf865b222918961d380c90c491cb638487eb26911306260872c84b309649d44625a5d631440fb84f102a62134312477d86f20dac18f472f8cb622fa380c4c10dc11ba632d93ce8c4b083418c81228ad30e848e5936b01da14ec62c84f125320c642b492288b5303b48ff8c588ad301c4586812889df34d4250424f98b203b41d6947524f646e48a8881100e2181c04141b1898224420d5c4c111bd004613b8011145a1ad403ec277002228b40d5801104ee28b41c7824f00fa28ec1ec89ed12822c0c93c8a3480fb00440d88a0904ee28b4289838f049e01f44ed83d902d227b451181e105ca116424282e729821d3c148874480fb004413b8a2d0a26134c22081b11412093c25587e1209a1aac32985f9098e27b429494c90dd205e4123807d0ad21ffc51144c789560e3c17283350e5e1f62255c74f09de4eaa0d8c01104ee28b4289838f049e06c451d84ab13b60f6445a87cb13d912ae127827f0022522451189fd1b06458c456824d0a9d06c60088277145a093c0d889db02d222d451185ef068631da0d8c01104ee28b42698441049e09fc0d889ed075a14a4076884526f20b442fc818f032201f4a4982f92236288a0d8c01104ee28b4289838f128212ac29941ab8032258c50482e113fe1f4a008c6b10c4a06c41c780110a260d1c26340118b5206c40d58347071e0eec3a890f30e9e1f84127904d0d56194c2fc80110c7656522d4c1b10b52093a263c3bb1ea21d5c263874d2b6e) (ReplayFast.packedGroup 6 0xa3e2b28cb683634dcc14786b70ae24a8c0d8807d051e15c4059879b13de193c28584bf13d5142e1c785132b02466c3ca82db21e627844f1850b29811e6e1c785130ace12e43ca919b21e60b6ca6086a713c221dc4f1428f8d6202cc0d8807d13d215c414784bf145506c62b880b30d62144c0d84769a1d6056c9f880bf018a17540c3808503a115c69b985708e13177c349457180fa02cc3848bbf00622bd449e8729033e1da42b88aa50f362da41c38b388f371adc1c6894d09561d4450090ef0df21e6c86b47698e5220545b486b70aad1ca60d58a3c8e1302cc03e87090d6e006c008870906aa1ca4529857b26fe2b144b687e48e5300443e28aaa8e131ee4572433587360cd2260c39b119103860f0937f0fca1fa43f587290e120382147c5131289092656384c5158508ee2ec868884371f543ee90ef0daa435c10d930482ef063449a41638a26131a059cb77004b02cc9cc80b30d6205dc5c08025051e09241aa81630746213c3f287030ea208e686b8bf32a29058e40a8a8102c647dc664823b04720fb2147d2a3144909261478815071e144c124894114fa13145f6424987460d540268a012a2a213c4bb402580fa02cc35881771702009456a91f7045e2aba012c6b106aa009440a8a4b049213145684025871e1ac41aa897b144a12e443282490b4a2acc52585ef0d9a0092147c769144909261d1891b2b0105de0598c93051e02cc5c0824902ee13049518b9289831da426082688ed3144c3e741778a26136c3b481771692131c5404177871e2004534894105ca28048d9959517f61bdc0bb48018a2609a426284c714f90926059828f17020784289880b04922004018480b9692202c4d74249970220741248998903b09a426289ab10170b844324269871e09a2400c4b90ace10fc8c794190f26108c3a343358a26169429887930f2a0cd437c829308e90a3e03e80b3159e2afc400828f15aa1b868fb84e1199230c4195c7ff2b5e024492e9442851f01f428980b3051e2b5c25c86e0851f0e3c26d87691496077c0268a01095641348d993ab06560a3a400cacf12f625e443247cf8972541a147c74505220a3c88447c589b61da23cdc009040d01761d185130a6246644a987948013017400481ee891f24d40ed42578a2a144454040b384ae4dcc05986b7091d02ce0598a16899743bc3f0890d21ad09a64a09580816701f40598269159e292c4a78347233109a613480b38166144caaf84cb16fd09a6567826924ee2b5c3ab874d02d2202c56a42ef886626a203ec07d05de1e6c3e2939916e51f168b28b808f370bbc3cd916504ad1e6e177807d091f06ac50942ef85de4e64247807d17350bbe35882ef0756123c35d91ef227e00445908a5d26fe1fac3a68c2113ed0bbe247807d0356287a150c2ef05411e5e05b8b528f1355348818a6a8e2f499492946eb88661e5a247c07d0dd61c5c99d86b10f12324c9bf87e70da2196c5de843f0972123a3c4c539177d1dbe995852c8e2f01f43589165084e26fa160c43f05811bae03e81ab22ca28b235ac5150a621e54879918f03be0e6c2d2869d2ad21e222b7c51511bd0a062c2881c80fb0a0403e8b76858f1f8447542578356284203ec6b70ade0a0403e8257058e1b0c54542c7a6fe1fa4394860316a60b6c13c82c7048e1ad2361c5d118a218040a684f510b1095e140856f0a2a095c3018bab231e12fc5d1425780fa0a040c5942901d2136c12b86b5ab5e2c72346c71714e915be14081ab14450a06140807d0ade1a341658a7f0d6e2e3c649811117191a360d58a168adf14e400842b787460ada260c4c517150a761c582db05390a0635b84c100fa15bc28983a306aa244425b868d050217bc2cc86e88d1b030406385a303aa076404289348cab1124426456f898201f42b786250356276a2b7c38d09820e8c52344c18d6e130229cc4db0665130603e84c10a720b2e88693f1018a02fc1654539898215ec538937f009a324c5b343338666057c199818b0116074a260c1ab0af628221e9c65b26ca4d44375421d8a2a1ad46064111809a4d9203ec07d043a0f4c2608b43144a1adc03e852b03ba2c2c2ef811114f20e9c0fd8b7909722d2a088c9a7144a1adc28993650cb61f9445f86f9022254ba0eec6b703b9130610e807d07a6144c3e789a687a71adc1e9835509820e8c512856f0a7225aa2b7c3d306aa130451283550a2615bc53e865b086a22fa2b7c3a3109e1f944754539a6ca213c3f243d3935a0924018886505c2144c32d88bf086a2d12124c4db10ca53b42ef84330b89087603e83d3144a09242b786b70a26289410e853913710876512898d0bbe1adc27085c5085a087425f89b48adf1adc16f828b03bb144c1c7919b09720772124c79b07a61ac42898a250a7201f41aa84c1074628941248975109e1e543d389c6849347dc117899283bb0e3c1de8ce303ba09243a742b786aa138432782b70d1a1a4c175917684931f8412444c182b64fc464e80cb018613c42d1820d1af20742124c58521961aac32a824887a71e6c35b851323020b6c3019191085e267a134c38f0d6e144c260407d80fa09a44ad83d3071e1adc3c9879f0fc21d6447583bd144a28121e9c95b0d6e56ea134c38f0d6e144c1a3927718ee22143a787570b0a1f843a68f81288e413440584cb0b5e178431586450f8a)) (q (ReplayFast.packedGroup 6 0x435c0eb82068043035402693991a5200840f78535138107be06a804d1a523a920ebc0d902f2086c0eb402181aa4e6401089be8013144c0f780312a0e3a9400441ef960a01342898d8301aa136c0ad939903de177c8e084a104720364a7c8207085a1c0c31190f3110508e606a804d02b647041aa8513074a2cac10d822303ae156c0bc837121ae3194381863b1171086e8e08b2b044612842ad82d506e2324418d41ef9d4a26720e1c515128206761e88532809b008c28981c303de2b1c524804d0d561aa42d7824914920134355839b0a6216943ca85e121e6067431e86b483df070c28980d503de29cc9f68a6d071e25045f684c514dd07be0e18b67038607bc02684c1140208e20f7c0d527da2d6c02684c10d52211c86b865302f2333c12a8b5c828f17746604009934613144cf400387360784298941912fe1e5437c90f32ad207bc0f880090d3a1a7c0a3809f0b0a114c0018c8d0f6a10542f841c38046086c52981c30a260904ac083970f2a1e7c37c90f30eb2552c34f82990779090606a93ed0436008c572421b8386144c06a81e10a621e4c3ca90ef21e609041cc869f27da086c29887930fc243bc39890d72a0e211c32981791532095690d92fc8483070c19a421ba336286412090d68387070c0118af3098a2baa0e1d0450386144c1cc821b152e084c54f421b8386131454e41c38386144c10d84c7208a2ef210dc0d506aa0e5c0f084b70972131402684c114020ba418684ab21ae4eac1dd8255043602444fe8b32861b41145dc86a921ae211c3298a5a85d32804260904501aa0d541cb81e1137a12ac86b93ab077605e412a88d103a909561cb87d904830a441944021804214c20e1c07b0482070c011942114aa13145284241804609240e1c02303862924822959b149d070e82294230736008c2898ac117da2ffc8c785a50f2a17842d790f30d6a18ac353419da2065534524415f861e2b12092c3ff27de0dc4174812480d701aca27412587fe06749f794fb00e21caa011c0d503ca0eb40118c590312053c1aa812502be076c49a8285061a4f820afc0d5075a31640c4942706aa053c2eb914d0386470432683251ff5049606a8023029e0d5462c8189030a0eb4076812503b6057c3dc412581aa008c0a7835518b20eb407681c323fe0dac092414f98b206240c280ed075a022c04887b8824b47fc3cd812281e303bc078848e80470eb406a812527e2056c886942709e2008c87b920f06aa549c0ed867726863fea092c3ad01aa0d5412a8125029e07540c28241011e168c2c1828505d74704168855b04b61924190424181aa09540a78125075a509c1aa82eb0481053e0a7815f037e1fc2175c0d5075a509c0188255024a05bc31d928d1fde12fc175412581aa0eb4a1381250061095606a83ad06aa0794221825503b607640af85a3050a0c349ef4255888603541aa8255230a0d2c1fb8ffb03864704192434b947e1fc2192d18506aa0eb40c281c30b061df41a590f684ab035412a83550649110e06a83ad284e00c41aa851310ca076c0ec814f02be06242c187b885d712e417543258c9e18ec289852b096e19dc33d8531087654743ca846d06490d2e2ad84fb292d0906190804304824b74147868e864b43cc881959515250c7e99595b685d7271c54f8dc916c509569f680d58d6206ac06a8255254627b212ac0111479084e4a08762833350040de416b80224a8c3944157a642026206ac6b105e206c41a580d509de00440f283a304fe193c1d6815701de03c40cc82f3054e05ac60b85ca82d7474c0b58c670096083c27d8482833303c40778199182e24ca0ccc3a304fe21e4a33819882af055c1a9884e82af0044327815683330e8c13f83ad03ca055c07780f10b06245c222802b2469055e13f83ad04161f3c09a8c5e81ab03541a9834b0a260bc40d883ad103a03b4627885904aa1c2c2168285189e03b458340d58356144c00882f10362035407687a9006103561a5885900220bc40d8864f075a0bac19280d5042613ec27881250ffe11ec14783ec824b144c43240d585e206c41758b2b0bbe0d2c3278325103a313c2898011075a4af409a831f01aa0b4416b80710bf218140cc81570642470412d821f024a110c21686530fd50bae1a5881d189e216428982f10362193c1d6825506d6164c17547a993fe1c2a18fc64f06d60c7c18c87a904e51a9628a89da891b550445a895124950d2e17881b1103a0044295834b108a17e4303864d091a0d4c44286530d4a220442c48858bbe139434748818356159c51d47eb8a661a963c987e10d49095612a91130e16551c418434b85e206c440e80ed00220eb41bc836b091a0d4c2ef8b2b0c9a0c7c3f5820b06960c6412582728fd70bc40d8881d091a0d4c0768b2b0c9a0de41b5831f0bbe08d43f5448d8022144c42c88df0a56123243bc66d2b210bae289801105e206c41d682eb0d1e219625b88de90b3004439445d7849a175c139484f84fe1f3a40ec1ab13fe0044405c0311003144c38547eba3463162326c64d0c92088c25088448fa719ec19047cf875a47fc1054235811a08d2175c28f1afa0de41758caf05ad164e1bc836b0b2635f20d1c1a3119513be1d681e504fe1c641d184ef222d1ee63e982548f370de4992409380ce024a35bc3970a2a07ba09ac3790269142e13f83a328cd) (q (ReplayFast.packedGroup 6 0x47d2051c0e702220614051811101ce00c4294818b2432062421985130ca61c3a0c4c0a30222039c01886d7001223a4294818b2432194c0c48a39209a1f943f089a1136e25cc0ef93b728ee1e8a0c4c0a30222039c018852903164864329942901b24bfc35487e90da6241c2144185984600c20b0c2e7068647720a8c4e102ba1484900847d0c9648b2088c1ef022104961c8871f244a104a088d39901ce26fc40080e700120a6437540e78146033409280e702a22a945b4807d02222152092c0e700fa4d943f2812505ce01f4051815102c2077c9cc870082c34e6454a412581ce0a6403e40cd89aa0332088c51503be0d0c12a84b325c607c40578b8f0a6603b40a7883081cf028c1d6853b18b203b4088814f09f613c40c4818509c204a40918161001a039c3dc86070c0a1854309835d0b4e1a4a066c4411731028e0e880a3019a0494430821b0866091428987ba84372e0ca128b5a819b074421980cd25fe202a0e8c0cd1392049606681d1024a00c40519429284e0d9c6a484f300fa14fc32981f990ba1aa2092c125086612e414b807c83a3033497f80310972144409292ff006210cc3b74125824a3f1462d4125801226da066c12505d60494051811100fa074461d8111019a4e645c241d1824a00249b287e521e64e642fe4125814604945b380cd179e044403e81d105b6075e1c4829c83a34d9432d82e706861f9c39f8b130676091cad7412581460494088807d18762d1a092c0a3022201f409281d1022203345c74125822201f40e8811100fa12e414b842f1711044629d8c5901da13c427e8189030a17543b081f9004d028e10d8c230472044409282410a2a002410e80a316a9049610d8c23024a08e40888009134626e44e0839703be0b9c0eb421b8472044410d8515284256dc9958b6c848350845ad421b84820444092821a848304941208030848b109c5a44241847204440048241043a0a645aa4241822204940048299137108e6088812514e625d411c8c23152e201c3a787570ece1d341878975075a035c06c84332b6e139c212423982222aa4092897503df4cacadd4111824a07bc11c94890222002461189b328422d3a088c00904820444a108b56848304444e5423983de077c2888125047201f493586f70df21f843ca8567006241345f685330d56194c25b9203087a10743a3423983de04943f980312912062c28880090482303421988bf0ca6136c43d823915fd09062888009048213144da41f1871a077c3c987950f3e1f8437c8759209a07c48d9855d2755090626d818b144e2ffc4a3865310f608e6a1f87be83df090411c807d0a220494122830d184607bc36742458a2225bc4b58603184607bc8c74241847201f41c483b10a220494120951f07b509064b4857b12d508e609292ff0062144497f812503de237a0ebc3430f45049611c8241048a4e640ef807d03ae0c6c0928b82863701f41a18255a84e0dc40c594290a2a2fe48cc813b096e4fcc12a81d283af01f40ef831b1706075c5ad431b83be0a645b684b317250a669b290e10909091611c8241150229cc2bd9399152d090611c800925fe053c62c80ed02f2090428a8ba90252048c21680af0a66450c4384241951a2aa4173865b23ba0cfc1a18247152e298c1229356847308e4120948900f90956045884c84834e6411c824100f90926aa48566847314440a780ed0472092412a8299025249ac216941c849308e497f80ed029e0024124851106362eac0a488c0863714442b387950df254c40914239a5fe03b40a7823915490c3ea128a80861b29b4a128a7a85d74e645de42e985b60a761a187a08533308c0048baa84ab09540a481dc84ab01f462c817907a509260888255001209240ef8b590ff22e0212ad2ff177d092603e92ff173d090653882410e9e1f84355860314fd09061c88a7f152a0b6caac4239aa3212e4094842d0edd086e9cc89c083df12e401841dd89720f92092c1250fe9075e58f8bc283a30b6c88e415b89720a5a092d4e116b502163be82ea809b088c2f64025835627b2004c513009a02140e8812505e20354004857100fa00940eb84b702b612e40ee41d78a621e7c3ac894d15c90136178800900fa049404281d101aa15c401281d7265614c42b384bf03ba47dc68c8225015e013457141dd897e2bb20ebc2f1001201f4092808512f207442b8802501aa075c25b84bf097207740b787ff0ca6432c57141dd95ce261486e8a5483af14c43cf8759129a15bc52741d183a2049417880090ae201f401280d503ae1b8456341d7a64e159a0e8c2f10012049403e8085158225e40ee857082b70cac0b7412585e200249518570810b4e6406a404d929a1b9414e40238f261f849b28bbe80130354649802301aa01341d2815b00120d5428980850f8a074429884b72a720754048812483a31e4c3f0936515e902160118009010a07440eb85132b6e260a0ebc79f0eb2201c4c141d18046002456240858046002406a939915c9002606a804d02b60e9400493f1221a02fc062850f06aa074404880850c620d320e8c1db03a212dca8940098012008695180308013144c0048021009a075c4c94009809a002401080d502b6201c3a790ef21ae05e444f41d781aa056c26d8d830bbe470425081d70e0643bc87987930a6610b4441862283af03541aa815b074a) (ReplayFast.packedGroup 6 0x174082808b8362000c06a81251446044462c8179011504460018125145a044400181250046004450b8a3d14120b6c0b14111831253940884189831206c600180248313000c06a81250312288c0ee8003024a28b40088125147a06c40f781c303be099c504841d0956344444786a90e8e1224ac041ef8022049414c89dc83bb000c09291170bf228b40e1c1250436276a0c4c003024a008c0018188833b286c14c8a12831304944ed8a17155a28b20c2c7930fc24dfc3cf87590f2a0e5450983cf13a9058e0eb8a2c8223000c09280230022044450d8c3b1481044600181250046058c0c280d9011605e4106820b09e20d9c50b90db02760e540ee8111145d06160018125142e28b41648a0882c7000c09285d10276077451d411185d2282a073c003049e00442b48c5901da319c95e8be100ca47bc04c408b800604940088a3d02c228b202ec1250006276c50b81df000621640928b1f1411008e0c4807d13cd000e9cc805d001209fc00180230482145445085330f2a44b41b3824480bb000c01182410a2a228429987930f2a43bc37c805d2342061202ec2410a2a000c45085330f2a43cc37c800909c20e6c881869f260a11d431d85ef027602bc371400381ce022c01180090482000c21682390222070c1c3871900ba360c87584a10aee0b5430b921b12da1c0c86b817925fa162c334862280bb550c02e41118006090437f9489071a14540f7400384821454299879f0eb246cc1a087950df2436409d879321de435c0bc819d033e075425b8515111e000a073c02301ce090428a85330f2643bc44781108117008c0b182411926022c1a186fe81170e341dd808b0ea108e6120838d0a2a0d04a7a941125c5058e27082410a2a14cc3c987950f3e43bc37c875921ae436447891b281cf10bc0b140238012008c4e98ae50046090400489d30a2a08e42998795225a0e8c4478adc81171be486c813b21e600242709105220645cc6844023811600241788023070e2ada045c26915ca090407380910116095426d829684ab228428a82552aa214b2073c001001209040f580e71142145412a852d176a12fc5df42558f261f8414840e789b62e64a1394290a52033412a84f30a0611241b3837301d2039c17c94c485231aac354865b062509a6120829104d22b72148c2410012008c44780090046090428a82910a650a5e5cc865528510a462178aad171109a628a823904cf223c29942558316074a123c13b254d027e04f86c4848b145443a4241801209048aa80c90bee04ac09180d9085a314428788150d8653e45758add15de2bca120c00914c20244ad7883d06ba176c2ef921b07da283454e422da63a0aba10ec5170e19086e359949284270e24aac4109896e04220f0c5270c2107464ff80da8387031c28541b1824a1a920d5c0b316f90676145800883130bc40d84125833e06aa03dc1e711f100e601c822c8047274c03e4009a73206245ac818901462b94004807b137d0026004818901462b94011812525462efa092c15d03c22e6c17384db072217f43ea874504f22e045938125057e11840c6875c83130674004818916a6008c0ae8b6103a22d9a0cec009071e06740c48b5304362da20cec18901462b120c4c1c3004605740e180090146008c0c4819d07160d0c1dd875121e61ba40f0838b05ce09041b241ef84262f220e8cc5b098a07443ee419d80122ea40048269098a2e8a0c4c51315ba07bc4c181892b7a06720f7c1ef02bb0574634923b0096247a0f7cadd0a262bcc55b84db06ba024444c81da83a31d34ac041c3838603fc0188841100d070e0e180312546028c004829912f9070e0e1800903a208740f0838b03de2eaa120c29108b1087695181d18046028c00481d0838700240e1851325462eac45e8bce8387028c00481c315ea159c14c8ade83a305742708add15ea0b9c1a191dd02f22e7455b41c38f2a43cc0ced59510922b720c4d14b0c7622ba0c2c0b324d62e0a092c09129a1008e0c48125033a06142708515114214cca7c91910f261e5401184230df243cc3e188aa833b049454a418981460494572416380362e22092c1250312058c0ce851503862d820cec5150339058e004816316a5062609280090439049605180090312074456e8ac5047214cc3ca879f0eb2049211cc42f15d5049637c952f21b2077c092421d91d208742898212843b07840048a6f151207be22c848505ce0d0c3a88365052231da0e8c0a300122934528842f0765070e447876283131454529418583862ef40c281c3098a06240048a568313061426281c3152506160e1846f001214c43ca86f903122a5c0c28b5a8313070c004846f0a621e5437c8a95030a06220e1c1d103de08740e1800916aa067c28a8009000613145a8419d8956223c0ce41c3871a12140e1874e843b058c0f7421b86860d820f8d0ef043907be00481ef14d629ccac190ef0fc2081c539851103e251ac29941f18012552453541ef8a2607c429981ef043508763a78484843710bc54f41ef917a07ba0f8c26703df002454681f121de07ba0f8c51100121e4c29884c5151107be28881e10012081c0f785310a66108420f86ab0fca43cc64684510f1107be1c582c283a307440518af32912028c0048adc83a3028c5294189a4d62d3a0c2c6b7177a05245cd4111a34202ca073c17503ce))))) (q (q (q (ReplayFast.packedGroup 6 0x19c407d81ff02b6436c0fb81d309e212b4462887681f70e9c0f1801729a629dc304843b0c3d029600180110062061c45981d503b2009c09d808929be090469080fa8143004401880a501f20044018860109b61dfc0c389210076004401880a50c021dfc0c392fd09b62484a0d83a721b6028403481d906ba0d040fd813b048a090207dc0fb042509160018213157a20fc58b4241800626ec4e189cf0d66087210dc18d00de4bf2109c003165903ee35980fa83ff0e9c0f18159029a028428488b082b70e9c279844903fe141a07dc3bf231a0672050c159029a1ec2045ccd3043d0046001801127fe028404540b38d661e82045c00300224ffc4e640198d664d92008c01902b64fa40ad84e30022147c109808b0dbe1ae44db8add0d664044265874f100e2d4a045c15b00220064323829f111a02cc558401182b600649f4815b09c6006424386b9146213ec04580110426086c11c916b251a2c3c35981b701f5086e4e289c9090e23bc25d821a84731acc7fd421b8d6642aa109c15b0d7228c427d808b0a3e1b7c4df8ae5177a196c0c1843f176a12ec10984928023056c35c8a3109f6022c28f86df00320a2c1d3829f21b6223409d80110d660d0c64f821d157100464df865b15ca060c06e82070e061c1c38286d30da213ac0088bb6842703741e6420b8a4e1de20adc125003221440ad41d180062cea0adc0210d66008400c81510006056c5b582e103ad06760018af682b7000c02b8a8315ed008e1ae87088033008c0ad93ff033a269c0e88051186a2b345bc843f0306196c06e8019040507460ad93ff0046067428f8b7301661b7c566419d82b6147c36f815b27fe008c33a8adc830b000c050415b8006008c09280a102a3000c4e6412580062eb2071d291041e03561b38d488047008c391800301aa26c40718b870d66075c9b282e10fca2d34879915518b62e52071c8610045035607180d50d660b7c0eb40d58006038c1ca86b30cb60ba49d289a50faa455406a40e38046218401040d598b6273a011c02301aa1acc56980d51306038ca128ac481c7035407186b9146213ec045851f074e436c09d8af315d610fc25d83de81c7008c359800301c6035456c8023072a4554565827915e2000c4c382df0426037c105874e81c7000c06a8023130e1acc0018af90aa62b6206ac02301671acc951402380464e5c01186b909c628c427d808b01f226fc2f28bbd176a12ec77340a385ba2d62011d3990043000c5e040198e0a1b4424b401185ce1dc439a8395087e190c28b846301c60c12004c367041d000e35880230006028c0928019006212fc51a40038d6200240088515063e000a008c0a3000612fc4e240098146000c25f86b1001212dc0108853002202cc54984330b8a177c52f40b3802225c2051c0a300062162008c1250021028e28986b111bd01f614c8030802301f42198513014601f407f86b10a6602cc008803081670b1c3c940a380fa028c05980210d62002402b80030a261cbc21a8aea81670084358800900ae214c57240a38fae01f6358802300421ac403e80a307520e840a889cb0166255428980d509a6475c4b089fd0ec9035628980d50d62259422f8c5a82a3028c03e824f2b4a2552051c07d12be028c4e5815109a6258421785c50bbe255a0a8c51301aa1ac445e8964814701f44af80d50d620a6203ec0210d620024001805700fa144c32d82410e1d01f635892a3000500860928020804b17fc14a4021804a008400180111435000e358800900062892010c0250d62008c03e8021273227540a8895a80430084ad2807d8d620084011802500fa056c05189d512b614540c295b68147028c0ad86b10042008c03e819d0436224c01284e10866074210dc6b1004a008403e896b111e1e9c4d541d190c617120cec6b102b6008c0128a7b1352054628a831e8147056c35880210046009403e8257014609140a8888f2b6d056e3588021090e009403e815b047206720adc6b100460094010807d0d620a640a8c2ef02b62e0a051c025004201f4358802312d605444d74025824a1ac421386b1004a008c3588513049100969cc86b1084e028c10d81d1004201f43588003004a144c3588aa112e1086e358821b13ae14545508a2a84371ac40018513154226f20e8c6b10046258a051c6b1084e028c010821b0d620eac289872503a22fc2051c6b10046028a124caa112c1028e358802100fa028c12489c90472258a059cc2304ed028e51286b1014625642bd895e80431ac40118255004202cc13389e50d621dcc56a83950a2625ec568894f124e01e42d287950f3e17bc87987590d3a24a431d8acf0d7609a401884d32ac6238c1ac809a84d31bbc4f242678d620024512932b0d62008412a95bb12f50956358842700421ac42898aa1130108e63588238849f1ac495140218d620064010424581661ac41248a8082b71ac40ad41c383862612120c433130508e68aa800880331ac400880190011086e358802281ab03544ae420b8ece4d84276917a83df037440941dd9ad64eec348868b0ada1584a5a41c381be2b520d8c05f0b4106262f7883a82d720d4088894882c745ac9a1806f0415054625c80e6822305040a28a9681cf10fc151408b82a2500a02ed1ef0b510096301821a8047000c0b58003004a022c073808b075614bc00181250046) (ReplayFast.packedGroup 6 0x20a40d1804680a707e4164805305b913f627e85468a2b084c1a481f882d705ac5b04513a3e6553a02bd3ad27fe015a288c3ed20be0faa285c9c7109625c2283c551220501262ef804889f70e4c65544ed97c61186435884b288e04546f5862b0bc2196442143d589b2074a059c4eb0c4a0c7c06d8c4f067207fc059834108460d1c2ef83db07aa118416085f90d5e1884272946305610c7e1c78399063d02ce275833903fe02cc01044eb830a05421c4c389066a0e34174438987120e4c175441d81ba037c20e44cf81fe133a1bcceb71fa63f447eb89f11f950a1616589d3029e03b43e7812306f20dac142950e89cf095c16844cf899e0c9220cc0e90a5208340c785d50832048c046837481d314a4074924e892b050405b8f1124e23ad2001c3bf00061252259d10b24d5124e0c284b2891f20441fc419b8336036a244c4890926123c73b4157a716055a26ad16722d106867ac81a11e2d055e1d483c906d602741ac84d502ae10e404e854b0d0e04ac3a4862882af01140ab44d5813a0d6426a83a9266e44fc9ad8439277e503434384dd032e23bc06d84e709d611b47c284011ef513ae2ac8f4689cf065c36d92a11e0513561d49337227e05c426e939488cf05c42339358833705c40cd44918022124401844cf82a202dc0fd416b938a02dc54e411182d6044454344cd8a3e20b46a744cba4d2151a262c33510fe0f6a260c5df013512fe2e985d904d110fe209843f07a512e601082df05850aa611782a90d9a248c2e7443588ae10d2259c33505d652241ed44978a5216ec10644938912123c2058e78891f103c20690a4891339d484d84112139120e38e907088fb0d9c5b74445888a246445195b488df3d7c2378e3a8537317414d446f83423c7a191d1f30646166c913446d82fe05ec57a4463868e2c9a230c79907b5117e0d98f5c88b3060416441a597b606940d081af1eb9069671b81a51c3905d68b69303002e002c0ec81d306aa05d2222c91920fa100c73c43c3909a4a42078c20b190a023c078436d888211240b9434f8a360d8a17fc3530d2108f6729905b080e4152113ce5320b6104482e41598cc6149c28f875d02b2213459241eda82e1902075c6bd115102e60a081ed05fd011e4148e1d035a3c0a002c005008e02e407586bf02a103ae1b6936a808f011c0028be903ce078c0f48027291654aa002c44503ce07940024047888a079c0f2823d000b15dc0758227000a011c06d938f053731fc5f281a1194d08f61b683a907861ecc02a85ef088a079c0f1834f226a002ca95823d02da02e44b3898912ae26340a08c41053511161ad844488a31afc9b5444586da472a221c34505ce190c899443f90fe06aa17fc2e702820bfa1c5c38b030a52241cb443d8b2a166c31444378d660baa049c25f012510d620284cf0eb510ce0c182ee81ef0e9c32390df21b6243c061857d01ee4a42028c051052110be359829e8007000c3ba442980062e92213c003175d036e00180da884b000ca6f44238006491a210c00313e5107e0018a0e883b000c56c4413800628721f9c00309990f96001894a87c7000c57c43df8006290a1edc00317890f4e0018b94879f000c5b843cd80062bea1dfc003178d0ee6001889a8767000c52c439780062b821c8c00315d10e2e001898686c3000c519434d8006240a1a5c00314510cfe0018bb0866b000c5d0432b80062912194c00313bd0c960018b6a863f000c5af431b8006280a189c00316810c3e0018b16861b000c58442ef80062af2175c00315350ba60018a9085bb000c59f42c98006299a163c00316690b0e0018b90857f000c5cb42af80062e1a151c00317990a7e41387e50e061aa486b86530f150a761a983e0852f002c00b83e30e210a562fa94a883031acc0c042918a3e44340ad42238942088c16b42778a4e461c641801284d31a5434b821e84cf298405b8b0484af0d9c966425580d24532127d24d1f990926001876d086d091628f8c9c8487086c010424180062f4210dd3cd0d66049414c81ff80062f4a0fdc003154d07e60018b2283df036410340fb802200c426d80fb0383000c0ad89cc81ab0044018942901aa509a0adc0110062136c07d80a5002200c40ad942706ce50a426d8d4909e6230a0adc0a500062f040ce86b3000620645b5410997aa04240ad89fb080642320adc40f2109043e7279053021e3b1a052d39900ad028622682a680af004401884db01f6004401880a100ae09fc30083a703f6136c05286530cbe056c2c59125055202bc06191f3038210ec43b41c180060044018818711660764013843b07f230e403b80892356090c55e8b352a1644dc0f7415b800626ec4e189cf0d6607e2052c01100620e9c0fd84db014a07fc09d814d038207240ad892103fa113410d886e83ff18041d390db03ee1f7c49040a5802200c4050860104fe0e9c0fd84db11660294061871103ee248409d81bf02b644942ce8d3b0c361864412415b800626ec4e183430481029626d8187004e4bf40ec83f307f1028600180a10ca6029439181ff06820d741228d2104261acc0ad42458006265a0ffc01100620284052858b284e0dcca1494a1074e136ca65893e82b70e3c9fd83b8814b004401884db014a03ee2928888814b004401880a1075e162c32f8601074e07ec26d80f90efe061c052835d0cda)) (q (ReplayFast.packedGroup 6 0x9de0b38276852f0e9c14b42cb84fe2dd2088c11110690a461a894fc83db0b2c2484159a63a07b20a6c14d02b107061d881c080a303fc028428781fe0a420adc0ff02b504de2528136815702ac143426984d216c2244d16f13f10f8e28f911900821f4211ec0170b59089e036823d2316089a1c5c3b307160f8a22ec391066a0d843a582ea88b30cd41ed885705d502661a3809888a313141b04427884e0c32223d1f304a51116264806c887b197448a44319f0a429424590b08857037406f8aae87c31494265418983120f842158b3709ae1474220817b0f9a24dc09d8bd7163910ae35e83e1125e4d5453143e1967a00c426e882e831305ec41b83e114ca06242158b1487c324bc53041898d7a19d49c2870321e600c4417843909ba02749b98b3d0d0e2c840c4862887430e842288031033e4a8c357803107c20374396854d12110f86ad281970062036c357817d2b4a0e841f0407980f201b21f0ced707920ea407c43d9886201b2089cc7300d9043e08781131bf10e8e12993310c4d0d8e2978a8a86a30b84a904349960a0cae1708b26865302340438026862f15dc16a41d386224cd20d1c1d3034503f62f3841b0156048a00ec01d002e03f2084c10900d90b1e2818449015a009a03fc07f06410aa62cd91b48547498492b82d0850b0614092414f875a459c26a88ef240e4c42088c19f0221044e089810d1d9104d622c821281db0d840c0832881330d0c1a54085851e376a039c171027101ae244806c80bb10f41f7400380ba31641ec80ed00d64d0c036814f0246000c04c828500e64c742ef8a0c80e703b40358003075a1b7487b406b800613bc1ec80ed18b24af46338085075a03b462c83d9000604d404c90f709fe13c40f283a5193a313c55d83850632111c039806b0252184c111ca0d00d902165f083190109000e1118c5902f20f649ad800306960d8419586b302c1088e1ec935b0485000e9ad8c5902f20f6400186b326b60f64154409987b24d6c111809901b60a8c154c1ff0dde0492151d35b07b231640bc80990446036c3598003866a0efc19e865b0e821dec00142998d660082136c3350dde0efa04cc3530131088e04c83d926b60d441214099a6b609b41d680ed21ee13c41ec8c5906be0a6464e8c4f15760c64039806b0252184c03682f709ca1232042c0ed075a02641a98b2b2382088c324808481333164032814f01310a66076826d18ce4af427792df17c109b61d6942704860d541424253888a01b20abc48d00d903ee055887c819f1aec2a682ee80db033c0368bb4819f033c5d1816b02ae03ec2bc8a9c82d74e6406d40cfa6ee033a0abc16b0dee43bc9cc825314424e6406786bd01d6055c4f54253990e094c06786bd02d6153458d4253819e03ac575415782ae27ac6808960849323643484157819e4e640ab91a1142905ae06786bf0df61cdc37b90ef02d62f2418b84dd272a2bac68089c482d74e6407d8a9d0c86094c06d40fb80da2ed4ad282a30d7e03ec2a68ab481f703ec151851f0d7e19d49b78bca81f70a8c1d08451171103be76e84cd1ea9033e35d854d058d01b60678aeb01de1acc40c80ef07620a8c12480fb153a0a44359806d071e1b9c50340fb81de1acc036851b181a2d82077c0cf0d6601b4124899f130203bc54e80f78a36131a077c2490546260407789b527fe200c4b040ef84921acc1c782a307620bc407d896119160b044e340cf8492271403680cf17de2d1407786b300da092415186b901a605ac76140ef80da0a8c29382490762147c1488a0717ea3214077859116a2322c3bb8b62819f1acc40387510df232f454e82490e9e1f84581892b054501b6359806c80fb0d7c717406d965e01f415183b1019e2a7402b80db071e092493b86e70e9e1f849b2803115d608bc15183b100ae092422e864721be113448792910e2e01b41a9826c80fb0a8c1d880cf153a015c06d807d05461ae41c7824924ee1b9c3a78adb0fc2562c9b284d70061033e03e8249165e2e8c2ef81eb07460d4c8b183e11066019c057948f221217bc154407d80fa033c1d882a304920a4454e86b3291209241518299090a00c43a88827179103c693291aa80fb1acc03e80db15d624a43a790ef1a02033a03ec6b3049201f41788249054603c41a48a9d0a3e03da1a4c51b06c6522451b40f1912e2a7428d836301b5033e12482a3071e1acc06780f112c22f8c6448929153a271c3a787e105822604323850a858324a43a787e10692217c35485310f6d03c606782f104921acc15180a5153a52244e3851d0dbe2604217807c819f092415189b5058212744c085350682264435c84e301e2033a29ac249054626d416093ff153a1acc8d981811bd61d3c05785ef0fc24b94285d37f135512761518249136a0b049ff8a9d0d660e3c17287d9220617bc31d849d13210b0612486b3071e2584160850b0dce2602285c535153a092435982a324ee0d1c3a888270a1514d612486b3071e0a8c323857513550b0612489b50d660a8c01886b91006260429a8a9d2b16313c25b82c1138d14d6124880909d90926151843901fe1ae459785df0d66401c124901889db0d1c359838f09d914ce26b89048a6305e43298155006114be3cb89b68a5b0fd42b6856b0a55057e0af8982816f2a8c05b8b668a5745ac00a801711fd068e0d280da808f) (q (ReplayFast.packedGroup 6 0x32f41404005875209fc1cf91e32b8a09ec00294d5224a0a9c179825880e7446c039832882d3417482a840520b5052e8f7809a821f084c40182ee821b0d7c7dd40f582f65152045c54f011503c604c8345066902ee6b880bb05d610dc18e82e881770a145f180208173133c0e380db064a07ec17380b9051a1bf2054ceff1db2122c77d4051806e014405480db00f238bc05d803701b601e40548b2701e20e3c53084450de103c607a8b36817700dc1af80f100a202ec46a80db020e147c03c8d3b048a502c360846d1c39041e8ea86850a9103c601b80ff01e103d601b80ff01ea03c607884eb06bd03d6028803701b601e4054807d09ba014405d88d5006e036c03c80a901fe193c07a810f1cc221e42468169006103d632782f109ba147422780bb01fe53c407a940b006103d601b80db00f20144246832b1d26391c2c682290e2645c43e087ad0c8a155431585c91d2a19c474740bb806e02ec06d807900a22c9c35c86b31c8503c6054803701b601e40288e2e817703fc21d40a9806e118c06d406f8912014e1a38489068a2c62028c0ff013600de0298037039e014407f91231a79014e0e78d3b006f03c40288053038e072c14381cf017601bc30986190c3a02a407a8103020e39dc71880371cf639f474192490b0e1ef43af86a307ce3a0422a86651cfd041e8a2930105aa384470282bb162103d60548dfd228a4c0416a842b1be902a60868107015201b421993011d5102a60868eab26023b42037c0bb00de0434054842f079502a6036840f1d9d01be05d80ff088e082c03780f90856052a037d14501fe0ecc998806f097203d405484e705a6186c12b834889cf3a7c2028e7287670e8c1d944b9a662481c2df84b90d463a742028e70897339bc2028e9a888f39dc2198e65080a39e2219c10d00da3b2a217c10d08123b321e5ced5021a3a3a1dcc4051c61052e70484051c1d03c607f80512246014c0e381cb050e073c05d80f116020ecc247814a81e3071c07f80512246014c0e58287039e02ec078860f07960ee42a243cb8c3203fc8919503187223cc21581f081e303fc02891230556540c61c83a308563b8a05dc0ff01e2448c05d40f1869245cc07f82ab01e2484a1dcd17906ce454205dc0ff11c24b0c03380bb076703fc58082d504ce30b20a5c14b09910e8e479827f09cd0bee2178b30839f071c0e5828700a203fc43681c703960a1c07f81cf007e325404b41f19df63bd42028efc839f073c0e381cb050e014407f8c9508560f2c0838e32839f071c0e5828700a603fc7018c95039e07c4036840f1dea45b477c41f19dee1024780916d1df5073e985922d0ac245a477d840f1df9072e9cb81c7a732009601086b301fe13ac0ad838900a601440e3802503e20eca012c05100a603fc275815b0712071c28d81cb05de0ee42ef835d068622bca238deb1fa6161431f802483971e1c68041c781fe13ac1cb82e903f222742ef835d05ca141a029d39900a5060e3a483a282c73ffc2048fde825b09cc13a926123e6088a044d261088d014e029808906ba529c26d84e124c20404719405389c603fc275815b096e136c270803100a60b7432181f880a703fc275805281e3535475d408989c6022407f81cf038e014407884db006103c607f84eb084a10cc7ab408989b602248b584e301fe13ac0ad81cf038e072c0288f171eb23f3426d84e1006204b47ee80f11ff60ed417583db02920cd2096d1011fee0bec0c1839681e313ac0e781cb09c219dc78b8fcd1fee0bec22d833e80a3058c271805102c604b407f84b9188a33a407844b980a2154404784b902c6177c94684c912620faa2a8c12d0a8b2c9c16f8b108973058c028818b0d72131a151c35d03890146151816300a204b407f84e306ba1ae436f8c1d09e62cdc5cc80310822082c46d91ba8547058c09684e30d720764410812d02c6138c35c8c1d03b20a8c9a1917f01fe00c425c82df16261acc208901089732ca42088fee8547136489c420b9c6e043475e40fb8a3a11049cf80fb0a19058e9cc84b9025b151409683ad284e0144105816301fe034c1338eb884171ae4271854b075a509c105827f054615440ac87fb0991154629384df0b02307485a84c90c3645cca7f4545825a0eb4a13820b011e138c35c85df06ba175c15840d7875a062c06b84db287e230c22485828a7f0fbc264412d81fe4bfc1d6816307b210ec7f6410180ee177c13a91f31fe210247ee409fa6be44ec1834059825a0164080809e8a7715841fc453589b620e2298d28d161e04a2241c48320d914be38190ef12da1d3c402450b9c5e3f440d48f568a07147c0089393006113f60cf809b00f237da0e4c6930d22072431343d3a6fe0f4a27ac17f091a06ea277c6b307b508ee30286070942169c11d44cd8a8e18542a241c98c5a16e20e2c1d1038a073c0e493bf099913564909392899313247f844cd8d72131c94680311046199c33889d109973fc404084c99fde10147ee44c7a726130e2798921269e40da25dcbb3131d12b629284ad0c6e13cc2a344a5808a0fac24ec51d2929124627a84fc880f2fbc0d543b39a020eca036c40700d91026204806c880b10140364403880601b2200c40100d91036206806c891b130c0364411897601b2207c41100d9102e207806c8727102c03642a3a2ce0a8a05cc3930171) (ReplayFast.packedGroup 6 0x17bc02a802b0be645cc21c80db24360074001913105aa23bc18b837101fa481cab8856d028a134ca72845d0d660a320a2c65116ca1a249f984b7093204ec2878125029a0f6c0dc8af2803b17bc02a83c5005617cc21c80db0246481c587957101fa15b400e884d01ca14a443d818f0fb6276426983710a1e4fcc09d814909de05140a6c3950885052621f84c50b3253020a2c6b3066900761d7801d0541043621c811f091e486c16282c281e309bc2d094b50d1500b690d84390d5e186c30e802d0122047c090808d251a123c06d829523920aac1f6826504ae44a408680f106f1043626982c5087d00b630e861b243610e41388d4104e645cc1ac810d023a481c587957104ae1ebc33c82310d5e529c34280db028a0e9ca728c5103ee00b44904145868207ec1c4814523f212040628458821b048c90d82d50d5e18746a0827304e208c41ac834122e610e406480c103f60e2408694a70d0a19b433c80db028a0d5c1ba8481018a11720a2c921034a05c40e9847a821b4d0c8b58243047a036c34281a4820f0a2c204806d020e01dc1ee810d028a486c111414580ee03fc139868520c24124a2990c6821b03fc86790632166514c90d904e820f185430990c921660fdc624921b1f22434419b904e814b4ffc05240efa55a085a073c30d0af60c3a071d0e30d51035e27283ef02ad00ce28c937f0fca43cc35394c10b0a1fb43ac86f9071a077c2bd930508ea0ef401984530d96105420b85f108e62e9a062c3bb0e9e1f841e9884b26fe104a061c3cd000615ec15f40bf86aa1da40f6819d254607fa059c151050a02cc12085170c861acc45740b389d602fc05983db08a2190c04c839506c2051417383030e721bd439987e10a2e110c2f786af02a2526c21b8009150a17e43568079088a066205fc4eb016605440ad81c703f6030c06a80c507b60b9ca4d8425017e035c01840c582a213ac0e3815b03f6031406ac34d066a1acc0e5939c8187054427580c309d605440ad838903f603141ed849324d6052432182e70d5e1beca4d87370682109418285df017e08940ee8030818b13ac0a8815b03f6071c63c86b3273a0f940e540c3880e0cd205fc41101cd02ce2758151016602fc1c886b3071502fe0fd80bf07b60cfc5f183df038e219a05fc285096607ea059c0b3066a0f6c321839502a2056c1b081450722026410282e7295902ce0a8815b01660e5c401834a816702cc5798c8b084102ce40180da814f0244096407d8122074200fc1512b4a260c49783a080274ddc0a84009ab4a004c0e880570a4e147c06a814d2232436c06280bf0b460022009c01f002613ac10e84270165007e009824502a6059400f8013048a054c1d2934501b656942a8810700fa113406180a7252203640718fbb1c5a069c07740e380a2038c7ab817f06a1029e32395a50d8201c4053805101c63b7c7d482b91315038e1a3898e814f15447168079041101f60838551002609140b283a5268a147c06d95a503c601f407180d10d363eec66d8e2d014e06cc46b41078026041c2a883a5268a0434071892b0d350436122831106120c540b28153189e0e949a285270186233c87385530646147c0f1892b0c3217cc111852b0ada0fd200fc339109a0f0c8ef801e80a70ee44d6401381b6004c029807901fe1544ad280511c59014ead2801300a2043406d401381b6004c029410d8a2a0432029d5a506be014c7dd42098a8a054203ecb0123ce3212009c9930ab6032421380130aaa0842009c55b019201f403b80c5084e02fc00985552521004e28f90db0026082400f44278006109a03ec55b01b61574064800300fa109e213854880fb569428f855900f9157606d95a502a2154403ec05300f9156e2ad89930aba156c2a880db2b4a014403c8e2c8abb56942ad815100a210ec1ec8fbe8ab7036cad280030ab6087428a8549084e04322adc5270a3e4d1488c8b2506ce03940098041278d156636c812104224a4434190da8aab047445245538a3e0ddc1b7801321b5038e28f852701c515462a8806511224b2c88c45518a4e4a44107806306ce4b5a059d5a501651526ad28212843b5694a7285d10d8604ec06d86250a2a07e416e8c0b04391516ad2805701b64eb44c783470c8e0ee44c543519256272a051c35101451506719806d1fb90f9e7e88e2f00da3f2a01ec03d07cd141e3578541122512e65dd847709131584169846d802a45a222ad00b1c76103c03690131fca16ac7f944479c62100471c44339e323c742058e12885f10cc21784030802398a219d0671cbe102483a442b9c5e10ac7e7442f9cb6102c834442b88063f2a20dc4031fc50f2e7c484031efd0ee61c786b319d90ece34387d2863b055c909831c86933a0c201908285d30ba484f432ba17a100c74c432988021024744431da15a39ec20790a685e71a244e8828f17750bae1758e911cda101474c42eb85d6423c207909285d7102403690c485d341fc2018e7e85a7158c20d416382c638d2164ce39077238da146cfeb202201b47214287a63a020409542819fda3fc42008fdc80370bbc359801b061d092627884f3049109ee213821284b3486c0354229a3de0b220e7c5df087618a204cc09901e20d82098c573026229da089c60301be4d243b5811283971d3c3a887e10df243cc35486ab0cae16bc2fd91030fb2)))) (q (q (ReplayFast.packedGroup 6 0x18ec1808225078209d4138866705c5014e39b80ff2b4a02cc018844109a614a41ca85210012177c0f283030c764dec23d816701fe10ec06d807907b20f045dd8c0100d615842368052817302ec142851b03d603fc26780d301723ad205dc0db050a15e437d86f3068a05040f581e501fe10ec05d83ab0d760e7c2a68b7b013601e41ec81171c2e06d40de803102e204c40bc84b7078e532205dc0db050a15e437c875105ce0d140a084fb03d602ec34c84850041045e03c848d0379044e70e8cbf0a15043603b850b034e117a075cd5f22d1027e207806d212d015e2738e9680a7465c1f682d308ed006625d896680270d248514011803226dc0088013137d004635980111306014c4b9838d05ca440c31d805312e6203c27680db02a2138c35c80231325014e00c89b7071e05449ff80db002222dc4c140198022260c0a8801901b6007c4df86b30d72140c4b98c791a22272417d86a8803f4e5c0a840198022260c00c86b3137e014c4e5817d126e007c4b940538022260c00c86b3137e0544497874b12e500661ca80111306054400c89bf19120b044e440198022260c0a886ef139624bc4b9829f29122722008c053136e006406d834505ce00444df95a512e605040a8851b0736077c293936313920c1c04f84430e661d1408282931341014e0a8801101d626fa00cc15100224e5c4df401180a600c408989b702a2149c359801101b612f43bb89c880231acc0298031022626dc0a88527002225cc1a182e70cb600640b081d703be1f943f3817904d61cfc107833b075a0ad44d64053822626dc1d881510a4e07941a1810d01b6509ca14818b09b24bfc029836706e60ddc93294a101f6015c4e481f312e5044e0a8811301b61acc36f84e30d7213cc28e8b99139200c4208865b219a4e048554053a5fe0a44029411382a2044c4b98c4f13921acca16835082270d1c3598be3071a203c230410d82a22f8c359887f12e61bbc4e4851f13961104268810d06ce07d49a2410d8a3e07848c38277297e446207bc04b025503d645d923c80bf017c0e440f189b2131a002c0f101ba0012070d36905aa0dac12f92ae800b038406d80f100f210b400280f5022d001607b811d01ae038406d80f100f2080400e80af000a081c38286f302f641141b183450e862b249e881bb0ca600c409d839d096e1104086815481ef038406d817b04061c0c37c811301c2036c07b93730af22dda07bc0d701c2036c07886bf003a03da089c11d01ae038406d80f10d7e007453f80f782263e3c01881890ca6135c07b411d81ae038406d80f100f24d9c8bf813b068203740bd9450800b0e7c06b86bf0402007495791250c1e0012086d20d0939041e179956081e3035c00e80f081ef0d6416c40f1a2fe0d644c940e1a72e035e21d801d81ae10e401086b30039035e21c80a6819f569406740a7a3de074200ec0a70872007419240a78872035c01080a7087215ec16140a78872035c00e831f0006029c0ce832500421b9c07b80db03f61e44092815d150607fa06bc439003a0c9408384390452035c001819d01c2411409240e18e9605aa06bc4390452007416181df26fe1f94192839901c25384086819c814f10e400e80a7064a0e64083822903be03c416180e126fe035c3f294e1021b459409240f18482000c078819c820f0e64ad2819d01c256c416140f1906e05aa063d37f0355029e21c80c701b6029c0e840c78872031c001801d063e035c373802081af10e40ce40c788720074060c2c3064a008416d83470771029e0538091017b136c016c5df2b5e4f8490d802c814f10e40e8835d0bbe029a056c21317c607e2039c27f11fa0b4200ec439003a0742016d17302ad007600e86150a9a00743098439005a02449f095af070e45cc90d815709b6090a016c01d0c2618543078073243616f4056802d044605648b982ab245a158c2cf828f0c121a24001824b021611c40cb82f906d24ec2016c01d0c26183c03980ad243600b400e8613053a183c2fc843904ea0aac3d28341023a032406380c107120deca24845c815b04843fb4073803a183cad086130c2a10e48b180bd01ae047c0908087011a49bc1d182c706fe0a5415583ed093e099407882830bd20ab40568369074e13242698523093601ca078c3c701e1035e05e9163003a184c307827304e208cc1a091730462035c0f180c9074e539462881f7052e1eac12b813109e247c4936891c81af10e430981fb04464cc4936812301d202bc0c0845c817b458c00e86130c2a183c21c927d017a10e40fd80db00422f8c09240bd8192539447a82950556139406b82651049007600e85df020e0484145811f01fe3ef47f88eb91fea3b8c15e80bd04563eb412d8f98820f10e408391ef0531041e2ef829d003a10e409680db020e055c8b98271021a07ec0a485ef0289052615587a5023a48b48a8856122b208f403881a4828b44bc0a08124821b05640648c17052a0fb2083c439003a47bc0a2812d01b6177c0a481070d0a18841c785ef077637ac3a881fb21e61a7c2878c50820f05142ef801d021a41940838e5c82931314269826c825b177c9f0835d22e6055c27084db025905162ef801d0682088c086c5db22e648b4989827481fb180c157402da2e6088a00ed21b021a5294086802d24360d642ef94a722c609c411982310c42) (ReplayFast.packedGroup 6 0x940a880530436136c016805e80d703242fb812a80bf0084001801a80a700840198003004a05441c3801a8013007404885df2b5e00249f0402d812200b2019c0210d66036c1c780030dce0672004c25909c20222001c05322ca017c004806b0005002601984e1001101ae8b28052800700cc227800900a60bc40128151003a193c03580850cd600bc00190031ffe15fc3e3400380d600940a8800300fe021c8a48ff0810f002404286851fa619ac017832f1f6101fe043800900d6021434280530066193c269802502a20074001840b00fe09cc946800900d60214342866b005e3f341978fac80ff45241408e3308e201fa043c00900d602143428423011902160128151003a18a480c90070816100472188e11fd501ae01986af181600940a8801d0c4e014c327800909a6000c1a9921f0d1500ce0048053004a0544035803303f60ce40f684e480d7014c9b9805f80121a1c34085df00be108c6058fda80bf00940a880090cde00bc2ef80530a72196c1894033806600940a880530a7200742988287050100ce01281510006014c9b9805f06c2104c1ef86b30065017e02f805326e601ac1a383da80d700940a8805326e6017c2118341001213940748003096e00740a18c0f0dee1bec3f086f3068e03f404286ad0d5e0664313926d0201017e004802502a20e6c0f5805326e612dc00e805f015e03b423a86f70fc201ac3788143026a01dc21983530856051c91f406b804a054400184ef07a5017e0128151001213940748053003a049c072805f06a608d47e78fd30fb618c420083670a263f2a02fc05326e6084c01281510736000c35980c48013014c02f91650011018602280f680bf017c1aa80528013017c0308c0b00be01840358085001207ec02f834107360eec0ef874f043213b406d4085804a0544001937f055d01ae02f8061001207ec1cd83410fda1d641dd821280c30d4c029405f80a600940a8801d00060184042823500be45240358087193645642b087ff0a7d017e0428061004a054402990e9003a09bc1398237045e024404c805f0d5e0084012815100060d1c209857b083d0266042802502a20184139809100a609bc11790e9003a02b419c809903f60c7c010802502a2146c001886b018a2fe431d8246815b00940a8805321d20804042806104de08bc11b801d00be1abc05683cf01860efa056c02502a2014c874808500c209bc117831f04e6024403b865b26ca04543f383610de613d2042c0850119026635781b0811b00940a8800903f60e6c02990e900060c3c1098c0b09d10216012815100a643a4030801d08460ccc042805f0d5e0c4c0128151001207ec1cd805321d2000c10993650cb61f94071896d04f5018601281510006014c87485df001209440fd81df073601842118333062602342088fc11f5e0c3c15d82b5064e47849a4408d804a054402990e900060c4c211808d013219a441540999f9209ec15b82dc811b1abc27782b702dd018604680611fa102360128151003a3f3a030c40d049e38ba029c053004a05442ef801d015a0184094812b04e61a3413a4061815a00940a8806101d2014c8f785df003a024404680991fa63f3c1c984011fa23f2c7e684d3278a4b6a056c02502a20184074805323de0074001834106ba02b420c8497024e02bc06080ec815b00940a8805300c202b404682650a52177c00e800301ca046c42687db06ea11241b3837301e60a9c5479346815b177c00e8129025602b40c19346815b04a4336868510f60424056884c80c30184012815100a6177c00e853105020fb4056c08d01ed0186012815100a6177c00e80030ac2158c030850123d501860298561004a05442ef801d00060184342888680c300940a880530ac615842ef801d000601842cd91ea80c3132412a810880a7014c030810501b6002405681fa80c310a40fc800903f600940a8939904861094066949b05b9014e01281510006014c10986b301cd014e9cc81f9004a054400481fb0a360e6c0ef8003061a0c3c18d8279293900960128061020a061405881c7050a014c03040b1804a02cc9cc80b080c300949cc80b305de018406d828503f6442c2bc40b3a3de0092058c06101b6061414281fb01fe12541864061804a5694030841d01fe03e49cc91ef01b602c406b88d52556206a058c0cf00490186ad8802580c2009410940618d660094028838f030a10941db80ff016207ec0e0800900c102c63a7838f03be08640e5406181b6043c012c02101721abc05d81fb004a036c1a78284804b02e435780bb03f6008428d8c0d03be06141c485df01fe02cc01284e106ba0ef46088ce30e9e1d442c2863b0fc21cf410c86f90d1e11d432980b50162035406386f9260a077c09e826b102e1e3c2f180610be21cec36440d58df211d405893050b0a077c15980d505ea09f41b240bb8042061407f81c101b6200c0ce828501fe00840c281c100a502e605c80bb030a014c14240bb8172036c0108803033902e62ef80ff016613841ae80230d22249431d864f02b607ec1c480b90bde146c35087dd0daa4c1409d81db011e4d3c1f684c8817303fc0e7405381b6014c3a788ed017207ecad2802080a71cf405c81fb2b4a026406d833d00a61d4c476802080a703fcad280b300621104269852905ce0e5429080090bbe1cdc029813b08fe)) (q (ReplayFast.packedGroup 6 0x87c250804c806b00d40908093014e019403480fd09e6021408f84c8806b04840e28093033e025c0208035007a3cec79c8f3d249a101479f403d890e00f47e584351fa100f61278fd2806b024c0e28097008207540218121090e067c01e9145095249340918125024e00d40e687130f0a402422b83f2806b10d401a8fae824f00d47d541259e3a3c6c2028f148247048c7958f2f080a3cb2091cf971f3e10d47ce403d80863e640208f17012604847ee858f1fde115c0e687150ebe00f204bc09300a6025a090c1230126014c09081c51f99048e0498053008a07148ae809300a604840df92c300ce3d641968fac82430114964411f8cd212c208ec00d002a025a08dc0930203008404340fb814e11a2078c101088206fc07d400381e2000a08bc5070005041e0838002822b0f540014113899a000a087c4c30005042e2638002821312b40014101a186000a07fc4d5000503f681b800281f7127400140f7894a000a079c0fb000503b6497800281d30f8c00140e78a66000a072c4910005038e27c800281b30f8400140d78a22000a06ac4670005033e3c08002819b28c4001403b8076000a065cc8500050326ac58002818f30b400140c59c96000a061cc2f000503066228002817f307400140bda68a000a05dd36f000502e69aa8002816b4d7400140b3a522000a058d119000502b61088002814f149400140a58a6e000a050c4d10005026626f800281271364001409189ae000a046c51d000502262938002810f152c00140858a8e000a041c543000501fe29e800280fb147c001407589c6000a038c07120ae102472a4071881e1014728406b8b6a486c90382d480c71374001405f8d7a000a029d3bf0005012602480531d16100474e40538812100c85f4049a12a39c420590888067000c27f84f70056151c28483830a0a141a015c003005600cc27184dd02e2036c1ce8c808057000c019802b06fa231c21c800309c6137445d8003247a135c25f930d00bd00ce001838109ee07f486d803327fe313c0a984d7263a12fc21c8053009206dca5c805fa2d6088a029c00327fe026c6728be7081233d2024c3530b1222b2019c00309ba000c27b90db0a860074281857d09ae45ac00184f703fa4c741bb90db0a860074281857d247a0f24111869706fa1414343822100de35fa016c00300021abcae4401b8006147c1d390db00064eb400d80a50f920d7c00193ad014a006c3e4806f00064eb400d83a7014a00b496b8053009209fc02f803324c2020c2db822280bf000c3238053275a029401690fb003600c4024926122b6120a016c003275a029406d8003275a029402f857d0f92006c024835f00ce01c426e802c80a7000c1d3851f21b6000c02493ad014a014c005807500e215f41b684d1206d014e00187cb0036012400b8449025e020c00185250b82170c25a401b874e006c02980030d72177c2c5865d02160fc2029c0030036012412587ef275a02941d386470a3e014c86d80030a4a455c03e40538006135c00dc00321be000c02480530c8e4eb4052819701b6093412587ef074e09fc226806300d600b413088e7003501ae126809304c601aa031c24b04fe01fc22582ed00c648f409c407f849a153c64b825d0216000c25083f10a86188a031c44b05da18e4a488677059a2a142ef867f2985014e001824d04961fbc9d680a5074e09fc28f81e30cc20a3c35c85df0ae61a5431a9261070a0b345428afd0bde025418e853703fa266c1344049800624ac0018647275a02940cb803100c6012402980db00fe000c9d680a50b2e036a03fc10d091a3892031c003275a02943e4835f0092014c031407d86da12ba031c3a704fe239c001892b0bbe23bc0ab40498006014c3e493ad014a0e9c28f80490a8607f486d80cb09ba47c40b9806306be19cc33f8687046609c4a4c82a507e1018e00184d70062036c6c894a500dd0126001827f00be00cc26e93ad014a15f426b8053074e23bc129866f0cf6177c024871b29320282019c3a70065014e00193ad014a026c00187ef00a64eb405283a70a3e025486d8003002e1fbc9d680a51215014e0018647275a0e9c28f81fd287a0b5403e8063192e09940294063800623cc306854a80a7000c03e83a70a3e07f406593ad014a014c04a80630bbe2cac035407d80064eb4052809a80d7000c35c82b080a7000c02993ad014a149402f804106da1c8202fc003074e4eca029c003275a02941d386470a3e3134959403380061374116402d821a044a012d0df0005008635c8002803745340ab4007800e4152004c5411fdd001e82d806d1ca5000e05380210d6600240018007004a054400e80330036081c06c949f0252049c212848f015e014c37b84750059014e1e88fec803700940a8803300a600240108033004a0544212801b005b02fc0fd401ba1de12ac297830c8013000c0128151003a00841c7803300fa0eec3a7812921de07ba001c00305de00940a880530065001e019802502a2001c00d8091000e002400dc00305dd001e01086b3004a054400e8021071e00cc001802d00be01ac0fd851b077a1d3c3a890ef0df2081ca9780d9015e001c00d405f804a0544010803300fe024402f407f8042002402fc30d0aae0c3a004c02502a20024019402d806600940a8802d04f6014e0488009817a0022016c0330042) (q (ReplayFast.packedGroup 6 0xe01a8021012602ec001803903b1000e0498003006a055c010818d00b9000e08d80370042024c02980a70bbe174c2ec86190c264e64024924d038a0474072800301b252f40c388690cca00f4045804316020c8402390508093029c01080cd01260124338817501b1012604983e702364e6430986190bb2174c2ef80370126014c0238d83043e0a240ec817703b5011e4a3898e808300842ef869107fa055c8b98274806f00d402080210126029c05a80bb006e008c2ef835d18da09241fe8156806f00dc01080bb014e02d401a8041031a024c023804900bb45a41fe856d0ac209241aa80e6809300d40538093004202d411340478126008405380b5019a05d411340418042000c04981d9004200e201fc6b3164d00e61aa80a7019a024c05a810901fe045432f80ea805f099c4c9402d82be031a013c013010d00560808013812200bc00a80130d0e1a14013802d00d2051a013c0130d0e009c017c01500261a143438063007200bc09e8e3308163fc2017c075005e036a01cc2a90c5100be00a80130d0a1a1c314801500261a1c0ac8063278a005404880610b2e3d6a016c16302aa111a013c281002b024403a8063014a01fc0158015251a45ac005852d03d2078c0f381271176009a00ac01d00261a1c0168015261a088a016c0130ce600bc00e867f00ea018c016809b04ca02047fb8f170c563e6401c8fdc805b00b403a8e330342036a016c01d00261a1c048807500c600b40ad8222805b024402d401784c62c3416a4013808e024403a80db0026017400b802d00fe0104946842f034e111c71a402d80260244946803f014a00b402e8017002601d406d809100c614b466e81a717c900fe010803f00ba005c048801300ea036c02393810b2e0524024402d805600b202ec3f70025010604880130fc64a2c03a80db23da018c03e88bb00ba20a200bc091002e555c009403f81f6004a00bc013008e024403180170242029403f802b194e14b200bc01301224a32009c0131eb2005c03a80db068e3f3200bd1ed01222efc03a817f01b5005603a809b00c648f407a8041002a005c033857d00de03a2009c0470026020c01f82230cf6186404b406fa2c6034201fc083003a024403a91af013600341eb81e5007e01bc8ca940f150901be015807f014a020c0488063026e045a01fc075003a1302009c01301220c64009807501b6011c031806f029a4bc401f83b301620e7479d406f8026011c8f6807500c60a047de868125e200fc7fd83b301620ed40888f16807f00fc2ef9210802701d406d8047002604ac09486c102a20512009c06f008e094c33781390d02004c30580f10d464002037c04704a61a04009867b05d21a6404c405d8bbe118a023c09100ea018c986805d00de036c040804680df0f5c1f5405d80ba029400e809100ea018c037815d23b501be03a805d003a02940b8930d00c64c740589417027a47cc8f6809102de01bc056800d0016319c63d40ad80ba020c048806307de3b14147868a80df43dc05980ad01960dc423e8c670abe2c04037905082e30114472416f80c647cc13a415d98ce083410783ad24c90176010806302ba0174025c04b009e02c20aec13d00c647cc8f6807502ba49041d985df00de3f320aec07500c605bc022804f02b905be010806300b9012621781210662012201cc45b007105ae4ca86431319059e08f8e3882cb03740e141618f1a272a071c4b700be021c07280e3000a123422281c3013e00c20aec0db2a3a0e742194145828a38d209bc62f026e1a2a0acc09102b2018c03a815b98ce0faa0acc3f70501048609083cb0812102c7be415582c6102c20d4153811a078c91d89430a1a012c8c9414d829a41aa0a8cfdd080638ca0a4c06902910536832840120dd052600e928b028f49fc31341459e3206b47e7409981323fca0a1c07f014a143409888fb0aca0fa204cccf701320f740a182eb028a0294041807f028e302404880b50a59051e2049012828b050c04c83290655050e22a80fb8122555a04cc09901f633dc7f281418286240207dcde71b4216542e6409999ee02647368c0902823a842cf8c6d07da003400589010b8e03ea0a0cc0919ee051480e84a70b7e4e040a091690016035a0a2c62b181233dc8b98e4911a6113c01c8e191202029c0a0413d812204f204ccfe5028a240404c84a3261a11ba0a2cfe5081e026448080a71bba33dc5ef81418972465a04cc40f01320514930904b26864e040a04145881e02646ee8cf70287029c469808d0882143424483ed001a002c2e34141a03a0cdc7c6413d80c620e204cc0db013214d2092c125242504ee740840f216104e68508e810806420209ac48d1f0504c604680a508ca045a097d21b07f209c2039d21b00e504b60d981af0352103c8378f4b18ae3e1204fc0a7011a110408b4071859201c4204840f1fc1015e02b809f219210248484117822e1434042802b86de00aa093c29b01b50496006940e8243388c70f84011c4d01c609082c880db01c482c906100da395a091c3d703450486804806d1fc5047e719840f1fdd042e80a900d081e38f2078c3d90021023e053808d0781013623c81da806b013401a808f01260fb41f5853b01e1013601a804d06ba024c010810b0d2212a426440fd9dc23b9c2028ee8812f3fcc7fd86991fed01362ef8034807b) (ReplayFast.packedGroup 6 0x21004e004c00e8001000a001c004800301b601e403b9165001604340208992801701e41a9898f0ffa13b44b340098002022400480070006036c002807900ee079400e8021016a039406a819b027e068c006800b0cfa31b47a684091e89003603c8445081e26542ef8f1c801700847a7816b0bbe1a241fe8f48800b0014003c0130002008406440058026001c002800b251a2404038400b800600740028031000e004c00080890016023401080848017036c24684cb1ced00160038013000a00040448021016a002c26580050026001c0b3800b8042000404480b50176000c00e800903ca007c005800d02822d94310819107fa533c8b4824905fe518c185809b002a014408588a712110036004800101120794001801d0166543436395710e2e499407984af0266068a005c00101124cc4a9e926c80130dbc01940078026000404480050c3a0214072808d2316002400680d90b66186400e8613000202242ec85df0016001a006c00126064c0405940078006026ca5e800701162c02004c0130006036c00e80312aae12342ef809b1ced001600e801100020eac02f83c906d6007406080c5013a000c0028613260646249fb871724ca4a6c0098008800b00041d5805f07920dbc1b59337003a041406080c5013a0794001800500fe0fdc006822301361c5c12f805b0156126a006c0010756017c1e4836f018203140f28143024a24e4310400581a602240f280db010a0394279808d01aa001400780b7088a082c72a40058e2e03dc0a784c88003000c06d801d0032000402f95b1000a0034009802300f2203400b809b161a222c070860f0f0600b200bc3a9002e09fc1cf807311ce055a00bc0d302be003e7008dff17b210146fe81411bf500360008005003256c400e86190c26003c008800301b601e403580170019003e43691e301a500363c1815f1bf900060098001004a0064006861300d60022006c01300e1002e05380130c2601ac2ec85d3297a00f2000c00103c6009400c8003003a012c06782f707da006c2b1800b001a11ac00780a7013e00a48c980bc80530dbc1b3801d00fa0b2c0f181130a1a24b416b400f804a000400e800301b6002c025929b006d003602580d7016206540d1400b819e007401580a5261a11940a94001804a00042f79213282e0154006800b281e04c2000c01d000645cc012801901b600a401a800f07d60fb404680630ac600dc05380d701721abc000807b02da32e4069802f103e13f44c4403780622404246811f2011003e01280130017013c005800f0006064c0d14035800618748c583fb2536018c05c81228053177c00c8025000645cc06d863304e204bc009811f201204b471c40178006007404d80190c26005a012c01900060074586809b091e004c2ef8025006a00e4014803b012a019401b403b8032000c00e8b0d0136004c2ef8025006a123c01c8029241a00de087803a80530064001801d161a123c01482b301b600c4246817d006e025444a804307ae3ac47b488731f1500de0328134806b000c00e809b0042004c4708081008a00dc1f68a850aca0a3c11d40298006036c00e8169008a00dc04a803100ca123461240258006007404d85df00260064586848f01b600a40128169006e00c4246905a8053000c00e809b0bbe00840098019161a123c44584c922e6238454282ab00590096001801d00420064586848f004a00a411c8ac08053007400882e115c9009603e8003013609fc00d83a706a608bc45688cd01dd0066001801d01f200a403e8025007e006401a897915660e9c02380ef001601a401085df0072238447383ed0c4217ac2b08608808f007401f8025006a2acc00c800301b6008c03c802903c603e45ee80130bbe383470784051c16050470440358032000c06d802300f200a400e80f9002603b48f78031013600d201fc023003a03e400180db007e011c071801323de026c8dd4047807e000c06d802300f2007407c814b1c0d00fe0128ae5007e00660128019004500fe011800301b601e421681190dda1d549ce4025804600a400180db00f201f421680dd1a021e7440990ef015e1d3c01282df05c21c4405e83a511da2d0a012c0050006036c03c842d01ba204c057879d004a028c5c040398026177c0f84029803a004400e800301b600a401c8079002638dc4458ebd02063f0201cc48d088a05840b28021017100a600e80f90006036c014802300f231546298e030282216c9468069249a003407e85c7018500de04080a1011d00d62468e0c8053007407c8ee2803f15b447b843c802b186403640038026007c9cc85df0006014400a8023803a0042001c003003e555c7de401f8006008400f80230d221a4c9c0804d02ad008e00f802106b60d74011803f00ad008e00f8003002a007401880211202008c014810707d500a6344917306ba0d54005804f22b600d4014840f215240cc7a490430afe08fc16740299c8a38540148e7e806b3d2c81a90af00530bf458e4023920245cc00e819f0cce11e42cf8c6d245a0fb405f802929aa0ffc0548727042a10c40118e771e923b4402c8f82804704ec207848b1c41007e15180210d26007c02293b4803f000c94684c88033037c5694003814e008405a8037014e0084066809300a6000c8c58c6d00461a4c344801f0682194c4c786b30031)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok33853 : (runProg 6 (evenMask 217) (s33853,get4 s33853 0) p33853).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H4_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1.H1 := by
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
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
  have Z14 := (m.upC 0 0 [4, 32] (by decide))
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
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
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
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z249 := (m.upC 5 0 [4, 7, 13] (by decide))
  have Z255 := (m.upC 5 0 [4, 13, 21] (by decide))
  have Z258 := (m.upC 5 0 [7, 1, 13] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z273 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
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
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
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
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z465 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z466 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z477 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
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
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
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
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z968 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z984 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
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
  have Z1057 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1076 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1082 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1083 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1088 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1096 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1098 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1099 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1105 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1107 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1108 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1111 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1116 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1119 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1128 := (m.upC 21 1 [20, 17, 53] (by decide))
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
  have Z1152 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1154 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1155 := (m.upC 22 0 [23, 18, 54] (by decide))
  have Z1158 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1160 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1161 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1164 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1170 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1172 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1174 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1192 := (m.upC 22 1 [18, 30, 54] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1197 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1203 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1204 := (m.upC 23 0 [22, 21, 7] (by decide))
  have Z1209 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1215 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1224 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1286 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1287 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1299 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1310 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1317 := (m.upC 25 0 [24, 9, 57] (by decide))
  have Z1321 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1322 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1323 := (m.upC 25 0 [27, 9, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1328 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1332 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1335 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1336 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1337 := (m.upC 25 1 [24, 27, 57] (by decide))
  have Z1341 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1344 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1347 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1348 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1349 := (m.upC 25 1 [27, 9, 57] (by decide))
  have Z1350 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1353 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1354 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1356 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1357 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1358 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1359 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1362 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1363 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1364 := (m.upC 26 0 [27, 24, 58] (by decide))
  have Z1368 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1369 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1370 := (m.upC 26 0 [27, 10, 58] (by decide))
  have Z1374 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1376 := (m.upC 26 0 [24, 10, 58] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1381 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1382 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1386 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1413 := (m.sepC 27 (by decide))
  have Z1414 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1416 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1419 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1425 := (m.upC 27 0 [25, 31, 11] (by decide))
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
  have Z1460 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1466 := (m.pinC 28 0 (by decide))
  have Z1467 := (m.pinC 28 1 (by decide))
  have Z1471 := (m.upC 28 0 [29, 12] (by decide))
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
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1531 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1593 := (m.upC 30 1 [28, 22, 14] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1617 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1624 := (m.upC 31 0 [27, 23, 63] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1639 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1669 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1679 := (m.upC 32 0 [40, 48, 0] (by decide))
  have Z1695 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1701 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1705 := (m.upC 32 1 [40, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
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
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1886 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1917 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1980 := (m.upC 38 0 [39, 36, 54] (by decide))
  have Z1981 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1987 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z1993 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1999 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2003 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2037 := (m.upC 39 0 [38, 35, 7] (by decide))
  have Z2039 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2048 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2076 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2139 := (m.upC 41 0 [40, 43, 57] (by decide))
  have Z2146 := (m.upC 41 0 [40, 57, 9] (by decide))
  have Z2150 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2152 := (m.upC 41 0 [43, 57, 9] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2158 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2170 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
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
  have Z2192 := (m.upC 42 0 [43, 40, 58] (by decide))
  have Z2199 := (m.upC 42 0 [43, 58, 10] (by decide))
  have Z2205 := (m.upC 42 0 [40, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2211 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2215 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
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
  have Z2299 := (m.upC 44 0 [45, 36] (by decide))
  have Z2301 := (m.upC 44 0 [45, 12] (by decide))
  have Z2306 := (m.upC 44 0 [40, 36] (by decide))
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
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2396 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2466 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2467 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2469 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2473 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2478 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50] (by decide))
  have Z2493 := (m.upC 48 0 [49, 32] (by decide))
  have Z2494 := (m.upC 48 0 [49, 16] (by decide))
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
  have Z2519 := (m.upC 48 1 [56, 16] (by decide))
  have Z2521 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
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
  have Z2579 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2586 := (m.upC 50 0 [48, 54, 58] (by decide))
  have Z2588 := (m.upC 50 0 [48, 54, 18] (by decide))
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
  have Z2650 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2652 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2653 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2654 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2659 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2661 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2663 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2665 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2667 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2669 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2672 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2688 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2713 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2719 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2720 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2764 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2773 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2785 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2801 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2802 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2804 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2805 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2807 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2817 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2820 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2839 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2840 := (m.sepC 55 (by decide))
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
  have Z2887 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2888 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2889 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2890 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2891 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2892 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2895 := (m.upC 56 0 [57, 58, 48] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2927 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2933 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2939 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2952 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2964 := (m.upC 57 0 [61, 49, 25] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2975 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2986 := (m.upC 57 1 [59, 49, 41] (by decide))
  have Z2987 := (m.upC 57 1 [59, 49, 25] (by decide))
  have Z2988 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z2997 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3012 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3017 := (m.upC 58 0 [62, 50, 26] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3028 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3033 := (m.upC 58 1 [59, 50, 42] (by decide))
  have Z3051 := (m.lowC 58 1 [56, 62, 50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3079 := (m.upC 59 1 [58, 57, 63] (by decide))
  have Z3080 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3082 := (m.upC 59 1 [58, 57, 27] (by decide))
  have Z3083 := (m.upC 59 1 [58, 63, 51] (by decide))
  have Z3084 := (m.upC 59 1 [58, 63, 43] (by decide))
  have Z3085 := (m.upC 59 1 [58, 63, 27] (by decide))
  have Z3086 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3087 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3088 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3089 := (m.upC 59 1 [57, 63, 51] (by decide))
  have Z3090 := (m.upC 59 1 [57, 63, 43] (by decide))
  have Z3091 := (m.upC 59 1 [57, 63, 27] (by decide))
  have Z3092 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3093 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3094 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3095 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3096 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3097 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3098 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3151 := (m.upC 60 1 [52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3169 := (m.upC 61 0 [63, 57, 53] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3216 := (m.upC 62 0 [63, 58, 54] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3267 := (m.upC 63 0 [62, 61, 47] (by decide))
  have Z3268 := (m.upC 63 0 [62, 61, 31] (by decide))
  have Z3274 := (m.upC 63 0 [62, 47, 31] (by decide))
  have Z3280 := (m.upC 63 0 [61, 47, 31] (by decide))
  have Z3307 := (m.upC 63 1 [59, 55, 47] (by decide))
  have Z3308 := (m.upC 63 1 [59, 55, 31] (by decide))
  have Z3309 := (m.upC 63 1 [59, 47, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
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
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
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
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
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
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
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
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3771 := (m.bitC 48 3 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3814 := (m.bitC 53 3 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3843 := (m.bitC 57 1 (by decide))
  have Z3845 := (m.bitC 57 2 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3974 := (m.poolC true [7, 11] [16] 1 0 (by decide))
  have Z3975 := (m.poolC true [7, 11] [32] 0 0 (by decide))
  have Z3976 := (m.poolC true [7, 11] [32] 0 1 (by decide))
  have Z3978 := (m.poolC true [7, 13] [16] 1 0 (by decide))
  have Z3979 := (m.poolC true [7, 13] [32] 0 0 (by decide))
  have Z3982 := (m.poolC true [7, 14] [16] 1 0 (by decide))
  have Z3983 := (m.poolC true [7, 14] [32] 0 0 (by decide))
  have Z3985 := (m.poolC true [7, 19] [16] 0 0 (by decide))
  have Z3997 := (m.poolC true [7, 25] [16] 0 0 (by decide))
  have Z3998 := (m.poolC true [7, 25] [16] 1 0 (by decide))
  have Z3999 := (m.poolC true [7, 25] [32] 0 0 (by decide))
  have Z4006 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4008 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4009 := (m.poolC true [7, 35] [16] 0 0 (by decide))
  have Z4010 := (m.poolC true [7, 35] [16] 1 0 (by decide))
  have Z4011 := (m.poolC true [7, 35] [32] 0 0 (by decide))
  have Z4013 := (m.poolC true [7, 37] [16] 0 0 (by decide))
  have Z4014 := (m.poolC true [7, 37] [16] 1 0 (by decide))
  have Z4015 := (m.poolC true [7, 37] [32] 0 0 (by decide))
  have Z4016 := (m.poolC true [7, 37] [32] 0 1 (by decide))
  have Z4022 := (m.poolC true [7, 41] [16] 1 0 (by decide))
  have Z4026 := (m.poolC true [7, 42] [16] 1 0 (by decide))
  have Z4027 := (m.poolC true [7, 42] [32] 0 0 (by decide))
  have Z4030 := (m.poolC true [7, 47] [16] 1 0 (by decide))
  have Z4050 := (m.poolC true [11, 13] [16] 1 0 (by decide))
  have Z4051 := (m.poolC true [11, 13] [32] 0 0 (by decide))
  have Z4054 := (m.poolC true [11, 14] [16] 1 0 (by decide))
  have Z4055 := (m.poolC true [11, 14] [32] 0 0 (by decide))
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
  have Z4083 := (m.poolC true [11, 35] [32] 0 0 (by decide))
  have Z4084 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4086 := (m.poolC true [11, 37] [16] 1 0 (by decide))
  have Z4087 := (m.poolC true [11, 37] [32] 0 0 (by decide))
  have Z4088 := (m.poolC true [11, 37] [32] 0 1 (by decide))
  have Z4094 := (m.poolC true [11, 41] [16] 1 0 (by decide))
  have Z4095 := (m.poolC true [11, 41] [32] 0 0 (by decide))
  have Z4098 := (m.poolC true [11, 42] [16] 1 0 (by decide))
  have Z4099 := (m.poolC true [11, 42] [32] 0 0 (by decide))
  have Z4102 := (m.poolC true [11, 47] [16] 1 0 (by decide))
  have Z4103 := (m.poolC true [11, 47] [32] 0 0 (by decide))
  have Z4123 := (m.poolC true [13, 14] [32] 0 0 (by decide))
  have Z4126 := (m.poolC true [13, 19] [16] 1 0 (by decide))
  have Z4135 := (m.poolC true [13, 22] [32] 0 0 (by decide))
  have Z4138 := (m.poolC true [13, 25] [16] 1 0 (by decide))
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
  have Z4167 := (m.poolC true [13, 42] [32] 0 0 (by decide))
  have Z4168 := (m.poolC true [13, 42] [32] 0 1 (by decide))
  have Z4170 := (m.poolC true [13, 47] [16] 1 0 (by decide))
  have Z4171 := (m.poolC true [13, 47] [32] 0 0 (by decide))
  have Z4172 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4190 := (m.poolC true [14, 19] [16] 1 0 (by decide))
  have Z4191 := (m.poolC true [14, 19] [32] 0 0 (by decide))
  have Z4194 := (m.poolC true [14, 21] [16] 1 0 (by decide))
  have Z4195 := (m.poolC true [14, 21] [32] 0 0 (by decide))
  have Z4198 := (m.poolC true [14, 22] [16] 1 0 (by decide))
  have Z4202 := (m.poolC true [14, 25] [16] 1 0 (by decide))
  have Z4203 := (m.poolC true [14, 25] [32] 0 0 (by decide))
  have Z4210 := (m.poolC true [14, 31] [16] 1 0 (by decide))
  have Z4211 := (m.poolC true [14, 31] [32] 0 0 (by decide))
  have Z4215 := (m.poolC true [14, 35] [32] 0 0 (by decide))
  have Z4216 := (m.poolC true [14, 35] [32] 0 1 (by decide))
  have Z4218 := (m.poolC true [14, 37] [16] 1 0 (by decide))
  have Z4219 := (m.poolC true [14, 37] [32] 0 0 (by decide))
  have Z4220 := (m.poolC true [14, 37] [32] 0 1 (by decide))
  have Z4227 := (m.poolC true [14, 41] [32] 0 0 (by decide))
  have Z4231 := (m.poolC true [14, 42] [32] 0 0 (by decide))
  have Z4233 := (m.poolC true [14, 47] [16] 0 0 (by decide))
  have Z4234 := (m.poolC true [14, 47] [16] 1 0 (by decide))
  have Z4235 := (m.poolC true [14, 47] [32] 0 0 (by decide))
  have Z4236 := (m.poolC true [14, 47] [32] 0 1 (by decide))
  have Z4254 := (m.poolC true [19, 21] [16] 1 0 (by decide))
  have Z4258 := (m.poolC true [19, 22] [16] 1 0 (by decide))
  have Z4259 := (m.poolC true [19, 22] [32] 0 0 (by decide))
  have Z4262 := (m.poolC true [19, 25] [16] 1 0 (by decide))
  have Z4270 := (m.poolC true [19, 31] [16] 1 0 (by decide))
  have Z4272 := (m.poolC true [19, 31] [32] 0 1 (by decide))
  have Z4274 := (m.poolC true [19, 35] [16] 1 0 (by decide))
  have Z4278 := (m.poolC true [19, 37] [16] 1 0 (by decide))
  have Z4286 := (m.poolC true [19, 41] [16] 1 0 (by decide))
  have Z4288 := (m.poolC true [19, 41] [32] 0 1 (by decide))
  have Z4294 := (m.poolC true [19, 47] [16] 1 0 (by decide))
  have Z4296 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4313 := (m.poolC true [21, 22] [16] 0 0 (by decide))
  have Z4314 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4315 := (m.poolC true [21, 22] [32] 0 0 (by decide))
  have Z4318 := (m.poolC true [21, 25] [16] 1 0 (by decide))
  have Z4326 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4328 := (m.poolC true [21, 31] [32] 0 1 (by decide))
  have Z4330 := (m.poolC true [21, 35] [16] 1 0 (by decide))
  have Z4334 := (m.poolC true [21, 37] [16] 1 0 (by decide))
  have Z4335 := (m.poolC true [21, 37] [32] 0 0 (by decide))
  have Z4336 := (m.poolC true [21, 37] [32] 0 1 (by decide))
  have Z4345 := (m.poolC true [21, 42] [16] 0 0 (by decide))
  have Z4349 := (m.poolC true [21, 47] [16] 0 0 (by decide))
  have Z4350 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4351 := (m.poolC true [21, 47] [32] 0 0 (by decide))
  have Z4352 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4370 := (m.poolC true [22, 25] [16] 1 0 (by decide))
  have Z4379 := (m.poolC true [22, 31] [32] 0 0 (by decide))
  have Z4381 := (m.poolC true [22, 35] [16] 0 0 (by decide))
  have Z4384 := (m.poolC true [22, 35] [32] 0 1 (by decide))
  have Z4385 := (m.poolC true [22, 37] [16] 0 0 (by decide))
  have Z4386 := (m.poolC true [22, 37] [16] 1 0 (by decide))
  have Z4387 := (m.poolC true [22, 37] [32] 0 0 (by decide))
  have Z4388 := (m.poolC true [22, 37] [32] 0 1 (by decide))
  have Z4395 := (m.poolC true [22, 41] [32] 0 0 (by decide))
  have Z4402 := (m.poolC true [22, 47] [16] 1 0 (by decide))
  have Z4426 := (m.poolC true [25, 31] [16] 1 0 (by decide))
  have Z4427 := (m.poolC true [25, 31] [32] 0 0 (by decide))
  have Z4428 := (m.poolC true [25, 31] [32] 0 1 (by decide))
  have Z4430 := (m.poolC true [25, 35] [16] 1 0 (by decide))
  have Z4431 := (m.poolC true [25, 35] [32] 0 0 (by decide))
  have Z4434 := (m.poolC true [25, 37] [16] 1 0 (by decide))
  have Z4435 := (m.poolC true [25, 37] [32] 0 0 (by decide))
  have Z4442 := (m.poolC true [25, 41] [16] 1 0 (by decide))
  have Z4443 := (m.poolC true [25, 41] [32] 0 0 (by decide))
  have Z4446 := (m.poolC true [25, 42] [16] 1 0 (by decide))
  have Z4448 := (m.poolC true [25, 42] [32] 0 1 (by decide))
  have Z4449 := (m.poolC true [25, 47] [16] 0 0 (by decide))
  have Z4450 := (m.poolC true [25, 47] [16] 1 0 (by decide))
  have Z4451 := (m.poolC true [25, 47] [32] 0 0 (by decide))
  have Z4515 := (m.poolC true [31, 35] [32] 0 0 (by decide))
  have Z4516 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4518 := (m.poolC true [31, 37] [16] 1 0 (by decide))
  have Z4519 := (m.poolC true [31, 37] [32] 0 0 (by decide))
  have Z4520 := (m.poolC true [31, 37] [32] 0 1 (by decide))
  have Z4526 := (m.poolC true [31, 41] [16] 1 0 (by decide))
  have Z4527 := (m.poolC true [31, 41] [32] 0 0 (by decide))
  have Z4528 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4530 := (m.poolC true [31, 42] [16] 1 0 (by decide))
  have Z4531 := (m.poolC true [31, 42] [32] 0 0 (by decide))
  have Z4532 := (m.poolC true [31, 42] [32] 0 1 (by decide))
  have Z4534 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4535 := (m.poolC true [31, 47] [32] 0 0 (by decide))
  have Z4536 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4554 := (m.poolC true [35, 37] [16] 1 0 (by decide))
  have Z4555 := (m.poolC true [35, 37] [32] 0 0 (by decide))
  have Z4556 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4562 := (m.poolC true [35, 41] [16] 1 0 (by decide))
  have Z4563 := (m.poolC true [35, 41] [32] 0 0 (by decide))
  have Z4564 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4567 := (m.poolC true [35, 42] [32] 0 0 (by decide))
  have Z4568 := (m.poolC true [35, 42] [32] 0 1 (by decide))
  have Z4593 := (m.poolC true [37, 41] [16] 0 0 (by decide))
  have Z4594 := (m.poolC true [37, 41] [16] 1 0 (by decide))
  have Z4595 := (m.poolC true [37, 41] [32] 0 0 (by decide))
  have Z4596 := (m.poolC true [37, 41] [32] 0 1 (by decide))
  have Z4597 := (m.poolC true [37, 42] [16] 0 0 (by decide))
  have Z4599 := (m.poolC true [37, 42] [32] 0 0 (by decide))
  have Z4602 := (m.poolC true [37, 47] [16] 1 0 (by decide))
  have Z4603 := (m.poolC true [37, 47] [32] 0 0 (by decide))
  have Z4604 := (m.poolC true [37, 47] [32] 0 1 (by decide))
  have Z4651 := (m.poolC true [41, 42] [32] 0 0 (by decide))
  have Z4652 := (m.poolC true [41, 42] [32] 0 1 (by decide))
  have Z4653 := (m.poolC true [41, 47] [16] 0 0 (by decide))
  have Z4655 := (m.poolC true [41, 47] [32] 0 0 (by decide))
  have Z4656 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4676 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [7, 11, 14] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [7, 11, 19] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [7, 11, 22] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [7, 11, 25] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [7, 11, 35] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [7, 11, 37] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [7, 11, 41] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [7, 13, 37] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 14, 19] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 14, 21] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [7, 14, 22] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [7, 14, 25] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 31] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 14, 35] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 14, 37] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 14, 41] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 14, 47] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [7, 19, 21] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [7, 19, 22] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [7, 19, 25] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [7, 19, 37] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [7, 19, 41] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 21, 37] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 21, 41] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [7, 22, 25] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [7, 22, 37] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [7, 22, 41] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [7, 22, 47] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [7, 25, 35] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [7, 25, 37] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 25, 41] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [7, 25, 47] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [7, 31, 37] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 35, 41] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [7, 37, 41] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [7, 37, 42] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [7, 37, 47] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [7, 41, 47] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 14] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [11, 13, 22] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [11, 14, 19] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [11, 14, 21] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [11, 14, 22] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 14, 25] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 14, 31] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [11, 14, 35] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [11, 14, 37] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [11, 14, 41] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [11, 14, 42] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 14, 47] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [11, 19, 37] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [11, 19, 42] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [11, 21, 22] [] 0 0 (by decide))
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
  have Z4984 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [11, 37, 42] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [13, 14, 19] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [13, 14, 22] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 14, 25] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 14, 31] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [13, 14, 35] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 14, 37] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 14, 41] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 14, 42] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [13, 19, 22] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [13, 19, 42] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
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
  have Z5158 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [14, 19, 22] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [14, 19, 25] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [14, 19, 31] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [14, 19, 35] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [14, 19, 37] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [14, 19, 41] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [14, 19, 42] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 47] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [14, 21, 22] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 31] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [14, 21, 35] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [14, 21, 41] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [14, 21, 42] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [14, 22, 25] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [14, 22, 31] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [14, 22, 35] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [14, 22, 37] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [14, 22, 41] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [14, 22, 42] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 47] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [14, 25, 35] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [14, 25, 37] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [14, 25, 41] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 47] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [14, 31, 35] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [14, 31, 37] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [14, 31, 41] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [14, 35, 37] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [14, 35, 41] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [14, 35, 42] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [14, 35, 47] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [14, 37, 41] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [14, 37, 42] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [14, 37, 47] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [14, 41, 47] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 42, 47] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [19, 21, 22] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [19, 21, 42] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [19, 22, 25] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [19, 22, 31] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [19, 22, 37] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [19, 22, 41] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [19, 22, 42] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [19, 25, 37] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [19, 25, 42] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [19, 31, 42] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [19, 37, 42] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [21, 22, 25] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [21, 22, 35] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [21, 22, 41] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [21, 22, 42] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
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
  have Z5545 := (m.poolC true [22, 35, 42] [] 0 0 (by decide))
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
  have Z5618 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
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
  have Z5755 := (m.poolC true [35, 37, 42] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [12] 1 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [60] 0 1 (by decide))
  have Z5958 := (m.poolC false [3, 6] [12] 1 0 (by decide))
  have Z5960 := (m.poolC false [3, 6] [60] 0 1 (by decide))
  have Z5962 := (m.poolC false [3, 9] [12] 1 0 (by decide))
  have Z5966 := (m.poolC false [3, 10] [12] 1 0 (by decide))
  have Z5968 := (m.poolC false [3, 10] [60] 0 1 (by decide))
  have Z5970 := (m.poolC false [3, 15] [12] 1 0 (by decide))
  have Z5972 := (m.poolC false [3, 15] [60] 0 1 (by decide))
  have Z5974 := (m.poolC false [3, 17] [12] 1 0 (by decide))
  have Z5976 := (m.poolC false [3, 17] [60] 0 1 (by decide))
  have Z5978 := (m.poolC false [3, 18] [12] 1 0 (by decide))
  have Z5980 := (m.poolC false [3, 18] [60] 0 1 (by decide))
  have Z5984 := (m.poolC false [3, 23] [60] 0 1 (by decide))
  have Z5986 := (m.poolC false [3, 27] [12] 1 0 (by decide))
  have Z5988 := (m.poolC false [3, 27] [60] 0 1 (by decide))
  have Z5990 := (m.poolC false [3, 33] [12] 1 0 (by decide))
  have Z5992 := (m.poolC false [3, 33] [60] 0 1 (by decide))
  have Z5994 := (m.poolC false [3, 34] [12] 1 0 (by decide))
  have Z5996 := (m.poolC false [3, 34] [60] 0 1 (by decide))
  have Z5998 := (m.poolC false [3, 39] [12] 1 0 (by decide))
  have Z6000 := (m.poolC false [3, 39] [60] 0 1 (by decide))
  have Z6002 := (m.poolC false [3, 43] [12] 1 0 (by decide))
  have Z6004 := (m.poolC false [3, 43] [60] 0 1 (by decide))
  have Z6008 := (m.poolC false [3, 51] [60] 0 1 (by decide))
  have Z6012 := (m.poolC false [3, 53] [60] 0 1 (by decide))
  have Z6014 := (m.poolC false [3, 54] [12] 1 0 (by decide))
  have Z6016 := (m.poolC false [3, 54] [60] 0 1 (by decide))
  have Z6018 := (m.poolC false [3, 57] [12] 1 0 (by decide))
  have Z6020 := (m.poolC false [3, 57] [60] 0 1 (by decide))
  have Z6022 := (m.poolC false [3, 58] [12] 1 0 (by decide))
  have Z6024 := (m.poolC false [3, 58] [60] 0 1 (by decide))
  have Z6030 := (m.poolC false [5, 6] [12] 1 0 (by decide))
  have Z6034 := (m.poolC false [5, 9] [12] 1 0 (by decide))
  have Z6038 := (m.poolC false [5, 10] [12] 1 0 (by decide))
  have Z6042 := (m.poolC false [5, 15] [12] 1 0 (by decide))
  have Z6046 := (m.poolC false [5, 17] [12] 1 0 (by decide))
  have Z6048 := (m.poolC false [5, 17] [60] 0 1 (by decide))
  have Z6050 := (m.poolC false [5, 18] [12] 1 0 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6054 := (m.poolC false [5, 23] [12] 1 0 (by decide))
  have Z6056 := (m.poolC false [5, 23] [60] 0 1 (by decide))
  have Z6058 := (m.poolC false [5, 27] [12] 1 0 (by decide))
  have Z6062 := (m.poolC false [5, 33] [12] 1 0 (by decide))
  have Z6064 := (m.poolC false [5, 33] [60] 0 1 (by decide))
  have Z6066 := (m.poolC false [5, 34] [12] 1 0 (by decide))
  have Z6068 := (m.poolC false [5, 34] [60] 0 1 (by decide))
  have Z6070 := (m.poolC false [5, 39] [12] 1 0 (by decide))
  have Z6072 := (m.poolC false [5, 39] [60] 0 1 (by decide))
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
  have Z6096 := (m.poolC false [5, 58] [60] 0 1 (by decide))
  have Z6102 := (m.poolC false [6, 9] [12] 1 0 (by decide))
  have Z6106 := (m.poolC false [6, 10] [12] 1 0 (by decide))
  have Z6110 := (m.poolC false [6, 15] [12] 1 0 (by decide))
  have Z6112 := (m.poolC false [6, 15] [60] 0 1 (by decide))
  have Z6114 := (m.poolC false [6, 17] [12] 1 0 (by decide))
  have Z6116 := (m.poolC false [6, 17] [60] 0 1 (by decide))
  have Z6118 := (m.poolC false [6, 18] [12] 1 0 (by decide))
  have Z6122 := (m.poolC false [6, 23] [12] 1 0 (by decide))
  have Z6130 := (m.poolC false [6, 33] [12] 1 0 (by decide))
  have Z6134 := (m.poolC false [6, 34] [12] 1 0 (by decide))
  have Z6136 := (m.poolC false [6, 34] [60] 0 1 (by decide))
  have Z6138 := (m.poolC false [6, 39] [12] 1 0 (by decide))
  have Z6140 := (m.poolC false [6, 39] [60] 0 1 (by decide))
  have Z6142 := (m.poolC false [6, 43] [12] 1 0 (by decide))
  have Z6144 := (m.poolC false [6, 43] [60] 0 1 (by decide))
  have Z6146 := (m.poolC false [6, 51] [12] 1 0 (by decide))
  have Z6148 := (m.poolC false [6, 51] [60] 0 1 (by decide))
  have Z6154 := (m.poolC false [6, 54] [12] 1 0 (by decide))
  have Z6156 := (m.poolC false [6, 54] [60] 0 1 (by decide))
  have Z6158 := (m.poolC false [6, 57] [12] 1 0 (by decide))
  have Z6162 := (m.poolC false [6, 58] [12] 1 0 (by decide))
  have Z6170 := (m.poolC false [9, 10] [12] 1 0 (by decide))
  have Z6172 := (m.poolC false [9, 10] [60] 0 1 (by decide))
  have Z6173 := (m.poolC false [9, 15] [12] 0 0 (by decide))
  have Z6174 := (m.poolC false [9, 15] [12] 1 0 (by decide))
  have Z6176 := (m.poolC false [9, 15] [60] 0 1 (by decide))
  have Z6178 := (m.poolC false [9, 17] [12] 1 0 (by decide))
  have Z6180 := (m.poolC false [9, 17] [60] 0 1 (by decide))
  have Z6182 := (m.poolC false [9, 18] [12] 1 0 (by decide))
  have Z6184 := (m.poolC false [9, 18] [60] 0 1 (by decide))
  have Z6190 := (m.poolC false [9, 27] [12] 1 0 (by decide))
  have Z6192 := (m.poolC false [9, 27] [60] 0 1 (by decide))
  have Z6194 := (m.poolC false [9, 33] [12] 1 0 (by decide))
  have Z6198 := (m.poolC false [9, 34] [12] 1 0 (by decide))
  have Z6200 := (m.poolC false [9, 34] [60] 0 1 (by decide))
  have Z6202 := (m.poolC false [9, 39] [12] 1 0 (by decide))
  have Z6206 := (m.poolC false [9, 43] [12] 1 0 (by decide))
  have Z6208 := (m.poolC false [9, 43] [60] 0 1 (by decide))
  have Z6210 := (m.poolC false [9, 51] [12] 1 0 (by decide))
  have Z6218 := (m.poolC false [9, 54] [12] 1 0 (by decide))
  have Z6220 := (m.poolC false [9, 54] [60] 0 1 (by decide))
  have Z6224 := (m.poolC false [9, 57] [60] 0 1 (by decide))
  have Z6228 := (m.poolC false [9, 58] [60] 0 1 (by decide))
  have Z6233 := (m.poolC false [10, 15] [12] 0 0 (by decide))
  have Z6234 := (m.poolC false [10, 15] [12] 1 0 (by decide))
  have Z6236 := (m.poolC false [10, 15] [60] 0 1 (by decide))
  have Z6238 := (m.poolC false [10, 17] [12] 1 0 (by decide))
  have Z6240 := (m.poolC false [10, 17] [60] 0 1 (by decide))
  have Z6242 := (m.poolC false [10, 18] [12] 1 0 (by decide))
  have Z6244 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6246 := (m.poolC false [10, 23] [12] 1 0 (by decide))
  have Z6250 := (m.poolC false [10, 27] [12] 1 0 (by decide))
  have Z6254 := (m.poolC false [10, 33] [12] 1 0 (by decide))
  have Z6258 := (m.poolC false [10, 34] [12] 1 0 (by decide))
  have Z6260 := (m.poolC false [10, 34] [60] 0 1 (by decide))
  have Z6262 := (m.poolC false [10, 39] [12] 1 0 (by decide))
  have Z6264 := (m.poolC false [10, 39] [60] 0 1 (by decide))
  have Z6266 := (m.poolC false [10, 43] [12] 1 0 (by decide))
  have Z6270 := (m.poolC false [10, 51] [12] 1 0 (by decide))
  have Z6276 := (m.poolC false [10, 53] [60] 0 1 (by decide))
  have Z6280 := (m.poolC false [10, 54] [60] 0 1 (by decide))
  have Z6282 := (m.poolC false [10, 57] [12] 1 0 (by decide))
  have Z6288 := (m.poolC false [10, 58] [60] 0 1 (by decide))
  have Z6293 := (m.poolC false [15, 17] [12] 0 0 (by decide))
  have Z6294 := (m.poolC false [15, 17] [12] 1 0 (by decide))
  have Z6296 := (m.poolC false [15, 17] [60] 0 1 (by decide))
  have Z6298 := (m.poolC false [15, 18] [12] 1 0 (by decide))
  have Z6300 := (m.poolC false [15, 18] [60] 0 1 (by decide))
  have Z6301 := (m.poolC false [15, 23] [12] 0 0 (by decide))
  have Z6302 := (m.poolC false [15, 23] [12] 1 0 (by decide))
  have Z6304 := (m.poolC false [15, 23] [60] 0 1 (by decide))
  have Z6306 := (m.poolC false [15, 27] [12] 1 0 (by decide))
  have Z6308 := (m.poolC false [15, 27] [60] 0 1 (by decide))
  have Z6309 := (m.poolC false [15, 33] [12] 0 0 (by decide))
  have Z6310 := (m.poolC false [15, 33] [12] 1 0 (by decide))
  have Z6312 := (m.poolC false [15, 33] [60] 0 1 (by decide))
  have Z6313 := (m.poolC false [15, 34] [12] 0 0 (by decide))
  have Z6314 := (m.poolC false [15, 34] [12] 1 0 (by decide))
  have Z6316 := (m.poolC false [15, 34] [60] 0 1 (by decide))
  have Z6318 := (m.poolC false [15, 39] [12] 1 0 (by decide))
  have Z6321 := (m.poolC false [15, 43] [12] 0 0 (by decide))
  have Z6324 := (m.poolC false [15, 43] [60] 0 1 (by decide))
  have Z6326 := (m.poolC false [15, 51] [12] 1 0 (by decide))
  have Z6328 := (m.poolC false [15, 51] [60] 0 1 (by decide))
  have Z6330 := (m.poolC false [15, 53] [12] 1 0 (by decide))
  have Z6334 := (m.poolC false [15, 54] [12] 1 0 (by decide))
  have Z6336 := (m.poolC false [15, 54] [60] 0 1 (by decide))
  have Z6340 := (m.poolC false [15, 57] [60] 0 1 (by decide))
  have Z6344 := (m.poolC false [15, 58] [60] 0 1 (by decide))
  have Z6346 := (m.poolC false [15, 63] [12] 1 0 (by decide))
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
  have Z6374 := (m.poolC false [17, 43] [12] 1 0 (by decide))
  have Z6376 := (m.poolC false [17, 43] [60] 0 1 (by decide))
  have Z6378 := (m.poolC false [17, 51] [12] 1 0 (by decide))
  have Z6380 := (m.poolC false [17, 51] [60] 0 1 (by decide))
  have Z6382 := (m.poolC false [17, 53] [12] 1 0 (by decide))
  have Z6384 := (m.poolC false [17, 53] [60] 0 1 (by decide))
  have Z6386 := (m.poolC false [17, 54] [12] 1 0 (by decide))
  have Z6388 := (m.poolC false [17, 54] [60] 0 1 (by decide))
  have Z6390 := (m.poolC false [17, 57] [12] 1 0 (by decide))
  have Z6392 := (m.poolC false [17, 57] [60] 0 1 (by decide))
  have Z6394 := (m.poolC false [17, 58] [12] 1 0 (by decide))
  have Z6396 := (m.poolC false [17, 58] [60] 0 1 (by decide))
  have Z6397 := (m.poolC false [17, 63] [12] 0 0 (by decide))
  have Z6401 := (m.poolC false [18, 23] [12] 0 0 (by decide))
  have Z6402 := (m.poolC false [18, 23] [12] 1 0 (by decide))
  have Z6406 := (m.poolC false [18, 27] [12] 1 0 (by decide))
  have Z6408 := (m.poolC false [18, 27] [60] 0 1 (by decide))
  have Z6410 := (m.poolC false [18, 33] [12] 1 0 (by decide))
  have Z6414 := (m.poolC false [18, 34] [12] 1 0 (by decide))
  have Z6416 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6418 := (m.poolC false [18, 39] [12] 1 0 (by decide))
  have Z6420 := (m.poolC false [18, 39] [60] 0 1 (by decide))
  have Z6422 := (m.poolC false [18, 43] [12] 1 0 (by decide))
  have Z6424 := (m.poolC false [18, 43] [60] 0 1 (by decide))
  have Z6426 := (m.poolC false [18, 51] [12] 1 0 (by decide))
  have Z6428 := (m.poolC false [18, 51] [60] 0 1 (by decide))
  have Z6432 := (m.poolC false [18, 53] [60] 0 1 (by decide))
  have Z6434 := (m.poolC false [18, 54] [12] 1 0 (by decide))
  have Z6438 := (m.poolC false [18, 57] [12] 1 0 (by decide))
  have Z6442 := (m.poolC false [18, 58] [12] 1 0 (by decide))
  have Z6444 := (m.poolC false [18, 58] [60] 0 1 (by decide))
  have Z6445 := (m.poolC false [18, 63] [12] 0 0 (by decide))
  have Z6452 := (m.poolC false [23, 27] [60] 0 1 (by decide))
  have Z6454 := (m.poolC false [23, 33] [12] 1 0 (by decide))
  have Z6456 := (m.poolC false [23, 33] [60] 0 1 (by decide))
  have Z6458 := (m.poolC false [23, 34] [12] 1 0 (by decide))
  have Z6460 := (m.poolC false [23, 34] [60] 0 1 (by decide))
  have Z6462 := (m.poolC false [23, 39] [12] 1 0 (by decide))
  have Z6464 := (m.poolC false [23, 39] [60] 0 1 (by decide))
  have Z6468 := (m.poolC false [23, 43] [60] 0 1 (by decide))
  have Z6470 := (m.poolC false [23, 51] [12] 1 0 (by decide))
  have Z6474 := (m.poolC false [23, 53] [12] 1 0 (by decide))
  have Z6476 := (m.poolC false [23, 53] [60] 0 1 (by decide))
  have Z6478 := (m.poolC false [23, 54] [12] 1 0 (by decide))
  have Z6482 := (m.poolC false [23, 57] [12] 1 0 (by decide))
  have Z6484 := (m.poolC false [23, 57] [60] 0 1 (by decide))
  have Z6486 := (m.poolC false [23, 58] [12] 1 0 (by decide))
  have Z6489 := (m.poolC false [23, 63] [12] 0 0 (by decide))
  have Z6494 := (m.poolC false [27, 33] [12] 1 0 (by decide))
  have Z6496 := (m.poolC false [27, 33] [60] 0 1 (by decide))
  have Z6498 := (m.poolC false [27, 34] [12] 1 0 (by decide))
  have Z6500 := (m.poolC false [27, 34] [60] 0 1 (by decide))
  have Z6504 := (m.poolC false [27, 39] [60] 0 1 (by decide))
  have Z6506 := (m.poolC false [27, 43] [12] 1 0 (by decide))
  have Z6508 := (m.poolC false [27, 43] [60] 0 1 (by decide))
  have Z6522 := (m.poolC false [27, 57] [12] 1 0 (by decide))
  have Z6524 := (m.poolC false [27, 57] [60] 0 1 (by decide))
  have Z6526 := (m.poolC false [27, 58] [12] 1 0 (by decide))
  have Z6528 := (m.poolC false [27, 58] [60] 0 1 (by decide))
  have Z6532 := (m.poolC false [27, 63] [60] 0 1 (by decide))
  have Z6534 := (m.poolC false [33, 34] [12] 1 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [60] 0 1 (by decide))
  have Z6538 := (m.poolC false [33, 39] [12] 1 0 (by decide))
  have Z6540 := (m.poolC false [33, 39] [60] 0 1 (by decide))
  have Z6542 := (m.poolC false [33, 43] [12] 1 0 (by decide))
  have Z6544 := (m.poolC false [33, 43] [60] 0 1 (by decide))
  have Z6546 := (m.poolC false [33, 51] [12] 1 0 (by decide))
  have Z6548 := (m.poolC false [33, 51] [60] 0 1 (by decide))
  have Z6552 := (m.poolC false [33, 53] [60] 0 1 (by decide))
  have Z6554 := (m.poolC false [33, 54] [12] 1 0 (by decide))
  have Z6556 := (m.poolC false [33, 54] [60] 0 1 (by decide))
  have Z6558 := (m.poolC false [33, 57] [12] 1 0 (by decide))
  have Z6560 := (m.poolC false [33, 57] [60] 0 1 (by decide))
  have Z6562 := (m.poolC false [33, 58] [12] 1 0 (by decide))
  have Z6566 := (m.poolC false [33, 63] [12] 1 0 (by decide))
  have Z6570 := (m.poolC false [34, 39] [12] 1 0 (by decide))
  have Z6572 := (m.poolC false [34, 39] [60] 0 1 (by decide))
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
  have Z6596 := (m.poolC false [34, 58] [60] 0 1 (by decide))
  have Z6602 := (m.poolC false [39, 43] [12] 1 0 (by decide))
  have Z6604 := (m.poolC false [39, 43] [60] 0 1 (by decide))
  have Z6606 := (m.poolC false [39, 51] [12] 1 0 (by decide))
  have Z6608 := (m.poolC false [39, 51] [60] 0 1 (by decide))
  have Z6612 := (m.poolC false [39, 53] [60] 0 1 (by decide))
  have Z6614 := (m.poolC false [39, 54] [12] 1 0 (by decide))
  have Z6616 := (m.poolC false [39, 54] [60] 0 1 (by decide))
  have Z6620 := (m.poolC false [39, 57] [60] 0 1 (by decide))
  have Z6624 := (m.poolC false [39, 58] [60] 0 1 (by decide))
  have Z6630 := (m.poolC false [43, 51] [12] 1 0 (by decide))
  have Z6636 := (m.poolC false [43, 53] [60] 0 1 (by decide))
  have Z6638 := (m.poolC false [43, 54] [12] 1 0 (by decide))
  have Z6640 := (m.poolC false [43, 54] [60] 0 1 (by decide))
  have Z6644 := (m.poolC false [43, 57] [60] 0 1 (by decide))
  have Z6648 := (m.poolC false [43, 58] [60] 0 1 (by decide))
  have Z6656 := (m.poolC false [51, 53] [60] 0 1 (by decide))
  have Z6658 := (m.poolC false [51, 54] [12] 1 0 (by decide))
  have Z6676 := (m.poolC false [53, 54] [60] 0 1 (by decide))
  have Z6680 := (m.poolC false [53, 57] [60] 0 1 (by decide))
  have Z6692 := (m.poolC false [54, 57] [60] 0 1 (by decide))
  have Z6694 := (m.poolC false [54, 58] [12] 1 0 (by decide))
  have Z6696 := (m.poolC false [54, 58] [60] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 6] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 6, 15] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 6, 18] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 6, 23] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 6, 33] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 6, 34] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 6, 43] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 6, 51] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 6, 54] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 9, 63] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 10, 63] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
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
  have Z6797 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 63] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 63] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 23, 63] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 33, 54] [] 0 0 (by decide))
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
  have Z6861 := (m.poolC false [3, 39, 58] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 39, 63] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 43, 53] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 43, 57] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 43, 58] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 43, 63] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 51, 54] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 51, 58] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 51, 63] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 53, 57] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 53, 63] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 57, 63] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 6, 33] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 6, 43] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 10, 43] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 15, 53] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 15, 58] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 15, 63] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 34, 63] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [6, 10, 15] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [6, 10, 34] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [6, 15, 18] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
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
  have Z7107 := (m.poolC false [6, 23, 27] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [6, 33, 34] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [6, 33, 43] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [6, 33, 51] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [6, 34, 43] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [6, 34, 51] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [6, 34, 58] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [6, 43, 51] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7174 := (m.poolC false [9, 10, 17] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [9, 10, 18] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [9, 10, 57] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [9, 10, 58] [] 0 0 (by decide))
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
  have Z7202 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [9, 18, 57] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [9, 18, 58] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [9, 23, 53] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [9, 27, 58] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [9, 43, 57] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [9, 43, 63] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [9, 57, 63] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [10, 15, 23] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [10, 15, 53] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [10, 15, 58] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [10, 15, 63] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [10, 17, 18] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [10, 17, 34] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [10, 17, 43] [] 0 0 (by decide))
  have Z7317 := (m.poolC false [10, 17, 57] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [10, 17, 58] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [10, 18, 43] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [10, 18, 63] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [10, 23, 27] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [10, 23, 63] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [10, 33, 51] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [10, 33, 63] [] 0 0 (by decide))
  have Z7363 := (m.poolC false [10, 34, 43] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [10, 39, 51] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [10, 43, 51] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [10, 43, 53] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [10, 43, 63] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [10, 51, 63] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [15, 17, 33] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [15, 17, 34] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [15, 17, 43] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [15, 17, 53] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [15, 17, 58] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [15, 17, 63] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 33] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [15, 18, 34] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [15, 18, 43] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [15, 18, 53] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [15, 18, 54] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 18, 58] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [15, 18, 63] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [15, 23, 43] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [15, 23, 53] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [15, 23, 54] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [15, 23, 58] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [15, 23, 63] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 27, 53] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 27, 54] [] 0 0 (by decide))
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
  have Z7464 := (m.poolC false [15, 39, 54] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [15, 39, 57] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 39, 58] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [15, 39, 63] [] 0 0 (by decide))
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
  have Z7484 := (m.poolC false [15, 54, 58] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [15, 54, 63] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [15, 57, 58] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [15, 57, 63] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [17, 18, 54] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [17, 18, 57] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 58] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 63] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 27, 58] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [17, 34, 58] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 34, 63] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 23, 63] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [18, 27, 57] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 27, 58] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 33, 63] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 34, 63] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 43, 53] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [18, 43, 63] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 51, 63] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [23, 34, 63] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [23, 51, 63] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [27, 34, 58] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [27, 39, 63] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [33, 34, 57] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 58] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 63] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 39, 58] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [33, 43, 53] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 43, 63] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [33, 51, 58] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 51, 63] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [33, 53, 63] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [34, 39, 57] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [34, 39, 58] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 39, 63] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [34, 43, 53] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [34, 43, 57] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [34, 43, 63] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [34, 51, 53] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [34, 51, 57] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [34, 51, 58] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [34, 51, 63] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [34, 54, 63] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [39, 43, 58] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [39, 43, 63] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [39, 51, 58] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [39, 51, 63] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [39, 57, 63] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [43, 51, 53] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [43, 51, 54] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [43, 51, 63] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [43, 53, 63] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [43, 58, 63] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [51, 54, 63] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [51, 58, 63] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [53, 57, 63] [] 0 0 (by decide))
  intro h16 h20 h27 h35 h38 h39 h62 h63 h80 h88 h91 h100 h102 h103 h120 h124
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u20 := negOk (f:=f) (i:=20) (fun eq => h20 ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mp eq))
  have u27 := posOk (f:=f) (i:=27) ((cell (p:=z) (x:=26) (s:=0) (by decide) (by decide)).mpr h27)
  have u35 := negOk (f:=f) (i:=35) (fun eq => h35 ((cell (p:=z) (x:=34) (s:=0) (by decide) (by decide)).mp eq))
  have u38 := negOk (f:=f) (i:=38) (fun eq => h38 ((cell (p:=z) (x:=37) (s:=0) (by decide) (by decide)).mp eq))
  have u39 := posOk (f:=f) (i:=39) ((cell (p:=z) (x:=38) (s:=0) (by decide) (by decide)).mpr h39)
  have u62 := posOk (f:=f) (i:=62) ((cell (p:=z) (x:=61) (s:=0) (by decide) (by decide)).mpr h62)
  have u63 := posOk (f:=f) (i:=63) ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mpr h63)
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u91 := negOk (f:=f) (i:=91) (fun eq => h91 ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := negOk (f:=f) (i:=102) (fun eq => h102 ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u124 := posOk (f:=f) (i:=124) ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mpr h124)
  have u1 := Z1
  have u65 := Z2
  have u29 := Z1466
  have u93 := Z1467
  have u31 := (R u63 (R u29 (R u27 Z1566 27) 29) 63)
  have u45 := Z2295
  have u109 := Z2296
  have u47 := (R u63 (R u45 (R u39 Z2396 39) 45) 63)
  have u49 := Z2488
  have u113 := Z2489
  have u56 := (R u120 Z2840 120)
  have u60 := (R u124 Z3052 124)
  have u61 := (R u62 (R u45 (R u29 Z3115 29) 45) 62)
  have u126 := (R u62 Z3158 62)
  have u127 := (R u63 Z3211 63)
  have good : Claims4 f s33853 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3998,(R (R Z7464 u16 16) u80 80),(R u1 Z3 1)⟩,⟨Z724,(R Z4946 u20 20),Z724,Z724⟩,⟨Z1830,Z6000,Z1830,Z1830⟩,⟨(R u63 Z2805 63),Z6725,(R u63 Z2805 63),(R u63 Z2805 63)⟩⟩,⟨⟨(R Z166 u20 20),Z4195,(R Z7739 u35 35),(R Z166 u20 20)⟩,⟨(R u93 Z1076 93),Z5108,(R u93 Z1076 93),(R u93 Z1076 93)⟩,⟨Z2186,(R (R Z6176 u16 16) u80 80),Z2186,Z2186⟩,⟨(R u124 Z3095 124),(R Z6854 u35 35),(R u124 Z3095 124),(R u124 Z3095 124)⟩⟩,⟨⟨Z354,Z4448,Z354,Z354⟩,⟨Z1329,(R Z5316 u20 20),Z1329,Z1329⟩,⟨(R u109 Z2321 109),(R (R Z6346 u16 16) u80 80),(R u109 Z2321 109),(R u109 Z2321 109)⟩,⟨Z3460,Z7152,Z3460,Z3460⟩⟩,⟨⟨(R u27 Z524 27),(R Z4774 u100 100),(R u27 Z524 27),(R u27 Z524 27)⟩,⟨(R u93 Z1497 93),(R (R Z5533 u38 38) u102 102),(R u93 Z1497 93),(R u93 Z1497 93)⟩,⟨(R u49 Z2525 49),Z6504,(R u49 Z2525 49),(R u49 Z2525 49)⟩,⟨Z3724,Z7361,Z3724,Z3724⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z4051,(R (R Z7485 u16 16) u80 80),(R u65 Z30 65)⟩,⟨(R u113 (R u65 Z875 65) 113),(R Z4981 u100 100),(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨(R u39 Z1987 39),Z6048,(R u39 Z1987 39),(R u39 Z1987 39)⟩,⟨(R u120 (R Z2888 u88 88) 120),(R Z6770 u35 35),(R u120 (R Z2888 u88 88) 120),(R u120 (R Z2888 u88 88) 120)⟩⟩,⟨⟨(R u1 Z200 1),Z4236,(R Z7774 u35 35),(R u1 Z200 1)⟩,⟨Z1128,(R Z5151 u100 100),Z1128,Z1128⟩,⟨Z2223,Z6224,Z2223,Z2223⟩,⟨(R u62 (R Z3183 u61 61) 62),Z6875,(R u62 (R Z3183 u61 61) 62),(R u62 (R Z3183 u61 61) 62)⟩⟩,⟨⟨Z392,Z4535,Z392,Z392⟩,⟨Z1357,(R Z5346 u20 20),Z1357,Z1357⟩,⟨(R u109 Z2362 109),Z6382,(R u109 Z2362 109),(R u109 Z2362 109)⟩,⟨Z3506,(R (R Z7199 u16 16) u80 80),Z3506,Z3506⟩⟩,⟨⟨Z567,(R (R Z4804 u38 38) u102 102),Z567,Z567⟩,⟨(R u93 Z1529 93),Z5603,(R u93 Z1529 93),(R u93 Z1529 93)⟩,⟨(R u113 Z2557 113),Z6552,(R u113 Z2557 113),(R u113 Z2557 113)⟩,⟨Z3765,(R (R Z7406 u16 16) u80 80),Z3765,Z3765⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),(R (R Z4086 u38 38) u102 102),Z7596,(R u65 Z63 65)⟩,⟨Z932,Z5036,Z932,Z932⟩,⟨(R u109 Z2110 109),Z6082,(R u109 Z2110 109),(R u109 Z2110 109)⟩,⟨(R u62 Z2964 62),(R (R Z6791 u16 16) u80 80),(R u62 Z2964 62),(R u62 Z2964 62)⟩⟩,⟨⟨Z276,Z4318,Z7807,Z276⟩,⟨Z1161,Z5211,Z1161,Z1161⟩,⟨Z2249,Z6266,Z2249,Z2249⟩,⟨Z3317,(R (R Z6944 u16 16) u80 80),Z3317,Z3317⟩⟩,⟨⟨Z471,(R (R Z4602 u38 38) u102 102),Z471,Z471⟩,⟨Z1413,(R Z5403 u20 20),Z1413,Z1413⟩,⟨Z2475,Z6418,Z2475,Z2475⟩,⟨Z3578,Z7246,Z3578,Z3578⟩⟩,⟨⟨Z594,Z4852,Z594,Z594⟩,⟨Z1639,(R (R Z5720 u38 38) u102 102),Z1639,Z1639⟩,⟨(R u113 Z2616 113),(R Z6588 u35 35),(R u113 Z2616 113),(R u113 Z2616 113)⟩,⟨Z3823,(R (R (R Z7427 u16 16) u80 80) u88 88),Z3823,Z3823⟩⟩⟩,⟨⟨⟨(R u1 Z102 1),(R Z4151 u100 100),(R Z7667 u88 88),(R u1 Z102 1)⟩,⟨Z1024,(R (R (R Z5079 u20 20) u38 38) u102 102),Z1024,Z1024⟩,⟨Z2159,(R Z6134 u35 35),Z2159,Z2159⟩,⟨(R (R Z3051 u91 91) u127 127),Z6832,(R (R Z3051 u91 91) u127 127),(R (R Z3051 u91 91) u127 127)⟩⟩,⟨⟨(R u39 Z320 39),(R (R Z4385 u38 38) u102 102),(R u39 Z320 39),(R u39 Z320 39)⟩,⟨Z1215,Z5242,Z1215,Z1215⟩,⟨(R u124 Z2284 124),(R (R Z6309 u16 16) u80 80),(R u124 Z2284 124),(R u124 Z2284 124)⟩,⟨Z3359,(R (R Z7072 u16 16) u80 80),Z3359,Z3359⟩⟩,⟨⟨Z500,(R Z4741 u100 100),Z500,Z500⟩,⟨(R u29 Z1471 29),(R (R (R Z5464 u38 38) u100 100) u102 102),(R u29 Z1471 29),(R u29 Z1471 29)⟩,⟨(R u113 Z2506 113),(R (R Z6460 u35 35) u88 88),(R u113 Z2506 113),(R u113 Z2506 113)⟩,⟨Z3641,(R (R Z7305 u16 16) u80 80),Z3641,Z3641⟩⟩,⟨⟨(R u45 (R u29 Z634 29) 45),(R Z4921 u20 20),(R u45 (R u29 Z634 29) 45),(R u45 (R u29 Z634 29) 45)⟩,⟨(R Z1734 u38 38),Z5966,(R Z1734 u38 38),(R Z1734 u38 38)⟩,⟨(R u49 Z2682 49),Z6640,(R u49 Z2682 49),(R u49 Z2682 49)⟩,⟨Z3880,(R (R Z7446 u16 16) u80 80),Z3880,Z3880⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R Z4009 u100 100),(R (R Z7468 u16 16) u80 80),(R u1 Z18 1)⟩,⟨Z767,(R (R Z4957 u38 38) u102 102),Z767,Z767⟩,⟨Z1834,Z6012,Z1834,Z1834⟩,⟨(R (R Z2839 u103 103) u127 127),Z6738,(R (R Z2839 u103 103) u127 127),(R (R Z2839 u103 103) u127 127)⟩⟩,⟨⟨Z175,Z4210,Z7746,Z175⟩,⟨(R u93 Z1088 93),(R Z5117 u100 100),(R u93 Z1088 93),(R u93 Z1088 93)⟩,⟨Z2192,Z6184,Z2192,Z2192⟩,⟨(R u124 Z3099 124),Z6858,(R u124 Z3099 124),(R u124 Z3099 124)⟩⟩,⟨⟨Z360,(R Z4515 u100 100),Z360,Z360⟩,⟨Z1336,(R Z5322 u20 20),Z1336,Z1336⟩,⟨(R u109 Z2325 109),(R Z6354 u88 88),(R u109 Z2325 109),(R u109 Z2325 109)⟩,⟨Z3465,Z7177,Z3465,Z3465⟩⟩,⟨⟨Z543,(R Z4784 u20 20),Z543,Z543⟩,⟨(R u29 Z1501 29),(R (R (R Z5542 u38 38) u100 100) u102 102),(R u29 Z1501 29),(R u29 Z1501 29)⟩,⟨(R u49 Z2529 49),Z6524,(R u49 Z2529 49),(R u49 Z2529 49)⟩,⟨Z3735,Z7371,Z3735,Z3735⟩⟩⟩,⟨⟨⟨Z35,(R Z4060 u20 20),Z7497,Z35⟩,⟨(R Z905 u20 20),Z4986,(R Z905 u20 20),(R Z905 u20 20)⟩,⟨(R (R u39 (R Z2002 u35 35) 39) u47 47),(R Z6056 u88 88),(R (R u39 (R Z2002 u35 35) 39) u47 47),(R (R u39 (R Z2002 u35 35) 39) u47 47)⟩,⟨(R u120 (R Z2892 u88 88) 120),Z6778,(R u120 (R Z2892 u88 88) 120),(R u120 (R Z2892 u88 88) 120)⟩⟩,⟨⟨(R u65 Z232 65),(R Z4262 u20 20),(R Z7779 u35 35),(R u65 Z232 65)⟩,⟨(R Z1143 u88 88),Z5172,(R Z1143 u88 88),(R Z1143 u88 88)⟩,⟨Z2235,(R (R Z6236 u16 16) u80 80),Z2235,Z2235⟩,⟨(R u63 (R (R (R Z3234 u31 31) u47 47) u61 61) 63),Z6891,(R u63 (R (R (R Z3234 u31 31) u47 47) u61 61) 63),(R u63 (R (R (R Z3234 u31 31) u47 47) u61 61) 63)⟩⟩,⟨⟨(R (R Z404 u80 80) u88 88),(R (R (R Z4556 u38 38) u100 100) u102 102),(R (R Z404 u80 80) u88 88),(R (R Z404 u80 80) u88 88)⟩,⟨(R u27 Z1363 27),(R Z5366 u20 20),(R u27 Z1363 27),(R u27 Z1363 27)⟩,⟨(R u109 Z2421 109),Z6390,(R u109 Z2421 109),(R u109 Z2421 109)⟩,⟨Z3540,(R Z7203 u88 88),Z3540,Z3540⟩⟩,⟨⟨Z574,Z4815,Z574,Z574⟩,⟨(R u93 Z1581 93),(R (R Z5618 u38 38) u102 102),(R u93 Z1581 93),(R u93 Z1581 93)⟩,⟨(R u49 Z2576 49),Z6560,(R u49 Z2576 49),(R u49 Z2576 49)⟩,⟨Z3774,(R (R Z7412 u16 16) u80 80),Z3774,Z3774⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z4095,Z7612,(R u65 Z67 65)⟩,⟨(R Z959 u20 20),Z5058,(R Z959 u20 20),(R Z959 u20 20)⟩,⟨(R u109 Z2122 109),Z6090,(R u109 Z2122 109),(R u109 Z2122 109)⟩,⟨(R u124 Z2976 124),Z6801,(R u124 Z2976 124),(R u124 Z2976 124)⟩⟩,⟨⟨Z287,(R (R Z4334 u38 38) u102 102),Z7822,Z287⟩,⟨(R Z1172 u31 31),Z5216,(R Z1172 u31 31),(R Z1172 u31 31)⟩,⟨Z2257,Z6282,Z2257,Z2257⟩,⟨Z3321,Z6984,Z3321,Z3321⟩⟩,⟨⟨Z478,Z4652,Z478,Z478⟩,⟨Z1425,Z5424,Z1425,Z1425⟩,⟨(R Z2485 u80 80),Z6426,(R Z2485 u80 80),(R Z2485 u80 80)⟩,⟨Z3595,(R Z7258 u35 35),Z3595,Z3595⟩⟩,⟨⟨Z605,(R (R Z4869 u38 38) u102 102),Z605,Z605⟩,⟨(R (R Z1656 u80 80) u88 88),(R (R (R Z5754 u38 38) u100 100) u102 102),(R (R Z1656 u80 80) u88 88),(R (R Z1656 u80 80) u88 88)⟩,⟨(R (R (R Z2650 u20 20) u56 56) u60 60),Z6602,(R (R (R Z2650 u20 20) u56 56) u60 60),(R (R (R Z2650 u20 20) u56 56) u60 60)⟩,⟨Z3845,(R (R (R Z7433 u16 16) u80 80) u88 88),Z3845,Z3845⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),(R (R Z4156 u38 38) u102 102),Z7691,(R u65 Z118 65)⟩,⟨Z1031,Z5088,Z1031,Z1031⟩,⟨Z2170,Z6142,Z2170,Z2170⟩,⟨(R u124 Z3083 124),Z6841,(R u124 Z3083 124),(R u124 Z3083 124)⟩⟩,⟨⟨Z331,Z4395,Z331,Z331⟩,⟨(R u93 Z1286 93),Z5263,(R u93 Z1286 93),(R u93 Z1286 93)⟩,⟨(R u45 Z2301 45),(R (R (R Z6314 u16 16) u35 35) u80 80),(R u45 Z2301 45),(R u45 Z2301 45)⟩,⟨Z3380,(R (R Z7076 u16 16) u80 80),Z3380,Z3380⟩⟩,⟨⟨Z504,Z4753,Z504,Z504⟩,⟨(R u93 Z1485 93),(R (R Z5475 u38 38) u102 102),(R u93 Z1485 93),(R u93 Z1485 93)⟩,⟨(R u113 Z2510 113),(R Z6470 u88 88),(R u113 Z2510 113),(R u113 Z2510 113)⟩,⟨Z3682,Z7313,Z3682,Z3682⟩⟩,⟨⟨(R u109 (R u93 Z664 93) 109),Z4926,(R u109 (R u93 Z664 93) 109),(R u109 (R u93 Z664 93) 109)⟩,⟨(R (R Z1759 u100 100) u102 102),Z5974,(R (R Z1759 u100 100) u102 102),(R (R Z1759 u100 100) u102 102)⟩,⟨(R u113 Z2719 113),Z6658,(R u113 Z2719 113),(R u113 Z2719 113)⟩,⟨Z3884,(R (R Z7451 u16 16) u80 80),Z3884,Z3884⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R (R Z4014 u38 38) u102 102),(R (R Z7473 u16 16) u80 80),(R u65 Z22 65)⟩,⟨(R Z774 u80 80),Z4966,(R Z774 u80 80),(R Z774 u80 80)⟩,⟨Z1838,Z6020,Z1838,Z1838⟩,⟨(R u120 Z2871 120),Z6744,(R u120 Z2871 120),(R u120 Z2871 120)⟩⟩,⟨⟨Z184,(R (R Z4218 u38 38) u102 102),Z7753,Z184⟩,⟨Z1099,Z5122,Z1099,Z1099⟩,⟨(R (R Z2211 u35 35) u47 47),(R Z6198 u35 35),(R (R Z2211 u35 35) u47 47),(R (R Z2211 u35 35) u47 47)⟩,⟨(R u124 Z3103 124),Z6864,(R u124 Z3103 124),(R u124 Z3103 124)⟩⟩,⟨⟨Z369,(R (R Z4520 u38 38) u102 102),Z369,Z369⟩,⟨Z1347,(R (R (R Z5331 u20 20) u38 38) u102 102),Z1347,Z1347⟩,⟨(R u45 Z2330 45),Z6362,(R u45 Z2330 45),(R u45 Z2330 45)⟩,⟨Z3491,(R (R (R Z7190 u16 16) u80 80) u88 88),Z3491,Z3491⟩⟩,⟨⟨Z556,(R (R Z4789 u20 20) u100 100),Z556,Z556⟩,⟨(R u29 Z1505 29),(R (R Z5554 u38 38) u102 102),(R u29 Z1505 29),(R u29 Z1505 29)⟩,⟨(R u113 Z2549 113),(R Z6534 u35 35),(R u113 Z2549 113),(R u113 Z2549 113)⟩,⟨Z3756,Z7387,Z3756,Z3756⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z4070,Z7520,(R u1 Z39 1)⟩,⟨Z921,Z5006,Z921,Z921⟩,⟨(R u39 Z2037 39),(R Z6066 u35 35),(R u39 Z2037 39),(R u39 Z2037 39)⟩,⟨(R u113 Z2928 113),(R (R Z6783 u16 16) u80 80),(R u113 Z2928 113),(R u113 Z2928 113)⟩⟩,⟨⟨Z249,(R (R (R Z4278 u20 20) u38 38) u102 102),(R Z7785 u35 35),Z249⟩,⟨(R Z1147 u88 88),(R Z5195 u20 20),(R Z1147 u88 88),(R Z1147 u88 88)⟩,⟨Z2239,Z6244,Z2239,Z2239⟩,⟨(R u63 (R u62 Z3267 62) 63),Z6925,(R u63 (R u62 Z3267 62) 63),(R u63 (R u62 Z3267 62) 63)⟩⟩,⟨⟨(R u65 Z440 65),(R Z4567 u100 100),(R u65 Z440 65),(R u65 Z440 65)⟩,⟨(R u27 Z1370 27),(R (R Z5375 u20 20) u100 100),(R u27 Z1370 27),(R u27 Z1370 27)⟩,⟨(R (R Z2458 u16 16) u47 47),Z6397,(R (R Z2458 u16 16) u47 47),(R (R Z2458 u16 16) u47 47)⟩,⟨Z3550,Z7216,Z3550,Z3550⟩⟩,⟨⟨Z581,Z4821,Z581,Z581⟩,⟨Z1606,Z5633,Z1606,Z1606⟩,⟨(R u49 Z2588 49),(R Z6572 u35 35),(R u49 Z2588 49),(R u49 Z2588 49)⟩,⟨Z3799,(R (R Z7417 u16 16) u80 80),Z3799,Z3799⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z4103,(R (R Z7634 u35 35) u88 88),(R u65 Z71 65)⟩,⟨(R Z984 u91 91),(R Z5063 u100 100),(R Z984 u91 91),(R Z984 u91 91)⟩,⟨Z2139,Z6106,Z2139,Z2139⟩,⟨(R Z2997 u126 126),(R Z6819 u88 88),(R Z2997 u126 126),(R Z2997 u126 126)⟩⟩,⟨⟨(R Z296 u102 102),Z4349,Z7842,(R Z296 u102 102)⟩,⟨(R Z1195 u88 88),(R Z5225 u100 100),(R Z1195 u88 88),(R Z1195 u88 88)⟩,⟨Z2269,(R (R Z6296 u16 16) u80 80),Z2269,Z2269⟩,⟨Z3333,(R Z7002 u35 35),Z3333,Z3333⟩⟩,⟨⟨Z489,Z4676,Z489,Z489⟩,⟨Z1453,(R Z5433 u100 100),Z1453,Z1453⟩,⟨(R u49 Z2493 49),Z6438,(R u49 Z2493 49),(R u49 Z2493 49)⟩,⟨Z3615,Z7277,Z3615,Z3615⟩⟩,⟨⟨(R Z612 u80 80),Z4904,(R Z612 u80 80),(R Z612 u80 80)⟩,⟨(R u49 (R u1 Z1678 1) 49),(R (R Z5797 u38 38) u102 102),(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R (R (R Z2654 u20 20) u56 56) u60 60),Z6612,(R (R (R Z2654 u20 20) u56 56) u60 60),(R (R (R Z2654 u20 20) u56 56) u60 60)⟩,⟨Z3866,(R (R Z7437 u16 16) u80 80),Z3866,Z3866⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z4167,(R Z7703 u35 35),(R u65 Z128 65)⟩,⟨(R Z1038 u88 88),(R (R Z5093 u38 38) u102 102),(R Z1038 u88 88),(R Z1038 u88 88)⟩,⟨Z2177,Z6154,Z2177,Z2177⟩,⟨(R u124 Z3087 124),Z6846,(R u124 Z3087 124),(R u124 Z3087 124)⟩⟩,⟨⟨Z343,Z4428,Z343,Z343⟩,⟨Z1307,(R Z5272 u100 100),Z1307,Z1307⟩,⟨(R u109 Z2313 109),(R (R Z6324 u16 16) u80 80),(R u109 Z2313 109),(R u109 Z2313 109)⟩,⟨Z3433,(R (R Z7081 u16 16) u80 80),Z3433,Z3433⟩⟩,⟨⟨Z508,(R Z4758 u100 100),Z508,Z508⟩,⟨(R u93 Z1489 93),Z5494,(R u93 Z1489 93),(R u93 Z1489 93)⟩,⟨(R u113 Z2514 113),(R Z6482 u88 88),(R u113 Z2514 113),(R u113 Z2514 113)⟩,⟨Z3708,Z7331,Z3708,Z3708⟩⟩,⟨⟨(R Z695 u16 16),Z4931,(R Z695 u16 16),(R Z695 u16 16)⟩,⟨(R Z1763 u102 102),(R Z5984 u88 88),(R Z1763 u102 102),(R Z1763 u102 102)⟩,⟨(R (R Z2757 u38 38) u56 56),Z6694,(R (R Z2757 u38 38) u56 56),(R (R Z2757 u38 38) u56 56)⟩,⟨Z3975,(R (R (R Z7455 u16 16) u35 35) u80 80),Z3975,Z3975⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z4026,(R (R Z7478 u16 16) u80 80),(R u65 Z26 65)⟩,⟨(R u49 (R u1 Z849 1) 49),Z4972,(R u49 (R u1 Z849 1) 49),(R u49 (R u1 Z849 1) 49)⟩,⟨(R u109 Z1917 109),Z6034,(R u109 Z1917 109),(R u109 Z1917 109)⟩,⟨(R u120 Z2878 120),Z6759,(R u120 Z2878 120),(R u120 Z2878 120)⟩⟩,⟨⟨(R Z191 u100 100),Z4231,Z7762,(R Z191 u100 100)⟩,⟨Z1111,Z5142,Z1111,Z1111⟩,⟨Z2217,Z6208,Z2217,Z2217⟩,⟨(R u62 Z3169 62),Z6869,(R u62 Z3169 62),(R u62 Z3169 62)⟩⟩,⟨⟨(R Z378 u16 16),Z4530,(R Z378 u16 16),(R Z378 u16 16)⟩,⟨Z1353,(R Z5341 u20 20),Z1353,Z1353⟩,⟨(R u45 Z2336 45),Z6374,(R u45 Z2336 45),(R u45 Z2336 45)⟩,⟨Z3498,(R (R Z7194 u16 16) u80 80),Z3498,Z3498⟩⟩,⟨⟨(R Z562 u91 91),Z4799,(R Z562 u91 91),(R Z562 u91 91)⟩,⟨(R u62 (R u29 Z1509 29) 62),(R Z5598 u100 100),(R u62 (R u29 Z1509 29) 62),(R u62 (R u29 Z1509 29) 62)⟩,⟨(R u113 Z2553 113),Z6542,(R u113 Z2553 113),(R u113 Z2553 113)⟩,⟨Z3761,(R (R (R Z7402 u16 16) u35 35) u80 80),Z3761,Z3761⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z4080,(R Z7538 u35 35),(R u1 Z43 1)⟩,⟨Z926,(R Z5015 u100 100),Z926,Z926⟩,⟨(R u120 Z2076 120),Z6074,(R u120 Z2076 120),(R u120 Z2076 120)⟩,⟨Z2942,(R (R Z6787 u16 16) u80 80),Z2942,Z2942⟩⟩,⟨⟨Z268,(R Z4296 u20 20),Z7801,Z268⟩,⟨Z1154,(R Z5201 u20 20),Z1154,Z1154⟩,⟨Z2243,(R Z6258 u35 35),Z2243,Z2243⟩,⟨(R u124 (R u120 Z3307 120) 124),(R (R (R Z6937 u16 16) u35 35) u80 80),(R u124 (R u120 Z3307 120) 124),(R u124 (R u120 Z3307 120) 124)⟩⟩,⟨⟨Z455,(R (R Z4595 u38 38) u102 102),Z455,Z455⟩,⟨(R (R u27 Z1381 27) u31 31),(R (R (R Z5384 u20 20) u38 38) u102 102),(R (R u27 Z1381 27) u31 31),(R (R u27 Z1381 27) u31 31)⟩,⟨Z2467,Z6408,Z2467,Z2467⟩,⟨Z3569,Z7238,Z3569,Z3569⟩⟩,⟨⟨(R Z588 u16 16),Z4831,(R Z588 u16 16),(R Z588 u16 16)⟩,⟨(R Z1628 u31 31),(R Z5711 u100 100),(R Z1628 u31 31),(R Z1628 u31 31)⟩,⟨(R u113 Z2612 113),(R Z6580 u35 35),(R u113 Z2612 113),(R u113 Z2612 113)⟩,⟨Z3813,(R (R Z7422 u16 16) u80 80),Z3813,Z3813⟩⟩⟩,⟨⟨⟨(R u1 Z90 1),Z4138,(R Z7646 u88 88),(R u1 Z90 1)⟩,⟨Z1017,Z5068,Z1017,Z1017⟩,⟨Z2152,Z6116,Z2152,Z2152⟩,⟨(R u63 (R u27 Z3017 27) 63),(R Z6828 u88 88),(R u63 (R u27 Z3017 27) 63),(R u63 (R u27 Z3017 27) 63)⟩⟩,⟨⟨Z300,Z4370,Z300,Z300⟩,⟨(R Z1199 u88 88),Z5230,(R Z1199 u88 88),(R Z1199 u88 88)⟩,⟨Z2275,(R (R (R Z6302 u16 16) u80 80) u88 88),Z2275,Z2275⟩,⟨Z3351,(R Z7059 u35 35),Z3351,Z3351⟩⟩,⟨⟨Z496,Z4736,Z496,Z496⟩,⟨(R u124 Z1457 124),(R (R Z5455 u38 38) u102 102),(R u124 Z1457 124),(R u124 Z1457 124)⟩,⟨(R u49 Z2500 49),(R Z6452 u88 88),(R u49 Z2500 49),(R u49 Z2500 49)⟩,⟨Z3619,(R (R (R Z7298 u16 16) u35 35) u80 80),Z3619,Z3619⟩⟩,⟨⟨(R Z616 u80 80),(R Z4911 u100 100),(R Z616 u80 80),(R Z616 u80 80)⟩,⟨(R u113 (R u65 Z1704 65) 113),Z5956,(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u124 (R u120 Z2665 120) 124),Z6624,(R u124 (R u120 Z2665 120) 124),(R u124 (R u120 Z2665 120) 124)⟩,⟨Z3875,(R (R Z7442 u16 16) u80 80),Z3875,Z3875⟩⟩⟩,⟨⟨⟨Z159,Z4172,(R Z7733 u35 35),Z159⟩,⟨(R u29 Z1044 29),Z5102,(R u29 Z1044 29),(R u29 Z1044 29)⟩,⟨Z2182,Z6170,Z2182,Z2182⟩,⟨(R u124 Z3091 124),(R Z6850 u35 35),(R u124 Z3091 124),(R u124 Z3091 124)⟩⟩,⟨⟨(R Z350 u103 103),(R (R Z4435 u38 38) u102 102),(R Z350 u103 103),(R Z350 u103 103)⟩,⟨Z1322,Z5293,Z1322,Z1322⟩,⟨(R u109 Z2317 109),(R (R Z6334 u16 16) u80 80),(R u109 Z2317 109),(R u109 Z2317 109)⟩,⟨Z3452,Z7131,Z3452,Z3452⟩⟩,⟨⟨Z512,Z4769,Z512,Z512⟩,⟨(R u93 Z1493 93),Z5514,(R u93 Z1493 93),(R u93 Z1493 93)⟩,⟨(R u113 Z2519 113),Z6494,(R u113 Z2519 113),(R u113 Z2519 113)⟩,⟨Z3718,(R Z7344 u35 35),Z3718,Z3718⟩⟩,⟨⟨(R Z719 u80 80),(R Z4941 u20 20),(R Z719 u80 80),(R Z719 u80 80)⟩,⟨(R (R Z1814 u100 100) u103 103),Z5992,(R (R Z1814 u100 100) u103 103),(R (R Z1814 u100 100) u103 103)⟩,⟨Z2787,Z6720,Z2787,Z2787⟩,⟨Z3982,(R (R (R Z7459 u16 16) u35 35) u80 80),Z3982,Z3982⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3999,(R (R Z7465 u16 16) u80 80),(R u1 Z7 1)⟩,⟨(R (R Z746 u16 16) u47 47),(R Z4947 u20 20),(R (R Z746 u16 16) u47 47),(R (R Z746 u16 16) u47 47)⟩,⟨Z1831,Z6002,Z1831,Z1831⟩,⟨(R u63 (R u39 Z2807 39) 63),(R (R Z6733 u16 16) u80 80),(R u63 (R u39 Z2807 39) 63),(R u63 (R u39 Z2807 39) 63)⟩⟩,⟨⟨(R Z167 u20 20),Z4198,(R Z7740 u35 35),(R Z167 u20 20)⟩,⟨(R u93 Z1077 93),Z5109,(R u93 Z1077 93),(R u93 Z1077 93)⟩,⟨Z2187,Z6178,Z2187,Z2187⟩,⟨(R u124 Z3096 124),(R Z6855 u35 35),(R u124 Z3096 124),(R u124 Z3096 124)⟩⟩,⟨⟨Z356,Z4449,Z356,Z356⟩,⟨Z1330,(R (R Z5317 u20 20) u100 100),Z1330,Z1330⟩,⟨(R u109 Z2322 109),(R (R Z6348 u16 16) u80 80),(R u109 Z2322 109),(R u109 Z2322 109)⟩,⟨Z3462,(R (R Z7173 u16 16) u80 80),Z3462,Z3462⟩⟩,⟨⟨(R u27 Z531 27),(R (R Z4775 u38 38) u102 102),(R u27 Z531 27),(R u27 Z531 27)⟩,⟨(R u93 Z1498 93),Z5535,(R u93 Z1498 93),(R u93 Z1498 93)⟩,⟨(R u49 Z2526 49),Z6506,(R u49 Z2526 49),(R u49 Z2526 49)⟩,⟨Z3726,(R Z7363 u35 35),Z3726,Z3726⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z4054,(R (R Z7486 u16 16) u80 80),(R u65 Z31 65)⟩,⟨(R u113 (R u65 Z876 65) 113),(R (R Z4982 u38 38) u102 102),(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨(R u39 Z1993 39),Z6050,(R u39 Z1993 39),(R u39 Z1993 39)⟩,⟨(R u120 (R Z2889 u88 88) 120),Z6771,(R u120 (R Z2889 u88 88) 120),(R u120 (R Z2889 u88 88) 120)⟩⟩,⟨⟨(R u1 Z201 1),(R Z4254 u20 20),(R Z7775 u35 35),(R u1 Z201 1)⟩,⟨Z1139,(R (R Z5158 u38 38) u102 102),Z1139,Z1139⟩,⟨Z2224,Z6228,Z2224,Z2224⟩,⟨(R u63 Z3216 63),Z6877,(R u63 Z3216 63),(R u63 Z3216 63)⟩⟩,⟨⟨(R (R Z400 u80 80) u88 88),Z4536,(R (R Z400 u80 80) u88 88),(R (R Z400 u80 80) u88 88)⟩,⟨Z1358,(R Z5347 u20 20),Z1358,Z1358⟩,⟨(R (R Z2381 u102 102) u126 126),Z6384,(R (R Z2381 u102 102) u126 126),(R (R Z2381 u102 102) u126 126)⟩,⟨Z3525,(R (R Z7200 u16 16) u80 80),Z3525,Z3525⟩⟩,⟨⟨Z568,Z4806,Z568,Z568⟩,⟨(R u93 Z1531 93),(R (R (R Z5608 u38 38) u100 100) u102 102),(R u93 Z1531 93),(R u93 Z1531 93)⟩,⟨(R u113 Z2558 113),Z6554,(R u113 Z2558 113),(R u113 Z2558 113)⟩,⟨Z3767,(R (R Z7409 u16 16) u80 80),Z3767,Z3767⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),(R (R Z4087 u38 38) u102 102),(R Z7598 u35 35),(R u65 Z64 65)⟩,⟨Z933,Z5037,Z933,Z933⟩,⟨(R u109 Z2115 109),Z6084,(R u109 Z2115 109),(R u109 Z2115 109)⟩,⟨(R u62 Z2965 62),(R (R Z6792 u16 16) u80 80),(R u62 Z2965 62),(R u62 Z2965 62)⟩⟩,⟨⟨Z281,Z4326,Z7816,Z281⟩,⟨Z1164,(R Z5212 u100 100),Z1164,Z1164⟩,⟨Z2251,Z6270,Z2251,Z2251⟩,⟨Z3318,(R (R Z6945 u16 16) u80 80),Z3318,Z3318⟩⟩,⟨⟨Z472,(R (R Z4603 u38 38) u102 102),Z472,Z472⟩,⟨(R u27 Z1414 27),Z5418,(R u27 Z1414 27),(R u27 Z1414 27)⟩,⟨Z2478,Z6420,Z2478,Z2478⟩,⟨Z3579,(R Z7248 u35 35),Z3579,Z3579⟩⟩,⟨⟨Z595,Z4854,Z595,Z595⟩,⟨(R (R Z1653 u80 80) u88 88),Z5732,(R (R Z1653 u80 80) u88 88),(R (R Z1653 u80 80) u88 88)⟩,⟨(R u113 Z2617 113),(R Z6590 u35 35),(R u113 Z2617 113),(R u113 Z2617 113)⟩,⟨Z3830,(R (R (R Z7429 u16 16) u80 80) u88 88),Z3830,Z3830⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),(R Z4152 u100 100),(R Z7677 u88 88),(R u65 Z115 65)⟩,⟨Z1025,(R Z5081 u20 20),Z1025,Z1025⟩,⟨Z2161,(R Z6136 u35 35),Z2161,Z2161⟩,⟨(R u124 Z3079 124),Z6833,(R u124 Z3079 124),(R u124 Z3079 124)⟩⟩,⟨⟨Z321,(R (R Z4386 u38 38) u102 102),Z321,Z321⟩,⟨(R (R Z1224 u20 20) u56 56),(R Z5258 u100 100),(R (R Z1224 u20 20) u56 56),(R (R Z1224 u20 20) u56 56)⟩,⟨(R u124 Z2287 124),(R (R Z6310 u16 16) u80 80),(R u124 Z2287 124),(R u124 Z2287 124)⟩,⟨Z3372,(R (R (R Z7073 u16 16) u35 35) u80 80),Z3372,Z3372⟩⟩,⟨⟨Z501,(R (R Z4742 u38 38) u102 102),Z501,Z501⟩,⟨(R u29 Z1477 29),(R Z5466 u100 100),(R u29 Z1477 29),(R u29 Z1477 29)⟩,⟨(R u113 Z2507 113),(R Z6462 u88 88),(R u113 Z2507 113),(R u113 Z2507 113)⟩,⟨Z3653,(R (R Z7306 u16 16) u80 80),Z3653,Z3653⟩⟩,⟨⟨(R u109 (R u93 Z654 93) 109),Z4922,(R u109 (R u93 Z654 93) 109),(R u109 (R u93 Z654 93) 109)⟩,⟨(R Z1735 u38 38),Z5968,(R Z1735 u38 38),(R Z1735 u38 38)⟩,⟨(R u49 Z2688 49),Z6644,(R u49 Z2688 49),(R u49 Z2688 49)⟩,⟨Z3881,(R (R Z7447 u16 16) u80 80),Z3881,Z3881⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R Z4010 u100 100),(R (R Z7469 u16 16) u80 80),(R u65 Z19 65)⟩,⟨(R Z771 u80 80),Z4959,(R Z771 u80 80),(R Z771 u80 80)⟩,⟨Z1835,Z6014,Z1835,Z1835⟩,⟨(R u120 Z2867 120),(R Z6739 u35 35),(R u120 Z2867 120),(R u120 Z2867 120)⟩⟩,⟨⟨Z178,Z4211,Z7747,Z178⟩,⟨Z1095,(R (R Z5118 u38 38) u102 102),Z1095,Z1095⟩,⟨Z2199,Z6190,Z2199,Z2199⟩,⟨(R u124 Z3100 124),Z6861,(R u124 Z3100 124),(R u124 Z3100 124)⟩⟩,⟨⟨Z363,(R Z4516 u100 100),Z363,Z363⟩,⟨Z1337,(R Z5327 u20 20),Z1337,Z1337⟩,⟨(R u109 Z2326 109),(R Z6356 u88 88),(R u109 Z2326 109),(R u109 Z2326 109)⟩,⟨Z3467,Z7185,Z3467,Z3467⟩⟩,⟨⟨Z545,(R Z4785 u20 20),Z545,Z545⟩,⟨(R u29 Z1502 29),(R Z5545 u100 100),(R u29 Z1502 29),(R u29 Z1502 29)⟩,⟨(R u49 Z2530 49),Z6526,(R u49 Z2530 49),(R u49 Z2530 49)⟩,⟨Z3737,Z7377,Z3737,Z3737⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z4062,Z7498,(R u1 Z36 1)⟩,⟨(R Z906 u20 20),(R Z5002 u100 100),(R Z906 u20 20),(R Z906 u20 20)⟩,⟨(R (R u39 (R Z2003 u35 35) 39) u47 47),Z6058,(R (R u39 (R Z2003 u35 35) 39) u47 47),(R (R u39 (R Z2003 u35 35) 39) u47 47)⟩,⟨(R u49 Z2895 49),(R (R Z6779 u16 16) u80 80),(R u49 Z2895 49),(R u49 Z2895 49)⟩⟩,⟨⟨(R u65 Z233 65),(R Z4270 u20 20),(R Z7781 u35 35),(R u65 Z233 65)⟩,⟨(R Z1144 u88 88),Z5173,(R Z1144 u88 88),(R Z1144 u88 88)⟩,⟨Z2236,Z6238,Z2236,Z2236⟩,⟨(R u63 (R (R (R Z3235 u31 31) u47 47) u61 61) 63),Z6894,(R u63 (R (R (R Z3235 u31 31) u47 47) u61 61) 63),(R u63 (R (R (R Z3235 u31 31) u47 47) u61 61) 63)⟩⟩,⟨⟨(R (R Z405 u80 80) u88 88),(R Z4562 u100 100),(R (R Z405 u80 80) u88 88),(R (R Z405 u80 80) u88 88)⟩,⟨(R u27 Z1364 27),(R Z5367 u20 20),(R u27 Z1364 27),(R u27 Z1364 27)⟩,⟨Z2435,Z6392,Z2435,Z2435⟩,⟨Z3545,Z7205,Z3545,Z3545⟩⟩,⟨⟨Z575,(R Z4816 u100 100),Z575,Z575⟩,⟨(R u93 Z1582 93),(R (R Z5619 u38 38) u102 102),(R u93 Z1582 93),(R u93 Z1582 93)⟩,⟨(R u49 Z2577 49),Z6562,(R u49 Z2577 49),(R u49 Z2577 49)⟩,⟨Z3793,(R (R Z7413 u16 16) u80 80),Z3793,Z3793⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z4098,Z7613,(R u65 Z68 65)⟩,⟨Z968,Z5059,Z968,Z968⟩,⟨(R u109 Z2128 109),Z6094,(R u109 Z2128 109),(R u109 Z2128 109)⟩,⟨(R u124 Z2986 124),Z6805,(R u124 Z2986 124),(R u124 Z2986 124)⟩⟩,⟨⟨Z290,(R (R Z4335 u38 38) u102 102),Z7826,Z290⟩,⟨(R Z1174 u31 31),Z5217,(R Z1174 u31 31),(R Z1174 u31 31)⟩,⟨Z2260,Z6288,Z2260,Z2260⟩,⟨Z3323,(R Z6992 u35 35),Z3323,Z3323⟩⟩,⟨⟨Z483,Z4653,Z483,Z483⟩,⟨Z1450,Z5425,Z1450,Z1450⟩,⟨(R Z2486 u80 80),Z6428,(R Z2486 u80 80),(R Z2486 u80 80)⟩,⟨Z3596,(R Z7259 u35 35),Z3596,Z3596⟩⟩,⟨⟨Z606,(R (R Z4870 u38 38) u102 102),Z606,Z606⟩,⟨(R (R Z1657 u80 80) u88 88),(R (R (R Z5755 u38 38) u100 100) u102 102),(R (R Z1657 u80 80) u88 88),(R (R Z1657 u80 80) u88 88)⟩,⟨(R (R Z2651 u20 20) u56 56),Z6604,(R (R Z2651 u20 20) u56 56),(R (R Z2651 u20 20) u56 56)⟩,⟨Z3847,(R (R Z7434 u16 16) u80 80),Z3847,Z3847⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),Z4162,(R Z7697 u35 35),(R u65 Z125 65)⟩,⟨Z1035,Z5089,Z1035,Z1035⟩,⟨Z2171,Z6144,Z2171,Z2171⟩,⟨(R u124 Z3084 124),Z6842,(R u124 Z3084 124),(R u124 Z3084 124)⟩⟩,⟨⟨Z332,Z4402,Z332,Z332⟩,⟨(R u93 Z1287 93),(R (R (R Z5268 u38 38) u100 100) u102 102),(R u93 Z1287 93),(R u93 Z1287 93)⟩,⟨(R u45 Z2306 45),(R (R (R Z6316 u16 16) u35 35) u80 80),(R u45 Z2306 45),(R u45 Z2306 45)⟩,⟨Z3382,(R (R Z7077 u16 16) u80 80),Z3382,Z3382⟩⟩,⟨⟨Z505,Z4754,Z505,Z505⟩,⟨(R u93 Z1486 93),(R (R Z5476 u38 38) u102 102),(R u93 Z1486 93),(R u93 Z1486 93)⟩,⟨(R u113 Z2511 113),(R Z6474 u88 88),(R u113 Z2511 113),(R u113 Z2511 113)⟩,⟨Z3684,Z7317,Z3684,Z3684⟩⟩,⟨⟨Z671,(R Z4927 u100 100),Z671,Z671⟩,⟨(R (R Z1760 u100 100) u102 102),Z5976,(R (R Z1760 u100 100) u102 102),(R (R Z1760 u100 100) u102 102)⟩,⟨(R u113 Z2720 113),Z6676,(R u113 Z2720 113),(R u113 Z2720 113)⟩,⟨Z3885,(R (R Z7452 u16 16) u80 80),Z3885,Z3885⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R (R Z4015 u38 38) u102 102),(R (R Z7474 u16 16) u80 80),(R u65 Z23 65)⟩,⟨Z776,Z4968,Z776,Z776⟩,⟨(R Z1840 u35 35),Z6022,(R Z1840 u35 35),(R Z1840 u35 35)⟩,⟨(R u120 Z2872 120),(R (R Z6749 u16 16) u80 80),(R u120 Z2872 120),(R u120 Z2872 120)⟩⟩,⟨⟨Z188,(R (R Z4219 u38 38) u102 102),Z7754,Z188⟩,⟨Z1105,(R Z5138 u100 100),Z1105,Z1105⟩,⟨(R Z2212 u47 47),(R Z6200 u35 35),(R Z2212 u47 47),(R Z2212 u47 47)⟩,⟨(R u124 Z3104 124),Z6866,(R u124 Z3104 124),(R u124 Z3104 124)⟩⟩,⟨⟨Z372,Z4526,Z372,Z372⟩,⟨Z1348,(R Z5333 u20 20),Z1348,Z1348⟩,⟨(R u62 (R u45 Z2332 45) 62),Z6364,(R u62 (R u45 Z2332 45) 62),(R u62 (R u45 Z2332 45) 62)⟩,⟨Z3493,(R (R Z7191 u16 16) u80 80),Z3493,Z3493⟩⟩,⟨⟨(R Z559 u91 91),(R (R (R Z4790 u20 20) u38 38) u102 102),(R Z559 u91 91),(R Z559 u91 91)⟩,⟨(R u29 Z1506 29),Z5566,(R u29 Z1506 29),(R u29 Z1506 29)⟩,⟨(R u113 Z2550 113),(R Z6536 u35 35),(R u113 Z2550 113),(R u113 Z2550 113)⟩,⟨Z3758,(R (R (R Z7399 u16 16) u80 80) u88 88),Z3758,Z3758⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z4072,(R Z7532 u35 35),(R u1 Z40 1)⟩,⟨Z922,Z5007,Z922,Z922⟩,⟨(R u39 Z2039 39),(R Z6068 u35 35),(R u39 Z2039 39),(R u39 Z2039 39)⟩,⟨(R u113 Z2933 113),(R (R (R Z6784 u16 16) u35 35) u80 80),(R u113 Z2933 113),(R u113 Z2933 113)⟩⟩,⟨⟨Z255,(R Z4286 u20 20),(R Z7786 u35 35),Z255⟩,⟨Z1148,(R Z5197 u20 20),Z1148,Z1148⟩,⟨Z2240,(R Z6246 u88 88),Z2240,Z2240⟩,⟨(R u63 (R u62 Z3268 62) 63),(R (R Z6932 u16 16) u80 80),(R u63 (R u62 Z3268 62) 63),(R u63 (R u62 Z3268 62) 63)⟩⟩,⟨⟨(R u65 Z441 65),(R Z4568 u100 100),(R u65 Z441 65),(R u65 Z441 65)⟩,⟨(R u27 Z1374 27),(R (R Z5376 u20 20) u100 100),(R u27 Z1374 27),(R u27 Z1374 27)⟩,⟨(R (R Z2459 u16 16) u47 47),(R Z6401 u88 88),(R (R Z2459 u16 16) u47 47),(R (R Z2459 u16 16) u47 47)⟩,⟨Z3563,Z7224,Z3563,Z3563⟩⟩,⟨⟨Z585,Z4827,Z585,Z585⟩,⟨Z1617,Z5638,Z1617,Z1617⟩,⟨(R u113 Z2603 113),(R Z6574 u35 35),(R u113 Z2603 113),(R u113 Z2603 113)⟩,⟨Z3800,(R (R Z7418 u16 16) u80 80),Z3800,Z3800⟩⟩⟩,⟨⟨⟨Z87,Z4123,(R Z7635 u88 88),Z87⟩,⟨Z985,(R (R Z5064 u38 38) u102 102),Z985,Z985⟩,⟨Z2146,(R (R Z6110 u16 16) u80 80),Z2146,Z2146⟩,⟨Z2999,(R (R Z6820 u35 35) u88 88),Z2999,Z2999⟩⟩,⟨⟨(R Z297 u102 102),Z4350,Z7847,(R Z297 u102 102)⟩,⟨(R Z1196 u88 88),(R (R Z5226 u38 38) u102 102),(R Z1196 u88 88),(R Z1196 u88 88)⟩,⟨(R u124 Z2271 124),(R (R Z6298 u16 16) u80 80),(R u124 Z2271 124),(R u124 Z2271 124)⟩,⟨Z3335,(R Z7008 u35 35),Z3335,Z3335⟩⟩,⟨⟨Z491,Z4733,Z491,Z491⟩,⟨(R u124 Z1454 124),(R (R Z5434 u38 38) u102 102),(R u124 Z1454 124),(R u124 Z1454 124)⟩,⟨(R u49 Z2494 49),Z6442,(R u49 Z2494 49),(R u49 Z2494 49)⟩,⟨Z3616,Z7291,Z3616,Z3616⟩⟩,⟨⟨(R Z613 u80 80),(R Z4905 u20 20),(R Z613 u80 80),(R Z613 u80 80)⟩,⟨(R u49 (R u1 Z1679 1) 49),(R (R Z5802 u38 38) u102 102),(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u124 (R u120 Z2659 120) 124),Z6614,(R u124 (R u120 Z2659 120) 124),(R u124 (R u120 Z2659 120) 124)⟩,⟨Z3868,(R (R Z7438 u16 16) u80 80),Z3868,Z3868⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z4168,Z7705,(R u65 Z129 65)⟩,⟨(R Z1040 u88 88),Z5095,(R Z1040 u88 88),(R Z1040 u88 88)⟩,⟨Z2178,Z6156,Z2178,Z2178⟩,⟨(R u124 Z3088 124),Z6847,(R u124 Z3088 124),(R u124 Z3088 124)⟩⟩,⟨⟨Z347,(R Z4430 u100 100),Z347,Z347⟩,⟨Z1310,(R (R Z5278 u38 38) u102 102),Z1310,Z1310⟩,⟨(R u109 Z2314 109),(R (R Z6326 u16 16) u80 80),(R u109 Z2314 109),(R u109 Z2314 109)⟩,⟨Z3434,(R Z7107 u88 88),Z3434,Z3434⟩⟩,⟨⟨Z509,(R (R Z4759 u38 38) u102 102),Z509,Z509⟩,⟨(R u93 Z1490 93),Z5510,(R u93 Z1490 93),(R u93 Z1490 93)⟩,⟨(R u113 Z2515 113),(R Z6484 u88 88),(R u113 Z2515 113),(R u113 Z2515 113)⟩,⟨Z3710,(R Z7332 u88 88),Z3710,Z3710⟩⟩,⟨⟨Z696,Z4932,Z696,Z696⟩,⟨Z1811,Z5986,Z1811,Z1811⟩,⟨(R u120 Z2764 120),Z6696,(R u120 Z2764 120),(R u120 Z2764 120)⟩,⟨Z3976,(R (R (R Z7456 u16 16) u35 35) u80 80),Z3976,Z3976⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z4027,(R (R Z7480 u16 16) u80 80),(R u65 Z27 65)⟩,⟨(R u49 (R u1 Z850 1) 49),Z4973,(R u49 (R u1 Z850 1) 49),(R u49 (R u1 Z850 1) 49)⟩,⟨(R (R Z1920 u102 102) u103 103),Z6038,(R (R Z1920 u102 102) u103 103),(R (R Z1920 u102 102) u103 103)⟩,⟨(R u120 Z2880 120),Z6763,(R u120 Z2880 120),(R u120 Z2880 120)⟩⟩,⟨⟨(R Z192 u100 100),Z4233,(R Z7769 u35 35),(R Z192 u100 100)⟩,⟨Z1114,Z5143,Z1114,Z1114⟩,⟨Z2219,Z6210,Z2219,Z2219⟩,⟨(R u62 (R Z3180 u61 61) 62),Z6870,(R u62 (R Z3180 u61 61) 62),(R u62 (R Z3180 u61 61) 62)⟩⟩,⟨⟨Z380,Z4531,Z380,Z380⟩,⟨Z1354,(R (R Z5342 u20 20) u100 100),Z1354,Z1354⟩,⟨(R u62 (R u45 Z2339 45) 62),Z6376,(R u62 (R u45 Z2339 45) 62),(R u62 (R u45 Z2339 45) 62)⟩,⟨Z3500,(R (R Z7195 u16 16) u80 80),Z3500,Z3500⟩⟩,⟨⟨(R Z563 u91 91),Z4800,(R Z563 u91 91),(R Z563 u91 91)⟩,⟨(R u62 (R u29 Z1510 29) 62),(R (R Z5599 u38 38) u102 102),(R u62 (R u29 Z1510 29) 62),(R u62 (R u29 Z1510 29) 62)⟩,⟨(R u113 Z2554 113),Z6544,(R u113 Z2554 113),(R u113 Z2554 113)⟩,⟨Z3762,(R (R Z7403 u16 16) u80 80),Z3762,Z3762⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),(R Z4082 u100 100),(R Z7577 u88 88),(R u1 Z44 1)⟩,⟨Z927,(R (R Z5022 u38 38) u102 102),Z927,Z927⟩,⟨(R (R (R Z2078 u100 100) u102 102) u103 103),Z6076,(R (R (R Z2078 u100 100) u102 102) u103 103),(R (R (R Z2078 u100 100) u102 102) u103 103)⟩,⟨Z2946,(R (R Z6788 u16 16) u80 80),Z2946,Z2946⟩⟩,⟨⟨(R Z270 u38 38),Z4313,Z7802,(R Z270 u38 38)⟩,⟨Z1155,(R Z5202 u20 20),Z1155,Z1155⟩,⟨Z2244,(R Z6260 u35 35),Z2244,Z2244⟩,⟨(R u124 (R u120 Z3308 120) 124),(R (R Z6938 u16 16) u80 80),(R u124 (R u120 Z3308 120) 124),(R u124 (R u120 Z3308 120) 124)⟩⟩,⟨⟨Z459,(R (R Z4596 u38 38) u102 102),Z459,Z459⟩,⟨(R (R u27 Z1382 27) u31 31),(R (R (R Z5385 u20 20) u38 38) u102 102),(R (R u27 Z1382 27) u31 31),(R (R u27 Z1382 27) u31 31)⟩,⟨Z2469,Z6410,Z2469,Z2469⟩,⟨Z3570,(R Z7239 u35 35),Z3570,Z3570⟩⟩,⟨⟨(R Z590 u16 16),Z4833,(R Z590 u16 16),(R Z590 u16 16)⟩,⟨(R (R Z1629 u16 16) u31 31),(R Z5712 u100 100),(R (R Z1629 u16 16) u31 31),(R (R Z1629 u16 16) u31 31)⟩,⟨(R u113 Z2613 113),(R Z6582 u35 35),(R u113 Z2613 113),(R u113 Z2613 113)⟩,⟨Z3814,(R (R (R Z7423 u16 16) u80 80) u88 88),Z3814,Z3814⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z4146,(R (R Z7653 u35 35) u88 88),(R u1 Z91 1)⟩,⟨Z1018,(R Z5074 u20 20),Z1018,Z1018⟩,⟨Z2156,Z6118,Z2156,Z2156⟩,⟨(R u63 (R u27 Z3018 27) 63),Z6829,(R u63 (R u27 Z3018 27) 63),(R u63 (R u27 Z3018 27) 63)⟩⟩,⟨⟨Z308,Z4379,Z308,Z308⟩,⟨Z1203,(R Z5237 u100 100),Z1203,Z1203⟩,⟨(R u124 Z2278 124),(R (R (R Z6304 u16 16) u80 80) u88 88),(R u124 Z2278 124),(R u124 Z2278 124)⟩,⟨Z3352,(R (R Z7069 u16 16) u80 80),Z3352,Z3352⟩⟩,⟨⟨Z497,Z4737,Z497,Z497⟩,⟨(R u124 Z1458 124),Z5457,(R u124 Z1458 124),(R u124 Z1458 124)⟩,⟨(R u49 Z2502 49),(R Z6454 u88 88),(R u49 Z2502 49),(R u49 Z2502 49)⟩,⟨Z3620,(R (R Z7299 u16 16) u80 80),Z3620,Z3620⟩⟩,⟨⟨(R Z617 u80 80),(R (R Z4912 u38 38) u102 102),(R Z617 u80 80),(R Z617 u80 80)⟩,⟨(R u113 (R u65 Z1705 65) 113),Z5958,(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u120 Z2667 120),Z6630,(R u120 Z2667 120),(R u120 Z2667 120)⟩,⟨Z3876,(R (R Z7443 u16 16) u80 80),Z3876,Z3876⟩⟩⟩,⟨⟨⟨(R Z162 u20 20),(R Z4190 u20 20),(R Z7734 u35 35),(R Z162 u20 20)⟩,⟨(R u29 Z1057 29),Z5104,(R u29 Z1057 29),(R u29 Z1057 29)⟩,⟨Z2183,Z6172,Z2183,Z2183⟩,⟨(R u124 Z3092 124),(R Z6851 u35 35),(R u124 Z3092 124),(R u124 Z3092 124)⟩⟩,⟨⟨(R Z351 u103 103),Z4442,(R Z351 u103 103),(R Z351 u103 103)⟩,⟨Z1323,Z5298,Z1323,Z1323⟩,⟨(R u109 Z2318 109),(R (R Z6336 u16 16) u80 80),(R u109 Z2318 109),(R u109 Z2318 109)⟩,⟨Z3454,(R Z7138 u35 35),Z3454,Z3454⟩⟩,⟨⟨(R u27 Z518 27),Z4770,(R u27 Z518 27),(R u27 Z518 27)⟩,⟨(R u93 Z1494 93),Z5515,(R u93 Z1494 93),(R u93 Z1494 93)⟩,⟨(R u113 Z2521 113),Z6496,(R u113 Z2521 113),(R u113 Z2521 113)⟩,⟨Z3719,(R Z7353 u35 35),Z3719,Z3719⟩⟩,⟨⟨(R Z720 u80 80),(R (R Z4942 u20 20) u100 100),(R Z720 u80 80),(R Z720 u80 80)⟩,⟨(R Z1815 u100 100),(R Z5994 u35 35),(R Z1815 u100 100),(R Z1815 u100 100)⟩,⟨(R u63 (R u39 Z2801 39) 63),Z6721,(R u63 (R u39 Z2801 39) 63),(R u63 (R u39 Z2801 39) 63)⟩,⟨Z3983,(R (R (R Z7460 u16 16) u35 35) u80 80),Z3983,Z3983⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z4006,(R (R Z7466 u16 16) u80 80),(R u1 Z8 1)⟩,⟨(R (R (R Z747 u16 16) u31 31) u47 47),Z4952,(R (R (R Z747 u16 16) u31 31) u47 47),(R (R (R Z747 u16 16) u31 31) u47 47)⟩,⟨Z1832,Z6004,Z1832,Z1832⟩,⟨(R u120 Z2817 120),Z6735,(R u120 Z2817 120),(R u120 Z2817 120)⟩⟩,⟨⟨Z172,Z4202,Z7741,Z172⟩,⟨(R u93 Z1082 93),Z5110,(R u93 Z1082 93),(R u93 Z1082 93)⟩,⟨Z2188,Z6180,Z2188,Z2188⟩,⟨(R u124 Z3097 124),Z6856,(R u124 Z3097 124),(R u124 Z3097 124)⟩⟩,⟨⟨Z357,Z4450,Z357,Z357⟩,⟨Z1332,(R (R (R Z5318 u20 20) u38 38) u102 102),Z1332,Z1332⟩,⟨(R u109 Z2323 109),Z6350,(R u109 Z2323 109),(R u109 Z2323 109)⟩,⟨Z3463,Z7174,Z3463,Z3463⟩⟩,⟨⟨Z539,Z4777,Z539,Z539⟩,⟨(R u93 Z1499 93),Z5536,(R u93 Z1499 93),(R u93 Z1499 93)⟩,⟨(R u49 Z2527 49),Z6508,(R u49 Z2527 49),(R u49 Z2527 49)⟩,⟨Z3729,(R Z7364 u35 35),Z3729,Z3729⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z4055,(R (R Z7487 u16 16) u80 80),(R u65 Z32 65)⟩,⟨Z883,Z4984,Z883,Z883⟩,⟨(R (R u39 (R Z1999 u35 35) 39) u47 47),Z6052,(R (R u39 (R Z1999 u35 35) 39) u47 47),(R (R u39 (R Z1999 u35 35) 39) u47 47)⟩,⟨(R u120 (R Z2890 u88 88) 120),Z6772,(R u120 (R Z2890 u88 88) 120),(R u120 (R Z2890 u88 88) 120)⟩⟩,⟨⟨(R u65 Z221 65),(R Z4258 u20 20),(R Z7776 u35 35),(R u65 Z221 65)⟩,⟨Z1140,(R (R Z5159 u38 38) u102 102),Z1140,Z1140⟩,⟨Z2231,(R (R Z6233 u16 16) u80 80),Z2231,Z2231⟩,⟨(R u63 (R (R Z3232 u47 47) u61 61) 63),Z6882,(R u63 (R (R Z3232 u47 47) u61 61) 63),(R u63 (R (R Z3232 u47 47) u61 61) 63)⟩⟩,⟨⟨(R Z402 u88 88),(R (R (R Z4554 u38 38) u100 100) u102 102),(R Z402 u88 88),(R Z402 u88 88)⟩,⟨Z1359,(R (R Z5363 u20 20) u100 100),Z1359,Z1359⟩,⟨(R u109 Z2409 109),Z6386,(R u109 Z2409 109),(R u109 Z2409 109)⟩,⟨Z3527,(R (R Z7201 u16 16) u80 80),Z3527,Z3527⟩⟩,⟨⟨Z569,Z4808,Z569,Z569⟩,⟨(R u93 Z1532 93),(R Z5610 u100 100),(R u93 Z1532 93),(R u93 Z1532 93)⟩,⟨Z2574,Z6556,Z2574,Z2574⟩,⟨Z3769,(R (R Z7410 u16 16) u80 80),Z3769,Z3769⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),(R (R Z4088 u38 38) u102 102),(R Z7604 u35 35),(R u65 Z65 65)⟩,⟨Z934,Z5042,Z934,Z934⟩,⟨(R u109 Z2116 109),Z6086,(R u109 Z2116 109),(R u109 Z2116 109)⟩,⟨(R Z2970 u60 60),(R Z6797 u35 35),(R Z2970 u60 60),(R Z2970 u60 60)⟩⟩,⟨⟨Z284,Z4328,Z7818,Z284⟩,⟨Z1167,(R (R Z5213 u38 38) u102 102),Z1167,Z1167⟩,⟨Z2253,Z6276,Z2253,Z2253⟩,⟨Z3319,Z6951,Z3319,Z3319⟩⟩,⟨⟨Z475,(R (R Z4604 u38 38) u102 102),Z475,Z475⟩,⟨(R u27 Z1416 27),(R Z5421 u100 100),(R u27 Z1416 27),(R u27 Z1416 27)⟩,⟨(R Z2483 u80 80),Z6422,(R Z2483 u80 80),(R Z2483 u80 80)⟩,⟨Z3589,Z7250,Z3589,Z3589⟩⟩,⟨⟨Z599,(R (R (R Z4859 u38 38) u100 100) u102 102),Z599,Z599⟩,⟨(R Z1654 u88 88),Z5733,(R Z1654 u88 88),(R Z1654 u88 88)⟩,⟨Z2626,(R Z6592 u35 35),Z2626,Z2626⟩,⟨Z3842,(R (R (R Z7430 u16 16) u80 80) u88 88),Z3842,Z3842⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),(R (R Z4154 u38 38) u102 102),(R Z7688 u35 35),(R u65 Z116 65)⟩,⟨Z1029,(R Z5082 u20 20),Z1029,Z1029⟩,⟨Z2164,Z6138,Z2164,Z2164⟩,⟨(R u124 Z3080 124),(R Z6839 u35 35),(R u124 Z3080 124),(R u124 Z3080 124)⟩⟩,⟨⟨Z328,(R (R Z4387 u38 38) u102 102),Z328,Z328⟩,⟨Z1254,(R (R Z5259 u38 38) u102 102),Z1254,Z1254⟩,⟨(R Z2290 u100 100),(R (R Z6312 u16 16) u80 80),(R Z2290 u100 100),(R Z2290 u100 100)⟩,⟨Z3373,(R (R Z7074 u16 16) u80 80),Z3373,Z3373⟩⟩,⟨⟨Z502,Z4744,Z502,Z502⟩,⟨(R (R (R u29 Z1483 29) u31 31) u61 61),(R Z5467 u100 100),(R (R (R u29 Z1483 29) u31 31) u61 61),(R (R (R u29 Z1483 29) u31 31) u61 61)⟩,⟨(R u113 Z2508 113),(R Z6464 u88 88),(R u113 Z2508 113),(R u113 Z2508 113)⟩,⟨Z3656,Z7307,Z3656,Z3656⟩⟩,⟨⟨(R u109 (R u93 Z660 93) 109),Z4923,(R u109 (R u93 Z660 93) 109),(R u109 (R u93 Z660 93) 109)⟩,⟨Z1736,(R (R Z5970 u16 16) u80 80),Z1736,Z1736⟩,⟨(R u113 Z2708 113),Z6648,(R u113 Z2708 113),(R u113 Z2708 113)⟩,⟨Z3882,(R (R Z7448 u16 16) u80 80),Z3882,Z3882⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R Z4011 u100 100),(R (R Z7470 u16 16) u80 80),(R u65 Z20 65)⟩,⟨(R Z772 u80 80),Z4960,(R Z772 u80 80),(R Z772 u80 80)⟩,⟨Z1836,Z6016,Z1836,Z1836⟩,⟨(R u120 Z2868 120),Z6741,(R u120 Z2868 120),(R u120 Z2868 120)⟩⟩,⟨⟨Z179,(R Z4215 u100 100),Z7748,Z179⟩,⟨Z1096,Z5120,Z1096,Z1096⟩,⟨Z2205,Z6192,Z2205,Z2205⟩,⟨(R u124 Z3101 124),Z6862,(R u124 Z3101 124),(R u124 Z3101 124)⟩⟩,⟨⟨Z365,(R (R Z4518 u38 38) u102 102),Z365,Z365⟩,⟨Z1341,(R Z5329 u20 20),Z1341,Z1341⟩,⟨(R u109 Z2328 109),Z6358,(R u109 Z2328 109),(R u109 Z2328 109)⟩,⟨Z3488,Z7186,Z3488,Z3488⟩⟩,⟨⟨Z547,(R Z4786 u20 20),Z547,Z547⟩,⟨(R u29 Z1503 29),(R (R Z5552 u38 38) u102 102),(R u29 Z1503 29),(R u29 Z1503 29)⟩,⟨(R u49 Z2531 49),Z6528,(R u49 Z2531 49),(R u49 Z2531 49)⟩,⟨Z3739,Z7378,Z3739,Z3739⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z4064,Z7499,(R u1 Z37 1)⟩,⟨(R Z907 u20 20),(R (R Z5003 u38 38) u102 102),(R Z907 u20 20),(R Z907 u20 20)⟩,⟨Z2030,Z6062,Z2030,Z2030⟩,⟨(R u113 Z2921 113),(R (R (R Z6781 u16 16) u80 80) u88 88),(R u113 Z2921 113),(R u113 Z2921 113)⟩⟩,⟨⟨Z244,(R Z4272 u20 20),(R Z7782 u35 35),Z244⟩,⟨(R Z1145 u88 88),Z5178,(R Z1145 u88 88),(R Z1145 u88 88)⟩,⟨Z2237,Z6240,Z2237,Z2237⟩,⟨(R u63 (R (R (R Z3237 u31 31) u47 47) u61 61) 63),(R (R Z6902 u16 16) u80 80),(R u63 (R (R (R Z3237 u31 31) u47 47) u61 61) 63),(R u63 (R (R (R Z3237 u31 31) u47 47) u61 61) 63)⟩⟩,⟨⟨(R u1 Z408 1),(R Z4563 u100 100),(R u1 Z408 1),(R u1 Z408 1)⟩,⟨(R u27 Z1368 27),(R Z5368 u20 20),(R u27 Z1368 27),(R u27 Z1368 27)⟩,⟨(R Z2456 u47 47),Z6394,(R Z2456 u47 47),(R Z2456 u47 47)⟩,⟨Z3546,Z7208,Z3546,Z3546⟩⟩,⟨⟨Z579,(R (R Z4817 u38 38) u102 102),Z579,Z579⟩,⟨(R u93 Z1593 93),(R (R Z5620 u38 38) u102 102),(R u93 Z1593 93),(R u93 Z1593 93)⟩,⟨(R u49 Z2579 49),Z6566,(R u49 Z2579 49),(R u49 Z2579 49)⟩,⟨Z3794,(R (R (R Z7414 u16 16) u35 35) u80 80),Z3794,Z3794⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z4099,Z7617,(R u65 Z69 65)⟩,⟨Z969,Z5060,Z969,Z969⟩,⟨Z2133,Z6096,Z2133,Z2133⟩,⟨(R u124 Z2987 124),Z6817,(R u124 Z2987 124),(R u124 Z2987 124)⟩⟩,⟨⟨Z294,(R (R Z4336 u38 38) u102 102),Z7832,Z294⟩,⟨Z1192,Z5222,Z1192,Z1192⟩,⟨(R Z2265 u60 60),(R (R Z6293 u16 16) u80 80),(R Z2265 u60 60),(R Z2265 u60 60)⟩,⟨Z3328,Z6994,Z3328,Z3328⟩⟩,⟨⟨Z486,Z4655,Z486,Z486⟩,⟨Z1451,Z5426,Z1451,Z1451⟩,⟨(R Z2487 u80 80),Z6432,(R Z2487 u80 80),(R Z2487 u80 80)⟩,⟨Z3613,Z7272,Z3613,Z3613⟩⟩,⟨⟨Z607,(R (R Z4871 u38 38) u102 102),Z607,Z607⟩,⟨(R (R Z1658 u80 80) u88 88),(R (R (R Z5756 u38 38) u100 100) u102 102),(R (R Z1658 u80 80) u88 88),(R (R Z1658 u80 80) u88 88)⟩,⟨(R (R Z2652 u20 20) u60 60),Z6606,(R (R Z2652 u20 20) u60 60),(R (R Z2652 u20 20) u60 60)⟩,⟨Z3854,(R (R (R Z7435 u16 16) u35 35) u80 80),Z3854,Z3854⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z4163,(R Z7698 u35 35),(R u65 Z126 65)⟩,⟨(R Z1036 u88 88),Z5091,(R Z1036 u88 88),(R Z1036 u88 88)⟩,⟨Z2175,Z6146,Z2175,Z2175⟩,⟨(R u124 Z3085 124),Z6843,(R u124 Z3085 124),(R u124 Z3085 124)⟩⟩,⟨⟨Z334,Z4426,Z334,Z334⟩,⟨(R u93 Z1299 93),(R Z5270 u100 100),(R u93 Z1299 93),(R u93 Z1299 93)⟩,⟨(R u45 Z2310 45),(R (R Z6318 u16 16) u80 80),(R u45 Z2310 45),(R u45 Z2310 45)⟩,⟨Z3395,(R (R Z7078 u16 16) u80 80),Z3395,Z3395⟩⟩,⟨⟨Z506,Z4755,Z506,Z506⟩,⟨(R u93 Z1487 93),Z5488,(R u93 Z1487 93),(R u93 Z1487 93)⟩,⟨(R u113 Z2512 113),(R Z6476 u88 88),(R u113 Z2512 113),(R u113 Z2512 113)⟩,⟨Z3694,Z7318,Z3694,Z3694⟩⟩,⟨⟨(R Z692 u16 16),(R (R Z4928 u38 38) u102 102),(R Z692 u16 16),(R Z692 u16 16)⟩,⟨(R (R Z1761 u100 100) u102 102),Z5978,(R (R Z1761 u100 100) u102 102),(R (R Z1761 u100 100) u102 102)⟩,⟨Z2731,Z6680,Z2731,Z2731⟩,⟨Z3886,(R (R (R Z7453 u16 16) u35 35) u80 80),Z3886,Z3886⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R (R Z4016 u38 38) u102 102),(R (R Z7475 u16 16) u80 80),(R u65 Z24 65)⟩,⟨(R u49 (R u1 Z840 1) 49),(R Z4969 u100 100),(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨(R u45 (R u39 Z1885 39) 45),Z6024,(R u45 (R u39 Z1885 39) 45),(R u45 (R u39 Z1885 39) 45)⟩,⟨(R u120 Z2874 120),(R Z6755 u35 35),(R u120 Z2874 120),(R u120 Z2874 120)⟩⟩,⟨⟨(R Z189 u100 100),(R (R Z4220 u38 38) u102 102),Z7757,(R Z189 u100 100)⟩,⟨Z1107,(R (R Z5139 u38 38) u102 102),Z1107,Z1107⟩,⟨(R (R Z2214 u35 35) u47 47),Z6202,(R (R Z2214 u35 35) u47 47),(R (R Z2214 u35 35) u47 47)⟩,⟨(R u109 (R u93 Z3150 93) 109),Z6867,(R u109 (R u93 Z3150 93) 109),(R u109 (R u93 Z3150 93) 109)⟩⟩,⟨⟨(R Z374 u16 16),Z4527,(R Z374 u16 16),(R Z374 u16 16)⟩,⟨Z1349,(R Z5334 u20 20),Z1349,Z1349⟩,⟨(R u45 Z2333 45),(R Z6366 u35 35),(R u45 Z2333 45),(R u45 Z2333 45)⟩,⟨Z3495,(R (R Z7192 u16 16) u80 80),Z3495,Z3495⟩⟩,⟨⟨Z560,(R Z4792 u20 20),Z560,Z560⟩,⟨(R u62 (R u29 Z1507 29) 62),Z5567,(R u62 (R u29 Z1507 29) 62),(R u62 (R u29 Z1507 29) 62)⟩,⟨(R u113 Z2551 113),Z6538,(R u113 Z2551 113),(R u113 Z2551 113)⟩,⟨Z3759,(R (R Z7400 u16 16) u80 80),Z3759,Z3759⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z4078,(R Z7533 u35 35),(R u1 Z41 1)⟩,⟨Z923,(R (R (R Z5012 u38 38) u100 100) u102 102),Z923,Z923⟩,⟨Z2048,Z6070,Z2048,Z2048⟩,⟨(R u113 Z2934 113),(R (R Z6785 u16 16) u80 80),(R u113 Z2934 113),(R u113 Z2934 113)⟩⟩,⟨⟨Z258,(R Z4288 u20 20),(R Z7793 u35 35),Z258⟩,⟨Z1149,(R (R Z5198 u20 20) u100 100),Z1149,Z1149⟩,⟨Z2241,Z6250,Z2241,Z2241⟩,⟨(R u63 Z3274 63),(R (R (R Z6934 u16 16) u80 80) u88 88),(R u63 Z3274 63),(R u63 Z3274 63)⟩⟩,⟨⟨(R u65 Z446 65),(R (R Z4593 u38 38) u102 102),(R u65 Z446 65),(R u65 Z446 65)⟩,⟨(R u27 Z1376 27),(R (R Z5377 u20 20) u100 100),(R u27 Z1376 27),(R u27 Z1376 27)⟩,⟨(R (R Z2460 u16 16) u47 47),(R Z6402 u88 88),(R (R Z2460 u16 16) u47 47),(R (R Z2460 u16 16) u47 47)⟩,⟨Z3564,Z7225,Z3564,Z3564⟩⟩,⟨⟨(R Z586 u16 16),(R Z4828 u100 100),(R Z586 u16 16),(R Z586 u16 16)⟩,⟨Z1624,(R (R (R Z5708 u38 38) u100 100) u102 102),Z1624,Z1624⟩,⟨(R u113 Z2604 113),(R Z6576 u35 35),(R u113 Z2604 113),(R u113 Z2604 113)⟩,⟨Z3810,(R (R Z7419 u16 16) u80 80),Z3810,Z3810⟩⟩⟩,⟨⟨⟨Z88,(R Z4126 u20 20),(R (R Z7643 u35 35) u88 88),Z88⟩,⟨(R Z986 u91 91),Z5066,(R Z986 u91 91),(R Z986 u91 91)⟩,⟨Z2150,(R (R Z6112 u16 16) u80 80),Z2150,Z2150⟩,⟨(R u63 Z3011 63),(R Z6822 u88 88),(R u63 Z3011 63),(R u63 Z3011 63)⟩⟩,⟨⟨(R Z298 u102 102),Z4351,(R Z298 u102 102),(R Z298 u102 102)⟩,⟨(R Z1197 u88 88),Z5228,(R Z1197 u88 88),(R Z1197 u88 88)⟩,⟨Z2272,(R (R Z6300 u16 16) u80 80),Z2272,Z2272⟩,⟨Z3337,Z7016,Z3337,Z3337⟩⟩,⟨⟨Z492,Z4734,Z492,Z492⟩,⟨(R u124 Z1455 124),Z5436,(R u124 Z1455 124),(R u124 Z1455 124)⟩,⟨(R u49 Z2496 49),Z6444,(R u49 Z2496 49),(R u49 Z2496 49)⟩,⟨Z3617,(R (R (R Z7295 u16 16) u80 80) u88 88),Z3617,Z3617⟩⟩,⟨⟨(R Z614 u80 80),Z4907,(R Z614 u80 80),(R Z614 u80 80)⟩,⟨(R u113 (R u65 Z1695 65) 113),Z5838,(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u120 Z2661 120),Z6616,(R u120 Z2661 120),(R u120 Z2661 120)⟩,⟨Z3873,(R (R Z7439 u16 16) u80 80),Z3873,Z3873⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z4170,Z7706,(R u65 Z130 65)⟩,⟨(R Z1041 u88 88),Z5096,(R Z1041 u88 88),(R Z1041 u88 88)⟩,⟨Z2179,Z6158,Z2179,Z2179⟩,⟨(R u124 Z3089 124),(R Z6848 u35 35),(R u124 Z3089 124),(R u124 Z3089 124)⟩⟩,⟨⟨(R Z348 u103 103),(R Z4431 u100 100),(R Z348 u103 103),(R Z348 u103 103)⟩,⟨Z1317,(R (R Z5279 u38 38) u102 102),Z1317,Z1317⟩,⟨(R u109 Z2315 109),(R (R Z6328 u16 16) u80 80),(R u109 Z2315 109),(R u109 Z2315 109)⟩,⟨Z3437,(R Z7128 u35 35),Z3437,Z3437⟩⟩,⟨⟨Z510,Z4761,Z510,Z510⟩,⟨(R u93 Z1491 93),(R Z5511 u100 100),(R u93 Z1491 93),(R u93 Z1491 93)⟩,⟨(R u113 Z2516 113),(R Z6486 u88 88),(R u113 Z2516 113),(R u113 Z2516 113)⟩,⟨Z3715,(R Z7336 u88 88),Z3715,Z3715⟩⟩,⟨⟨Z714,(R Z4937 u20 20),Z714,Z714⟩,⟨(R (R Z1812 u100 100) u103 103),Z5988,(R (R Z1812 u100 100) u103 103),(R (R Z1812 u100 100) u103 103)⟩,⟨(R u120 Z2773 120),Z6713,(R u120 Z2773 120),(R u120 Z2773 120)⟩,⟨Z3978,(R (R (R Z7457 u16 16) u35 35) u80 80),Z3978,Z3978⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z4030,(R (R Z7481 u16 16) u80 80),(R u65 Z28 65)⟩,⟨(R u113 (R u65 Z866 65) 113),Z4974,(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨(R u39 Z1980 39),(R (R Z6042 u16 16) u80 80),(R u39 Z1980 39),(R u39 Z1980 39)⟩,⟨(R u120 Z2883 120),(R (R Z6764 u16 16) u80 80),(R u120 Z2883 120),(R u120 Z2883 120)⟩⟩,⟨⟨(R Z193 u100 100),Z4234,(R Z7770 u35 35),(R Z193 u100 100)⟩,⟨Z1116,(R (R (R Z5148 u38 38) u100 100) u102 102),Z1116,Z1116⟩,⟨Z2220,Z6218,Z2220,Z2220⟩,⟨(R u62 (R Z3181 u61 61) 62),Z6872,(R u62 (R Z3181 u61 61) 62),(R u62 (R Z3181 u61 61) 62)⟩⟩,⟨⟨Z383,Z4532,Z383,Z383⟩,⟨Z1355,(R (R (R Z5343 u20 20) u38 38) u102 102),Z1355,Z1355⟩,⟨(R u109 Z2356 109),Z6378,(R u109 Z2356 109),(R u109 Z2356 109)⟩,⟨Z3501,(R (R Z7196 u16 16) u80 80),Z3501,Z3501⟩⟩,⟨⟨(R Z564 u91 91),Z4802,(R Z564 u91 91),(R Z564 u91 91)⟩,⟨(R u93 Z1527 93),Z5601,(R u93 Z1527 93),(R u93 Z1527 93)⟩,⟨(R u113 Z2555 113),Z6546,(R u113 Z2555 113),(R u113 Z2555 113)⟩,⟨Z3763,(R (R Z7404 u16 16) u80 80),Z3763,Z3763⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),(R Z4083 u100 100),Z7585,(R u1 Z45 1)⟩,⟨Z930,(R (R Z5023 u38 38) u102 102),Z930,Z930⟩,⟨Z2083,Z6078,Z2083,Z2083⟩,⟨(R u62 Z2952 62),(R (R Z6789 u16 16) u80 80),(R u62 Z2952 62),(R u62 Z2952 62)⟩⟩,⟨⟨(R Z273 u38 38),Z4314,Z7803,(R Z273 u38 38)⟩,⟨Z1158,(R Z5203 u20 20),Z1158,Z1158⟩,⟨Z2246,Z6262,Z2246,Z2246⟩,⟨(R u124 Z3309 124),(R (R Z6939 u16 16) u80 80),(R u124 Z3309 124),(R u124 Z3309 124)⟩⟩,⟨⟨Z465,(R (R Z4597 u38 38) u102 102),Z465,Z465⟩,⟨(R (R u27 Z1383 27) u31 31),(R Z5397 u20 20),(R (R u27 Z1383 27) u31 31),(R (R u27 Z1383 27) u31 31)⟩,⟨Z2472,(R Z6414 u35 35),Z2472,Z2472⟩,⟨Z3572,Z7241,Z3572,Z3572⟩⟩,⟨⟨(R Z591 u16 16),(R Z4849 u100 100),(R Z591 u16 16),(R Z591 u16 16)⟩,⟨(R (R Z1630 u16 16) u31 31),(R (R Z5718 u38 38) u102 102),(R (R Z1630 u16 16) u31 31),(R (R Z1630 u16 16) u31 31)⟩,⟨(R u113 Z2614 113),(R Z6584 u35 35),(R u113 Z2614 113),(R u113 Z2614 113)⟩,⟨Z3816,(R (R (R (R Z7425 u16 16) u35 35) u80 80) u88 88),Z3816,Z3816⟩⟩⟩,⟨⟨⟨(R u1 Z99 1),Z4147,(R (R Z7654 u35 35) u88 88),(R u1 Z99 1)⟩,⟨Z1019,(R Z5075 u20 20),Z1019,Z1019⟩,⟨Z2157,(R Z6122 u88 88),Z2157,Z2157⟩,⟨(R u124 Z3028 124),(R Z6830 u35 35),(R u124 Z3028 124),(R u124 Z3028 124)⟩⟩,⟨⟨(R u39 Z309 39),(R Z4381 u100 100),(R u39 Z309 39),(R u39 Z309 39)⟩,⟨Z1204,(R (R Z5238 u38 38) u102 102),Z1204,Z1204⟩,⟨(R u124 Z2280 124),(R (R Z6306 u16 16) u80 80),(R u124 Z2280 124),(R u124 Z2280 124)⟩,⟨Z3353,(R (R (R Z7070 u16 16) u80 80) u88 88),Z3353,Z3353⟩⟩,⟨⟨Z498,Z4738,Z498,Z498⟩,⟨(R u124 Z1459 124),Z5458,(R u124 Z1459 124),(R u124 Z1459 124)⟩,⟨(R u49 Z2504 49),(R Z6456 u88 88),(R u49 Z2504 49),(R u49 Z2504 49)⟩,⟨Z3633,(R (R Z7300 u16 16) u80 80),Z3633,Z3633⟩⟩,⟨⟨Z618,Z4915,Z618,Z618⟩,⟨Z1712,Z5960,Z1712,Z1712⟩,⟨(R u124 Z2669 124),Z6636,(R u124 Z2669 124),(R u124 Z2669 124)⟩,⟨Z3878,(R (R (R Z7444 u16 16) u35 35) u80 80),Z3878,Z3878⟩⟩⟩,⟨⟨⟨(R Z164 u20 20),(R Z4191 u20 20),(R Z7735 u35 35),(R Z164 u20 20)⟩,⟨Z1065,(R Z5105 u100 100),Z1065,Z1065⟩,⟨Z2184,(R (R Z6173 u16 16) u80 80),Z2184,Z2184⟩,⟨(R u124 Z3093 124),(R Z6852 u35 35),(R u124 Z3093 124),(R u124 Z3093 124)⟩⟩,⟨⟨(R Z352 u103 103),Z4443,(R Z352 u103 103),(R Z352 u103 103)⟩,⟨Z1327,(R Z5313 u20 20),Z1327,Z1327⟩,⟨(R u109 Z2319 109),(R (R Z6340 u16 16) u80 80),(R u109 Z2319 109),(R u109 Z2319 109)⟩,⟨Z3456,(R Z7139 u35 35),Z3456,Z3456⟩⟩,⟨⟨Z519,Z4771,Z519,Z519⟩,⟨(R u93 Z1495 93),Z5516,(R u93 Z1495 93),(R u93 Z1495 93)⟩,⟨(R u49 Z2523 49),(R Z6498 u35 35),(R u49 Z2523 49),(R u49 Z2523 49)⟩,⟨Z3721,Z7354,Z3721,Z3721⟩⟩,⟨⟨(R Z721 u80 80),(R (R (R Z4943 u20 20) u38 38) u102 102),(R Z721 u80 80),(R Z721 u80 80)⟩,⟨(R Z1817 u103 103),(R Z5996 u35 35),(R Z1817 u103 103),(R Z1817 u103 103)⟩,⟨(R u63 Z2802 63),(R Z6722 u35 35),(R u63 Z2802 63),(R u63 Z2802 63)⟩,⟨(R Z3985 u20 20),(R (R Z7461 u16 16) u80 80),(R Z3985 u20 20),(R Z3985 u20 20)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z14 1),Z4008,(R (R Z7467 u16 16) u80 80),(R u1 Z14 1)⟩,⟨(R (R (R Z748 u16 16) u31 31) u47 47),(R Z4956 u100 100),(R (R (R Z748 u16 16) u31 31) u47 47),(R (R (R Z748 u16 16) u31 31) u47 47)⟩,⟨Z1833,Z6008,Z1833,Z1833⟩,⟨(R u120 Z2820 120),(R Z6736 u88 88),(R u120 Z2820 120),(R u120 Z2820 120)⟩⟩,⟨⟨Z173,Z4203,Z7742,Z173⟩,⟨(R u93 Z1083 93),Z5116,(R u93 Z1083 93),(R u93 Z1083 93)⟩,⟨Z2189,Z6182,Z2189,Z2189⟩,⟨(R u124 Z3098 124),Z6857,(R u124 Z3098 124),(R u124 Z3098 124)⟩⟩,⟨⟨Z359,Z4451,Z359,Z359⟩,⟨Z1335,(R Z5321 u20 20),Z1335,Z1335⟩,⟨(R u109 Z2324 109),Z6352,(R u109 Z2324 109),(R u109 Z2324 109)⟩,⟨Z3464,Z7175,Z3464,Z3464⟩⟩,⟨⟨Z542,Z4779,Z542,Z542⟩,⟨Z1500,Z5537,Z1500,Z1500⟩,⟨(R u49 Z2528 49),Z6522,(R u49 Z2528 49),(R u49 Z2528 49)⟩,⟨Z3733,Z7370,Z3733,Z3733⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),(R Z4058 u20 20),Z7490,(R u65 Z34 65)⟩,⟨(R Z904 u20 20),Z4985,(R Z904 u20 20),(R Z904 u20 20)⟩,⟨(R (R u39 Z2001 39) u47 47),(R Z6054 u88 88),(R (R u39 Z2001 39) u47 47),(R (R u39 Z2001 39) u47 47)⟩,⟨(R u120 (R Z2891 u88 88) 120),Z6773,(R u120 (R Z2891 u88 88) 120),(R u120 (R Z2891 u88 88) 120)⟩⟩,⟨⟨(R u65 Z227 65),(R Z4259 u20 20),(R Z7777 u35 35),(R u65 Z227 65)⟩,⟨(R Z1142 u88 88),(R (R Z5160 u38 38) u102 102),(R Z1142 u88 88),(R Z1142 u88 88)⟩,⟨Z2232,(R (R Z6234 u16 16) u80 80),Z2232,Z2232⟩,⟨(R u63 (R (R Z3233 u31 31) u61 61) 63),(R (R Z6886 u16 16) u80 80),(R u63 (R (R Z3233 u31 31) u61 61) 63),(R u63 (R (R Z3233 u31 31) u61 61) 63)⟩⟩,⟨⟨(R (R Z403 u80 80) u88 88),(R (R (R Z4555 u38 38) u100 100) u102 102),(R (R Z403 u80 80) u88 88),(R (R Z403 u80 80) u88 88)⟩,⟨(R u27 Z1362 27),(R (R (R Z5364 u20 20) u38 38) u102 102),(R u27 Z1362 27),(R u27 Z1362 27)⟩,⟨(R u109 Z2412 109),Z6388,(R u109 Z2412 109),(R u109 Z2412 109)⟩,⟨Z3531,Z7202,Z3531,Z3531⟩⟩,⟨⟨Z573,Z4813,Z573,Z573⟩,⟨(R u93 Z1534 93),(R Z5611 u100 100),(R u93 Z1534 93),(R u93 Z1534 93)⟩,⟨Z2575,Z6558,Z2575,Z2575⟩,⟨Z3771,(R (R (R Z7411 u16 16) u80 80) u88 88),Z3771,Z3771⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z4094,Z7605,(R u65 Z66 65)⟩,⟨Z936,(R Z5057 u20 20),Z936,Z936⟩,⟨(R u109 Z2121 109),Z6088,(R u109 Z2121 109),(R u109 Z2121 109)⟩,⟨(R u124 Z2975 124),Z6799,(R u124 Z2975 124),(R u124 Z2975 124)⟩⟩,⟨⟨Z285,(R Z4330 u100 100),Z7819,Z285⟩,⟨(R Z1170 u31 31),Z5215,(R Z1170 u31 31),(R Z1170 u31 31)⟩,⟨Z2255,Z6280,Z2255,Z2255⟩,⟨Z3320,(R Z6971 u88 88),Z3320,Z3320⟩⟩,⟨⟨Z477,Z4651,Z477,Z477⟩,⟨(R u27 Z1419 27),(R (R Z5422 u38 38) u102 102),(R u27 Z1419 27),(R u27 Z1419 27)⟩,⟨(R Z2484 u80 80),Z6424,(R Z2484 u80 80),(R Z2484 u80 80)⟩,⟨Z3591,(R Z7257 u35 35),Z3591,Z3591⟩⟩,⟨⟨Z600,(R Z4861 u100 100),Z600,Z600⟩,⟨(R Z1655 u80 80),Z5738,(R Z1655 u80 80),(R Z1655 u80 80)⟩,⟨Z2628,(R Z6596 u35 35),Z2628,Z2628⟩,⟨Z3843,(R (R (R Z7432 u16 16) u80 80) u88 88),Z3843,Z3843⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),(R (R Z4155 u38 38) u102 102),Z7689,(R u65 Z117 65)⟩,⟨Z1030,(R Z5083 u20 20),Z1030,Z1030⟩,⟨Z2166,Z6140,Z2166,Z2166⟩,⟨(R u124 Z3082 124),Z6840,(R u124 Z3082 124),(R u124 Z3082 124)⟩⟩,⟨⟨Z329,(R (R Z4388 u38 38) u102 102),Z329,Z329⟩,⟨(R u29 (R u27 Z1255 27) 29),Z5261,(R u29 (R u27 Z1255 27) 29),(R u29 (R u27 Z1255 27) 29)⟩,⟨(R u45 Z2299 45),(R (R (R Z6313 u16 16) u35 35) u80 80),(R u45 Z2299 45),(R u45 Z2299 45)⟩,⟨Z3375,(R (R Z7075 u16 16) u80 80),Z3375,Z3375⟩⟩,⟨⟨Z503,(R Z4752 u20 20),Z503,Z503⟩,⟨(R u93 Z1484 93),(R (R Z5474 u38 38) u102 102),(R u93 Z1484 93),(R u93 Z1484 93)⟩,⟨(R u113 Z2509 113),(R Z6468 u88 88),(R u113 Z2509 113),(R u113 Z2509 113)⟩,⟨Z3680,(R Z7311 u35 35),Z3680,Z3680⟩⟩,⟨⟨(R u109 (R u93 Z663 93) 109),Z4924,(R u109 (R u93 Z663 93) 109),(R u109 (R u93 Z663 93) 109)⟩,⟨(R Z1737 u38 38),(R (R Z5972 u16 16) u80 80),(R Z1737 u38 38),(R Z1737 u38 38)⟩,⟨(R u113 Z2713 113),Z6656,(R u113 Z2713 113),(R u113 Z2713 113)⟩,⟨Z3883,(R (R Z7450 u16 16) u80 80),Z3883,Z3883⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R (R Z4013 u38 38) u102 102),(R (R Z7472 u16 16) u80 80),(R u65 Z21 65)⟩,⟨(R Z773 u80 80),Z4961,(R Z773 u80 80),(R Z773 u80 80)⟩,⟨Z1837,Z6018,Z1837,Z1837⟩,⟨(R u120 Z2869 120),Z6742,(R u120 Z2869 120),(R u120 Z2869 120)⟩⟩,⟨⟨Z181,(R Z4216 u100 100),Z7749,Z181⟩,⟨Z1098,Z5121,Z1098,Z1098⟩,⟨(R (R Z2210 u35 35) u47 47),Z6194,(R (R Z2210 u35 35) u47 47),(R (R Z2210 u35 35) u47 47)⟩,⟨(R u124 Z3102 124),Z6863,(R u124 Z3102 124),(R u124 Z3102 124)⟩⟩,⟨⟨Z366,(R (R Z4519 u38 38) u102 102),Z366,Z366⟩,⟨Z1344,(R (R Z5330 u20 20) u100 100),Z1344,Z1344⟩,⟨Z2329,Z6360,Z2329,Z2329⟩,⟨Z3489,(R (R Z7188 u16 16) u80 80),Z3489,Z3489⟩⟩,⟨⟨Z551,(R Z4788 u20 20),Z551,Z551⟩,⟨(R u62 (R u29 Z1504 29) 62),(R (R Z5553 u38 38) u102 102),(R u62 (R u29 Z1504 29) 62),(R u62 (R u29 Z1504 29) 62)⟩,⟨(R u49 Z2532 49),Z6532,(R u49 Z2532 49),(R u49 Z2532 49)⟩,⟨Z3741,Z7382,Z3741,Z3741⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z4066,Z7500,(R u1 Z38 1)⟩,⟨Z920,Z5005,Z920,Z920⟩,⟨(R u39 Z2035 39),Z6064,(R u39 Z2035 39),(R u39 Z2035 39)⟩,⟨(R u113 Z2927 113),(R (R Z6782 u16 16) u80 80),(R u113 Z2927 113),(R u113 Z2927 113)⟩⟩,⟨⟨Z247,(R (R Z4274 u20 20) u100 100),(R Z7784 u35 35),Z247⟩,⟨Z1146,(R Z5194 u20 20),Z1146,Z1146⟩,⟨Z2238,Z6242,Z2238,Z2238⟩,⟨Z3264,(R Z6905 u88 88),Z3264,Z3264⟩⟩,⟨⟨(R u65 Z434 65),(R Z4564 u100 100),(R u65 Z434 65),(R u65 Z434 65)⟩,⟨(R u27 Z1369 27),(R (R (R (R Z5373 u20 20) u38 38) u100 100) u102 102),(R u27 Z1369 27),(R u27 Z1369 27)⟩,⟨(R (R Z2457 u16 16) u47 47),Z6396,(R (R Z2457 u16 16) u47 47),(R (R Z2457 u16 16) u47 47)⟩,⟨Z3547,Z7209,Z3547,Z3547⟩⟩,⟨⟨Z580,Z4819,Z580,Z580⟩,⟨(R (R Z1604 u91 91) u127 127),Z5632,(R (R Z1604 u91 91) u127 127),(R (R Z1604 u91 91) u127 127)⟩,⟨(R u49 Z2586 49),(R Z6570 u35 35),(R u49 Z2586 49),(R u49 Z2586 49)⟩,⟨Z3795,(R (R Z7416 u16 16) u80 80),Z3795,Z3795⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z4102,Z7622,(R u65 Z70 65)⟩,⟨(R Z983 u91 91),Z5062,(R Z983 u91 91),(R Z983 u91 91)⟩,⟨Z2136,Z6102,Z2136,Z2136⟩,⟨(R u124 Z2988 124),(R Z6818 u88 88),(R u124 Z2988 124),(R u124 Z2988 124)⟩⟩,⟨⟨(R Z295 u102 102),Z4345,Z7839,(R Z295 u102 102)⟩,⟨Z1193,Z5224,Z1193,Z1193⟩,⟨(R Z2266 u60 60),(R (R Z6294 u16 16) u80 80),(R Z2266 u60 60),(R Z2266 u60 60)⟩,⟨Z3331,Z6995,Z3331,Z3331⟩⟩,⟨⟨Z488,Z4656,Z488,Z488⟩,⟨(R u124 Z1452 124),Z5432,(R u124 Z1452 124),(R u124 Z1452 124)⟩,⟨(R u49 Z2490 49),Z6434,(R u49 Z2490 49),(R u49 Z2490 49)⟩,⟨Z3614,Z7275,Z3614,Z3614⟩⟩,⟨⟨Z611,Z4884,Z611,Z611⟩,⟨(R u49 (R u1 Z1669 1) 49),(R (R Z5796 u38 38) u102 102),(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R (R (R Z2653 u20 20) u56 56) u60 60),Z6608,(R (R (R Z2653 u20 20) u56 56) u60 60),(R (R (R Z2653 u20 20) u56 56) u60 60)⟩,⟨Z3861,(R (R Z7436 u16 16) u80 80),Z3861,Z3861⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z4164,(R Z7699 u35 35),(R u65 Z127 65)⟩,⟨(R Z1037 u88 88),(R Z5092 u100 100),(R Z1037 u88 88),(R Z1037 u88 88)⟩,⟨Z2176,Z6148,Z2176,Z2176⟩,⟨(R u124 Z3086 124),Z6844,(R u124 Z3086 124),(R u124 Z3086 124)⟩⟩,⟨⟨Z340,Z4427,Z340,Z340⟩,⟨(R Z1304 u91 91),(R Z5271 u100 100),(R Z1304 u91 91),(R Z1304 u91 91)⟩,⟨(R (R (R u45 Z2312 45) u47 47) u61 61),(R (R Z6321 u16 16) u80 80),(R (R (R u45 Z2312 45) u47 47) u61 61),(R (R (R u45 Z2312 45) u47 47) u61 61)⟩,⟨Z3417,(R (R Z7080 u16 16) u80 80),Z3417,Z3417⟩⟩,⟨⟨Z507,Z4757,Z507,Z507⟩,⟨(R u93 Z1488 93),Z5489,(R u93 Z1488 93),(R u93 Z1488 93)⟩,⟨(R u113 Z2513 113),(R Z6478 u88 88),(R u113 Z2513 113),(R u113 Z2513 113)⟩,⟨Z3707,Z7325,Z3707,Z3707⟩⟩,⟨⟨(R Z694 u16 16),Z4930,(R Z694 u16 16),(R Z694 u16 16)⟩,⟨(R Z1762 u100 100),Z5980,(R Z1762 u100 100),(R Z1762 u100 100)⟩,⟨Z2734,Z6692,Z2734,Z2734⟩,⟨Z3974,(R (R (R Z7454 u16 16) u35 35) u80 80),Z3974,Z3974⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z4022,(R (R Z7477 u16 16) u80 80),(R u65 Z25 65)⟩,⟨(R u49 (R u1 Z846 1) 49),(R (R Z4970 u38 38) u102 102),(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨(R u45 (R u39 Z1886 39) 45),Z6030,(R u45 (R u39 Z1886 39) 45),(R u45 (R u39 Z1886 39) 45)⟩,⟨(R u120 Z2877 120),Z6756,(R u120 Z2877 120),(R u120 Z2877 120)⟩⟩,⟨⟨(R Z190 u100 100),Z4227,Z7758,(R Z190 u100 100)⟩,⟨Z1108,Z5141,Z1108,Z1108⟩,⟨(R (R Z2215 u35 35) u47 47),Z6206,(R (R Z2215 u35 35) u47 47),(R (R Z2215 u35 35) u47 47)⟩,⟨(R u109 (R u93 Z3151 93) 109),Z6868,(R u109 (R u93 Z3151 93) 109),(R u109 (R u93 Z3151 93) 109)⟩⟩,⟨⟨(R Z375 u16 16),Z4528,(R Z375 u16 16),(R Z375 u16 16)⟩,⟨Z1350,(R Z5335 u20 20),Z1350,Z1350⟩,⟨(R u62 (R u45 Z2335 45) 62),(R Z6368 u35 35),(R u62 (R u45 Z2335 45) 62),(R u62 (R u45 Z2335 45) 62)⟩,⟨Z3496,(R (R (R Z7193 u16 16) u35 35) u80 80),Z3496,Z3496⟩⟩,⟨⟨(R Z561 u91 91),(R Z4794 u20 20),(R Z561 u91 91),(R Z561 u91 91)⟩,⟨(R u29 Z1508 29),Z5572,(R u29 Z1508 29),(R u29 Z1508 29)⟩,⟨(R u113 Z2552 113),Z6540,(R u113 Z2552 113),(R u113 Z2552 113)⟩,⟨Z3760,(R (R Z7401 u16 16) u80 80),Z3760,Z3760⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z4079,(R Z7537 u35 35),(R u1 Z42 1)⟩,⟨Z924,(R Z5014 u100 100),Z924,Z924⟩,⟨(R (R Z2056 u38 38) u56 56),Z6072,(R (R Z2056 u38 38) u56 56),(R (R Z2056 u38 38) u56 56)⟩,⟨(R u113 Z2939 113),(R (R Z6786 u16 16) u80 80),(R u113 Z2939 113),(R u113 Z2939 113)⟩⟩,⟨⟨Z261,(R Z4294 u20 20),Z7797,Z261⟩,⟨Z1152,(R (R (R Z5199 u20 20) u38 38) u102 102),Z1152,Z1152⟩,⟨Z2242,Z6254,Z2242,Z2242⟩,⟨(R u62 Z3280 62),(R (R Z6935 u16 16) u80 80),(R u62 Z3280 62),(R u62 Z3280 62)⟩⟩,⟨⟨(R u65 Z447 65),(R (R Z4594 u38 38) u102 102),(R u65 Z447 65),(R u65 Z447 65)⟩,⟨(R u27 Z1380 27),(R (R (R Z5383 u20 20) u38 38) u102 102),(R u27 Z1380 27),(R u27 Z1380 27)⟩,⟨Z2466,Z6406,Z2466,Z2466⟩,⟨Z3566,(R Z7233 u88 88),Z3566,Z3566⟩⟩,⟨⟨(R Z587 u16 16),(R (R Z4829 u38 38) u102 102),(R Z587 u16 16),(R Z587 u16 16)⟩,⟨(R (R Z1627 u16 16) u31 31),(R Z5710 u100 100),(R (R Z1627 u16 16) u31 31),(R (R Z1627 u16 16) u31 31)⟩,⟨(R u113 Z2605 113),(R Z6578 u35 35),(R u113 Z2605 113),(R u113 Z2605 113)⟩,⟨Z3811,(R (R Z7421 u16 16) u80 80),Z3811,Z3811⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z4135,(R Z7645 u88 88),(R u1 Z89 1)⟩,⟨(R Z988 u91 91),Z5067,(R Z988 u91 91),(R Z988 u91 91)⟩,⟨Z2151,Z6114,Z2151,Z2151⟩,⟨(R u63 (R u27 Z3012 27) 63),(R Z6823 u88 88),(R u63 (R u27 Z3012 27) 63),(R u63 (R u27 Z3012 27) 63)⟩⟩,⟨⟨(R Z299 u102 102),Z4352,(R Z299 u102 102),(R Z299 u102 102)⟩,⟨(R Z1198 u88 88),Z5229,(R Z1198 u88 88),(R Z1198 u88 88)⟩,⟨(R u124 Z2274 124),(R (R (R Z6301 u16 16) u80 80) u88 88),(R u124 Z2274 124),(R u124 Z2274 124)⟩,⟨Z3339,(R (R Z7053 u16 16) u80 80),Z3339,Z3339⟩⟩,⟨⟨Z495,(R Z4735 u20 20),Z495,Z495⟩,⟨Z1456,Z5437,Z1456,Z1456⟩,⟨(R u49 Z2497 49),Z6445,(R u49 Z2497 49),(R u49 Z2497 49)⟩,⟨Z3618,(R (R Z7296 u16 16) u80 80),Z3618,Z3618⟩⟩,⟨⟨Z615,Z4910,Z615,Z615⟩,⟨(R u113 (R u65 Z1701 65) 113),Z5954,(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u124 Z2663 124),Z6620,(R u124 Z2663 124),(R u124 Z2663 124)⟩,⟨Z3874,(R (R Z7440 u16 16) u80 80),Z3874,Z3874⟩⟩⟩,⟨⟨⟨Z141,Z4171,Z7711,Z141⟩,⟨Z1042,Z5097,Z1042,Z1042⟩,⟨Z2180,Z6162,Z2180,Z2180⟩,⟨(R u124 Z3090 124),(R Z6849 u35 35),(R u124 Z3090 124),(R u124 Z3090 124)⟩⟩,⟨⟨(R Z349 u103 103),(R (R Z4434 u38 38) u102 102),(R Z349 u103 103),(R Z349 u103 103)⟩,⟨Z1321,(R (R Z5280 u38 38) u102 102),Z1321,Z1321⟩,⟨(R u109 Z2316 109),(R (R Z6330 u16 16) u80 80),(R u109 Z2316 109),(R u109 Z2316 109)⟩,⟨Z3451,Z7130,Z3451,Z3451⟩⟩,⟨⟨Z511,(R Z4768 u20 20),Z511,Z511⟩,⟨(R u93 Z1492 93),(R (R Z5512 u38 38) u102 102),(R u93 Z1492 93),(R u93 Z1492 93)⟩,⟨(R u113 Z2517 113),(R Z6489 u88 88),(R u113 Z2517 113),(R u113 Z2517 113)⟩,⟨Z3716,(R Z7342 u88 88),Z3716,Z3716⟩⟩,⟨⟨(R Z718 u80 80),(R Z4939 u20 20),(R Z718 u80 80),(R Z718 u80 80)⟩,⟨(R (R Z1813 u100 100) u103 103),Z5990,(R (R Z1813 u100 100) u103 103),(R (R Z1813 u100 100) u103 103)⟩,⟨(R (R Z2785 u102 102) u126 126),(R (R Z6716 u16 16) u80 80),(R (R Z2785 u102 102) u126 126),(R (R Z2785 u102 102) u126 126)⟩,⟨Z3979,(R (R (R Z7458 u16 16) u35 35) u80 80),Z3979,Z3979⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z4050,(R (R Z7484 u16 16) u80 80),(R u65 Z29 65)⟩,⟨(R u113 (R u65 Z872 65) 113),Z4980,(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨(R u39 Z1981 39),Z6046,(R u39 Z1981 39),(R u39 Z1981 39)⟩,⟨(R u120 Z2887 120),Z6769,(R u120 Z2887 120),(R u120 Z2887 120)⟩⟩,⟨⟨(R u1 Z195 1),Z4235,(R Z7773 u35 35),(R u1 Z195 1)⟩,⟨Z1119,(R Z5150 u100 100),Z1119,Z1119⟩,⟨Z2222,Z6220,Z2222,Z2222⟩,⟨(R u62 (R Z3182 u61 61) 62),Z6873,(R u62 (R Z3182 u61 61) 62),(R u62 (R Z3182 u61 61) 62)⟩⟩,⟨⟨Z386,Z4534,Z386,Z386⟩,⟨Z1356,(R Z5345 u20 20),Z1356,Z1356⟩,⟨(R u109 Z2359 109),Z6380,(R u109 Z2359 109),(R u109 Z2359 109)⟩,⟨Z3505,(R (R Z7197 u16 16) u80 80),Z3505,Z3505⟩⟩,⟨⟨Z565,(R Z4803 u100 100),Z565,Z565⟩,⟨(R u93 Z1528 93),Z5602,(R u93 Z1528 93),(R u93 Z1528 93)⟩,⟨(R u113 Z2556 113),Z6548,(R u113 Z2556 113),(R u113 Z2556 113)⟩,⟨Z3764,(R (R Z7405 u16 16) u80 80),Z3764,Z3764⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),(R Z4084 u100 100),Z7586,(R u65 Z62 65)⟩,⟨Z931,(R (R Z5024 u38 38) u102 102),Z931,Z931⟩,⟨(R u45 Z2084 45),Z6080,(R u45 Z2084 45),(R u45 Z2084 45)⟩,⟨(R u62 Z2953 62),(R (R Z6790 u16 16) u80 80),(R u62 Z2953 62),(R u62 Z2953 62)⟩⟩,⟨⟨Z275,Z4315,Z7806,Z275⟩,⟨Z1160,Z5208,Z1160,Z1160⟩,⟨Z2247,Z6264,Z2247,Z2247⟩,⟨(R u120 Z3310 120),(R (R Z6941 u16 16) u80 80),(R u120 Z3310 120),(R u120 Z3310 120)⟩⟩,⟨⟨Z466,(R (R Z4599 u38 38) u102 102),Z466,Z466⟩,⟨(R (R u27 Z1386 27) u31 31),(R Z5398 u20 20),(R (R u27 Z1386 27) u31 31),(R (R u27 Z1386 27) u31 31)⟩,⟨Z2473,(R Z6416 u35 35),Z2473,Z2473⟩,⟨Z3575,Z7242,Z3575,Z3575⟩⟩,⟨⟨Z593,(R (R Z4850 u38 38) u102 102),Z593,Z593⟩,⟨(R (R Z1631 u16 16) u31 31),(R (R Z5719 u38 38) u102 102),(R (R Z1631 u16 16) u31 31),(R (R Z1631 u16 16) u31 31)⟩,⟨(R u113 Z2615 113),(R Z6586 u35 35),(R u113 Z2615 113),(R u113 Z2615 113)⟩,⟨Z3817,(R (R (R Z7426 u16 16) u80 80) u88 88),Z3817,Z3817⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z4148,(R (R Z7659 u35 35) u88 88),(R u1 Z100 1)⟩,⟨Z1023,(R (R Z5078 u20 20) u100 100),Z1023,Z1023⟩,⟨Z2158,Z6130,Z2158,Z2158⟩,⟨(R u124 Z3033 124),Z6831,(R u124 Z3033 124),(R u124 Z3033 124)⟩⟩,⟨⟨(R u39 Z310 39),(R Z4384 u100 100),(R u39 Z310 39),(R u39 Z310 39)⟩,⟨Z1209,Z5240,Z1209,Z1209⟩,⟨Z2281,(R (R Z6308 u16 16) u80 80),Z2281,Z2281⟩,⟨Z3357,(R (R Z7071 u16 16) u80 80),Z3357,Z3357⟩⟩,⟨⟨Z499,Z4740,Z499,Z499⟩,⟨(R Z1460 u91 91),Z5459,(R Z1460 u91 91),(R Z1460 u91 91)⟩,⟨(R u49 Z2505 49),(R (R Z6458 u35 35) u88 88),(R u49 Z2505 49),(R u49 Z2505 49)⟩,⟨Z3639,(R (R Z7302 u16 16) u80 80),Z3639,Z3639⟩⟩,⟨⟨(R u45 (R u29 Z628 29) 45),Z4916,(R u45 (R u29 Z628 29) 45),(R u45 (R u29 Z628 29) 45)⟩,⟨(R Z1733 u38 38),Z5962,(R Z1733 u38 38),(R Z1733 u38 38)⟩,⟨(R u124 (R u120 Z2672 120) 124),Z6638,(R u124 (R u120 Z2672 120) 124),(R u124 (R u120 Z2672 120) 124)⟩,⟨Z3879,(R (R Z7445 u16 16) u80 80),Z3879,Z3879⟩⟩⟩,⟨⟨⟨(R Z165 u20 20),Z4194,(R Z7738 u35 35),(R Z165 u20 20)⟩,⟨(R u93 Z1070 93),(R (R Z5106 u38 38) u102 102),(R u93 Z1070 93),(R u93 Z1070 93)⟩,⟨Z2185,(R (R Z6174 u16 16) u80 80),Z2185,Z2185⟩,⟨(R u124 Z3094 124),(R Z6853 u35 35),(R u124 Z3094 124),(R u124 Z3094 124)⟩⟩,⟨⟨Z353,Z4446,Z353,Z353⟩,⟨Z1328,(R Z5314 u20 20),Z1328,Z1328⟩,⟨(R u109 Z2320 109),(R (R Z6344 u16 16) u80 80),(R u109 Z2320 109),(R u109 Z2320 109)⟩,⟨Z3458,(R Z7143 u35 35),Z3458,Z3458⟩⟩,⟨⟨(R u27 Z522 27),Z4773,(R u27 Z522 27),(R u27 Z522 27)⟩,⟨(R u93 Z1496 93),(R Z5532 u100 100),(R u93 Z1496 93),(R u93 Z1496 93)⟩,⟨(R u49 Z2524 49),(R Z6500 u35 35),(R u49 Z2524 49),(R u49 Z2524 49)⟩,⟨Z3722,Z7356,Z3722,Z3722⟩⟩,⟨⟨Z722,(R Z4945 u20 20),Z722,Z722⟩,⟨Z1829,Z5998,Z1829,Z1829⟩,⟨(R u63 (R u39 Z2804 39) 63),Z6724,(R u63 (R u39 Z2804 39) 63),(R u63 (R u39 Z2804 39) 63)⟩,⟨Z3997,(R (R Z7462 u16 16) u80 80),Z3997,Z3997⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p33853 ok33853)
