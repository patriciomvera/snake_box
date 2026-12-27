import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H4_R1_H3_R1_H4_R1_H4_R1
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
private def s15572 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 1135039059707527222) (lf 57349) (lf 57349)) (lf 499763) (lf 2007157) (lf 15034056899)) (node (node (lf 7748434236364146507923) (lf 138001997987910) (lf 7748434236364146507923) (lf 7748434236364146507923)) (lf 1153027620231151800) (lf 3440927) (lf 6641602572536254922782)) (node (node (lf 1368227) (lf 1099005861554978920) (lf 1368227) (lf 1368227)) (lf 1843415) (lf 3482023) (lf 1135012667535654952)) (node (lf 16107552940) (lf 15906676933) (lf 95668450738216) (lf 123158725509166))) (node (node (node (lf 4630683653) (lf 1008923977160769600) (lf 4630683653) (lf 4630683653)) (lf 2056371) (lf 7986667575) (lf 16107962531)) (node (node (lf 12282224791) (lf 140754333892628) (lf 12282224791) (lf 12282224791)) (lf 8412670170696942895236) (lf 3506479) (lf 900818892124225566)) (node (node (lf 819750800901554310) (lf 140753864065140) (lf 819750800901554310) (lf 819750800901554310)) (lf 2056403) (lf 3408255) (lf 16107962408)) (node (lf 93089501971846011145191444) (lf 16040911015) (lf 123158389964846) (lf 7896026217641687826484))) (node (node (node (lf 11208351879) (lf 131955624083540) (lf 11208351879) (lf 11208351879)) (lf 12953559213) (lf 2056427) (lf 1008901984511967260)) (node (node (lf 1515669) (lf 1130512371275055172) (lf 1515669) (lf 1515669)) (lf 1062970472097464516) (lf 3473723) (lf 1080969474288910366)) (node (node (lf 1417261) (lf 9076680871163843870740) (lf 1417261) (lf 1417261)) (lf 14832738461) (lf 954870333855924252) (lf 9298023798844391161900)) (node (lf 9002857884217955877012) (lf 139104396091627) (lf 878307492667850806) (lf 123158993993780))) (node (node (node (lf 112711552835717) (lf 16845471880) (lf 112711552835717) (lf 112711552835717)) (lf 4228243487) (lf 141304224555201) (lf 123158993797148)) (node (node (lf 8117414155484147122316) (lf 140753864188020) (lf 8117414155484147122316) (lf 8117414155484147122316)) (lf 12544308438262509879316) (lf 3539285) (lf 131956429013022)) (node (node (lf 1360121175480811558) (lf 9003056044246666379320) (lf 1360121175480811558) (lf 1360121175480811558)) (lf 1892547) (lf 878307491057238046) (lf 918833291707449390)) (node (lf 1515577) (lf 131957436268718) (lf 123158188548160) (lf 7896071254737473241142)))) (node (node (node (node (lf 1335429) (lf 123158725656640) (lf 1335429) (lf 1335429)) (lf 516123) (lf 68727329169461) (lf 123159530078275)) (node (node (lf 12147925139) (lf 17181925516) (lf 12147925139) (lf 12147925139)) (lf 680003) (lf 3162407) (lf 7895981169550786134046)) (node (node (lf 29140078370853) (lf 140753998250102) (lf 29140078370853) (lf 29140078370853)) (lf 1843401) (lf 3539321) (lf 15034023976)) (node (lf 1466419) (lf 15369543845) (lf 13423108136) (lf 7896161322331974303790))) (node (node (node (lf 10000375941) (lf 1135030264285593664) (lf 10000375941) (lf 10000375941)) (lf 1548349) (lf 135805928128694) (lf 138553499082876)) (node (node (lf 14429905047) (lf 1098968476816801819) (lf 14429905047) (lf 14429905047)) (lf 1035945575462789314) (lf 3424565) (lf 1008905283181117470)) (node (node (lf 8486322024707295297670) (lf 1098968478562287652) (lf 8486322024707295297670) (lf 8486322024707295297670)) (lf 1810525) (lf 3539327) (lf 7084360466799689891884)) (node (lf 93091568025198314593222676) (lf 1908841) (lf 109964250480692) (lf 900825490670485556))) (node (node (node (lf 7305658333200028598407) (lf 138553499156604) (lf 7305658333200028598407) (lf 7305658333200028598407)) (lf 12685058205) (lf 1711436585126035516) (lf 900819991501651996)) (node (node (lf 253979) (lf 1130538759554515012) (lf 253979) (lf 253979)) (lf 8707854107422429315212) (lf 3522881) (lf 963880282023968798)) (node (node (lf 1351139265865949226) (lf 9002758795676143108132) (lf 1351139265865949226) (lf 1351139265865949226)) (lf 123160269340830) (lf 123155771842588) (lf 7896161321232462676012)) (node (lf 65424767508519) (lf 139104396091565) (lf 123157517459510) (lf 1008922876843819060))) (node (node (node (lf 918828891447050372) (lf 138004279656552) (lf 918828891447050372) (lf 918828891447050372)) (lf 12953575599) (lf 141304157438144) (lf 1080981568782778396)) (node (node (lf 999886538786652302) (lf 17181016200) (lf 999886538786652302) (lf 999886538786652302)) (lf 134704470204565) (lf 3490135) (lf 123156845396008)) (node (node (lf 1360147564766552102) (lf 1153055657374416952) (lf 1360147564766552102) (lf 1360147564766552102)) (lf 1925283) (lf 954870333990141982) (lf 7084369475098456277038)) (node (lf 35737953558569) (lf 141303419363561) (lf 1135012670153392192) (lf 954873084379824182)))) (node (node (node (node (lf 1335431) (lf 963882483328925760) (lf 1335431) (lf 1335431)) (lf 1548467) (lf 1135041812513980596) (lf 1135023662652096579)) (node (node (lf 14295474325) (lf 130852286742638) (lf 14295474325) (lf 14295474325)) (lf 1728707) (lf 3375405) (lf 7084333437505344225310)) (node (node (lf 1026915284114751620) (lf 1071946880663797796) (lf 1026915284114751620) (lf 1026915284114751620)) (lf 1827037) (lf 3391869) (lf 117661435084840)) (node (lf 12148170899) (lf 7986864231) (lf 15033720872) (lf 1008923975952810030))) (node (node (node (lf 13221666949) (lf 131955624050772) (lf 13221666949) (lf 13221666949)) (lf 8389140541) (lf 7986913337) (lf 1008893188418813980)) (node (node (lf 10134659209) (lf 1130534359494672422) (lf 10134659209) (lf 10134659209)) (lf 15638012041) (lf 3359031) (lf 1008906382692761630)) (node (node (lf 57728185999397) (lf 140748629590054) (lf 57728185999397) (lf 57728185999397)) (lf 15101305045) (lf 774708756574732316) (lf 918834391084875820)) (node (lf 103916265447589) (lf 128108541542600) (lf 123157383241780) (lf 1008911881727377460))) (node (node (node (lf 11476770955) (lf 131956429455444) (lf 11476770955) (lf 11476770955)) (lf 16980091037) (lf 9445872513899808129212) (lf 7896071240443822080028)) (node (node (lf 1269899) (lf 1130533264412213352) (lf 1269899) (lf 1269899)) (lf 183625824419910) (lf 3293509) (lf 963882481047224350)) (node (node (lf 12684992677) (lf 9076861023945032040484) (lf 12684992677) (lf 12684992677)) (lf 106994141370981130044981282) (lf 1134996726765027356) (lf 1008923975818592300)) (node (lf 93696104730989123407757334) (lf 9298240007368016167084) (lf 109964250579008) (lf 1080981570393391156))) (node (node (node (lf 96217938911367) (lf 138005219180662) (lf 96217938911367) (lf 96217938911367)) (lf 12819226783) (lf 3514795) (lf 774706000279437342)) (node (node (lf 4362330141) (lf 1044925282631090212) (lf 4362330141) (lf 4362330141)) (lf 1540278906820018198) (lf 3318163) (lf 112162266054696)) (node (node (lf 16040452263) (lf 9076861061328427384936) (lf 16040452263) (lf 16040452263)) (lf 7315726437) (lf 123156242350110) (lf 1080963977804431406)) (node (lf 4362543157) (lf 17248952557) (lf 117661166649411) (lf 123158994010166)))) (node (node (node (node (lf 1597579) (lf 7896161332227578953792) (lf 1597579) (lf 1597579)) (lf 1564851) (lf 1135041811574325428) (lf 123159665205334)) (node (node (lf 1237015) (lf 1130511268542185492) (lf 1237015) (lf 1237015)) (lf 117111747322053) (lf 3506477) (lf 7895990176750040891422)) (node (node (lf 30239724216359) (lf 1107976777194455078) (lf 30239724216359) (lf 30239724216359)) (lf 1827027) (lf 3506557) (lf 123159530078248)) (node (lf 1482805) (lf 15638257863) (lf 123156845584428) (lf 1135030263077634094))) (node (node (node (lf 9597689991) (lf 16107962568) (lf 9597689991) (lf 9597689991)) (lf 4094009373) (lf 206716105818168) (lf 1008900885000323100)) (node (node (lf 1237129) (lf 1130534360702631992) (lf 1237129) (lf 1237129)) (lf 112713566560397) (lf 3522871) (lf 918839887703572510)) (node (node (lf 11745468587) (lf 1099009160492515438) (lf 11745468587) (lf 11745468587)) (lf 14832804045) (lf 864780749122306076) (lf 918839888643096620)) (node (lf 6936804533563976614036) (lf 15906726091) (lf 1135006073083625524) (lf 123158725558324))) (node (node (node (lf 95118293049483) (lf 1135030265761988694) (lf 95118293049483) (lf 95118293049483)) (lf 532543) (lf 25636487230) (lf 123158725361692)) (node (node (lf 846763051944411276) (lf 1130537662727225452) (lf 846763051944411276) (lf 846763051944411276)) (lf 8929188018558074372242) (lf 3375445) (lf 1080980469405351966)) (node (node (lf 130303739076749) (lf 9076626837863919976486) (lf 130303739076749) (lf 130303739076749)) (lf 1876163) (lf 810737553727979550) (lf 1135030262943416364)) (node (lf 9076653869361651925158) (lf 909359) (lf 954870336271843392) (lf 1135039059573309492))) (node (node (node (lf 95668115988614) (lf 137998642544660) (lf 95668115988614) (lf 95668115988614)) (lf 17248559295) (lf 3473693) (lf 963857187447570462)) (node (node (lf 303139) (lf 1098969577671262246) (lf 303139) (lf 303139)) (lf 15101255893) (lf 3211625) (lf 963870381587218472)) (node (node (lf 16174669997) (lf 1153056760912593012) (lf 16174669997) (lf 16174669997)) (lf 15906709733) (lf 131954482855966) (lf 7896071250339426730030)) (node (lf 12416639157) (lf 16577896691) (lf 116561923440707) (lf 1080981570527608886))))) (node (node (node (node (node (lf 1106053) (lf 112163609378880) (lf 1106053) (lf 1106053)) (lf 499755) (lf 8389566549) (lf 16107798723)) (node (node (lf 1220629) (lf 138004279689320) (lf 1220629) (lf 1220629)) (lf 565315) (lf 3473695) (lf 6715389548831227346974)) (node (node (lf 1400995) (lf 1108015259832991852) (lf 1400995) (lf 1400995)) (lf 1761481) (lf 3252619) (lf 13691846696)) (node (lf 131954281660588) (lf 15906676901) (lf 98966985670696) (lf 954875282866208814))) (node (node (node (lf 4630814725) (lf 1080981571198697536) (lf 4630814725) (lf 4630814725)) (lf 2056363) (lf 7986667575) (lf 16107962435)) (node (node (lf 14429708439) (lf 747687700647411739) (lf 14429708439) (lf 14429708439)) (lf 8412670172895966150788) (lf 3277107) (lf 918833290633707550)) (node (node (lf 1035927981531652258) (lf 140753998282870) (lf 1035927981531652258) (lf 1035927981531652258)) (lf 2056395) (lf 3441023) (lf 138553498501160)) (node (lf 93091568025198314593337380) (lf 16577781959) (lf 819754099167117364) (lf 1008906384169156660))) (node (node (node (lf 13355835527) (lf 123159665279062) (lf 13355835527) (lf 13355835527)) (lf 12953559197) (lf 2072701) (lf 900818891990007836)) (node (node (lf 1515657) (lf 1130531062973005892) (lf 1515657) (lf 1515657)) (lf 990904631520952460) (lf 3522875) (lf 9298023791147809767454)) (node (node (lf 59926403964965) (lf 9076897043945958047764) (lf 59926403964965) (lf 59926403964965)) (lf 16980353181) (lf 963859940924637212) (lf 123158725492780)) (node (lf 9002857885867424645268) (lf 139104127639725) (lf 109963377926198) (lf 131955087015988))) (node (node (node (lf 112711552966797) (lf 16845488264) (lf 112711552966797) (lf 112711552966797)) (lf 516143) (lf 141303419248833) (lf 7896161312436369653788)) (node (node (lf 1302559) (lf 140754334679156) (lf 1302559) (lf 1302559)) (lf 12544308434414017740820) (lf 3359063) (lf 1135030262003892254)) (node (node (lf 11142328850567594852390) (lf 1153049060304551992) (lf 11142328850567594852390) (lf 11142328850567594852390)) (lf 1892515) (lf 109961766527006) (lf 7822230230848925761582)) (node (lf 35737953558581) (lf 131957436235950) (lf 123158187761728) (lf 1008911881861595190)))) (node (node (node (node (lf 1597573) (lf 131954818678848) (lf 1597573) (lf 1597573)) (lf 417835) (lf 139104664576181) (lf 123159530987604)) (node (node (lf 14295408787) (lf 137999850520614) (lf 14295408787) (lf 14295408787)) (lf 1614019) (lf 3309863) (lf 1008900885134540830)) (node (node (lf 55528357437477) (lf 101164600361016) (lf 55528357437477) (lf 55528357437477)) (lf 761939) (lf 3187075) (lf 16107765800)) (node (lf 3691421747) (lf 1892455) (lf 13423370280) (lf 1008922876441165870))) (node (node (node (lf 11074117765) (lf 15034056904) (lf 11074117765) (lf 11074117765)) (lf 4362575925) (lf 1112522164304265398) (lf 138554572562556)) (node (node (lf 118209782145171) (lf 140754334023716) (lf 118209782145171) (lf 118209782145171)) (lf 1035937878814244998) (lf 3473717) (lf 1080962877219045406)) (node (node (lf 31338833174565) (lf 140748495372324) (lf 31338833174565) (lf 31338833174565)) (lf 8389369941) (lf 734173611149213724) (lf 7822230229749414133804)) (node (lf 101716973740197) (lf 1621353597059760168) (lf 954862087988478004) (lf 918839889179967540))) (node (node (node (lf 13490004103) (lf 1008923978502946900) (lf 13490004103) (lf 13490004103)) (lf 16980091061) (lf 141304224719085) (lf 7896026204447548293148)) (node (node (lf 1286299) (lf 140750642962500) (lf 1286299) (lf 1286299)) (lf 1062970472097415308) (lf 3547567) (lf 123158725378078)) (node (node (lf 1351139265865949220) (lf 9002839860469435924516) (lf 1351139265865949220) (lf 1351139265865949220)) (lf 17248821471) (lf 123158389817372) (lf 1008922876306948140)) (node (lf 93696104730989123407855654) (lf 132507057627309) (lf 123158390030390) (lf 1080980470881746996))) (node (node (node (lf 918828892453707914) (lf 138004548092012) (lf 918828892453707914) (lf 918828892453707914)) (lf 12953575583) (lf 1157563658807279808) (lf 9298122869240100470812)) (node (node (lf 999903581552459926) (lf 135249460789366) (lf 999903581552459926) (lf 999903581552459926)) (lf 9003002017000365523092) (lf 3391835) (lf 112161863352360)) (node (node (lf 11745452175) (lf 1153056756886061112) (lf 11745452175) (lf 11745452175)) (lf 1990851) (lf 963859941058854942) (lf 900819992709611566)) (node (lf 4362543159) (lf 16175194345) (lf 1135014321366990912) (lf 963880283634581558)))) (node (node (node (node (lf 1597575) (lf 123158994092096) (lf 1597575) (lf 1597575)) (lf 1548459) (lf 1135041812513849524) (lf 1135023667417153620)) (node (node (lf 12147925125) (lf 138004682358894) (lf 12147925125) (lf 12147925125)) (lf 1613893) (lf 3391789) (lf 900815593589293086)) (node (node (lf 1026919682161262724) (lf 1098968478428069924) (lf 1026919682161262724) (lf 1026919682161262724)) (lf 1810643) (lf 3416479) (lf 15034056744)) (node (lf 12282388627) (lf 6912794663) (lf 15032934440) (lf 1080981569990737966))) (node (node (node (lf 13221798021) (lf 1135023667752697940) (lf 13221798021) (lf 13221798021)) (lf 4094074925) (lf 7986815033) (lf 109961632088092)) (node (node (lf 12416376981) (lf 1130537658029604902) (lf 12416376981) (lf 12416376981)) (lf 1044945627757707400) (lf 3408183) (lf 1080963976730689566)) (node (node (lf 1333096278779019300) (lf 1098979473678565432) (lf 1333096278779019300) (lf 1333096278779019300)) (lf 15101305037) (lf 810737553593761820) (lf 1008906383632285740)) (node (lf 101716973625493) (lf 131957033582792) (lf 123157382455348) (lf 1080969475765305396))) (node (node (node (lf 13624254603) (lf 1135030265627770964) (lf 13624254603) (lf 13624254603)) (lf 1564735) (lf 9335178535360133824700) (lf 1008911880116764700)) (node (node (lf 1286173) (lf 1130534363923857512) (lf 1286173) (lf 1286173)) (lf 5839167571) (lf 3162439) (lf 123158993813534)) (node (node (lf 11611185293) (lf 9076897052742051069988) (lf 11611185293) (lf 11611185293)) (lf 1892581) (lf 1134992876326379548) (lf 1080981569856520236)) (node (lf 93696104730988573316399126) (lf 8855504637150434525356) (lf 112163273834560) (lf 9298122882434240004148))) (node (node (node (lf 783713206178758790) (lf 17181139080) (lf 783713206178758790) (lf 783713206178758790)) (lf 1581121) (lf 3547567) (lf 783713199668396062)) (node (node (lf 532511) (lf 1098968478159634468) (lf 532511) (lf 532511)) (lf 1540295949585891350) (lf 3514795) (lf 123157382332456)) (node (node (lf 16040452239) (lf 9076897090125446414440) (lf 16040452239) (lf 16040452239)) (lf 7047258181) (lf 123155906060318) (lf 9297978763947629002798)) (node (lf 3825639465) (lf 17248952553) (lf 117661167542358) (lf 1008922876978036790)))) (node (node (node (node (lf 1335443) (lf 1008922877649125440) (lf 1335443) (lf 1335443)) (lf 2056383) (lf 2023543) (lf 131955757965398)) (node (node (lf 47832447049751) (lf 1130534358286712852) (lf 47832447049751) (lf 47832447049751)) (lf 125907840344261) (lf 3359023) (lf 1008901984646184990)) (node (node (lf 88859811084653856798556166) (lf 1107986672799105080) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (lf 1827019) (lf 3539325) (lf 1135023662652096552)) (node (lf 31339638579237) (lf 15638257831) (lf 123158389948460) (lf 1135039059170656302))) (node (node (node (lf 11208302727) (lf 138553499123836) (lf 11208302727) (lf 11208302727)) (lf 8389107757) (lf 206716105719864) (lf 900815593455075356)) (node (node (lf 1515671) (lf 1130537659237564472) (lf 1515671) (lf 1515671)) (lf 130305886871693) (lf 3359035) (lf 7822284265248361283614)) (node (node (lf 11611234443) (lf 140753864081524) (lf 11611234443) (lf 11611234443)) (lf 16980353237) (lf 878307490923020316) (lf 7822284272944942678060)) (node (lf 9002857885867424759972) (lf 15906726059) (lf 1135014320561684532) (lf 131954818580532))) (node (node (node (lf 112710479093899) (lf 1135039061855010902) (lf 112710479093899) (lf 112710479093899)) (lf 4228309039) (lf 210014640652350) (lf 131954818383900)) (node (node (lf 990878240020267148) (lf 1130537662861443182) (lf 990878240020267148) (lf 990878240020267148)) (lf 1744981) (lf 3391829) (lf 1008923974879068190)) (node (node (lf 8707709974640019669132) (lf 9076861025044543668262) (lf 8707709974640019669132) (lf 8707709974640019669132)) (lf 1876131) (lf 878300893987373086) (lf 1135039059036438572)) (node (lf 9076653869361651925142) (lf 131957436268774) (lf 963875884313002048) (lf 900825490804703286))) (node (node (node (lf 3422740499) (lf 137999850504230) (lf 3422740499) (lf 3422740499)) (lf 12953559225) (lf 3490077) (lf 123155905839134)) (node (node (lf 319523) (lf 1044936277747367992) (lf 319523) (lf 319523)) (lf 14430150857) (lf 3244397) (lf 123157516566568)) (node (lf 16174817455) (lf 16443580645) (lf 1134996726899245086) (lf 1008911881324724270)) (node (lf 12953526455) (lf 16443662547) (lf 117661435084867) (lf 9298122883533751631926))))) (node (node (node (node (node (lf 1138821) (lf 954873085050912832) (lf 1138821) (lf 1138821)) (lf 516147) (lf 8389566517) (lf 963886879429279828)) (node (node (lf 46732801187861) (lf 138004682342510) (lf 46732801187861) (lf 46732801187861)) (lf 581699) (lf 3490079) (lf 7084324430306089467934)) (node (node (lf 1466531) (lf 1108016359344619630) (lf 1466531) (lf 1466531)) (lf 1843413) (lf 3424633) (lf 116561655005224)) (node (lf 16107700398) (lf 16443547845) (lf 100066497314856) (lf 123158993944622))) (node (node (node (lf 9463472261) (lf 9298122889031309770816) (lf 9463472261) (lf 9463472261)) (lf 2056347) (lf 135805928259798) (lf 16107962563)) (node (node (lf 12282159239) (lf 1130494776941264932) (lf 12282159239) (lf 12282159239)) (lf 1630279) (lf 3375413) (lf 7822230222052832739358)) (node (node (lf 1035923583015338118) (lf 1107967981235650582) (lf 1035923583015338118) (lf 1035923583015338118)) (lf 1663131) (lf 3473791) (lf 918829993038299180)) (node (lf 93091568025198314593337364) (lf 16577781927) (lf 864790095440904244) (lf 1080963978207084596))) (node (node (node (lf 11208417415) (lf 1135024767532761174) (lf 11208417415) (lf 11208417415)) (lf 16980123837) (lf 1711436585663037500) (lf 1008905283046899740)) (node (node (lf 101165137297544) (lf 1130534361507938372) (lf 101165137297544) (lf 101165137297544)) (lf 1062962225558880396) (lf 3375425) (lf 112163609100318)) (node (node (lf 1351112876580225060) (lf 1153055654958497812) (lf 1351112876580225060) (lf 1351112876580225060)) (lf 15101321375) (lf 963856087936163868) (lf 131954818514988)) (node (lf 1499191) (lf 139104396091621) (lf 109964250497078) (lf 1135019268364009524))) (node (node (node (lf 774704907278172292) (lf 91268592222235) (lf 774704907278172292) (lf 774704907278172292)) (lf 516127) (lf 141304157569248) (lf 1008922875233206300)) (node (node (lf 1288063580369010710) (lf 140754334695542) (lf 1288063580369010710) (lf 1288063580369010710)) (lf 12544308438262509764628) (lf 3408215) (lf 1135039058096914462)) (node (node (lf 1360147563759878182) (lf 9076870042139403075640) (lf 1360147563759878182) (lf 1360147563759878182)) (lf 1990891) (lf 954852741804097566) (lf 1008905284254859310)) (node (lf 31339772813353) (lf 131407344877742) (lf 123158390112320) (lf 1080969475899523126)))) (node (node (node (node (lf 1138823) (lf 1135017070146060352) (lf 1138823) (lf 1138823)) (lf 11584834534455200006170) (lf 139104664461493) (lf 131955623747668)) (node (node (lf 10537312389) (lf 138001058480184) (lf 10537312389) (lf 10537312389)) (lf 1630403) (lf 3375401) (lf 6641611579735509680158)) (node (node (lf 810742502000967812) (lf 1107966881589805076) (lf 810742502000967812) (lf 810742502000967812)) (lf 679963) (lf 3219847) (lf 138551887888424)) (node (lf 92487031301390908245950482) (lf 7047274567) (lf 13691805736) (lf 1080980470479093806))) (node (node (node (lf 13221601413) (lf 16107798728) (lf 13221601413) (lf 13221601413)) (lf 4362575917) (lf 135805122822326) (lf 900806797361922076)) (node (node (lf 118209782210711) (lf 1130504672680280102) (lf 118209782210711) (lf 118209782210711)) (lf 13490512009) (lf 3506485) (lf 9297969747952281223198)) (node (node (lf 57727112241189) (lf 828753600431194150) (lf 57727112241189) (lf 57727112241189)) (lf 6241820701) (lf 711654507528044572) (lf 1008905284120641580)) (node (lf 134702322573477) (lf 132506789404873) (lf 954870335466537012) (lf 7822284277342989189172))) (node (node (node (lf 109960357789828) (lf 1080981572540874836) (lf 109960357789828) (lf 109960357789828)) (lf 12684992669) (lf 9445872513900345131196) (lf 1008906382558543900)) (node (node (lf 1302683) (lf 140754334285892) (lf 1302683) (lf 1302683)) (lf 614471) (lf 3195205) (lf 131954818400286)) (node (node (lf 11611234469) (lf 9076626836764408348708) (lf 11611234469) (lf 11611234469)) (lf 17248821469) (lf 131952335355932) (lf 1080980470344876076)) (node (lf 93696104730989123407855638) (lf 139104127590605) (lf 131953610481718) (lf 9298113875234985246772))) (node (node (node (lf 918828892453707908) (lf 138004682309742) (lf 918828892453707908) (lf 918828892453707908)) (lf 12819292335) (lf 141303352131776) (lf 131956428996636)) (node (node (lf 999903581552459918) (lf 747687707224096804) (lf 999903581552459918) (lf 999903581552459918)) (lf 1761367) (lf 3440987) (lf 123156979630120)) (node (node (lf 12819226791) (lf 9076861041537218084932) (lf 12819226791) (lf 12819226791)) (lf 1990819) (lf 963857187447791646) (lf 918834391219093550)) (node (lf 3825655849) (lf 17248952559) (lf 13691846851) (lf 123158725574710)))) (node (node (node (node (lf 1204363) (lf 131955087114304) (lf 1204363) (lf 1204363)) (lf 1548443) (lf 1103514964915290292) (lf 123159664943190)) (node (node (lf 14295670933) (lf 17181925518) (lf 14295670933) (lf 14295670933)) (lf 1459221259480481796) (lf 3440941) (lf 918829992098775070)) (node (node (lf 8412526040113556504708) (lf 1107975677682827300) (lf 8412526040113556504708) (lf 8412526040113556504708)) (lf 1810635) (lf 3441021) (lf 16107798568)) (node (lf 16308953267) (lf 16040927463) (lf 15033983016) (lf 9298122879135705120814))) (node (node (node (lf 2617434119) (lf 123159665246294) (lf 2617434119) (lf 2617434119)) (lf 4094074909) (lf 7852597305) (lf 123155771621404)) (node (node (lf 1237141) (lf 1130511270958104632) (lf 1237141) (lf 1237141)) (lf 13758980235) (lf 3424567) (lf 9297978755151535980574)) (node (node (lf 1400875) (lf 140749837549624) (lf 1400875) (lf 1400875)) (lf 16980386013) (lf 819744752848519196) (lf 9297978762848117375020)) (node (lf 134702591025317) (lf 131957033566408) (lf 123158390014004) (lf 9298023803242437673012))) (node (node (node (lf 11476787339) (lf 1135039061720793172) (lf 11476787339) (lf 11476787339)) (lf 4362592311) (lf 210014640652350) (lf 954873082634993692)) (node (node (lf 6241361941) (lf 1130537662458789992) (lf 6241361941) (lf 6241361941)) (lf 14295916691) (lf 3293511) (lf 7896161313535881281566)) (node (node (lf 15906218149) (lf 1153056755543883812) (lf 15906218149) (lf 15906218149)) (lf 1925349) (lf 1135014318951071772) (lf 9298122878036193493036)) (node (lf 135802102669479) (lf 9298226494919463764140) (lf 954868685058244672) (lf 131956429193268))) (node (node (node (lf 95667109314694) (lf 17181925512) (lf 95667109314694) (lf 95667109314694)) (lf 1441187619047702584) (lf 3375389) (lf 810734797835272222)) (node (node (lf 532509) (lf 828753600028540966) (lf 532509) (lf 532509)) (lf 16577650887) (lf 3260771) (lf 109963377033256)) (node (node (lf 96218744414351) (lf 1153055660595642472) (lf 96218744414351) (lf 96218744414351)) (lf 7047258149) (lf 123158389833758) (lf 918839888777314350)) (node (lf 4362543145) (lf 1153054011731837160) (lf 16107765827) (lf 1080980471015964726)))) (node (node (node (node (lf 1597587) (lf 1080980471687053376) (lf 1597587) (lf 1597587)) (lf 1466539) (lf 974935) (lf 1135024764781297750)) (node (node (lf 10671546515) (lf 1130537656821645332) (lf 10671546515) (lf 10671546515)) (lf 8412670172896167502018) (lf 3408175) (lf 9297942726354516951070)) (node (node (lf 88859811120682653817520134) (lf 140749837533240) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (lf 2056415) (lf 3359103) (lf 123159664312360)) (node (lf 64325255864357) (lf 16577847527) (lf 123156980588590) (lf 900819993112264756))) (node (node (node (lf 13355786375) (lf 138554572865660) (lf 13355786375) (lf 13355786375)) (lf 8389107741) (lf 2072827) (lf 918829991964557340)) (node (node (lf 12416360585) (lf 1130538758749208632) (lf 12416360585) (lf 12416360585)) (lf 121509793800333) (lf 3391803) (lf 7896071241543333707806)) (node (node (lf 11745452171) (lf 140753998299254) (lf 11745452171) (lf 11745452171)) (lf 14832803997) (lf 109961632309276) (lf 7896071249239915102252)) (node (lf 9002857885867424759956) (lf 1941613) (lf 864791194952532022) (lf 1135017069340753972))) (node (node (node (lf 95118293049477) (lf 138554573062268) (lf 95118293049477) (lf 95118293049477)) (lf 4228309023) (lf 141304224686305) (lf 1135017067730141212)) (node (node (lf 990895282651873428) (lf 1108019656671526939) (lf 990895282651873428) (lf 990895282651873428)) (lf 64327135043605) (lf 3424597) (lf 1080981568916996126)) (node (node (lf 1433647) (lf 9076897053841562697766) (lf 1433647) (lf 1433647)) (lf 1925351) (lf 864780749256523806) (lf 6715425586424339398702)) (node (lf 9076626847213796245654) (lf 1080995317913796782) (lf 963875879145463872) (lf 918839889314185270))) (node (node (node (lf 10134659219) (lf 138001058463800) (lf 10134659219) (lf 10134659219)) (lf 17248559293) (lf 3522845) (lf 1134993975837786142)) (node (node (lf 417827) (lf 1098979473275912248) (lf 417827) (lf 417827)) (lf 1761493) (lf 3309933) (lf 963875879145439272)) (node (lf 16174817453) (lf 15638241445) (lf 1134993975838007326) (lf 1080969475362652206)) (node (lf 12953526453) (lf 16443662515) (lf 15034056867) (lf 131956429209654))))) (node (node (node (node (node (lf 1204357) (lf 963880284305670208) (lf 1204357) (lf 1204357)) (lf 516139) (lf 7852433461) (lf 963886874261880899)) (node (node (lf 10537312403) (lf 138005084995700) (lf 10537312403) (lf 10537312403)) (lf 614467) (lf 3178785) (lf 900814494077648926)) (node (node (lf 1351717) (lf 140753864032372) (lf 1351717) (lf 1351717)) (lf 1745097) (lf 3449251) (lf 117661166649384)) (node (lf 16107700396) (lf 16443547813) (lf 105564055535656) (lf 1135019267961356334))) (node (node (node (lf 11074084997) (lf 131956429291584) (lf 11074084997) (lf 11074084997)) (lf 9224227824150015983770) (lf 135805928259766) (lf 138553498501187)) (node (node (lf 14429642887) (lf 1130504672546062372) (lf 14429642887) (lf 14429642887)) (lf 12027736550504384708614) (lf 3391797) (lf 7896017198347805163550)) (node (node (lf 1035927981061849222) (lf 828752500919566372) (lf 1035927981061849222) (lf 1035927981061849222)) (lf 9224371956932425629850) (lf 3506559) (lf 1008901985585709100)) (node (lf 93091568025196665124454420) (lf 15503777959) (lf 878307492533633076) (lf 9297978767246163886132))) (node (node (node (lf 13356032135) (lf 16107962572) (lf 13356032135) (lf 13356032135)) (lf 12685058221) (lf 1711436585662906428) (lf 1080962877084827676)) (node (node (lf 237595) (lf 1130537660042870852) (lf 237595) (lf 237595)) (lf 1062970472097464460) (lf 3408193) (lf 954873082769211422)) (node (node (lf 1351139264859291684) (lf 9076897045045469675542) (lf 1351139264859291684) (lf 1351139264859291684)) (lf 14967038111) (lf 123156242333724) (lf 123158993928236)) (node (lf 31339772698647) (lf 139104396091597) (lf 963877534855512118) (lf 7896161325630509187124))) (node (node (node (lf 918820095354028164) (lf 138001997955142) (lf 918820095354028164) (lf 918820095354028164)) (lf 12953575607) (lf 141304157569216) (lf 1008923974744850460)) (node (node (lf 855771350710796430) (lf 81373256810516) (lf 855771350710796430) (lf 855771350710796430)) (lf 16443416773) (lf 3424599) (lf 954857684640038952)) (node (node (lf 1360147564766552106) (lf 9076897063737167347768) (lf 1360147564766552106) (lf 1360147564766552106)) (lf 1925315) (lf 954849988058832926) (lf 9297969756748374245422)) (node (lf 3825655861) (lf 16175194349) (lf 131954281570368) (lf 9298023804341949300790)))) (node (node (node (node (lf 1204359) (lf 954875284074168384) (lf 1204359) (lf 1204359)) (lf 1564861) (lf 1135041812513980628) (lf 1135023665269669972)) (node (node (lf 12147990677) (lf 138001998004294) (lf 12147990677) (lf 12147990677)) (lf 1663171) (lf 3457321) (lf 6715398556030482104350)) (node (node (lf 1026919682631049378) (lf 828752500785348644) (lf 1026919682631049378) (lf 1026919682631049378)) (lf 1558296054108602394) (lf 3375485) (lf 116561923440680)) (node (lf 12282405043) (lf 7047274535) (lf 116559171977256) (lf 9298113871936450363438))) (node (node (node (lf 11074183301) (lf 123159531028564) (lf 11074183301) (lf 11074183301)) (lf 4362575901) (lf 7986913385) (lf 7895918118056491204636)) (node (node (lf 7896026205551422750854) (lf 1130511269750145062) (lf 7896026205551422750854) (lf 7896026205551422750854)) (lf 13490495625) (lf 3522869) (lf 7084369466302363254814)) (node (node (lf 57728185999399) (lf 1044926382545371174) (lf 57728185999399) (lf 57728185999399)) (lf 8389369885) (lf 878288799225069596) (lf 9297969755648862617644)) (node (lf 134702322573461) (lf 131957033582820) (lf 963877534721294388) (lf 7896071253637961613364))) (node (node (node (lf 9597722763) (lf 9298122900026426048596) (lf 9597722763) (lf 9597722763)) (lf 16980091053) (lf 9445872513900345000124) (lf 900825489059872796)) (node (node (lf 1269907) (lf 1130537660177088582) (lf 1269907) (lf 1269907)) (lf 909383) (lf 3227973) (lf 1135017067864358942)) (node (node (lf 130303739125901) (lf 1153022670682914852) (lf 130303739125901) (lf 130303739125901)) (lf 140752589668572) (lf 131954482839580) (lf 9298113870836938735660)) (node (lf 93696104703966975552176150) (lf 139104127393965) (lf 109964049014848) (lf 1008923976355463220))) (node (node (node (lf 96217938911371) (lf 138005084962932) (lf 96217938911371) (lf 96217938911371)) (lf 12819292319) (lf 3449251) (lf 1135030261869674524)) (node (node (lf 253981) (lf 828752500516913188) (lf 253981) (lf 253981)) (lf 1540295949585891398) (lf 3490139) (lf 109963242799144)) (node (node (lf 11745419407) (lf 9076861042636729712710) (lf 11745419407) (lf 11745419407)) (lf 8929278100447367282850) (lf 963877533244899358) (lf 1008906383766503470)) (node (lf 35737953542185) (lf 16175177961) (lf 116561655914580) (lf 1135017069474971702)))) (node (node (node (node (lf 1335435) (lf 1135019269169315904) (lf 1335435) (lf 1335435)) (lf 2056381) (lf 9298262528114529304756) (lf 123159664312387)) (node (node (lf 7822230220957683957892) (lf 1130504671472320532) (lf 7822230220957683957892) (lf 7822230220957683957892)) (lf 11953940565910645915652) (lf 3457325) (lf 7822203200455068467230)) (node (node (lf 1368103) (lf 828753600296976422) (lf 1368103) (lf 1368103)) (lf 2056413) (lf 3473789) (lf 138552156323880)) (node (lf 8929043885775664726162) (lf 16577798375) (lf 123156846370860) (lf 131956429144110))) (node (node (node (lf 4765048839) (lf 1135024767264325718) (lf 4765048839) (lf 4765048839)) (lf 8389107765) (lf 206716105818216) (lf 900814493943431196)) (node (node (lf 12416376969) (lf 1130531062167699512) (lf 12416376969) (lf 12416376969)) (lf 1053954476615417994) (lf 3473719) (lf 900825489194090526)) (node (node (lf 3154485291) (lf 1108015260235645036) (lf 3154485291) (lf 3154485291)) (lf 15101304989) (lf 878301993364799516) (lf 900825490133614636)) (node (lf 134702322458773) (lf 7449976939) (lf 131953476263988) (lf 954873084245606452))) (node (node (node (lf 7453250302387237781643) (lf 131956429471830) (lf 7453250302387237781643) (lf 7453250302387237781643)) (lf 4362592303) (lf 25636552766) (lf 963880281889751068)) (node (node (lf 10478164998020038606868) (lf 140754334580840) (lf 10478164998020038606868) (lf 10478164998020038606868)) (lf 14430134419) (lf 3457359) (lf 1008922875367424030)) (node (node (lf 15906218125) (lf 9002839861568947552294) (lf 15906218125) (lf 15906218125)) (lf 1990885) (lf 774708756708950046) (lf 131956429127724)) (node (lf 7010591510958326464662) (lf 7449960495) (lf 954868679756505152) (lf 1135030263480287284))) (node (node (node (lf 95668115988618) (lf 16845488268) (lf 95668115988618) (lf 95668115988618)) (lf 12953575609) (lf 3440925) (lf 864777994169024542)) (node (node (lf 158333969612828) (lf 1044926382142717990) (lf 158333969612828) (lf 158333969612828)) (lf 9076798001593970114710) (lf 3178857) (lf 112162400288808)) (node (node (lf 12953444525) (lf 1153056760107286632) (lf 12953444525) (lf 12953444525)) (lf 7315693637) (lf 131952335372318) (lf 7822284274044454305838)) (node (lf 106115288719541) (lf 7986896947) (lf 138551887888451) (lf 1008923976489680950)))) (node (node (node (node (lf 7158066364012550996100) (lf 9298113881832055013440) (lf 7158066364012550996100) (lf 7158066364012550996100)) (lf 1466523) (lf 974903) (lf 1135024762163740739)) (node (node (lf 10671546503) (lf 140747891441684) (lf 10671546503) (lf 10671546503)) (lf 8412634141899923931268) (lf 3457327) (lf 7084360459103108497438)) (node (node (lf 100617059360903) (lf 1108015260101427308) (lf 100617059360903) (lf 100617059360903)) (lf 1728715) (lf 3383707) (lf 131955757334568)) (node (lf 64324987297813) (lf 16040911047) (lf 123156979802158) (lf 7822239241346715402292))) (node (node (node (lf 10134610055) (lf 963886882180743252) (lf 10134610055) (lf 10134610055)) (lf 12953559221) (lf 2056435) (lf 7895990175650529263644)) (node (node (lf 1220745) (lf 140754334187576) (lf 1220745) (lf 1220745)) (lf 130305886822541) (lf 3440955) (lf 1008911880250982430)) (node (node (lf 8633859947400709554314) (lf 9076626827968315326484) (lf 8633859947400709554314) (lf 8633859947400709554314)) (lf 16980353229) (lf 112163273539612) (lf 1008911881190506540)) (node (lf 9002839869819446395028) (lf 1639370194860933164) (lf 864791188510081078) (lf 954875283268862004))) (node (node (node (lf 112710479093893) (lf 138005084799003) (lf 112710479093893) (lf 112710479093893)) (lf 516151) (lf 141304224686273) (lf 963882480913006620)) (node (node (lf 990895282651873420) (lf 1130538762775740532) (lf 990895282651873420) (lf 990895282651873420)) (lf 12544308438262509879364) (lf 3490133) (lf 9298122870339612098590)) (node (node (lf 61026049810471) (lf 1153056755678101542) (lf 61026049810471) (lf 61026049810471)) (lf 1990887) (lf 864777994370547742) (lf 7084360467899201519662)) (node (lf 9076653869361651826838) (lf 1080995317913796782) (lf 963877535526600768) (lf 7822284278442500816950))) (node (node (node (lf 12013707411) (lf 138001863770180) (lf 12013707411) (lf 12013707411)) (lf 17248559289) (lf 3408159) (lf 6420241643651337650206)) (node (node (lf 1351843) (lf 1107986672530669624) (lf 1351843) (lf 1351843)) (lf 15101255881) (lf 3285391) (lf 123158187737128)) (node (lf 12886327468) (lf 16443613413) (lf 94568939094056) (lf 9298023799943902789678)) (node (lf 105565532897460) (lf 16577880275) (lf 15034056771) (lf 1135030263614505014))))))
set_option maxRecDepth 524288 in
private def p15572 : Prog := (q (q (q (ReplayFast.packedGroup 6 0x10e44fcc46f0a4527de4d389ee897f12fc29342df89ba0b7a4fac3370a0d27ce211845693e326044f7c25f083e115a4f6c18b097527ae04280d693d3097c20f89a9076913a6274852693cf0e1c08749df8e1607cc3dd49d3805e04324d1c3370a0525c619b80de92df099c0fd828092db0df4013811080fb00fc03e419780fe065a4adc48b093a059a4a8c04313bd24de1b28414923f12ec2488148920700ac08843e1805e0f821fec3fd032d144e0178387036e044a1c4c38900660a8a261c36506aa10520efc03103bd0f861be81b302250e2e0c781da8047008c48142cb89ba0c3a162c38702250ac62618454855f0e24088429b82a60442011c023126d00de013810c80470b1401c802312e20ac40264023923e009401c804d00460abc4b640238536254401c82cb006e008c4ad838b13c10a6e01c8025009a0b2c027815300d204441a9829b13c225b401b895a8597013c01282cb12a2054c20c806900ca0eee047824906eb0d044bd42cb807204b4165402380460dd41c7c3ab09f2133414a42cb89aa256a01bc38f058a247c027804d08f613dc01b82ad12dd0b16012891e81f70b1418a82ca806f0e4c01b835d07c203ea0a7c14f0776144a4bec18f0371147e1d281248a270144081411d8682141a01ac0350239141e121897a8a0309ac07344ff872e13c2174c34501d1077e17481de82db039c0b6826f024113d615a8056852f11ec1b9802109f2133414b447b86e60eaa15ec2bd08f513ce1f983b289df0d144c244ed866e036a275c0ef0cb1137e220897c8997010402642a78682268a06bc0c701ad039606480e482370a1415340fb81f6046a25cc4cb097111f6265847c897f13cc25f44c189e6137a247c501091d12a628384a8897b144c25e448b8a26122a258c51f0961063627f818c86a313d41a8430f89da0c3a25fc4ef061d12f6275830e841b12fc10644a389820832245c4bd04190636251818c877f032c1df41c3873e070a23dc0370915114607f89d2827f10f422840cf819611ea040c0cf0101040e081813e824b040409241238202048a15bc28f056d036606580d881b7032c06d40e18196038208ac0ff0229044e07f8112821f03fc087411181fe0442090c10102410a8e14582a2889f10f4227444d887a11320cbc105032d0b6614882d8821b03fc08640e9819a03a2073c0cd01cd114e21e8452891308f4244429d85160a7214fc28b053d267e19f899e93cb00140b7807493c7027400f49e1807604040b7812485570ab415549df873e0aaa093c03b024d0476097811c93bb0c7c17b41278202049a26dc51309b513560b789ce852f0a0c14b411d81f60e3c08e4127874a049a25dc51f09760832150c28b05410efe19e80da823b071c08e416b82d6089a1dbc3b7077d0f860ae8074857b0f8426a42b9857a0ae419341d587fa089a093c1d5024d13c61fc8424891703ec1c9811c87c313c424543a786360b02023c047074d077e14583e083bb077410c81de8553009421641c3851a0aa20dfc1c3042206fa397c72f0f6a08ec394472f846208ac116872e883303fc015810c882710641ab841293b70cd44ecc45d069d275e28b84978a02125a40fc405080e207a4eac13702cd274e1c4811493a3013c03249cb84da075a249c9cb0925273e0278074939b013c039442d809e01a2214c42906be10b24e5c5130a4103b6066831101d9130e294820d0996130a4e4c523096b141c25a40ed80ea03b206fc0cb01bd271e008836e87bf05c41d083de938b0a1401b82a69387063c113451d8a3a147c26c49c1880622724dfc2df137b145426ec50709b90ffe1b7843f07fe0c9a285c66d01de1b8212bc25704e9141628a843908df11bc282429585060a52269c50b09a5111611b844480db10fc03649bb85060dcc14a406d87f60c9a035c06b000a01b21f1c26f07c503ae06680ea9373139c2404451867e11424c7c195044d22464498891064d0a7e1c48033053d134627884d088570fe4215405781a2015a155c28d05550e9e14683a689af263c26b43a7874e0aaa094c101025111ee19b847a9367093406ec33d01b926c606589b28a07032c4d844fb8a0613ea257c4af10ba0f2c3ac44af878e0f3c3ab447388e612ba286c43d08a1133628684cc89c7147c27149b78a26124a4dac4e30a3e143a274c4f309d1139e23784e6935b032c4d649b3868226c612180de80c70d0403149ad868626b24d7c4cd0a1a13e24d6c25101bd0ed62028237088d0ece1d98353076926ae1a9835507b526a622b89a79302143a4d2c5210a22267611a899c9347017c06f49a182060414113499f887a093c1e78452933b0cbc2028446932f265c13a44a78a26129a4cdc28f05220c9a4ccc2d305c10bce16982f2845f08c4117865c848f04e41238226932f144426346a18c5a1a844cac249011e25ea4c9c18b03991226197844687c7033405080ea87c30e14150435d8a16122203cc3e106ba0f8a03bc077001a01e24c8c52904ea132623984c8931f1404292498d84e2060a4c5c4591313059c4c3c525093f140424f449b8a3e126a03ec07d003d261606680ec8a23144c28849838a4e121627984849303147c28e497f8a3a147c26240638196018c23dc24d01bd11c6238847a92fb0d941aa8251068625ec06e8453011e105206ec0cb012203724bdc0cb01b9) (q (ReplayFast.packedGroup 6 0x9bc113429b80560a6a1c2c24912f5052e1c2814a831b093c50c40fd81fa06324f9c25f13e5135602084d4855f09ac27742a781960a9a0d7c24301b905661c1815880ff06bc03f403380660aba255c24509550be61a182f888a300cc2284a5784d61cda362c6c50289294606f87a900d10a76132845682970a741a0814a945709345154a2984920372513c34508c60d3a50dc0a104de075a50ac9850091284e1188a0083a30f3c09f41598056056408a41cf83a208140e7407f80fe0ff24e3c013138d277e01589de906f00bc41b49f9806620da4efc38302b204424c4c5e501e2152a4c1c0cd0ae9259607780f30a7525862a380ef0ae120de0aa8936900700940264449865e08f422447bb87360eba3d4c9ad005218ea206c28b051e0b021e0c3c507820dba205c40b081a0dba321c1370c8502b61378347015a03aa1afc35f06a610523b5c26f0142039a3a2c347014603a239bc347014603aa321c26307b2262a0a5c38503be0a8402f80e0828f052c1018146876709ac23642f984a2113a024c04905f20ecc07988088a370d0c28d463b868618ea319c34304a2113c1f884528b8b145425489a68a1b0d0c32143bf81220efa275c24913050ece02482f9076613ac2e287370d9a1ea4119850d101a09941808807083a115c29085110c65143619b82510a1a1174405450d8a1a200c1e3880a8e17115c4fc81f114351c1e20e82f28deb139428889fe8d9b0cdc4ca4643811e18ee128897a82cf0f640b34633860a280440245c581e60be22e1c27512fe115a275c0ef01e6193a024c04904f60be41d98049048613ac319823f0b8a07cc18285c28c6703bc31945c581de190a2e1c049048a08fc20982f90486170c4b08a1302f601dc49945c384862852024c2f901de01241d982f90c6e196c0bd863b0b1704dc1ec8a50896312c425244ab866a1b320e1c3d91312116a024c3b305f213ac19b897b01820cdc4bd808f011a043404180dd00921d1438589df10621eec11984070212269c4a584ab0826125c52b86cc80930cdc4bd808f011a021c4d1817b08c625bc03b870700b60c0405a80bf0852162c37a8a27038601222c5c58b003e162452f85c28b17162c52f85c48e0f0cdc4bd808f011a268c06e8069001a013405a846312de05ec1808429106e1b341f386f58ed61bbc38386f50f3b062c0f38a288ed7297c3ce87eb0ed607cc20e83d912c9297e0f6841f11fd13ae3a184eb0486037441c8709105e05ec3c0813714c225ec041808f14be1ee2530c3411055297e1198109080e269c52eca4d0289296e20481a485af0b5c0404a5984d2060252bc3bd02952956122846112dd294e122850c94a309940b3849f0a4a1162349c26508461a4a525c23f03fa0a0251fc0410241281e51f851488b3099422c49f18952068a4d3c233021207cc0d44983811e036249bc38302211b3e1bf893707a51b36230850c8d97107428284888d8f10e44fc84568d27026c22d898301c91a1e0228120894708cc0c581e502120684526814a821f0e0c087430d8232097406484a3093e058217cc6cd07661a1c18686cf04760be435b86cb02f61a4c1828a0707b21b1c22c89a714011b260d189f109491b1610581a28d43090c14044c188e2035a186c2f90d6e0c3423086ca895b0e1c1c18452861b1b1417c86b7048a04fc1e386cc85c3069425284ad0976130418682e085f30ecc07a862d0d960cdc35081f105f1146e128850c85f31a1c52883370a360ef417c86cf04a2292c28642f9845a096413a84c5098e26042888a010d8e0be43644a51880a101c36786c7149f094406e451b866e2924041897b04a21b3c28d8444949308b452484c704ea081c1028149034a29362548494949326dc2538a48949711743664a498292082c0d24a4784ea13144c08a1e8a3708b428b851b092e132413a8207029128fe26e82e0944b047c4e543b3876628fc07a8a250c591b2622b841d0d91291620e8a4384b2115a520c1ef04ad28fe1d986b702fa1b32512c0630d890ece1d980f3147e289228ec2d3083a0b8428e8456947f018c4014a3d930228ee1328a1e935326a44ff4a11849e284251cc31b058d28de04181a8946b0e041504a3388e613824cbc231132e111a518c18b08122872517c99113dd073621181cd1392115a515c337145528b604d842105e528ae067897b00520164043801e943b08dc50e4a2984ba026c21080e5039a12d42404a11866a2842513c3a102452896077864e85ab0b54040447d88fa1382511c4c90a11284622e8a109443265c5054a1f883a115a50ec1a5095214542234a19935a0d0c0ab850c87670ecc50c4a1b880e10e20e5c119039528660be883887670ecc077817d0cb5285e0c5841f0232072c25a852313dd20de2148413106e284c4bc841d083e1faa41bc7ef0f7a20dc419841f0136101c4a34a1581de196a4b0c0ef0cb920f604a81bc87670cdc120897b011e268c04680dd02fa054c0ab83b30a1a1eec41e88310812104c4ef8969017a241a1d9c46104fe0ecc20988310e16277c41e840312c2252c096893311fa132c4ab4a13880610143db4a1187921432507c41f141b27ec4f74a0b86560ed2504c34507c5058e24f81628563108c0c582b0940f098c1328692940b0f6422c4a03883a26a2500c32b0806111a4ffc403091127f64d3844693f7) (ReplayFast.packedGroup 6 0x2a96122845f15092a660f18274952f08ac503c1f1148d1c2e5058409140d039613280e4849f093c55242d584ba2afa045c08b05a91b1611986c48563097c15841b384b21c2a0d5c0cb03662a640d5476984be1da253ec511143308ec22345558a82100c2aa4003801a000c03241b7868618ec0db801485470afc15140158496114a003c015000e01a247dc34308a523c60668a188a3f28fc28f838a91df0d0c4d6804f14a1102e125840b08a50e061a082c085470e0415141b1804e29f20d5c1b1035523b647888fb11de04b447648fb91e204bc47648f191e223ec09588ec832306440448080807f00fc0208a96952303fc082836d06b62a420e5c25b03952b1e0de83f914ef2aac53b4abf81360392523c259148d12c61b583590829043e25881a481f700cc087841901f52ac62028abe954710042274a8981e61aa208fc0a5023e077253fc41913a6036252fc1091295296606e8414942f0e1c208442b87f210441a9842a93ef27dc56787d693ef101452c407395a201cc1b749f18aea03cc2f249eb80ba023406c49cb8a8e03d42f049c78a9603d42f2495b8316256a002c005156101ce4e3801900e5209e32280f50f610a9e33780f5105107364e58826827f073409f818d054d059e0b38490827f04fc4e5c0f50cd9272612f8423139627240e5413f827e209a22ac23508a9264631d808715aa1daa48fc1090dfd115619689ea854f04fc0c3427b8242297c02280c48347031c0648630827f0734122896f0ffa097c13d81e103fa1c8420f813f02ee11543cb413f8faa1c84122896f0ffa1d5c2268451027e146c31d83bd0106128a09fc757046609144b787fd0316142c52b8429122a01ac19f81a3027d09ee122896f0ffa0a0413582690a161b843cb851b031a143406483bd0eae1f5409b82330316247a0e6c85d039a09ec07986e084f709ec41341cd854e09ec0f0882704b208c44f882710e6e26440e649f1846209640f0879713af2a2413a40db8682023406d45298a5203d44d2c0f30c6114a632980ef0d7d13264c889f2854f09ec41380f501e6096433686e1054e26943fe885d104e08c40c182710e6e27c4294884709920eec5638274854f09ec41380f30dc203d433682a7134b018c42342a78ed6189431087570c861e5c4238ab50422064c1538070930f023c55184ea82cb261c0b2491d93ee282a364c9d7028d1a6e34d80ef0c8109ee13d824102ee25bc364850b123a1f540fe808f09d6292c0a98a7e923b1e5c39087fd03ca098c50b46c984d6295c48e89a50cd909ee390885d0eae09ec121896f0ffa1b243ea890383fa023c2758a4b0432240a364c1af10a208ec084840903ca062c364491d848625bc3fe81af10a221741358a5714961f5420f8429082610244bc427b8eae1c84285866d04d6295c52587d502122694108818104f62ad43fe81e512392a2e01280c4934b292c3ea885d12de1ff44d289f093cf018c3e0449b84c6126c54544518e4204243ab431f93ce043c20c845113a60c7a52cc4030f91293652c8280889b279c087844c8347113c1de8401028e29340d140db80be036a56ac7a900e12b1e56387d487ff0e8c1ff42b586360ad2569c1370466122a1a4c349064d074612781d095a3005c00880728873108421c4aaf841606245578160959f101c42949ed84b627b2103c20703412b0e5678ac30f612b3e0f881e70fc52b3639b8428959710040d34ac987b21e5a4f8c9f310ad08364f8820c958f078c3fe4ac5810a101c0d2439987320dba561c1eb0f45296e1fc835f084d081e254820c839b115c20e88568337082c0cd814482d3097c0e641258ed602840928a1a82cb05a41038164933b280c4ce494f810a296a48ec91d0832253a560c03900e92afe1978a1c957b005c00480668fef107c3fb4abb837a00bc0dd4ab9801a000c0344ab7885225aa18fc33905920c7c1754ab58ed605bc50d4ab38492023c48184ea8a1305ec23244f5827a016c27a44b9897214224e5c42308b505d60ba89ca9563000c03a445582321152274c4e905dd2abe08b81d692072aac48181b8955b190c39f4aab83720e1c0de4a19831e2862554c23b14012a9e19f83c708a5059e24d8166897704dc12d84ba940b260447bc263140923d609b814482cf098c0b341db84d62612092c12503b523b647a88ed026223da496c11903da24b2552c343135a055c2294aa382a606e2550c0a514492a7e1b0836707b52a76135828095370c6c02c805695330c5c1c247f7883a1fda54bc18f03ad2a56075803f13092a4e287898113e52a4620781ba874b026c4924125874a010409249cf8072273a547c263143d2a36131845587b21154292849f1515091e138824695170f640b44a89898a26045024a8395061ffa543c231088d06fe04a81be950b0f1c09f4a838e4604643cc4a81817603aa51cc311147129fe10c81b893c7027c4f14a7d8072013216ac09d05a929b61dd881283a7058410581d280e301c45364a7b939a000c2164a79930a013c5304a77881e06f253ac1f503d61bea539c3f1058d29c616e8296856b0ad45304a6f83d61ac2536c06f003d29ae310862506dd29a6514881a94cf25ec06f802900d1299606f897b005210b2531c9c706de006403a4a6181d6261401f8074854700b41514a5f8076048214cc299058106ae0d582269433))) (q (q (ReplayFast.packedGroup 6 0x76455f832906560bac30541d985560d1c0ec42ab87c6107c2e5429f83c217942da81f9138e172c31d8a29070a0954314860b052f0ca42018996852b04442f2808306d60a542da89f1138e18ec5148249070a18a453b860b0652100c10c818f0e6e172c53a861908422afa14ac111010617940f8819906b20dac4e3863b0c521044202846912d10856236813e8223055404183590016085414a81fb052e08fc0c781b902fa044214bc155042a0a540fd862906b2002c1b585b5082210140be859b022a087c2ca42958c520d641b582950b6a104420281298b6a172c1b083590026002c0bd817d0b4204a42cd81150b2a042408c8948852b172c1b0801306d607f40bd84270b4204a42ca841f051b07b408c8958843f07cc52f421582aa075e552860082070d9c00c85b5031e03bc0dc857511e22ad40a68102838308dc51041bb887a032c1a1899a833b100c0dd415384ce075a078c153133607040ce828b11960854065821f019a0a440de889f05d607f416e85410bb203c42b441c182a6266c10a844f0516232c148819d113e0bac16e8613037710142d6419d817e21ca0a9c221042e00040dd819d000222ac14588cd052222841758152833b0004455821b016a030445f819d15aa0c0c14641bb838203040dd428d86c20dac21283930b5d0896147829111c2238c193422386ce0d64147828b05820b0c0ab83d083b3107430c41b1866a10f41478291019a06c20e4c57901de153a0dac0f501e614ba0d8c345064d06ae138873682e70c444bd41718c26101c2dd415586ce0d841ac836b14d5054e16e819f0b59049e199840c82270e2c1b0836b084904361a6834b133502f65048acc804f26242ba4023866a2b3a010c2cf1125000600082c700020084183838880430a7c000c02100020e641be829b11010086000802110ce22040138897062e02f2010c89700420434011886a821b0c7410d82ad11c90086010810d0226225c44983ff1109044e18e821b055a254450a410d80420a34220843f01fe21a4436839f06de0e1c437842f05e900860108861112e0ffc43140218226049c013811102a6000407f810d004e04440a08371076e13f426889bb004202fc43c412782260a6c4414113807a0d4c155410d90e20892000c441021a00041ca83eb07b50006000810d112e0a94220843f042e10f4110882d0566009c093817301860f741a98307017e29dc0894127800204344d5829b10ed000608683ed021a000444b8441024e235c0aa83ff10f604bc43080c310f90556111821b111621dc0978153111a10640d5806a824f05c41d083e4821b0b3c4368127059e0c8c18e83170642055444888d3004e000410d80c3021a00e445c8353025e044408988b102f202e428f4155888210fc07f837d12da224c0bc8a63075a06c2093c897023720b41848846821b000406189e1117204bc45840bd82a604344ca806a8047110421e838302a90006000887f0046226401788970179008e44b87030002046c461838d054a0acc0118353070e06d44648127118222ba093c8c71186020c0938435074506d6000811b116d008e08d80011186008c43888c880470004220843f01fe06d41b7839d004506d644b858c8237000444b8441087e03fc1be811b11920e5c2c6836e823700041be811b0f76107c20e82bd115d046e46683e900470b3c4624001912e110421f80ff00020df4381858d06de0eb438a4001800200840418897062e0c84011838705d6046c4dd89af0369046e0ec88d48047008c44b87148047008c1bb80010042046c1c6838e8237008c1bb80010042225c15288d70e060a5415984cf004e13ec0888141076e0fb446940238002225c01181c90236076616e870e839310fc21e8ada804700040418897062e0c8417581c900460bec3814023804610743884023870e110421e802302ab05541ea402391a213fc01141c985b60e3414b40018002225c1838702836b0e3423d40bd82a60434047806a800306d444b82a50e061c3c00083e1017a0aca000c897087a1c5c20181b5112e10f438b832b0a26217c0e4800111a9046e46c89df110d00061b9838d075613e427b84cd09a626ec00082cd02360b4c1658998839322ec2c68441087e086c11080ff06fa0dbc1cd839703b222cc46f81c90ded06d644b86f10dde1c3c21e8717036a2702378c31706420bac1c3829b10f11bbe44b86f1087e10f420782a5088210fc10b843d044203fc44e81bd0dde044c005802706de0acc167839511351bc610b8317087a0884190838715562274175870f0e2e102437846ef8e1a1c1420486ee91cb02e456a48b790e2230a45ac43d08c90f7e22083de912f0c8c18b82c313be0b0214fc29f058f0c8c18b89f9138a0b1a438c433085e22d40da88c685eb0bd4438439981fe0df41cc43a3916e22d445d8a71112d0bd621f83a305ea10920dac43f087a06d450b48c1887e109421382ed038a0af21c9c41d11c90af615e83928733110421f828d07310ffe0158153085908962208323044a0c7418b88c911820a341ff45c7883a171a45ecad9117a10d446f4ad988662b6256dc387081d2b6621788ba959f09145674ad78486036256ac0eb00912b461a2826b01d516162c2858703c6160a4e2c15300650e4e1c989c488a311443ea4acf88c2113a41ec18f03f220f255fc505150d) (ReplayFast.packedGroup 6 0x944110804d03a209c4127818283a304140e882730309074600d822104da041400d86cd04a2037412381d101e61592123c0f30ab10746082801b0d9a088c128804d066a114c1de863b0106101c0798a49049e155a082c10508ba11842f341058036094417c804d86b60db43668a588037041422e801b00120044184804d11d1041612e80670bce03d42a64067819a10f4147401b83a2002400b806700ca0f3c21e8335142211844cf801b06b60db41608325060a10541458105048e061200dc01b068a0a2a00dc009002e019c1ad801b06da0b9c15082ff05b20ae4066828a85a715c407985e0812b07f404a42c783e216aa111c1f103d6168a0dcc0f50371025608280ff012906e62a882230a6a07ac0dc82c70a850b361958403157d0b1e1188a4683730c042a34095837202545484223844614ac5048546844709cc11142bd940a1672155c34305550a7e1ec8692843310142ac42178432101410b4295880a1542148c5b7080a18aa147c26b051d090608080ff04810a3e12289a08517088c145855c82d302640b4428b81ea14aa12ec57701de1532120c8ed0b050746004801700ca074455e422583ca07bc2de422381e603bc29c4221819610f412889a080d3002400b806506ea01a210cc5b9080e183a10bc4030b55072604d81e7084209744c941bd831e07e40de41bb84e213ba0cec19d0ff906d60318182801709c4005419d833a1f9436683010f4a2a5c3fc41b1880e14720cec7fd066e090c4bd8083033a1acc13281af0fea06c4230880106561b343d284090a3a0c043fc41b1848606c44bd83370ff906c60608243050209a43b881b1031a20040da87a5048603743fa8155141506d61218281036208644c341b1848629320cec5cd0ffa013e121833712e225ec568804f055d002e1a284ef001603aa027c04f0052002a097c335068a09444bd89710f5213bc075804f001501f61dc8053056d002e005807c8253002c20541278016278a088c00b132101c600580708207002c515404780160f0200fc00b003d00ee232813e8043040c01d8021008e1c2410d831d15aa01240008217087a088405a8305017a06e420988bc81e30b4c195870a808f00040788047114d03c60008131025e2292023c131025a22b201dc11110d202e418e821b15a90086078802107da0f7a010c0470042219c167886c804300ec010888e807700ec4f284ca822313cc078410d87b21e4a081c31d043602ec56a40f190ea03c401c889481e3200c44440ed8212051a013c9811489004e13780a103f20e2a005c36106d603b4065802700160c0419b86cd096210940098a09068a06c4081899b0222237a009c01301e6002c07686cd0602009c00985690ade06cc2ad40ed8016004c0da8305141206c407a85370aaa0672009c0ed01e2002c00985df01960d841b586cd060a10942d384b10bb2107420388df021a25e2078c301001503b6009853b12ca002c2b08301141206c41828103051617ac4d485d88033100c195851c8027002c009834d08c2118c11183090bd9004e09380f106660cd41b3836106b206ec0788013066a0cc41ac836b081e0d840be8241075e0a0413384270251004e07883370026006413b822502fa05dc07681c8844b049c0788333066a0d9c1b0835903770f5430183f506120ec2078c30901e206c402440f186b20dac1828309081e03c41a2804882e30304350412786ce0d8454f8171024e002c3668309060a0c042e885ef0b5217cc0d9c41d036503c60788224824f2a7c0dd800b07ce049a0ddca9f0376174c07a853e833b07ac5074027833a024431d80268517096412f85c083770d9c1b08170833b0a2c1488091053d05c60bd83e4825304a40b889770862258a0b8c42f086a25aa094c96912f210cc4ba4111833a05c2081c41f0b8d00761e3851a801700742f281030a96044409f800b057a26b2005c111027e00742f281030a96002c00c817d02520eec03484ea825318a4088813f003a1794081854b048625bc0d7860b06b20dac2da8417081204a2088c01d0bca040c2a5828f051618941f883810c01009e1ac836b082228a4207401d804e00742da827302220d641b589c7145214340478469081e2512013c0270c5200742da850d04e6271a013c01d0b6a09cc4e38a29058d007600e8629080a009c2a5801d0c520cbc08881f1156208144cb4027803a06641ac836b05160a440138091067a1044175402784e627c4305801d0c521024195811103e2284c50e8515031613742e58999015a186200ec273003a06ec12889f1068e186406e841d0366182a00ec2731312260c013822b03e200741a38a470c3107661968097880e266200ec43d0332044400e800b07c6266c14a833b0c1612c404b840703b2250a165c34304a2146c54283c914a10b1e201860a8587117c0ebc3c914a5044e13f813e82070d9c1b0835906d629ac08181d70c51040e08185b5065e044c2d083b502ab2814287411382f60552081c595047e0664077857503fa295c13586190206044c2e5829503da108405f88fe82270284089410381de15d416183e3063a040a161c1110b960a5421081ed127d0af60058019154a117c03483c90a350aae12880e0853f0cf4175429586c20dac21341118222020c14a829f03c217944f889c70c7618a40cc835906d60a2c1488411080a)) (q (ReplayFast.packedGroup 6 0x18c408428580d213d2141c18b0395097612b80631085095e321875084a7107c0f585c2848f26340974225831e2ad210cc405044908260f68119008a25620efc18f0249011651f8121008a14020eac1e3145d06ee13881bb01d60274034414b86860b0a088c333144d037e31d8087135a1ea40dc805b00e5035606a81110bc603d406f411181aa037c088832f0c4e08642ff411181aa188c06a80df018e094c0bd859e80630944018814b04120aaa025c04b135a040602d805f003d03fe1bd8379040100c601881df146a080206fc0df01aa0a14143861701fe178c07985730e6e09c40ea859e81ff035408080df0c2e03540d7860905060444313863b0a1a020c2d980ff00c61664203810309c211cc4d385928223035452b8573019206bc088860884332a943114209854608020eac3d911ee135c16840df81be040606a854881bf037c07fc0d50bfd037e06f80d50c4e03541dd85b301fe18240d78100837309c403480e681ff0cac14540df837206bc1a089950c76020c06a8283050a18242d9840701be03fc10c810283730354080412988d604fa080c25d0bc5006e135801b0a0d035614480d506020404196832b025211842a9861f009e0a42094c0d502020cac18485f70202035419683090a7a0a240118401048a040419480d506020c2414182850a0e020c08184d909c604a407f85fa82532a142fa410182520a2423080d505b60c0406f861f048e075408040df81be082412b412986020c242f88129069e0d140dc856282530c2406a8335066e17dc123853c81ab0c0414480d5025206bc30341298512035414781af0252159a148c1290af9035614780d506021514094852c851f0354144804f061214f2144c28f0512157c148825f141216fa148c28f0602095c2ee428986020a3c09485dc82031514027856c81ab0a3c06a83050bad035606a830900910356144841d018e2b4404c8101065e09ac5688283017a035418280b50c2217e44868941057e12aa144c301060a181a080c289050a0402147c30904ba0c042f8425385120a1c1294009849a033c02c897b00ba0022145c2830512282c20489be84bb096412bc289050a10742748a1e84a712fc47b4101820213941784247865e0a0c14489ff080626fa111c345066e0d3a10cc4e309b1085e230824504d62b4405d828083ab03240888606824f049c07f41b98192037e1448285050e12f406f411186560442094c289050a1074177812789ce148c51d411185060a24143840305be0c3a06fc4e501bd040e171830b05c904061438289097903fe18580df883a0bba05cc25111dd002e12680de80130024005404f8012013a04ac009025101ce004812680e300240884069801201c2023c009008d01960048102803f002400f404d83aa113a010c1090d89006e18880ea802f098c4c5401187e60fbc28d400980360d6c1b68017048e01340be801104fe09f413c83ed07e2002406589a1062e0c8c0108a6703b22a4420b821711b60b3c43782ad119d004605c80098036091c026801106da0d6c034817d001203fc00b806500e615ec2ab80950ab20864084841112250256026801b012901ce123804d02f6004400d836d06b60da41b1807300d205f40778531012a0d6c1b680ff0a66042414a8411125102e6123804d00220db41ad836902f60d8c03980690486032c08080ff126224ac44a812b134209dc49a406982fa05ec2c086430afd0046026824702fa05ec13580cd06d20d8c004801101fe005c03a8a6107ca13bc18e89a1047e090c032859d0b22165c2d883d902122442026c04d0372165c05c836306da03fc4e582d300d216c411182710b221cdc08484250c2a10744aa4223809a06e42cb86430b3906e602689cb00c617f205cc04d003611a2026c01b009a17a40dc80f30af6282436683010b72088c30e822b148d013600d804d0d9a06e418485ce809b094c180804d04ae0c1405c4257804e03cc2b540279426009c2874253809a16942ae8237080a0c1418085d50bb60cac120c9fd1475013600d8305042e282402685a50b7a079c507404d803601340dc40b98baa0b1c1188256809b28241a28247020203fc19b830506120d3c1f9804d12f6083c0758a81017223b42c4404d820203fc05a80c1017e03ac4768253009a161c2c781c10481095e2ea8a470c09091e00d862b048e179c07a80f30c4215342bb86cd141216dc2e6822304aa0704182860c848f006c3158621048e153412e834515a20f8c05185cd0c3627cc290851109120a4404ac23f0129091e00d862b0c42091c4fa8083035e1b3430685b706561014500851509ba2664180861a848f006c3158229046e02542db40698492023c03484ea844b07c44cb4221867e114a0b9c17301d5064e0c982d6840b0d941e9420184a223ea0f4c1fb0851076619c829883af02140ec404d809a1612097c221025d01f615d807c83a7081455741d184b6074a0e1c23d129d066e100819a820b098c0e1406783d6291a00dc10500ce006c2f04105820a0884033801b05a609c4137850d0b6216742e4822b03c6095c15e84c4820b019c00d89ca80cf006c00b8067020a258422f8aa5048a0d0c0eb8a66820b006c082822104f204fa082c06700362582026c2250b4a07a42d1401b802e0cd400d8251009a284422e8a8514a1013608282730036) (ReplayFast.packedGroup 6 0x5344be400b811a002c0398500857f098c00c42bd8c861ca2058c0b10577273c28042b992120aa449e42b181060062157c4210599009601289d0855b001421642ab88d22ada02ec08f09d60e1402e8059062201cc0748ac101890a8e0e484b90871081e0c5825b040d0a660f98926852b0a5447940818422020214ac901025a23e212ec25d0d150a3e345825d0d510a2e4768708851327dc4b440bd831602f2143c137020908d61198137046909de09b841d020902f624584b3017909d6379818b0df5058e0b1852484bb042433d41d783ae28cc10141d583e2075204ac3cd012900ae1288343095a00aa12bca2d13720b52129c41d13f62a3a123c35f09e108d61ec82b08433042437d412584de0492109c3c5082902260fc8088840b09642644203846a2b12049c45508fa075a044c18f1565007e0448093003d07be1a18995149e146c36782f883ab07d437941cb8132068620e82f3136a28020cdc2650031065e2028195846e09020c9c41d0dea0bca0b9c213027a299a0abc4ab02ae268a08ac1f712f903f609e811481ab03f406a4165841606820acc19b15a50546200810c8273146404184c0822b09b44e1402f847a04e2015c115005e00ac155414f84ce0a3a09dc311074d02ae0558192827308dc323400b8276002a04ac33f012904be1e184c30401048e40f87b508061eb208fc25904c61da2088c0590221043617c8201079211b205ec1ed0395015e18180488017016402b8315001502961ec816511ed01fe00b805b048a10f40658343035e2654281863b021a294c17c896f02b20dfc03f835f082a0fe4052817b154a0b0c0a780b90246089c13b83ef017e23b405e88ea814b005c086805b048a18ec05280c11499029600b810d031901f60528a25023e065421282d906be01f4100410d802e016c22f846110ad02d65338051044e02ce03f819704020d5c102407d80fa0d22045c2810166140202dc05b0116043414c86508117016c0458017016a117400e825708ba007440840b580b6208c07986dc80b7005c0458335068a276402d81511045016e0458017135a02d402d812f08ba0b2a097c017011604bc12340b5802e022c09780df016a060a097c08b002e2844097813902a303d433441399422208a097c0170116018c4d68059049e063431d8345019a0cd421e844b09be021c15b806d064e293c16c40b5942218ec05c80b505d1037e138812e8117005c41080f301161b6c421806301be1d4432187908223017400f410d81ea0a2a05ec41f0df1022e07a866680d309c409c824d054201bc0dc806900e62a6c4c2406f813a021c0b94017802e022c3aa806f021a02f408886df02a203bc33541518dbe032423186cd02f6090c3e9879512de08cc09b82610ff60f644ad411180de043405e8463002e022c3aa804f04d62824182866b14961fec42787d308aa062c23a81110472031c25d40bd802e209405e80f30dbd02f600b808b0eaa08b403780bd14121fec12a86cd03aa1f4a088c17b0f29022e045817d021b005c42d408b802e209404580bd81ea19aa045c063108901be42c801780de02f40bd808b021a005a045c06f011607bc088815083df022c50480170ff227bc290851113fe0c1442640bd802e022c03781ef017a04440be80ef051107be00b80bd02a203bc3684151811601bc231801701a609ac0be8305149601ac0a88413124102f600b810d00de022c13582af141202f43c987f9083e28fc38f81ed0232257c13f895882ab0464546410d81de1b7200bc08b00de005c0868155035e1b344fa817b00c6054404187d1109a1d4c38f82370b8a2802086c10d0cbd05560bd8668821b022c0378017066e1b34121817b021a05dc532410d835e104c0a8893b04fe1f0c38881f31265005e045806f02aa07bc086863f11ee0f6429080170a22080c50083050cc507be02781110cd10556045806f02aa197c045806f021b06bc36684130d9a06bc0a880771276118c03c810d12710556027865e80df097407a825d011605540f7806f05160964366806301e608c4353868903e2101413a84c7136e129c14a86c480df08c41a2827114122614075825900de01cc06d821883df095c1188a0904b207bc10cc2530c9507be50486cd060a07bc10c425d811609743288287053303bc35e428794121f844f785210a2227fc182881884bb204404586cd00c61ebc39e8405046e201c18388191402145428b84a9092e008437e425781e61b420aac15501ea0554118808b04b2095c31f828b1412192c0f589d684af1b3412b825d136603cc144425d84b2097419580f30da90976079829884af1b3412c83451412095c10c832b03de1e2403186430e9108660a88997043207ac3d0425781ba0efc107c20f14f107be195883e82ab022c3bc81ef0ca20c1440c815513fd07be3bc8643050e1cf2010c1f30041022e045827304ae07060bd803a82a3101420187c68117208404580f30db5022e410825d04b203d433388430776036c3e781ef0382212c06e83bf0422016c045815083df0eec3e781ef0e39097641080f50cce09743c842a1849a27aa14cc2190d4d095e410879104ae05f401d4295821219e2148c1011361054603981b8829b05340a88226811b023402e8ad6851f10fc4c74009866e002206ac0d506a10a2e079862e85131a643218688850f)))) (q (q (ReplayFast.packedGroup 6 0x36176804b003a002c504804f001a110c0cc8429083a01cc01a80910826048c3ef873b11ba08d2039c04b0016007406d8035866e0d14276820f12f50036025801d00160cdc0278a09068a110c0cc824d00ca26cc150897b001a027c0748041006a011e11b8a06806b0bb42148413024610744ae8947061203043ed81c712cd002e01a800b152e1dea005c035003a06bc3c5800b0e4e011c3b78423065610240f380d0808f00d40d7878b003a012c05080db0035002e025819905da05f40054035952e007403982370886012c071819905da034c03c8243035e104c4fb804708521fdc4bc80f7090e0d740be83f304fe011453f897312ce25744a9812b006a068438c4047835e090c0cc80a10ed625bc1f1817d07e20fcc00d831114fe020c2818a650576135409d82950526078c38c401d809600740278047015e2a5c3bf40af80960074027804701622a5c3be401d808e012c3cc8a4f0f1606cc3bd807308be0072023ca97008e012c0278a09083a047c05780b107b2116c292849f13aa1d0403188168163117411140af8096011c504804f083a0bb42148199016206d405740b188ce0c14209812312f102be025804f030618ec04389ad149e0cdc21e82ed068a0664065812f00b2026e15b832705b20fec127408b80c6212203ccaad00a3018c4094047952e012c03c8072803b0664065834304a2293c4d6801d05960be428d805106be011c026826b102501e60cc8079105206bc0a4407980f2022c5528aac811718ec128834314ca204c135845f011501e61a180630586204a039c04b03320bb4005818080df26b41288343019602d2005c13f076600ec03c8ac904a201bc3d489ad0c7611b402c8111001601cc0588041048e10a43fb890480972a5c04d814b015e06bc0cc804b0886104c03b840508c624ea0a5c14b0d220564321868482b3012c0a5818d0135052e04d8305029605643bb858b0e750566025832b032d052e03189b3101e012c19589b30332110c0918194813702bc0a5804b035e026c36b86d30682036c283409b835e06640258443082627dc0be81590136057e3ce87f28137026c12b876e8137090c0cc82ed08521fdc53f89530136049a0acc1af0332110c20989f7048607ec53f8a3d0a1e282c3a5821f0e31026e13080c9046e026c0c5842305aa1a4c23f84830902122c24f84b502be07420a5c77b0d7e0984064804b046e101450f82410a420cac40d89b30e7e056412940af809602bc0c2814b0d2206bc4fa80db0d2d052e0c280af0096052c0d789f50106066c3c6414b830a02bc02581831366052c3bb4185815e012c0c281b1035e27d404182bf0db106c60c286c0831b0cdc12689b312f6036c35d4185815e06140d7804b0362063413b874c836306bc0318841031b036c4fa4185815e012c0c18261066e09344d9897b0106006440e414b866e09344bd80db810603c2057c04b088600ea025ca97030a090c0d7804b015e036c3cc878f0d3a118c4b782570ee5036e0c2804b015e090c0a5846312de063435a83d901b619f20c6c24308c625bc0be829f04ee1cd20a5c1af033205264fb825303e61c8a057c24305da0d0c55289ad0c76117c0a58083010e146c4b78a6515720ef40578149031a1a3c33984a30cfd06361768429031a1db20a4c63b0486117c4b789ad0a362a940a58ab9010e0bb405783bd0362052434182d70ce106c6121845f12de0bb4214851b077a0d0c552814b14ca06343988149846604dc0b38148831b026c2118924824f0864399404b830a063402581030f3606140c6804b02061b940648263030a0634025810300c628ec29085230a4a149c25a849f090a07240728099033a1d6c13381fb03a62b4a081c3410a0e295403b80bf05da10a4169404b830a063442e87970682141c0438083035e1b844288263083a101c0d88a3b024e148429182a509b611bc081843705260ea4024804b056506360c28847031a1e1c0c28847031a06bc42a840704a607cc38b418d88c206340f74185830a018c0da82dd05be1dfc13b874085bf117400e42dd830a06d403186bf10521dec39f80c904ca09445538a3b0802094c2908159936e05620c2c185102e204c508877504ee1ce216dc2570ffd05460a8825285af0f6406d42d3883a23aa123c1af03f60774123824e81c310644e980e085a3219401b88a285070794141420d831604dc08481e5041905ae119816a81d301cc074422b8456290206dc18b01b5078e19581e2803f07e400f42cf865628c20efc26f03bd089e115822683bf07e40ef404d887e0132166c7cd02121c6a105c30300fd08060a283bd04162b2c10042c7847628043df42a3880e079c151416b826e05aa0b2c16502890a160f587a6844f095454c422585b20d220f1c409141626f4172416b83160c3209ec16b1309036e0f289c8816708ac0f1409d810209c4066843d0c760d0c0388251010e299c09e822707fa02ca040c0db010202741428072810309c40dc80eb010e01bc18c808081670be410083f10165039e20380e683c7078c10240e783ce10e2016c0eb005a039a07ec1f9044903462828a18803f063c550801f01a203f2160c38102762772003c4eb0776001c55c80ae812b0d4c1aa8094829b00cc16040e781ce03ac4e88a38805b28e4016813a811b265418b808f019607f411f8267031e) (q (ReplayFast.packedGroup 6 0x1b3400381790251002e2868009800e002c00d8009009e05ec355804b13ea020c0d7817b0fb209940114009803a002403180070102006c0268681045a291c0fa8674809b03cc00ec00b0012018c003808100361a7c00e872f0f6a099450f85210a22280418287ac803b0024005806305be061a004c01b00160024026801d0e5e03cc029841d148614842888a01060a0b1c39540538d5a28241428a46803b001c005801b01be0072026c01b0f55002600d800b000e002400e87aa806b0d140dd401b803606bc003800b009627d4041817b009e00d40268237080a03c40ce86d90316079c08781c8809b01743724035835e012c4fa808302f6013c01a86e501e21b62025c9f504d211840b84035819227d40438083035e05ec52a817703f600d411b840501e228ec1328521094e1444222884105222a840c481a7091606940a181f30dcd00d651d8521136e129c01a874f0e3608cc16681f302c900d6132841d080e1b1c0f983090e19006e54b8007001600d400d804b00a60c1435d8081101d012e51d81970a460cac25a81c90fbe0c1c3ed401b800e002c00d8035083a0bb4214804b009a1f9c361818b03ce0d14138816901d50136003800b0036037c16f86b88097012c3ce87e680970cdc1288a110c760b7c532804a806b2a5c0058a09066e01340328305083a101401a86bb0d0a0cac06881f30ced0196026800b060a065c195830910090136003800b003609b40268a090d860994182841d02461b1c0f98700809b0cdc0658251149e284416f845d02e6013417c82130a3501763ce819c80a708dc0038a010a2a11bc07386af01021f72023c0e71446089a01ac24d00c625ec04180f1101d006e54b818700c62052005c00b0036001c0bd87b10016001c54480810f81006e3ea800b8016001c0bd8047006a001c0058269035e014c04083410a0e020c00d806500ba00ea032c2ed0fee1ac436b81e7080e283202ec15f04660bb43fb829d0a4226dc253805d02120804076405d85461bea00dc01b0d15014e09f88b508ca01bc31d4047800e05dc0054035800e002c01a8443048614244b740358016001c0bd885d006a01c43704035801618ec04389ad03f60d0c121896f000e05ec45a81af05da032c071803500fa0a4201ac00b035e001c121817712de038c4d6863b010e0d0c0bd88b505da032c0b98a67029e014c112401b8dd21d2c20381f3083a0994363400b952e002c11b8007080a204c04086bf04820cac00cc81b060e2022005c007001601a404e8a971051002e00c8251001606cc057400b801600ac12882ed0e7e107410a80dd0c7618cc37f835f03e6042427880c11299006637180f31051002e00381790429001e00580070d9a003c00d804f035e27d434687630106099401a80190ecd00d600386cd0016003c00d81af0ec6013c3468a5504ae1d7200dc00b000e1b34007875f00361d9c079868d006a009c3b1401b801e001c366800b0036017403187608037002c00386cd001e1d7c079868c801f001c005800f003627d404181af009e1b340238263143e006429386a50f3e121416a404793ea020c0d782430d9a25bc2318263004700643e5401b8016001c007801b035e013c36680230d5a1e9c12b87cc80470bb4003800f0016006c214841d13ea011c01182df0172012e05f88ea8047001c01184ab035e013c36681030d9d011e0038157001d006e12186cd14aa25bc23187d8801f001c366800b003628240078047009600d60488034809708c40138a4703d61e7a023c00f0016001c00d8a09066e1b3408f8046801f012c005800700362824366800f00ba1e9c397806680bb001c0588182801f002c00386cd00c61f14003806500360d140678059152a086c00789b300c60bb419b86cd019604bc04d404b800e006c00586cd0f6a02c43d94047857a09344d9897b05621eb200dc0070016006c02380070d9a002c07986430d01011e003800b00c61b3400ec0f30d45006e366841d00360a1c394401b8d9a018c3d5400d9526111a003c00b000e1d941dd8784800f002c003801d001a110c00d826b008e0eec2758995149607f4188846500ba076c1f98a3f05520ffc4768712808f06bc00e84430f4627dc12981ed0de5006e0058007003a003400d8079046205fc1dd805d0fe20784102401b8f462b0c3d88231040900360058007003a0bb413187f70852011c006808f0a1a07f400d87ff0d0e0a3439140478016001c00e80470a1a022c0bf4047808e1e8c3eb8ac3040a08b40a8872c803b0f8c1888995083a098c006c3d908b6149424f89d513ce1cb2003c00b009600340d7801d09d607f41dd808f011a110c17684290fee00ec0be800714f61fc413d83a5051a19ea00ec0730f91003604680d3003a0032046c0e900e6143416d86e28097002c04684430096090c0d7896f08ca05f404486a90f9227dc396832b04760902025c00b011a027c124808f037a02d420082630656012c5018a868097002c025408d81b603dc046808881ef036c121896f0fae117c3ea40e981b606bc3e4850d10a5036e0238a8901e6143437140d3813e092405aca69015f03cc06e86d6813f2a243d840738f46095c354404b94da1ec2023c8290a1a1ec200ec0f30d6229bc157400d8d7e095c3f1400b80e60034005804b009e00d40488a970eed003600680470039) (ReplayFast.packedGroup 6 0x1b404a40ab8e4607cc3eb409181de1b8c24489ff080220f436b406d82fa00ea035c23f0229016613880eb03720c640c8402f84c6058c22d40118ca60044326402b883e1f8a011c64d02321902008c231145d0026011803b005e00440be803b004600bc02c8011001202d2008c71300b201ac1a180430a0618ec015801102f62ae40488121017e23b2035c05900d602d422f824502f6000c226806d153a295c02281e90fee246448a8119024e1e8a036c0950346013c03686310c9a05ac322406d826e03bc11c86b10d52018e0a289ed09210166286805908be05f40bd8a4b03fa01ac1358003013601b407780630d6101b63268063823207b44858a3f122d016628680b4805f008c01d8aa5005e00ec0118aa5002a14a2023c179003900565528015008601cc413806900c602ac05c804700b606ac02c806c81572a9417e80b300b5018e00a8aa503fe010c413806903162b0c06082fd00b61fdc21480ab02f2018c18f894c8183010c41386530172075c101805b094a06ac4c088f700d900561e3833f154a143400a80690062100450740b98cca03d440d40b5902603d4330404b8cde03bc37140238ffe00ec025817b083e008a052c1ed0265012e02582a707762122025c043054d00f6345808d004100ee10a8013827e09fc0258857000e004c00181cc8027012c42b8007039a05740258857000e142c00987fd084610a410487208027004c01d80c10a1500ee00980b9016a02b43b580a110ae00ec20e8443048a000c052810502ba190c08b8135000a046c3ab81dd095e267c27f82c50e42056c15d88ec802702d401e818f016a142c0e68a1b0026045c20d8a8d0005030605c800900bb017400140b98086073205ac113042902c610e8174815f20a402187b100621014138873710421b2c32940ab838a108c00e409d83f200f202bc233013a035a005c00b1025013612c82630ef500ce3dc8405107500be2868042805314844f740218c720c2431b401f8d6203bc326400380420704010817b0e420006001802902f60004019813f04fa10f40f9801f005d00a6001817b027e09f4019800102ee10f400f845100520234003805710ad00a6285876b0142243c4e880291515000e0bd8033000205dc3fe81ed083e097c026808d035610a422b894d0a46246c25a846f000610ec09681cf12b202640b7816c809b013428540a98c8a03bc35440958d1603bc31c404f851e03bc31c81090c8900de31a808d0cf5007e00f897c806705ec089400182f6044c0bd8177000210644e98037027e09f453f866d005e239c0428851063e211a000c17b0076013c11f8177006605ec13481b70a16211c0668001012a0cfc110829b059206b418d813c81471b4c0778660809f08fc41b89df01b205dc49b83bd020e05ec027875710ba19b43648448809f09a411f8281077a05ec0bb804f0eae1ff412f841f028e124c22b409d88f211dc24b84a902c90086010813f02fa02741218903013a090c010896f0ede06bc09f817d0e4e1bb43b28a7f0212079405187650ede1e2c203841f1296296c4a640a3813a090c010896f0ede1d940d7878b012224743cc409d80420274525826b0d35027604e869a813f25bc0fd821102490276320876514ae1e44049878b060e1e02010c0210e4e05f43cb402184fe09e4376814103020fc422f8799013a06bc3c58aa90806143c28a8517130212a424b89ef00421dbc01e8764813b1a6c3cc823b0282295c00b8785056a00b404c81a10f1607643c0409b8c6a03bc33d4091818218ea046ca570117001c03f407d8c861cb202ec6430ead00c602e8a7500ba01f401880f503e2191203ec1e100f900f60c7803c80bb078402e86ff03da1f8c03ec18f00f214a401ec007011e092455984eb13662654286807f01562b1c18983110152044417b803d018901e60c780fd024901ce37f80f50c6901c63bd81190fc5013e125818f089611b40fb8aba805f1f5403986ab005e1f6402782170f65013e13980f50086191a017c0730d561f540278647005e03d43d9402f8faa01cc355804f005e01c43e58a5715a2072c3e8404f809e01ba039c0730faa001c18087d080e703bc3234071860a1f52037c337132a010a036c77b01ea1902034c64d01ea1f8a033c99d1051019639984230ea1016647b897f0455010e003807f060200c602c80c3000e01fc17e80430062104c4fb890680b3010c018800700fe0bf402e8064808711a4018c00900620be428d83bd0802019c31d808300b220243a18a490f7100c65278067006218ec0438009135a0944003807f00d202b43a280a308da02e41e38aa70202296c02182c080d30124033c00704150196209828880c71cfc48f87b080bb07543d881f30dfd016640481f10f710026004800700fe0c0c029c00700fe014652b8048809b001c03f804b860620e2011c79915062a3200ec77b0fc6055437f401b800e0c0403f4009800e01fc180824d01ba002420989f700c6001c03f805108d203cc36980ad158607fc4b44009935a016412680dd025e001c03f806300a20adc004800b81e61b4a004c10d0c76021c4d68111049a03741a180cb068e1d14036804100720c0c20a80c101fe0e1c14540078012001c005817b04d2292c28686cd08c9002e00486cd05da002c00d83bb09d602243fb842908d20ae200dc00b0012))) (q (q (ReplayFast.packedGroup 6 0x12dc24780a48017000c00f813702fa02540be817b0036003c0cc80fb00022a940d7841313ee002a00fc17b02fa006c0078199002e007c00280fb03f6000403b8298803f005c000802d001e006c552817d004600bc0be801b154a000c016800f000200a400b8095080a08dc00f825b041900be0018029046e0d040d78507010600bc0f9820703522974399402f833227da014c19903460d0412181af01c2104c4fb88a88047005c000800f033205f40bd808d008a00a4063802305a100a652b8017005a003c11b800302fa00a4399806504b602f2014c08d002e0004016800f046e000c0bd8029004619340f289ed091a04ca014c00f005a08dc0018001028a12444f6849908e2115401f87f2802f0004016800f046e000c00d817d0dd204dc00b80e3000a00dc37d80c700c5005e016817d0002003c0cc801b154a05ec202809b0682090c0d780e10826002e03b89288003003c0cc800302fa005c374802f04ba0324130800103f6049c13a8ad300510006016801702fa1ba4007802f04ba000c1308137046e066400d8aa5080a026c1a08243001606bc283808700fe1c64209808305220cac053800105c224cc0c482750082054a000c00103ce25bc37d402f800605f400b86e9026e00b400782370036038c0028037024e031c19789ed08ea143c06b819f1431005e007802d0006006c552817d02f600bc52b8017006200142028034800b09ac046817d02f6001201ac19903e6011409381190842255c215828c80630424071803d065e07ec4f48126805f003c0848199005a006c552817d012a0d040d78507010e26c43a580830202102420981f3005e07ec1678126805f24cc01c88fc801f003c001801b077600c2007c17d0006006c552817b005e1bcc39680a904d6295c00b800f000a1e8a007c1370232003a018c17d00f900be0be800302f6190c0fe86e9012a295c03c80450fee10a41468732805b006c552802f0fae0eec016402f82fa006c55287590e46000c0cc8109046623d424a84a9005a06bc08e80ab13ee28da016c17b02fa006c552800904ce012c002c3e30ed6027c15a800506222744539401b803605f40128747000e1f041198713021204dc0b388f4803705ec001802d003618f2016c17b02fa1c9400184630dd603bc34a8a09060a09ac3b6878314960cb43b08109010a079402b40258612009a007c3d9084600ba006c32b0019002e0ae800e800f0094275808f013a001c00581fd0006057453d87f104f624b4389400b804a002c003c021000e005c275874503560ab2012c0b5014607f452b800302ba077c02287f108521fdc1468712802b05ec00a8009088610a423487f71245005600a83c7079605ec0d5802d068a11a43fb842901022424012893c805b06ac0bd8015078e009c1848469006209c45408048802b00b40d58081006a10a43fb8015009e05ec0ff817900b2274405b88ea805b06ac013827100be018401680bb06120054027c17b00621fdc15540498fee2ada00cc0210f62016c0498018807f0c1c0134021849610f4010804903f209bc478876b0142015401f80b100e9012622180088043143429480d10165000602481070002008402783bb0da5013e036868b047e18c411c804f0dc60cbc0f6801f00d604e404840218042013e22f803a8043000402481310256013c00180ef00da008409b826102c2127c29284a1090a127408580c900a203e4337823b0916039414e845903da01ec1fb839107ae0352027c06d077613ac044803b157205ec09089cd07e624ba000c05100da1aa4000804f00910006036804900a6117c000818080a706bc3e4806d0e5a012409587d70656000c09b826102c212744fb8a7c80a307cc024c06d01a21ba2019c7330dd20a0c39640278066009c02483051011012601980271016012440380cb0d6e014c0608805065a202450480bf00a2203411e800c80a300cc013880901961adc1a289da809300cc013830110110036201800c80670144069806f006602fc0c581e701a6012410b8ad102d2005a019c04901a600cc02980c104d6085c56883051496005c04c87b703261ef2019c03308c2034a019c04900a6030406180cd08c60024197823d00da02fc1358a57106a003441584010066100c0fe817b105e0fc415a8339029a06fa066c0c3017e012452b8017019a20ec568809913e6148c2738707060a20ca066c04914ae005c01d8ad10132014c0608193060a20c2061c0cd00de030c41a40d380da1d0c068c6430005030e037806d00061074061406f94120122029c053004e01bc40440cf883a116a066c0ad0091009e07a80c104e6010c2868273004e03165148042804f012406280bf015a282441d8835004e20ba062c25903d6033441d80f5018203145148995052e20ba066c0cd01ea0302066c6cd018b09cc02140c3850e1d0a060c0490cb2282405f80c30cba0cd406283010cae108410b864f03d6095406086c704522a8a062c6590186197422e865a8187032c31680c30c9e19645688099018a195c50480bf083a27cc29184e705e60c1432a40cb81c60122062c0490186295c32740c38cb20c0432b865900920d141f180bf088608bc0f580c18cb201241a283e3040a02fe3f680bf0fb60124568808d0132192452b87eb042e1fbc11e830503421fa205fc27301ea192403787ec8167) (ReplayFast.packedGroup 3 0x2e41968827010a03d4026877b0022136404b401187b2004200dc04300e6003c07a8827001201a45618443031602bc0e1877b00e2126c252400d803602e401082a7001e08f400f801700d203d4011800d00b5001600f800502f2077a002c01b003e003c07a802300b600140234023835600ac00e401f8a52006e0458303004d00464c080ce801f002c007864d00221914294801783f201e2008c00b0ca6003c3268a970cce02b400589a50ca5003e0e280090016194c0f5800b0ca609540e280108017000c009400588461f8a001c0250003006c0be8003001e06640008017003e04dc0058a57000a019439980330232)) (q (ReplayFast.packedGroup 2 0x4400f401381ea010c00740118086003c057800101ea0072001c01f00030004036805d0006000600080ad0116003c00c80ad0116003c02d8011009a019c0ef88268023005c0574001800203d4062800e800300340098001001b0034021800f003e02e407a801b015a004400c80ae802302b402d8043001e) (ReplayFast.packedGroup 1 0x1383090016000c01d8005000e007c0008009002a05fa004c003001a28a400780f5003e000401140058006001401d40038026000c00484430056)))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok15572 : (runProg 6 (evenMask 217) (s15572,get4 s15572 0) p15572).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H4_R1_H3_R1_H4_R1_H4_R1.H2 := by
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
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z299 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z351 := (m.lowC 6 1 [7, 2, 14, 22, 38] (by decide))
  have Z362 := (m.upC 7 0 [6, 15, 39] (by decide))
  have Z368 := (m.upC 7 0 [5, 15, 39] (by decide))
  have Z371 := (m.upC 7 0 [3, 15, 39] (by decide))
  have Z373 := (m.upC 7 0 [15, 23, 39] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z496 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z539 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z543 := (m.upC 10 1 [11, 14, 2] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z546 := (m.upC 10 1 [11, 2, 26] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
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
  have Z684 := (m.upC 13 0 [15, 9, 45] (by decide))
  have Z696 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z779 := (m.upC 15 0 [14, 13, 7] (by decide))
  have Z780 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z785 := (m.upC 15 0 [14, 7, 31] (by decide))
  have Z791 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z800 := (m.lowC 15 0 [14, 13, 11, 31, 47] (by decide))
  have Z840 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z846 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z850 := (m.upC 16 0 [24, 0, 48] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z872 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z875 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z876 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z896 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z984 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z991 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z993 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z998 := (m.upC 19 0 [18, 27, 51] (by decide))
  have Z1004 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z1010 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1076 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1082 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1102 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1116 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1118 := (m.lowC 21 0 [20, 23, 17, 5, 53] (by decide))
  have Z1119 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1121 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1122 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1131 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1132 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1133 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1134 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1137 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1146 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1161 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1169 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1170 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1171 := (m.lowC 22 0 [23, 20, 18, 6, 54] (by decide))
  have Z1172 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1173 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1177 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1179 := (m.upC 22 1 [23, 18, 30] (by decide))
  have Z1180 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1181 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1184 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1186 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1229 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1231 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1236 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1242 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1248 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1250 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1251 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1252 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1253 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1278 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1281 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1286 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1292 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1309 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1322 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1328 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1332 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1333 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1335 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1342 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1343 := (m.upC 25 1 [24, 9, 57] (by decide))
  have Z1344 := (m.upC 25 1 [27, 29, 17] (by decide))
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
  have Z1368 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1369 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1382 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1384 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1385 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1386 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1395 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1407 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1408 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1409 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1410 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1411 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1413 := (m.sepC 27 (by decide))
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
  have Z1440 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1442 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1445 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1451 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1461 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1466 := (m.pinC 28 0 (by decide))
  have Z1467 := (m.pinC 28 1 (by decide))
  have Z1469 := (m.upC 28 0 [29, 24] (by decide))
  have Z1470 := (m.upC 28 0 [29, 20] (by decide))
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
  have Z1492 := (m.upC 28 1 [30, 60] (by decide))
  have Z1493 := (m.upC 28 1 [24, 20] (by decide))
  have Z1494 := (m.upC 28 1 [24, 12] (by decide))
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
  have Z1606 := (m.sepC 31 (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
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
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1864 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1978 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1983 := (m.upC 38 0 [39, 34, 54] (by decide))
  have Z2003 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2034 := (m.upC 39 0 [38, 37, 7] (by decide))
  have Z2037 := (m.upC 39 0 [38, 35, 7] (by decide))
  have Z2039 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2040 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2160 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2176 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2182 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2211 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2277 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2281 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2283 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2286 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2298 := (m.upC 44 0 [45, 40] (by decide))
  have Z2308 := (m.upC 44 0 [40, 12] (by decide))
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
  have Z2326 := (m.upC 44 1 [36, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [45, 46, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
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
  have Z2396 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2433 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2467 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2473 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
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
  have Z2518 := (m.upC 48 1 [56, 32] (by decide))
  have Z2519 := (m.upC 48 1 [56, 16] (by decide))
  have Z2521 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2523 := (m.upC 49 0 [48, 51, 53] (by decide))
  have Z2525 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2526 := (m.upC 49 0 [48, 51, 17] (by decide))
  have Z2528 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2549 := (m.upC 49 1 [48, 51, 53] (by decide))
  have Z2550 := (m.upC 49 1 [48, 51, 57] (by decide))
  have Z2552 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2553 := (m.upC 49 1 [48, 53, 57] (by decide))
  have Z2554 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2555 := (m.upC 49 1 [48, 53, 17] (by decide))
  have Z2556 := (m.upC 49 1 [48, 57, 33] (by decide))
  have Z2557 := (m.upC 49 1 [48, 57, 17] (by decide))
  have Z2558 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2575 := (m.sepC 50 (by decide))
  have Z2578 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2579 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2586 := (m.upC 50 0 [48, 54, 58] (by decide))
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
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2660 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2676 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2678 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2679 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2680 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2713 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2714 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2762 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2769 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2771 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2774 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2775 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2776 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2777 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2780 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2782 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2783 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2785 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2802 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2807 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2834 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2835 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2836 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2837 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2838 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2839 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2870 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2871 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2873 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2875 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2879 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2881 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2884 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2887 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2908 := (m.upC 56 0 [58, 48, 24] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2927 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2933 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2958 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2959 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2962 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2990 := (m.upC 57 1 [61, 49, 25] (by decide))
  have Z2993 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z2994 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z2995 := (m.lowC 57 1 [56, 59, 61, 41, 25] (by decide))
  have Z2996 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z2997 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3005 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3006 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3009 := (m.upC 58 0 [59, 42, 26] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3046 := (m.lowC 58 1 [59, 56, 62, 50, 42] (by decide))
  have Z3047 := (m.lowC 58 1 [59, 56, 62, 50, 26] (by decide))
  have Z3048 := (m.lowC 58 1 [59, 56, 62, 42, 26] (by decide))
  have Z3049 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
  have Z3050 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3054 := (m.upC 59 0 [58, 57, 51] (by decide))
  have Z3056 := (m.upC 59 0 [58, 57, 27] (by decide))
  have Z3061 := (m.upC 59 0 [58, 51, 27] (by decide))
  have Z3067 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3141 := (m.upC 60 1 [61, 44, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3151 := (m.upC 60 1 [52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3195 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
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
  have Z3333 := (m.conC 8 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3464 := (m.bitC 14 3 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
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
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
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
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3771 := (m.bitC 48 3 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3823 := (m.conC 3 (by decide))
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
  have Z4122 := (m.poolC true [13, 14] [16] 1 0 (by decide))
  have Z4123 := (m.poolC true [13, 14] [32] 0 0 (by decide))
  have Z4124 := (m.poolC true [13, 14] [32] 0 1 (by decide))
  have Z4130 := (m.poolC true [13, 21] [16] 1 0 (by decide))
  have Z4138 := (m.poolC true [13, 25] [16] 1 0 (by decide))
  have Z4142 := (m.poolC true [13, 26] [16] 1 0 (by decide))
  have Z4144 := (m.poolC true [13, 26] [32] 0 1 (by decide))
  have Z4146 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4148 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4151 := (m.poolC true [13, 35] [32] 0 0 (by decide))
  have Z4156 := (m.poolC true [13, 37] [32] 0 1 (by decide))
  have Z4164 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4166 := (m.poolC true [13, 42] [16] 1 0 (by decide))
  have Z4167 := (m.poolC true [13, 42] [32] 0 0 (by decide))
  have Z4170 := (m.poolC true [13, 47] [16] 1 0 (by decide))
  have Z4171 := (m.poolC true [13, 47] [32] 0 0 (by decide))
  have Z4172 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4174 := (m.poolC true [13, 55] [16] 1 0 (by decide))
  have Z4176 := (m.poolC true [13, 55] [32] 0 1 (by decide))
  have Z4182 := (m.poolC true [13, 61] [16] 1 0 (by decide))
  have Z4183 := (m.poolC true [13, 61] [32] 0 0 (by decide))
  have Z4184 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4194 := (m.poolC true [14, 21] [16] 1 0 (by decide))
  have Z4202 := (m.poolC true [14, 25] [16] 1 0 (by decide))
  have Z4204 := (m.poolC true [14, 25] [32] 0 1 (by decide))
  have Z4210 := (m.poolC true [14, 31] [16] 1 0 (by decide))
  have Z4211 := (m.poolC true [14, 31] [32] 0 0 (by decide))
  have Z4212 := (m.poolC true [14, 31] [32] 0 1 (by decide))
  have Z4215 := (m.poolC true [14, 35] [32] 0 0 (by decide))
  have Z4226 := (m.poolC true [14, 41] [16] 1 0 (by decide))
  have Z4227 := (m.poolC true [14, 41] [32] 0 0 (by decide))
  have Z4228 := (m.poolC true [14, 41] [32] 0 1 (by decide))
  have Z4230 := (m.poolC true [14, 42] [16] 1 0 (by decide))
  have Z4231 := (m.poolC true [14, 42] [32] 0 0 (by decide))
  have Z4232 := (m.poolC true [14, 42] [32] 0 1 (by decide))
  have Z4234 := (m.poolC true [14, 47] [16] 1 0 (by decide))
  have Z4235 := (m.poolC true [14, 47] [32] 0 0 (by decide))
  have Z4236 := (m.poolC true [14, 47] [32] 0 1 (by decide))
  have Z4238 := (m.poolC true [14, 55] [16] 1 0 (by decide))
  have Z4240 := (m.poolC true [14, 55] [32] 0 1 (by decide))
  have Z4246 := (m.poolC true [14, 61] [16] 1 0 (by decide))
  have Z4247 := (m.poolC true [14, 61] [32] 0 0 (by decide))
  have Z4254 := (m.poolC true [19, 21] [16] 1 0 (by decide))
  have Z4258 := (m.poolC true [19, 22] [16] 1 0 (by decide))
  have Z4262 := (m.poolC true [19, 25] [16] 1 0 (by decide))
  have Z4266 := (m.poolC true [19, 26] [16] 1 0 (by decide))
  have Z4270 := (m.poolC true [19, 31] [16] 1 0 (by decide))
  have Z4274 := (m.poolC true [19, 35] [16] 1 0 (by decide))
  have Z4276 := (m.poolC true [19, 35] [32] 0 1 (by decide))
  have Z4280 := (m.poolC true [19, 37] [32] 0 1 (by decide))
  have Z4286 := (m.poolC true [19, 41] [16] 1 0 (by decide))
  have Z4294 := (m.poolC true [19, 47] [16] 1 0 (by decide))
  have Z4295 := (m.poolC true [19, 47] [32] 0 0 (by decide))
  have Z4296 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4350 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4351 := (m.poolC true [21, 47] [32] 0 0 (by decide))
  have Z4352 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4402 := (m.poolC true [22, 47] [16] 1 0 (by decide))
  have Z4403 := (m.poolC true [22, 47] [32] 0 0 (by decide))
  have Z4404 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4422 := (m.poolC true [25, 26] [16] 1 0 (by decide))
  have Z4426 := (m.poolC true [25, 31] [16] 1 0 (by decide))
  have Z4428 := (m.poolC true [25, 31] [32] 0 1 (by decide))
  have Z4432 := (m.poolC true [25, 35] [32] 0 1 (by decide))
  have Z4442 := (m.poolC true [25, 41] [16] 1 0 (by decide))
  have Z4444 := (m.poolC true [25, 41] [32] 0 1 (by decide))
  have Z4448 := (m.poolC true [25, 42] [32] 0 1 (by decide))
  have Z4450 := (m.poolC true [25, 47] [16] 1 0 (by decide))
  have Z4451 := (m.poolC true [25, 47] [32] 0 0 (by decide))
  have Z4452 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4454 := (m.poolC true [25, 55] [16] 1 0 (by decide))
  have Z4462 := (m.poolC true [25, 61] [16] 1 0 (by decide))
  have Z4464 := (m.poolC true [25, 61] [32] 0 1 (by decide))
  have Z4470 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4471 := (m.poolC true [26, 31] [32] 0 0 (by decide))
  have Z4472 := (m.poolC true [26, 31] [32] 0 1 (by decide))
  have Z4474 := (m.poolC true [26, 35] [16] 1 0 (by decide))
  have Z4476 := (m.poolC true [26, 35] [32] 0 1 (by decide))
  have Z4492 := (m.poolC true [26, 42] [32] 0 1 (by decide))
  have Z4494 := (m.poolC true [26, 47] [16] 1 0 (by decide))
  have Z4496 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4498 := (m.poolC true [26, 55] [16] 1 0 (by decide))
  have Z4514 := (m.poolC true [31, 35] [16] 1 0 (by decide))
  have Z4516 := (m.poolC true [31, 35] [32] 0 1 (by decide))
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
  have Z4538 := (m.poolC true [31, 55] [16] 1 0 (by decide))
  have Z4546 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4548 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4556 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4564 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4567 := (m.poolC true [35, 42] [32] 0 0 (by decide))
  have Z4568 := (m.poolC true [35, 42] [32] 0 1 (by decide))
  have Z4575 := (m.poolC true [35, 55] [32] 0 0 (by decide))
  have Z4583 := (m.poolC true [35, 61] [32] 0 0 (by decide))
  have Z4595 := (m.poolC true [37, 41] [32] 0 0 (by decide))
  have Z4599 := (m.poolC true [37, 42] [32] 0 0 (by decide))
  have Z4602 := (m.poolC true [37, 47] [16] 1 0 (by decide))
  have Z4603 := (m.poolC true [37, 47] [32] 0 0 (by decide))
  have Z4604 := (m.poolC true [37, 47] [32] 0 1 (by decide))
  have Z4608 := (m.poolC true [37, 55] [32] 0 1 (by decide))
  have Z4650 := (m.poolC true [41, 42] [16] 1 0 (by decide))
  have Z4651 := (m.poolC true [41, 42] [32] 0 0 (by decide))
  have Z4655 := (m.poolC true [41, 47] [32] 0 0 (by decide))
  have Z4656 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4658 := (m.poolC true [41, 55] [16] 1 0 (by decide))
  have Z4666 := (m.poolC true [41, 61] [16] 1 0 (by decide))
  have Z4667 := (m.poolC true [41, 61] [32] 0 0 (by decide))
  have Z4668 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4674 := (m.poolC true [42, 47] [16] 1 0 (by decide))
  have Z4675 := (m.poolC true [42, 47] [32] 0 0 (by decide))
  have Z4676 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4678 := (m.poolC true [42, 55] [16] 1 0 (by decide))
  have Z4686 := (m.poolC true [42, 61] [16] 1 0 (by decide))
  have Z4687 := (m.poolC true [42, 61] [32] 0 0 (by decide))
  have Z4694 := (m.poolC true [47, 55] [16] 1 0 (by decide))
  have Z4695 := (m.poolC true [47, 55] [32] 0 0 (by decide))
  have Z4696 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4703 := (m.poolC true [47, 61] [32] 0 0 (by decide))
  have Z4704 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4714 := (m.poolC true [55, 61] [16] 1 0 (by decide))
  have Z5063 := (m.poolC true [13, 14, 35] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 14, 42] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [13, 22, 35] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [13, 22, 37] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [13, 22, 42] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [13, 42, 61] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [14, 19, 21] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [14, 19, 22] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [14, 19, 25] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [14, 19, 31] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [14, 19, 42] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 47] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [14, 19, 61] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [14, 21, 22] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [14, 21, 25] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [14, 21, 26] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 31] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [14, 21, 35] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [14, 21, 42] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [14, 22, 25] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [14, 22, 26] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [14, 22, 31] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [14, 22, 35] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [14, 22, 37] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [14, 22, 41] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [14, 22, 42] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 47] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [14, 22, 61] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [14, 25, 31] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [14, 25, 35] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [14, 25, 37] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [14, 25, 41] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [14, 25, 42] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 47] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [14, 25, 55] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [14, 25, 61] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 26, 31] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 47] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [14, 26, 55] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [14, 26, 61] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [14, 31, 35] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [14, 31, 37] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [14, 31, 41] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [14, 31, 42] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [14, 31, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [14, 31, 61] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [14, 35, 37] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [14, 35, 41] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [14, 35, 42] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [14, 35, 47] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [14, 35, 55] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [14, 35, 61] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [14, 37, 42] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [14, 37, 47] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [14, 41, 42] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [14, 41, 47] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [14, 41, 55] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 42, 47] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [14, 42, 55] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [14, 42, 61] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [14, 47, 55] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [14, 47, 61] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [14, 55, 61] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [19, 22, 37] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [19, 25, 37] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [19, 26, 37] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [19, 26, 42] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [19, 31, 42] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [19, 37, 42] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [19, 37, 61] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [19, 41, 61] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [19, 42, 55] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [21, 26, 61] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [21, 42, 61] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [22, 25, 26] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [22, 25, 31] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [22, 25, 37] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [22, 25, 41] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [22, 25, 61] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [22, 26, 35] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [22, 26, 37] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [22, 26, 55] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [22, 26, 61] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [22, 31, 37] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [22, 31, 42] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [22, 35, 47] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [22, 37, 41] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [22, 37, 61] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [22, 41, 42] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [22, 41, 61] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [22, 42, 47] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [22, 42, 55] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [22, 42, 61] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [25, 26, 61] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [25, 35, 61] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [25, 41, 61] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [25, 42, 61] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [26, 35, 61] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [26, 42, 61] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [26, 55, 61] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [31, 42, 61] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [35, 41, 61] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [35, 42, 61] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [35, 47, 61] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [37, 42, 61] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [41, 42, 61] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [42, 55, 61] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5942 := (m.poolC false [57] [12, 60] 0 1 (by decide))
  have Z5956 := (m.poolC false [3, 5] [60] 0 1 (by decide))
  have Z5960 := (m.poolC false [3, 6] [60] 0 1 (by decide))
  have Z5977 := (m.poolC false [3, 18] [12] 0 0 (by decide))
  have Z5996 := (m.poolC false [3, 34] [60] 0 1 (by decide))
  have Z6008 := (m.poolC false [3, 51] [60] 0 1 (by decide))
  have Z6012 := (m.poolC false [3, 53] [60] 0 1 (by decide))
  have Z6016 := (m.poolC false [3, 54] [60] 0 1 (by decide))
  have Z6020 := (m.poolC false [3, 57] [60] 0 1 (by decide))
  have Z6024 := (m.poolC false [3, 58] [60] 0 1 (by decide))
  have Z6026 := (m.poolC false [3, 63] [12] 1 0 (by decide))
  have Z6028 := (m.poolC false [3, 63] [60] 0 1 (by decide))
  have Z6032 := (m.poolC false [5, 6] [60] 0 1 (by decide))
  have Z6036 := (m.poolC false [5, 9] [60] 0 1 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6060 := (m.poolC false [5, 27] [60] 0 1 (by decide))
  have Z6064 := (m.poolC false [5, 33] [60] 0 1 (by decide))
  have Z6068 := (m.poolC false [5, 34] [60] 0 1 (by decide))
  have Z6080 := (m.poolC false [5, 51] [60] 0 1 (by decide))
  have Z6088 := (m.poolC false [5, 54] [60] 0 1 (by decide))
  have Z6092 := (m.poolC false [5, 57] [60] 0 1 (by decide))
  have Z6100 := (m.poolC false [5, 63] [60] 0 1 (by decide))
  have Z6120 := (m.poolC false [6, 18] [60] 0 1 (by decide))
  have Z6128 := (m.poolC false [6, 27] [60] 0 1 (by decide))
  have Z6136 := (m.poolC false [6, 34] [60] 0 1 (by decide))
  have Z6154 := (m.poolC false [6, 54] [12] 1 0 (by decide))
  have Z6156 := (m.poolC false [6, 54] [60] 0 1 (by decide))
  have Z6168 := (m.poolC false [6, 63] [60] 0 1 (by decide))
  have Z6192 := (m.poolC false [9, 27] [60] 0 1 (by decide))
  have Z6196 := (m.poolC false [9, 33] [60] 0 1 (by decide))
  have Z6220 := (m.poolC false [9, 54] [60] 0 1 (by decide))
  have Z6224 := (m.poolC false [9, 57] [60] 0 1 (by decide))
  have Z6230 := (m.poolC false [9, 63] [12] 1 0 (by decide))
  have Z6232 := (m.poolC false [9, 63] [60] 0 1 (by decide))
  have Z6349 := (m.poolC false [17, 18] [12] 0 0 (by decide))
  have Z6352 := (m.poolC false [17, 18] [60] 0 1 (by decide))
  have Z6360 := (m.poolC false [17, 27] [60] 0 1 (by decide))
  have Z6389 := (m.poolC false [17, 57] [12] 0 0 (by decide))
  have Z6400 := (m.poolC false [17, 63] [60] 0 1 (by decide))
  have Z6408 := (m.poolC false [18, 27] [60] 0 1 (by decide))
  have Z6412 := (m.poolC false [18, 33] [60] 0 1 (by decide))
  have Z6436 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6440 := (m.poolC false [18, 57] [60] 0 1 (by decide))
  have Z6496 := (m.poolC false [27, 33] [60] 0 1 (by decide))
  have Z6512 := (m.poolC false [27, 51] [60] 0 1 (by decide))
  have Z6520 := (m.poolC false [27, 54] [60] 0 1 (by decide))
  have Z6524 := (m.poolC false [27, 57] [60] 0 1 (by decide))
  have Z6528 := (m.poolC false [27, 58] [60] 0 1 (by decide))
  have Z6532 := (m.poolC false [27, 63] [60] 0 1 (by decide))
  have Z6536 := (m.poolC false [33, 34] [60] 0 1 (by decide))
  have Z6548 := (m.poolC false [33, 51] [60] 0 1 (by decide))
  have Z6556 := (m.poolC false [33, 54] [60] 0 1 (by decide))
  have Z6560 := (m.poolC false [33, 57] [60] 0 1 (by decide))
  have Z6564 := (m.poolC false [33, 58] [60] 0 1 (by decide))
  have Z6566 := (m.poolC false [33, 63] [12] 1 0 (by decide))
  have Z6568 := (m.poolC false [33, 63] [60] 0 1 (by decide))
  have Z6592 := (m.poolC false [34, 57] [60] 0 1 (by decide))
  have Z6656 := (m.poolC false [51, 53] [60] 0 1 (by decide))
  have Z6660 := (m.poolC false [51, 54] [60] 0 1 (by decide))
  have Z6664 := (m.poolC false [51, 57] [60] 0 1 (by decide))
  have Z6672 := (m.poolC false [51, 63] [60] 0 1 (by decide))
  have Z6680 := (m.poolC false [53, 57] [60] 0 1 (by decide))
  have Z6692 := (m.poolC false [54, 57] [60] 0 1 (by decide))
  have Z6701 := (m.poolC false [57, 58] [12] 0 0 (by decide))
  have Z6704 := (m.poolC false [57, 58] [60] 0 1 (by decide))
  have Z6706 := (m.poolC false [57, 63] [12] 1 0 (by decide))
  have Z6708 := (m.poolC false [57, 63] [60] 0 1 (by decide))
  have Z6712 := (m.poolC false [58, 63] [60] 0 1 (by decide))
  have Z6714 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 63] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 6, 58] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 57] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 27, 57] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 27, 58] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 51, 57] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 53, 58] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 54, 58] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 57, 63] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 58, 63] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 6, 27] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 9, 58] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 54] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 58] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 18, 58] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 27, 58] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 27, 63] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 53, 58] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 57, 63] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 58, 63] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [6, 10, 58] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [6, 17, 27] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [6, 17, 57] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [6, 17, 63] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [6, 18, 27] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [6, 18, 51] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [6, 18, 63] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [6, 27, 57] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [6, 27, 63] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [6, 53, 58] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [6, 54, 57] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [6, 57, 63] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [6, 58, 63] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [9, 27, 58] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [9, 33, 58] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [9, 57, 58] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [9, 57, 63] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [10, 57, 58] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [17, 18, 57] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 27, 58] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 27, 63] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 53, 58] [] 0 0 (by decide))
  have Z7564 := (m.poolC false [17, 57, 58] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [17, 58, 63] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [18, 27, 57] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 27, 58] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 53, 58] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [18, 57, 58] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [18, 58, 63] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [27, 51, 57] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [27, 51, 63] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [27, 54, 58] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [27, 57, 58] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [27, 57, 63] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [27, 58, 63] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 53, 58] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [34, 53, 58] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [51, 53, 58] [] 0 0 (by decide))
  have Z7840 := (m.poolC false [51, 57, 58] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [51, 57, 63] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [51, 58, 63] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [57, 58, 63] [] 0 0 (by decide))
  intro h8 h16 h39 h40 h60 h63 h64 h72 h76 h80 h84 h88 h103 h108 h124 h127
  have u8 := posOk (f:=f) (i:=8) ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mpr h8)
  have u16 := posOk (f:=f) (i:=16) ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mpr h16)
  have u39 := posOk (f:=f) (i:=39) ((cell (p:=z) (x:=38) (s:=0) (by decide) (by decide)).mpr h39)
  have u40 := posOk (f:=f) (i:=40) ((cell (p:=z) (x:=39) (s:=0) (by decide) (by decide)).mpr h40)
  have u60 := posOk (f:=f) (i:=60) ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mpr h60)
  have u63 := posOk (f:=f) (i:=63) ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mpr h63)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u72 := negOk (f:=f) (i:=72) (fun eq => h72 ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mp eq))
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := posOk (f:=f) (i:=88) ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mpr h88)
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := posOk (f:=f) (i:=108) ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mpr h108)
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := (R u40 (R u16 (R u8 Z362 8) 16) 40)
  have u6 := (R u40 (R u16 (R u8 Z368 8) 16) 40)
  have u4 := (R u40 (R u16 (R u8 Z371 8) 16) 40)
  have u24 := (R u40 (R u16 (R u8 Z373 8) 16) 40)
  have u12 := (R u76 Z565 76)
  have u29 := Z1466
  have u93 := Z1467
  have u104 := (R u40 Z2030 40)
  have u38 := (R u40 (R u39 (R u8 Z2034 8) 39) 40)
  have u36 := (R u40 (R u39 (R u8 Z2037 8) 39) 40)
  have u48 := (R u40 (R u39 (R u8 Z2039 8) 39) 40)
  have u56 := (R u40 (R u39 (R u8 Z2040 8) 39) 40)
  have u44 := (R u108 Z2242 108)
  have u45 := Z2295
  have u109 := Z2296
  have u47 := (R u63 (R u45 (R u39 Z2396 39) 45) 63)
  have u49 := Z2488
  have u113 := Z2489
  have u61 := (R u63 (R u45 (R u29 Z3121 29) 45) 63)
  have good : Claims4 f s15572 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),(R Z5703 u56 56),(R u1 Z3 1),(R u1 Z3 1)⟩,(R u29 Z1469 29),Z2946,(R (R Z4604 u38 38) u48 48)⟩,⟨⟨Z455,(R Z6068 u6 6),Z455,Z455⟩,(R Z1655 u80 80),Z3463,Z5209⟩,⟨⟨(R u113 (R u65 Z872 65) 113),(R Z6871 u4 4),(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,(R u108 (R u76 Z2275 76) 108),Z3830,(R Z5371 u84 84)⟩,⟨(R u88 (R (R Z1250 u72 72) u84 84) 88),(R u113 Z2554 113),(R Z4258 u84 84),(R (R Z5546 u36 36) u48 48)⟩⟩,⟨⟨⟨(R u1 Z44 1),(R Z5738 u48 48),(R u1 Z44 1),(R u1 Z44 1)⟩,(R u93 Z1495 93),(R u60 Z3009 60),(R (R Z4694 u48 48) u56 56)⟩,⟨⟨(R u76 Z544 76),(R Z6232 u64 64),(R u76 Z544 76),(R u76 Z544 76)⟩,Z1762,Z3542,(R Z5237 u36 36)⟩,⟨⟨(R Z983 u84 84),(R (R Z7035 u6 6) u64 64),(R Z983 u84 84),(R Z983 u84 84)⟩,(R u109 Z2323 109),Z3882,(R (R (R Z5408 u48 48) u56 56) u84 84)⟩,⟨Z1328,(R u113 Z2614 113),(R Z4404 u48 48),Z5592⟩⟩,⟨⟨⟨(R u65 Z126 65),(R (R Z5798 u38 38) u56 56),(R u65 Z126 65),(R u65 Z126 65)⟩,(R u93 Z1528 93),(R u109 (R u93 Z3151 93) 109),(R Z5110 u48 48)⟩,⟨⟨(R u108 (R u76 Z607 76) 108),Z6536,(R u108 (R u76 Z607 76) 108),(R u108 (R u76 Z607 76) 108)⟩,(R Z1971 u104 104),Z3594,(R Z5264 u56 56)⟩,⟨⟨Z1095,Z7255,Z1095,Z1095⟩,(R u109 Z2364 109),Z4164,Z5462⟩,⟨Z1358,Z2762,Z4472,(R (R Z5620 u38 38) u48 48)⟩⟩,⟨⟨⟨Z292,(R (R Z5956 u4 4) u6 6),Z292,Z292⟩,(R u29 Z1567 29),Z3306,(R (R Z5160 u38 38) u48 48)⟩,⟨⟨Z722,(R Z6706 u64 64),Z722,Z722⟩,(R Z2159 u44 44),Z3715,(R (R Z5303 u48 48) u56 56)⟩,⟨⟨(R (R Z1169 u7 7) u24 24),Z7720,(R (R Z1169 u7 7) u24 24),(R (R Z1169 u7 7) u24 24)⟩,(R u113 Z2513 113),Z4212,(R Z5512 u38 38)⟩,⟨Z1413,(R (R Z2837 u103 103) u127 127),(R Z4534 u48 48),Z5657⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R (R Z5712 u36 36) u48 48),(R u65 Z22 65),(R u65 Z22 65)⟩,(R u29 Z1475 29),Z2965,(R Z4655 u48 48)⟩,⟨⟨(R u76 Z488 76),(R (R Z6100 u6 6) u64 64),(R u76 Z488 76),(R u76 Z488 76)⟩,(R u49 (R u1 Z1679 1) 49),Z3498,Z5216⟩,⟨⟨Z894,(R (R Z6883 u4 4) u64 64),Z894,Z894⟩,(R u108 (R u76 Z2286 76) 108),Z3864,(R (R (R Z5377 u36 36) u48 48) u84 84)⟩,⟨Z1254,(R u113 Z2558 113),(R (R Z4274 u36 36) u84 84),Z5566⟩⟩,⟨⟨⟨(R u65 Z66 65),(R Z5745 u48 48),(R u65 Z66 65),(R u65 Z66 65)⟩,Z1500,(R (R Z3048 u124 124) u127 127),(R Z4704 u48 48)⟩,⟨⟨(R u76 Z548 76),Z6389,(R u76 Z548 76),(R u76 Z548 76)⟩,(R Z1812 u103 103),Z3566,(R Z5242 u48 48)⟩,⟨⟨Z988,(R Z7092 u7 7),Z988,Z988⟩,Z2329,Z3886,Z5432⟩,⟨Z1333,Z2628,(R Z4432 u36 36),(R Z5598 u36 36)⟩⟩,⟨⟨⟨Z139,(R (R Z5809 u38 38) u48 48),Z139,Z139⟩,(R u93 Z1532 93),(R (R Z3182 u61 61) u64 64),(R Z5128 u36 36)⟩,⟨⟨(R u45 (R u29 Z634 29) 45),Z6564,(R u45 (R u29 Z634 29) 45),(R u45 (R u29 Z634 29) 45)⟩,Z1975,Z3619,(R Z5271 u36 36)⟩,⟨⟨(R (R Z1119 u6 6) u24 24),Z7498,(R (R Z1119 u6 6) u24 24),(R (R Z1119 u6 6) u24 24)⟩,(R (R Z2433 u103 103) u127 127),(R Z4171 u48 48),Z5488⟩,⟨Z1369,Z2775,(R Z4494 u48 48),(R Z5633 u48 48)⟩⟩,⟨⟨⟨(R Z296 u72 72),(R Z6008 u4 4),(R Z296 u72 72),(R Z296 u72 72)⟩,(R u93 Z1581 93),(R (R Z3313 u124 124) u127 127),(R Z5179 u56 56)⟩,⟨⟨(R Z772 u80 80),(R (R (R Z6730 u4 4) u6 6) u64 64),(R Z772 u80 80),(R Z772 u80 80)⟩,Z2182,Z3722,(R (R Z5322 u48 48) u84 84)⟩,⟨⟨(R (R Z1173 u7 7) u24 24),(R Z7731 u64 64),(R (R Z1173 u7 7) u24 24),(R (R Z1173 u7 7) u24 24)⟩,(R u113 Z2517 113),Z4228,Z5521⟩,⟨Z1418,Z2871,Z4546,(R Z5665 u36 36)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R Z5719 u38 38),(R u65 Z26 65),(R u65 Z26 65)⟩,(R u93 Z1485 93),(R Z2994 u124 124),Z4667⟩,⟨⟨(R u76 Z498 76),(R Z6154 u7 7),(R u76 Z498 76),(R u76 Z498 76)⟩,(R u113 (R u65 Z1705 65) 113),Z3527,Z5224⟩,⟨⟨(R Z932 u84 84),(R Z6955 u6 6),(R Z932 u84 84),(R Z932 u84 84)⟩,(R u109 Z2313 109),Z3874,(R (R Z5384 u38 38) u84 84)⟩,⟨(R u93 Z1286 93),(R u49 Z2586 49),(R (R Z4294 u48 48) u84 84),(R Z5572 u48 48)⟩⟩,⟨⟨⟨(R u65 Z70 65),(R (R Z5770 u36 36) u56 56),(R u65 Z70 65),(R u65 Z70 65)⟩,(R u29 Z1504 29),(R u60 Z3056 60),(R Z5068 u48 48)⟩,⟨⟨(R u76 Z593 76),Z6436,(R u76 Z593 76),(R u76 Z593 76)⟩,(R u108 Z1864 108),Z3572,(R Z5253 u48 48)⟩,⟨⟨Z1004,(R (R Z7106 u7 7) u64 64),Z1004,Z1004⟩,(R u109 Z2356 109),Z4130,(R Z5445 u38 38)⟩,⟨Z1344,(R (R Z2678 u84 84) u124 124),(R Z4450 u48 48),(R Z5603 u48 48)⟩⟩,⟨⟨⟨(R u65 Z226 65),(R (R Z5843 u48 48) u56 56),(R u65 Z226 65),(R u65 Z226 65)⟩,(R u93 Z1536 93),Z3208,Z5142⟩,⟨⟨(R u109 (R u93 Z664 93) 109),Z6656,(R u109 (R u93 Z664 93) 109),(R u109 (R u93 Z664 93) 109)⟩,(R (R u39 (R Z2003 u7 7) 39) u47 47),Z3639,(R Z5279 u38 38)⟩,⟨⟨(R u88 Z1132 88),Z7559,(R u88 Z1132 88),(R u88 Z1132 88)⟩,(R u49 Z2505 49),Z4182,(R Z5494 u48 48)⟩,⟨Z1385,Z2782,(R Z4516 u36 36),(R Z5639 u56 56)⟩⟩,⟨⟨⟨Z343,(R Z6024 u4 4),Z343,Z343⟩,(R u93 Z1593 93),Z3337,(R Z5193 u84 84)⟩,⟨⟨(R u16 Z780 16),(R Z6800 u4 4),(R u16 Z780 16),(R u16 Z780 16)⟩,(R (R Z2211 u44 44) u47 47),Z3756,(R (R Z5343 u38 38) u84 84)⟩,⟨⟨(R u88 Z1181 88),Z7835,(R u88 Z1181 88),(R u88 Z1181 88)⟩,(R u49 Z2523 49),(R Z4234 u48 48),(R Z5528 u56 56)⟩,⟨(R u60 Z1426 60),(R u88 Z2881 88),(R Z4567 u36 36),(R (R Z5675 u38 38) u48 48)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),Z5732,(R u65 Z30 65),(R u65 Z30 65)⟩,(R u93 Z1489 93),(R Z2998 u124 124),(R Z4676 u48 48)⟩,⟨⟨Z512,Z6196,Z512,Z512⟩,Z1749,Z3533,Z5229⟩,⟨⟨Z941,(R Z6969 u6 6),Z941,Z941⟩,(R u109 Z2318 109),Z3878,(R (R Z5398 u48 48) u84 84)⟩,⟨Z1307,(R u113 Z2604 113),(R Z4351 u48 48),(R Z5579 u48 48)⟩⟩,⟨⟨⟨(R u65 Z115 65),(R (R (R Z5779 u36 36) u48 48) u56 56),(R u65 Z115 65),(R u65 Z115 65)⟩,(R u29 Z1508 29),(R (R u60 (R Z3075 u44 44) 60) u64 64),(R Z5097 u48 48)⟩,⟨⟨(R u108 (R u76 Z600 76) 108),Z6520,(R u108 (R u76 Z600 76) 108),(R u108 (R u76 Z600 76) 108)⟩,Z1957,Z3579,(R Z5259 u38 38)⟩,⟨⟨(R u93 Z1070 93),(R Z7167 u7 7),(R u93 Z1070 93),(R u93 Z1070 93)⟩,(R u109 Z2360 109),Z4146,(R Z5455 u38 38)⟩,⟨Z1354,(R u113 Z2713 113),Z4462,(R (R Z5612 u36 36) u48 48)⟩⟩,⟨⟨⟨Z281,(R Z5855 u48 48),Z281,Z281⟩,(R u63 (R u29 Z1557 29) 63),(R (R u63 (R (R Z3235 u47 47) u61 61) 63) u64 64),(R (R Z5152 u36 36) u48 48)⟩,⟨⟨(R Z718 u80 80),Z6680,(R Z718 u80 80),(R Z718 u80 80)⟩,Z2133,Z3707,(R Z5294 u56 56)⟩,⟨⟨Z1140,Z7586,Z1140,Z1140⟩,(R u113 Z2509 113),Z4202,(R Z5501 u48 48)⟩,⟨Z1408,(R u63 (R u39 Z2807 39) 63),Z4528,(R Z5648 u56 56)⟩⟩,⟨⟨⟨(R (R Z351 u72 72) u103 103),(R Z6036 u6 6),(R (R Z351 u72 72) u103 103),(R (R Z351 u72 72) u103 103)⟩,(R u88 Z1641 88),Z3455,(R Z5202 u84 84)⟩,⟨⟨(R u49 (R u1 Z840 1) 49),(R Z6815 u4 4),(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,(R u108 Z2269 108),Z3794,(R Z5357 u84 84)⟩,⟨⟨(R u88 Z1231 88),(R Z7852 u64 64),(R u88 Z1231 88),(R u88 Z1231 88)⟩,(R u113 Z2549 113),(R Z4240 u56 56),Z5536⟩,⟨(R u76 Z1442 76),(R u113 Z2921 113),(R Z4595 u38 38),(R Z5694 u56 56)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z19 65),(R (R Z5708 u36 36) u38 38),(R u65 Z19 65),(R u65 Z19 65)⟩,(R u29 Z1470 29),(R u60 Z2958 60),(R (R Z4608 u38 38) u56 56)⟩,⟨⟨Z459,(R Z6080 u6 6),Z459,Z459⟩,(R u49 (R u1 Z1669 1) 49),Z3464,Z5210⟩,⟨⟨(R u113 (R u65 Z875 65) 113),(R Z6876 u4 4),(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,(R u108 (R u76 Z2277 76) 108),Z3854,(R (R (R Z5373 u36 36) u38 38) u84 84)⟩,⟨(R u88 (R Z1251 u72 72) 88),(R u113 Z2555 113),(R Z4262 u84 84),(R Z5552 u38 38)⟩⟩,⟨⟨⟨(R u1 Z45 1),(R Z5739 u56 56),(R u1 Z45 1),(R u1 Z45 1)⟩,(R u93 Z1497 93),(R u63 Z3018 63),(R (R Z4695 u48 48) u56 56)⟩,⟨⟨(R u76 Z545 76),Z6349,(R u76 Z545 76),(R u76 Z545 76)⟩,Z1763,Z3559,(R Z5238 u38 38)⟩,⟨⟨(R Z984 u84 84),(R (R Z7036 u6 6) u64 64),(R Z984 u84 84),(R Z984 u84 84)⟩,(R u109 Z2325 109),Z3883,(R (R Z5410 u48 48) u84 84)⟩,⟨Z1329,(R u113 Z2615 113),Z4422,(R Z5593 u48 48)⟩⟩,⟨⟨⟨(R u65 Z127 65),(R (R Z5802 u38 38) u48 48),(R u65 Z127 65),(R u65 Z127 65)⟩,(R u93 Z1529 93),Z3158,(R Z5117 u36 36)⟩,⟨⟨(R u108 (R u76 Z611 76) 108),Z6548,(R u108 (R u76 Z611 76) 108),(R u108 (R u76 Z611 76) 108)⟩,(R Z1972 u104 104),Z3596,Z5266⟩,⟨⟨Z1102,Z7290,Z1102,Z1102⟩,(R u109 Z2365 109),Z4166,(R (R Z5468 u36 36) u48 48)⟩,⟨Z1359,Z2769,(R Z4474 u36 36),(R (R Z5621 u38 38) u56 56)⟩⟩,⟨⟨⟨Z293,(R (R Z5960 u4 4) u7 7),Z293,Z293⟩,(R u63 (R u29 Z1568 29) 63),Z3310,Z5172⟩,⟨⟨Z724,(R Z6708 u64 64),Z724,Z724⟩,(R Z2160 u44 44),Z3716,(R Z5305 u48 48)⟩,⟨⟨(R Z1170 u24 24),(R Z7722 u64 64),(R Z1170 u24 24),(R Z1170 u24 24)⟩,(R u113 Z2514 113),(R Z4215 u36 36),Z5514⟩,⟨Z1414,(R (R Z2838 u103 103) u127 127),(R Z4535 u48 48),(R Z5658 u48 48)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R (R Z5713 u36 36) u56 56),(R u65 Z23 65),(R u65 Z23 65)⟩,(R u29 Z1477 29),Z2979,(R Z4656 u48 48)⟩,⟨⟨(R u76 Z489 76),(R Z6120 u7 7),(R u76 Z489 76),(R u76 Z489 76)⟩,(R u113 (R u65 Z1695 65) 113),Z3505,(R Z5217 u48 48)⟩,⟨⟨Z896,(R (R Z6890 u6 6) u7 7),Z896,Z896⟩,(R u45 Z2298 45),Z3866,(R (R (R Z5378 u36 36) u56 56) u84 84)⟩,⟨(R u29 Z1255 29),Z2575,(R (R Z4276 u36 36) u84 84),(R Z5567 u48 48)⟩⟩,⟨⟨⟨(R u65 Z67 65),(R (R (R Z5756 u36 36) u38 38) u48 48),(R u65 Z67 65),(R u65 Z67 65)⟩,(R u29 Z1501 29),(R Z3049 u124 124),(R Z4714 u56 56)⟩,⟨⟨Z554,(R Z6400 u64 64),Z554,Z554⟩,(R Z1814 u103 103),Z3568,(R Z5243 u56 56)⟩,⟨⟨Z991,(R (R Z7094 u7 7) u64 64),Z991,Z991⟩,(R u45 Z2335 45),Z4122,Z5436⟩,⟨Z1335,(R (R Z2651 u36 36) u56 56),Z4442,(R Z5599 u38 38)⟩⟩,⟨⟨⟨(R u76 Z176 76),(R Z5838 u48 48),(R u76 Z176 76),(R u76 Z176 76)⟩,(R u93 Z1533 93),Z3195,Z5132⟩,⟨⟨(R u109 (R u93 Z654 93) 109),(R Z6566 u64 64),(R u109 (R u93 Z654 93) 109),(R u109 (R u93 Z654 93) 109)⟩,(R Z1976 u104 104),Z3620,(R (R Z5272 u36 36) u48 48)⟩,⟨⟨(R (R Z1121 u6 6) u24 24),Z7519,(R (R Z1121 u6 6) u24 24),(R (R Z1121 u6 6) u24 24)⟩,(R u108 Z2467 108),(R Z4172 u48 48),(R Z5489 u48 48)⟩,⟨Z1382,Z2776,(R Z4496 u48 48),(R Z5634 u56 56)⟩⟩,⟨⟨⟨(R Z297 u72 72),(R Z6012 u4 4),(R Z297 u72 72),(R Z297 u72 72)⟩,(R u93 Z1582 93),(R Z3314 u127 127),Z5181⟩,⟨⟨(R Z773 u80 80),(R (R Z6746 u4 4) u7 7),(R Z773 u80 80),(R Z773 u80 80)⟩,Z2187,Z3735,(R (R Z5331 u38 38) u84 84)⟩,⟨⟨(R u88 Z1177 88),(R Z7732 u64 64),(R u88 Z1177 88),(R u88 Z1177 88)⟩,(R u113 Z2518 113),Z4230,(R Z5522 u36 36)⟩,⟨(R u60 Z1420 60),(R u88 Z2873 88),Z4548,(R Z5666 u36 36)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),(R (R Z5720 u38 38) u48 48),(R u65 Z27 65),(R u65 Z27 65)⟩,(R u93 Z1486 93),(R Z2995 u124 124),Z4668⟩,⟨⟨(R u76 Z499 76),(R Z6156 u7 7),(R u76 Z499 76),(R u76 Z499 76)⟩,Z1712,Z3528,(R Z5225 u36 36)⟩,⟨⟨(R Z933 u84 84),(R Z6956 u6 6),(R Z933 u84 84),(R Z933 u84 84)⟩,(R u109 Z2314 109),Z3875,(R (R (R Z5385 u38 38) u48 48) u84 84)⟩,⟨(R u93 Z1292 93),(R u49 Z2591 49),(R (R Z4295 u48 48) u84 84),(R Z5573 u56 56)⟩⟩,⟨⟨⟨(R u65 Z71 65),(R Z5772 u36 36),(R u65 Z71 65),(R u65 Z71 65)⟩,(R u29 Z1505 29),(R u60 Z3061 60),(R (R Z5078 u36 36) u84 84)⟩,⟨⟨(R u76 Z594 76),Z6440,(R u76 Z594 76),(R u76 Z594 76)⟩,(R Z1867 u104 104),Z3574,(R Z5254 u56 56)⟩,⟨⟨(R (R Z1010 u4 4) u24 24),(R Z7125 u7 7),(R (R Z1010 u4 4) u24 24),(R (R Z1010 u4 4) u24 24)⟩,(R u109 Z2357 109),Z4138,(R Z5449 u48 48)⟩,⟨Z1347,(R (R Z2679 u84 84) u124 124),(R Z4451 u48 48),(R Z5604 u56 56)⟩⟩,⟨⟨⟨(R u65 Z227 65),(R Z5845 u48 48),(R u65 Z227 65),(R u65 Z227 65)⟩,Z1553,Z3209,(R Z5143 u48 48)⟩,⟨⟨Z671,Z6660,Z671,Z671⟩,(R u45 Z2084 45),Z3642,(R (R Z5280 u38 38) u48 48)⟩,⟨⟨(R u88 Z1133 88),Z7564,(R u88 Z1133 88),(R u88 Z1133 88)⟩,(R u113 Z2506 113),Z4183,(R Z5495 u56 56)⟩,⟨Z1386,Z2783,(R Z4520 u38 38),Z5641⟩⟩,⟨⟨⟨(R Z347 u72 72),(R (R Z6026 u4 4) u64 64),(R Z347 u72 72),(R Z347 u72 72)⟩,Z1606,Z3339,(R Z5194 u84 84)⟩,⟨⟨(R u16 (R u8 Z785 8) 16),(R Z6803 u4 4),(R u16 (R u8 Z785 8) 16),(R u16 (R u8 Z785 8) 16)⟩,(R (R Z2212 u44 44) u47 47),Z3763,(R (R Z5347 u48 48) u84 84)⟩,⟨⟨(R u88 Z1184 88),Z7840,(R u88 Z1184 88),(R u88 Z1184 88)⟩,(R u49 Z2525 49),(R Z4235 u48 48),Z5530⟩,⟨(R u60 Z1428 60),(R u88 Z2884 88),(R Z4568 u36 36),(R Z5688 u48 48)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),(R Z5733 u48 48),(R u65 Z31 65),(R u65 Z31 65)⟩,(R u93 Z1492 93),Z2999,(R Z4678 u56 56)⟩,⟨⟨Z531,Z6220,Z531,Z531⟩,Z1750,Z3536,(R Z5230 u48 48)⟩,⟨⟨Z959,(R Z6990 u6 6),Z959,Z959⟩,(R u109 Z2319 109),Z3879,(R Z5401 u84 84)⟩,⟨Z1309,(R u113 Z2605 113),(R Z4352 u48 48),(R Z5582 u56 56)⟩⟩,⟨⟨⟨(R u65 Z117 65),(R (R Z5781 u36 36) u48 48),(R u65 Z117 65),(R u65 Z117 65)⟩,(R u29 Z1509 29),(R (R u60 (R Z3077 u44 44) 60) u64 64),(R Z5105 u36 36)⟩,⟨⟨(R u108 (R u76 Z601 76) 108),Z6524,(R u108 (R u76 Z601 76) 108),(R u108 (R u76 Z601 76) 108)⟩,Z1960,Z3589,Z5261⟩,⟨⟨(R u93 Z1076 93),(R (R Z7171 u7 7) u64 64),(R u93 Z1076 93),(R u93 Z1076 93)⟩,(R u109 Z2361 109),Z4148,Z5457⟩,⟨Z1355,(R u113 Z2714 113),Z4464,(R (R Z5613 u36 36) u56 56)⟩⟩,⟨⟨⟨Z282,(R Z5858 u56 56),Z282,Z282⟩,(R u29 Z1564 29),(R u63 (R (R Z3237 u47 47) u61 61) 63),(R (R Z5153 u36 36) u56 56)⟩,⟨⟨(R Z719 u80 80),Z6692,(R Z719 u80 80),(R Z719 u80 80)⟩,Z2136,Z3708,(R Z5298 u48 48)⟩,⟨⟨Z1146,Z7625,Z1146,Z1146⟩,(R u113 Z2510 113),Z4204,(R Z5504 u56 56)⟩,⟨Z1409,(R (R Z2834 u103 103) u127 127),Z4530,(R Z5653 u36 36)⟩⟩,⟨⟨⟨(R u1 Z420 1),(R Z6052 u6 6),(R u1 Z420 1),(R u1 Z420 1)⟩,(R u88 Z1643 88),Z3456,(R (R Z5203 u48 48) u84 84)⟩,⟨⟨(R u49 (R u1 Z846 1) 49),(R Z6833 u4 4),(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,(R u108 Z2270 108),Z3813,(R (R Z5358 u48 48) u84 84)⟩,⟨(R u88 Z1236 88),(R u113 Z2550 113),Z4246,(R Z5537 u48 48)⟩,⟨(R u76 Z1445 76),(R u113 Z2927 113),(R Z4599 u38 38),Z5696⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z20 65),(R Z5710 u36 36),(R u65 Z20 65),(R u65 Z20 65)⟩,(R u29 Z1473 29),(R u60 Z2959 60),Z4650⟩,⟨⟨Z478,(R Z6088 u6 6),Z478,Z478⟩,(R u49 (R u1 Z1675 1) 49),Z3465,Z5211⟩,⟨⟨(R u113 (R u65 Z876 65) 113),(R Z6879 u4 4),(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,(R u108 (R u76 Z2281 76) 108),Z3860,(R (R Z5375 u36 36) u84 84)⟩,⟨(R u88 (R (R Z1252 u72 72) u84 84) 88),(R u113 Z2556 113),(R Z4266 u84 84),(R (R Z5554 u38 38) u48 48)⟩⟩,⟨⟨⟨(R u65 Z62 65),Z5741,(R u65 Z62 65),(R u65 Z62 65)⟩,(R u93 Z1498 93),(R (R Z3046 u124 124) u127 127),(R (R Z4696 u48 48) u56 56)⟩,⟨⟨(R u76 Z546 76),Z6352,(R u76 Z546 76),(R u76 Z546 76)⟩,Z1765,Z3563,Z5240⟩,⟨⟨(R Z985 u84 84),(R Z7066 u7 7),(R Z985 u84 84),(R Z985 u84 84)⟩,(R u109 Z2326 109),Z3884,(R Z5422 u38 38)⟩,⟨Z1330,(R u113 Z2616 113),Z4426,(R Z5594 u56 56)⟩⟩,⟨⟨⟨(R u65 Z128 65),(R Z5805 u38 38),(R u65 Z128 65),(R u65 Z128 65)⟩,(R u93 Z1530 93),(R (R Z3180 u61 61) u64 64),(R Z5122 u48 48)⟩,⟨⟨(R (R u76 Z612 76) u80 80),Z6556,(R (R u76 Z612 76) u80 80),(R (R u76 Z612 76) u80 80)⟩,(R Z1973 u104 104),Z3614,(R (R Z5268 u36 36) u38 38)⟩,⟨⟨(R (R Z1116 u6 6) u24 24),(R Z7291 u64 64),(R (R Z1116 u6 6) u24 24),(R (R Z1116 u6 6) u24 24)⟩,(R u109 Z2412 109),Z4167,(R (R Z5469 u36 36) u56 56)⟩,⟨Z1360,Z2771,(R Z4476 u36 36),(R Z5623 u38 38)⟩⟩,⟨⟨⟨(R Z294 u72 72),(R Z5977 u4 4),(R Z294 u72 72),(R Z294 u72 72)⟩,(R u63 (R u29 Z1569 29) 63),(R (R Z3311 u124 124) u127 127),(R Z5173 u48 48)⟩,⟨⟨(R (R Z750 u7 7) u47 47),(R Z6712 u64 64),(R (R Z750 u7 7) u47 47),(R (R Z750 u7 7) u47 47)⟩,(R Z2162 u44 44),Z3718,(R Z5308 u56 56)⟩,⟨⟨(R (R Z1171 u7 7) u24 24),Z7728,(R (R Z1171 u7 7) u24 24),(R (R Z1171 u7 7) u24 24)⟩,(R u113 Z2515 113),Z4226,(R Z5516 u48 48)⟩,⟨Z1415,(R (R Z2839 u103 103) u127 127),(R Z4536 u48 48),(R Z5659 u56 56)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R Z5715 u36 36),(R u65 Z24 65),(R u65 Z24 65)⟩,(R (R u29 Z1483 29) u61 61),Z2990,(R Z4658 u56 56)⟩,⟨⟨(R u76 Z496 76),(R Z6128 u7 7),(R u76 Z496 76),(R u76 Z496 76)⟩,(R u113 (R u65 Z1701 65) 113),Z3508,Z5222⟩,⟨⟨(R Z930 u84 84),(R Z6915 u6 6),(R Z930 u84 84),(R Z930 u84 84)⟩,(R u45 Z2308 45),Z3868,(R (R Z5380 u36 36) u84 84)⟩,⟨Z1278,(R u49 Z2578 49),(R (R Z4280 u38 38) u84 84),(R Z5568 u56 56)⟩⟩,⟨⟨⟨(R u65 Z68 65),(R (R (R Z5757 u36 36) u38 38) u56 56),(R u65 Z68 65),(R u65 Z68 65)⟩,(R u29 Z1502 29),(R (R Z3050 u124 124) u127 127),(R Z5063 u36 36)⟩,⟨⟨Z557,Z6408,Z557,Z557⟩,(R u108 Z1853 108),Z3569,Z5245⟩,⟨⟨Z993,(R Z7096 u7 7),Z993,Z993⟩,(R u45 Z2336 45),Z4123,(R Z5438 u48 48)⟩,⟨Z1342,Z2660,Z4444,Z5601⟩⟩,⟨⟨⟨(R (R Z190 u72 72) u84 84),(R Z5839 u56 56),(R (R Z190 u72 72) u84 84),(R (R Z190 u72 72) u84 84)⟩,(R u93 Z1534 93),Z3206,(R Z5133 u48 48)⟩,⟨⟨(R u109 (R u93 Z660 93) 109),(R Z6568 u64 64),(R u109 (R u93 Z660 93) 109),(R u109 (R u93 Z660 93) 109)⟩,(R u40 (R u39 Z1978 39) 40),Z3633,(R (R Z5273 u36 36) u56 56)⟩,⟨⟨(R u88 Z1122 88),Z7520,(R u88 Z1122 88),(R u88 Z1122 88)⟩,(R u108 Z2473 108),(R Z4174 u56 56),(R Z5490 u56 56)⟩,⟨Z1383,Z2777,(R Z4498 u56 56),Z5636⟩⟩,⟨⟨⟨(R Z299 u72 72),(R Z6016 u4 4),(R Z299 u72 72),(R Z299 u72 72)⟩,(R u93 Z1590 93),(R (R Z3315 u124 124) u127 127),(R (R Z5183 u48 48) u56 56)⟩,⟨⟨(R Z774 u80 80),(R Z6793 u4 4),(R Z774 u80 80),(R Z774 u80 80)⟩,Z2189,Z3737,(R (R Z5335 u48 48) u84 84)⟩,⟨⟨(R u88 Z1179 88),Z7761,(R u88 Z1179 88),(R u88 Z1179 88)⟩,(R u113 Z2519 113),Z4231,(R Z5523 u38 38)⟩,⟨(R u60 Z1422 60),(R u88 Z2875 88),(R (R Z4556 u36 36) u38 38),(R (R Z5667 u36 36) u48 48)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),(R (R Z5721 u38 38) u56 56),(R u65 Z28 65),(R u65 Z28 65)⟩,(R u93 Z1487 93),(R Z2996 u124 124),(R Z4674 u48 48)⟩,⟨⟨(R u76 Z501 76),(R (R Z6168 u7 7) u64 64),(R u76 Z501 76),(R u76 Z501 76)⟩,(R (R Z1735 u36 36) u38 38),Z3530,(R Z5226 u38 38)⟩,⟨⟨Z934,(R Z6957 u6 6),Z934,Z934⟩,(R u109 Z2315 109),Z3876,(R (R (R Z5386 u38 38) u56 56) u84 84)⟩,⟨(R u93 Z1293 93),(R u113 Z2602 113),(R (R Z4296 u48 48) u84 84),Z5575⟩⟩,⟨⟨⟨(R u1 Z102 1),(R (R Z5774 u36 36) u48 48),(R u1 Z102 1),(R u1 Z102 1)⟩,(R u29 Z1506 29),(R u60 Z3067 60),(R (R Z5083 u48 48) u84 84)⟩,⟨⟨(R u108 (R u76 Z595 76) 108),Z6496,(R u108 (R u76 Z595 76) 108),(R u108 (R u76 Z595 76) 108)⟩,(R u109 Z1906 109),Z3575,Z5256⟩,⟨⟨Z1042,(R (R Z7127 u7 7) u64 64),Z1042,Z1042⟩,(R u109 Z2358 109),Z4142,Z5452⟩,⟨Z1348,(R (R Z2680 u84 84) u124 124),(R Z4452 u48 48),Z5606⟩⟩,⟨⟨⟨(R u65 Z232 65),(R Z5848 u56 56),(R u65 Z232 65),(R u65 Z232 65)⟩,(R u29 Z1554 29),(R (R u63 (R Z3233 u61 61) 63) u64 64),(R Z5150 u36 36)⟩,⟨⟨(R u16 Z684 16),Z6664,(R u16 Z684 16),(R u16 Z684 16)⟩,(R u109 Z2116 109),Z3649,Z5292⟩,⟨⟨(R u88 Z1134 88),(R Z7566 u64 64),(R u88 Z1134 88),(R u88 Z1134 88)⟩,(R u113 Z2507 113),Z4184,Z5497⟩,⟨Z1395,Z2785,Z4526,(R (R Z5643 u48 48) u56 56)⟩⟩,⟨⟨⟨(R (R Z349 u72 72) u103 103),(R (R Z6028 u4 4) u64 64),(R (R Z349 u72 72) u103 103),(R (R Z349 u72 72) u103 103)⟩,(R (R Z1628 u24 24) u64 64),Z3451,(R Z5195 u84 84)⟩,⟨⟨(R u16 (R u8 Z791 8) 16),(R Z6807 u4 4),(R u16 (R u8 Z791 8) 16),(R u16 (R u8 Z791 8) 16)⟩,(R u108 Z2223 108),Z3771,(R (R Z5353 u36 36) u84 84)⟩,⟨⟨Z1186,(R Z7841 u64 64),Z1186,Z1186⟩,(R u49 Z2526 49),(R Z4236 u48 48),(R Z5533 u38 38)⟩,⟨(R u60 Z1431 60),(R Z2887 u104 104),(R (R Z4575 u36 36) u56 56),(R Z5689 u56 56)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),(R Z5734 u56 56),(R u65 Z32 65),(R u65 Z32 65)⟩,(R u93 Z1493 93),(R u63 (R u60 Z3005 60) 63),Z4686⟩,⟨⟨(R u76 Z539 76),Z6224,(R u76 Z539 76),(R u76 Z539 76)⟩,Z1759,Z3538,Z5233⟩,⟨⟨Z960,(R (R Z6991 u6 6) u64 64),Z960,Z960⟩,(R u109 Z2320 109),Z3880,(R (R Z5403 u48 48) u84 84)⟩,⟨Z1322,(R u113 Z2612 113),(R Z4402 u48 48),(R Z5588 u36 36)⟩⟩,⟨⟨⟨(R u65 Z118 65),(R (R Z5784 u36 36) u56 56),(R u65 Z118 65),(R u65 Z118 65)⟩,(R u29 Z1510 29),(R u109 (R u93 Z3141 93) 109),(R Z5106 u38 38)⟩,⟨⟨(R u76 Z605 76),Z6528,(R u76 Z605 76),(R u76 Z605 76)⟩,Z1968,Z3591,Z5262⟩,⟨⟨(R u93 Z1082 93),(R (R Z7172 u7 7) u64 64),(R u93 Z1082 93),(R u93 Z1082 93)⟩,(R u109 Z2362 109),(R Z4151 u36 36),Z5458⟩,⟨Z1356,Z2734,Z4470,(R Z5615 u36 36)⟩⟩,⟨⟨⟨Z290,(R (R Z5864 u48 48) u56 56),Z290,Z290⟩,(R u29 Z1565 29),Z3304,(R Z5155 u36 36)⟩,⟨⟨(R Z720 u80 80),Z6701,(R Z720 u80 80),(R Z720 u80 80)⟩,Z2156,Z3710,(R Z5299 u56 56)⟩,⟨⟨Z1148,Z7630,Z1148,Z1148⟩,(R u113 Z2511 113),Z4210,Z5509⟩,⟨Z1410,(R Z2835 u127 127),Z4531,(R Z5654 u38 38)⟩⟩,⟨⟨⟨(R u65 Z434 65),(R Z6060 u6 6),(R u65 Z434 65),(R u65 Z434 65)⟩,(R u88 Z1647 88),Z3458,(R Z5206 u84 84)⟩,⟨⟨(R u49 (R u1 Z850 1) 49),(R Z6836 u4 4),(R u49 (R u1 Z850 1) 49),(R u49 (R u1 Z850 1) 49)⟩,(R u108 (R u76 Z2272 76) 108),Z3816,(R Z5367 u84 84)⟩,⟨(R u88 Z1242 88),(R u113 Z2552 113),Z4247,(R Z5538 u56 56)⟩,⟨(R u76 Z1451 76),(R u113 Z2928 113),(R (R Z4602 u38 38) u48 48),(R (R Z5698 u48 48) u56 56)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z21 65),(R Z5711 u36 36),(R u65 Z21 65),(R u65 Z21 65)⟩,(R u29 Z1474 29),(R u60 Z2962 60),Z4651⟩,⟨⟨(R u76 Z486 76),(R Z6092 u6 6),(R u76 Z486 76),(R u76 Z486 76)⟩,(R u49 (R u1 Z1678 1) 49),Z3469,(R Z5212 u36 36)⟩,⟨⟨Z883,(R (R Z6882 u4 4) u64 64),Z883,Z883⟩,(R u108 (R u76 Z2283 76) 108),Z3861,(R (R Z5376 u36 36) u84 84)⟩,⟨(R u88 (R (R Z1253 u72 72) u84 84) 88),(R u113 Z2557 113),(R Z4270 u84 84),(R Z5557 u38 38)⟩⟩,⟨⟨⟨(R u65 Z64 65),(R (R Z5743 u48 48) u56 56),(R u65 Z64 65),(R u65 Z64 65)⟩,(R u93 Z1499 93),(R (R Z3047 u124 124) u127 127),(R Z4703 u48 48)⟩,⟨⟨(R u76 Z547 76),Z6360,(R u76 Z547 76),(R u76 Z547 76)⟩,(R Z1789 u36 36),Z3564,Z5241⟩,⟨⟨(R Z986 u84 84),(R Z7084 u7 7),(R Z986 u84 84),(R Z986 u84 84)⟩,(R u109 Z2328 109),Z3885,(R Z5426 u48 48)⟩,⟨Z1332,(R u113 Z2617 113),Z4428,Z5596⟩⟩,⟨⟨⟨(R u65 Z130 65),(R (R (R Z5807 u38 38) u48 48) u56 56),(R u65 Z130 65),(R u65 Z130 65)⟩,(R u93 Z1531 93),(R (R Z3181 u61 61) u64 64),(R Z5123 u56 56)⟩,⟨⟨(R u45 (R u29 Z628 29) 45),Z6560,(R u45 (R u29 Z628 29) 45),(R u45 (R u29 Z628 29) 45)⟩,(R Z1974 u104 104),Z3615,(R Z5270 u36 36)⟩,⟨⟨(R (R Z1118 u6 6) u24 24),Z7395,(R (R Z1118 u6 6) u24 24),(R (R Z1118 u6 6) u24 24)⟩,(R u109 Z2421 109),(R Z4170 u48 48),(R (R Z5476 u38 38) u48 48)⟩,⟨Z1368,Z2774,Z4492,Z5632⟩⟩,⟨⟨⟨(R Z295 u72 72),(R Z5996 u4 4),(R Z295 u72 72),(R Z295 u72 72)⟩,(R u93 Z1580 93),(R (R Z3312 u124 124) u127 127),(R Z5178 u48 48)⟩,⟨⟨(R Z771 u80 80),(R (R Z6714 u4 4) u6 6),(R Z771 u80 80),(R Z771 u80 80)⟩,(R u108 Z2176 108),Z3719,(R Z5320 u84 84)⟩,⟨⟨(R (R Z1172 u7 7) u24 24),Z7730,(R (R Z1172 u7 7) u24 24),(R (R Z1172 u7 7) u24 24)⟩,(R u113 Z2516 113),Z4227,Z5519⟩,⟨(R u60 Z1417 60),(R u88 Z2870 88),(R Z4538 u56 56),Z5661⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R Z5718 u38 38),(R u65 Z25 65),(R u65 Z25 65)⟩,(R u93 Z1484 93),(R Z2993 u124 124),Z4666⟩,⟨⟨(R u76 Z497 76),(R Z6136 u7 7),(R u76 Z497 76),(R u76 Z497 76)⟩,(R u113 (R u65 Z1704 65) 113),Z3512,Z5223⟩,⟨⟨(R Z931 u84 84),(R Z6948 u6 6),(R Z931 u84 84),(R Z931 u84 84)⟩,(R (R (R u45 Z2312 45) u47 47) u61 61),Z3873,(R (R Z5383 u38 38) u84 84)⟩,⟨(R u93 Z1281 93),(R u49 Z2579 49),(R Z4286 u84 84),Z5570⟩⟩,⟨⟨⟨(R u65 Z69 65),(R (R Z5769 u36 36) u48 48),(R u65 Z69 65),(R u65 Z69 65)⟩,(R u29 Z1503 29),(R u60 Z3054 60),Z5067⟩,⟨⟨Z564,Z6412,Z564,Z564⟩,(R u108 Z1859 108),Z3570,Z5247⟩,⟨⟨Z998,(R Z7101 u7 7),Z998,Z998⟩,(R u45 Z2339 45),Z4124,Z5441⟩,⟨Z1343,(R (R Z2676 u84 84) u124 124),Z4448,Z5602⟩⟩,⟨⟨⟨(R u65 Z221 65),Z5841,(R u65 Z221 65),(R u65 Z221 65)⟩,(R u93 Z1535 93),Z3207,(R Z5138 u36 36)⟩,⟨⟨(R u109 (R u93 Z663 93) 109),Z6592,(R u109 (R u93 Z663 93) 109),(R u109 (R u93 Z663 93) 109)⟩,(R u40 (R u39 Z1983 39) 40),Z3635,(R Z5275 u36 36)⟩,⟨⟨Z1131,(R Z7521 u64 64),Z1131,Z1131⟩,(R (R Z2485 u80 80) u104 104),(R Z4176 u56 56),Z5492⟩,⟨Z1384,Z2780,(R Z4514 u36 36),(R Z5638 u48 48)⟩⟩,⟨⟨⟨Z340,(R Z6020 u4 4),Z340,Z340⟩,(R u93 Z1591 93),Z3333,(R Z5185 u48 48)⟩,⟨⟨(R u16 (R u8 Z779 8) 16),(R Z6795 u4 4),(R u16 (R u8 Z779 8) 16),(R u16 (R u8 Z779 8) 16)⟩,(R (R Z2210 u44 44) u47 47),Z3739,(R (R Z5342 u36 36) u84 84)⟩,⟨⟨(R u88 Z1180 88),Z7789,(R u88 Z1180 88),(R u88 Z1180 88)⟩,(R u113 Z2521 113),Z4232,(R Z5527 u48 48)⟩,⟨Z1424,(R u88 Z2879 88),(R Z4564 u36 36),(R Z5670 u36 36)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),(R Z5723 u38 38),(R u65 Z29 65),(R u65 Z29 65)⟩,(R u93 Z1488 93),Z2997,(R Z4675 u48 48)⟩,⟨⟨Z510,Z6192,Z510,Z510⟩,(R Z1736 u36 36),Z3531,Z5228⟩,⟨⟨Z936,(R Z6960 u6 6),Z936,Z936⟩,(R u109 Z2316 109),Z3877,(R (R Z5388 u38 38) u84 84)⟩,⟨Z1304,(R u113 Z2603 113),(R Z4350 u48 48),(R (R Z5577 u48 48) u56 56)⟩⟩,⟨⟨⟨(R u1 Z104 1),(R Z5777 u36 36),(R u1 Z104 1),(R u1 Z104 1)⟩,(R u29 Z1507 29),(R (R u60 (R Z3073 u44 44) 60) u64 64),(R Z5092 u36 36)⟩,⟨⟨(R u76 Z599 76),Z6512,(R u76 Z599 76),(R u76 Z599 76)⟩,(R Z1920 u103 103),Z3577,(R Z5258 u36 36)⟩,⟨⟨(R u29 Z1044 29),(R Z7165 u7 7),(R u29 Z1044 29),(R u29 Z1044 29)⟩,(R u109 Z2359 109),Z4144,(R Z5454 u36 36)⟩,⟨Z1353,(R u49 Z2682 49),(R Z4454 u56 56),(R Z5610 u36 36)⟩⟩,⟨⟨⟨Z244,(R (R Z5853 u48 48) u56 56),Z244,Z244⟩,(R u29 Z1555 29),(R (R u63 (R (R Z3234 u47 47) u61 61) 63) u64 64),(R Z5151 u36 36)⟩,⟨⟨(R Z696 u6 6),(R Z6672 u64 64),(R Z696 u6 6),(R Z696 u6 6)⟩,(R u109 Z2122 109),Z3684,(R Z5293 u48 48)⟩,⟨⟨(R u88 Z1137 88),Z7585,(R u88 Z1137 88),(R u88 Z1137 88)⟩,(R u113 Z2508 113),Z4194,(R (R Z5499 u48 48) u56 56)⟩,⟨Z1407,(R u63 Z2802 63),Z4527,(R Z5645 u48 48)⟩⟩,⟨⟨⟨(R (R Z350 u72 72) u103 103),(R (R Z6032 u6 6) u7 7),(R (R Z350 u72 72) u103 103),(R (R Z350 u72 72) u103 103)⟩,(R u88 Z1637 88),Z3454,(R Z5197 u84 84)⟩,⟨⟨(R (R u16 (R Z800 u12 12) 16) u48 48),(R Z6812 u4 4),(R (R u16 (R Z800 u12 12) 16) u48 48),(R (R u16 (R Z800 u12 12) 16) u48 48)⟩,Z2241,Z3793,(R (R Z5354 u38 38) u84 84)⟩,⟨⟨(R u88 Z1229 88),(R Z7842 u64 64),(R u88 Z1229 88),(R u88 Z1229 88)⟩,(R u49 Z2528 49),(R Z4238 u56 56),Z5535⟩,⟨Z1440,(R u49 Z2908 49),(R Z4583 u36 36),(R Z5693 u48 48)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z34 65),Z5736,(R u65 Z34 65),(R u65 Z34 65)⟩,(R u93 Z1494 93),(R u63 (R u60 Z3006 60) 63),Z4687⟩,⟨⟨(R u76 Z543 76),(R Z6230 u64 64),(R u76 Z543 76),(R u76 Z543 76)⟩,Z1761,Z3540,Z5236⟩,⟨⟨Z979,(R Z7029 u6 6),Z979,Z979⟩,(R u109 Z2322 109),Z3881,(R (R Z5404 u56 56) u84 84)⟩,⟨Z1327,(R u113 Z2613 113),(R Z4403 u48 48),Z5591⟩⟩,⟨⟨⟨(R u65 Z125 65),(R Z5796 u38 38),(R u65 Z125 65),(R u65 Z125 65)⟩,(R u93 Z1527 93),(R u109 (R u93 Z3150 93) 109),Z5109⟩,⟨⟨(R u108 (R u76 Z606 76) 108),(R Z6532 u64 64),(R u108 (R u76 Z606 76) 108),(R u108 (R u76 Z606 76) 108)⟩,Z1969,Z3593,(R Z5263 u48 48)⟩,⟨⟨Z1091,Z7246,Z1091,Z1091⟩,(R u109 Z2363 109),(R Z4156 u38 38),(R Z5459 u48 48)⟩,⟨Z1357,(R (R Z2757 u38 38) u56 56),Z4471,(R Z5618 u38 38)⟩⟩,⟨⟨⟨Z291,Z5942,Z291,Z291⟩,(R u63 (R u29 Z1566 29) 63),Z3305,(R Z5159 u38 38)⟩,⟨⟨(R Z721 u80 80),Z6704,(R Z721 u80 80),(R Z721 u80 80)⟩,(R Z2157 u44 44),Z3713,Z5301⟩,⟨⟨Z1161,(R Z7632 u64 64),Z1161,Z1161⟩,(R u113 Z2512 113),Z4211,Z5510⟩,⟨Z1411,(R Z2836 u103 103),Z4532,Z5656⟩⟩,⟨⟨⟨(R u65 Z440 65),(R Z6064 u6 6),(R u65 Z440 65),(R u65 Z440 65)⟩,(R u88 Z1650 88),Z3462,Z5208⟩,⟨⟨(R u113 (R u65 Z866 65) 113),(R Z6837 u4 4),(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,(R u108 Z2273 108),Z3823,(R (R Z5368 u48 48) u84 84)⟩,⟨(R u88 (R (R Z1248 u72 72) u84 84) 88),(R u113 Z2553 113),(R Z4254 u84 84),Z5540⟩,⟨(R (R Z1461 u84 84) u124 124),(R u113 Z2933 113),(R (R Z4603 u38 38) u48 48),(R Z5700 u48 48)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p15572 ok15572)
