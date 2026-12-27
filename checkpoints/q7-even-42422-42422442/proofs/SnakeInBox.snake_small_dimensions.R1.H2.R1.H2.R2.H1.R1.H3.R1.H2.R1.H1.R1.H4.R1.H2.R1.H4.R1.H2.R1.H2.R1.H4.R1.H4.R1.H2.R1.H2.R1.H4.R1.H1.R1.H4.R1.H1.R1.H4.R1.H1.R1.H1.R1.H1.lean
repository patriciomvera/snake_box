import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H1_R1_H4_R1_H1_R1_H1_R1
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
private def s38279 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3424599) (lf 57349) (lf 57349)) (node (lf 6715398561535624495238) (lf 138549404860512) (lf 6715398561535624495238) (lf 6715398561535624495238)) (node (lf 11953940559313576148996) (lf 7896017207143898185774) (lf 11953940559313576148996) (lf 11953940559313576148996)) (node (lf 15906676901) (lf 140754334629998) (lf 15906676901) (lf 15906676901))) (node (node (lf 4899282953) (lf 98966985670672) (lf 4899282953) (lf 4899282953)) (node (lf 129753983254668) (lf 12080021520) (lf 129753983254668) (lf 129753983254668)) (node (lf 100344237589254090412032012) (lf 117659958689846) (lf 100344237589254090412032012) (lf 100344237589254090412032012)) (node (lf 17114718439) (lf 7674593209172499939340) (lf 17114718439) (lf 17114718439))) (node (node (lf 1543675923) (lf 1144001175226966046) (lf 1543675923) (lf 1543675923)) (node (lf 828761849185206420) (lf 9371846795140289593372) (lf 828761849185206420) (lf 828761849185206420)) (node (lf 1098997070428668052) (lf 1130494775330652172) (lf 1098997070428668052) (lf 1098997070428668052)) (node (lf 2072827) (lf 1153035863883120662) (lf 2072827) (lf 2072827))) (node (node (lf 10478164998020038606868) (lf 1144021519816441908) (lf 10478164998020038606868) (lf 10478164998020038606868)) (node (lf 1007679) (lf 9371756729744811786280) (lf 1007679) (lf 1007679)) (node (lf 1810637) (lf 1130534359494672422) (lf 1810637) (lf 1810637)) (node (lf 3522841) (lf 8707800059272789360708) (lf 3522841) (lf 3522841)))) (node (node (node (lf 1597579) (lf 3162467) (lf 1597579) (lf 1597579)) (node (lf 3825541157) (lf 783712100156669968) (lf 3825541157) (lf 3825541157)) (node (lf 44535120453701) (lf 7896125293534955274286) (lf 44535120453701) (lf 44535120453701)) (node (lf 15638257831) (lf 6789068426640514777096) (lf 15638257831) (lf 15638257831))) (node (node (lf 11476787339) (lf 548880) (lf 11476787339) (lf 11476787339)) (node (lf 855780147877691534) (lf 109957605818384) (lf 855780147877691534) (lf 855780147877691534)) (node (lf 8707854109071898083468) (lf 12885688384) (lf 8707854109071898083468) (lf 8707854109071898083468)) (node (lf 68727329300533) (lf 7969669057857863204878) (lf 68727329300533) (lf 68727329300533))) (node (node (lf 12147925125) (lf 783720904101576748) (lf 12147925125) (lf 12147925125)) (node (lf 101717107957911) (lf 756691605259616286) (lf 101717107957911) (lf 101717107957911)) (node (lf 135804653068439) (lf 1130531059349127182) (lf 135804653068439) (lf 135804653068439)) (node (lf 2089087) (lf 936838887815823396) (lf 2089087) (lf 2089087))) (node (node (lf 14966579343) (lf 918839882200645667) (lf 14966579343) (lf 14966579343)) (node (lf 4362575901) (lf 112161460944936) (lf 4362575901) (lf 4362575901)) (node (lf 2089183) (lf 107762541969476) (lf 2089183) (lf 2089183)) (node (lf 3162407) (lf 8707836094666878156880) (lf 3162407) (lf 3162407)))) (node (node (node (lf 10000343173) (lf 3252619) (lf 10000343173) (lf 10000343173)) (node (lf 101716168319113) (lf 1134993975837704208) (lf 101716168319113) (lf 101716168319113)) (node (lf 57729796874249) (lf 100067638165556) (lf 57729796874249) (lf 57729796874249)) (node (lf 7449976939) (lf 1153012773199069192) (lf 7449976939) (lf 7449976939))) (node (node (lf 112711552835717) (lf 900827138327379996) (lf 112711552835717) (lf 112711552835717)) (node (lf 1369119578441187344) (lf 756690505747988508) (lf 1369119578441187344) (lf 1369119578441187344)) (node (lf 44535388905489) (lf 138552156323916) (lf 44535388905489) (lf 44535388905489)) (node (lf 65428660084791) (lf 7674521155976508391444) (lf 65428660084791) (lf 65428660084791))) (node (node (lf 118209782145159) (lf 810743601377476654) (lf 118209782145159) (lf 118209782145159)) (node (lf 9076626847213796245654) (lf 7896026205547059920926) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 729161) (lf 1130533258775068692) (lf 729161) (lf 729161)) (node (lf 141304291885248) (lf 8560226090190170095654) (lf 141304291885248) (lf 141304291885248))) (node (node (lf 1351717) (lf 963880277192015939) (lf 1351717) (lf 1351717)) (node (lf 4228243487) (lf 9371729710346070769708) (lf 4228243487) (lf 4228243487)) (node (lf 1892581) (lf 127553751547974) (lf 1892581) (lf 1892581)) (node (lf 3391803) (lf 9076861061328427384936) (lf 3391803) (lf 3391803)))) (node (node (node (lf 4764852231) (lf 3506557) (lf 4764852231) (lf 4764852231)) (node (lf 15772016811) (lf 11543085072) (lf 15772016811) (lf 15772016811)) (node (lf 1044949476249731208) (lf 1135006070466150452) (lf 1044949476249731208) (lf 1044949476249731208)) (node (lf 139104127590605) (lf 7969930263337716285448) (lf 139104127590605) (lf 139104127590605))) (node (node (lf 11745222795) (lf 878307491057238046) (lf 11745222795) (lf 11745222795)) (node (lf 64324987297813) (lf 9297942725255005323292) (lf 64324987297813) (lf 64324987297813)) (node (lf 16443400389) (lf 1130504670667014152) (lf 16443400389) (lf 16443400389)) (node (lf 7986913385) (lf 1153011674626949142) (lf 7986913385) (lf 7986913385))) (node (node (lf 5973155849) (lf 864790088998453300) (lf 5973155849) (lf 5973155849)) (node (lf 532537) (lf 139648580960286) (lf 532537) (lf 532537)) (node (lf 1827019) (lf 1130504672546062372) (lf 1827019) (lf 1827019)) (node (lf 3211529) (lf 9076770962947600744504) (lf 3211529) (lf 3211529))) (node (node (lf 8412526040113556504708) (lf 1135019269370642508) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 141300197744825) (lf 9371810775139363586092) (lf 141300197744825) (lf 141300197744825)) (node (lf 7315726437) (lf 1130537661385048152) (lf 7315726437) (lf 7315726437)) (lf 3211591)))) (node (node (node (node (lf 77978150488493595035746308) (lf 3359067) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 8486322024707295297670) (lf 139646433230915) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 15369576645) (lf 7084369475098456277038) (lf 15369576645) (lf 15369576645)) (node (lf 1892455) (lf 140754334695542) (lf 1892455) (lf 1892455))) (node (node (lf 92368171745412) (lf 100060054863888) (lf 92368171745412) (lf 92368171745412)) (node (lf 7449468967) (lf 900819985864507408) (lf 7449468967) (lf 7449468967)) (node (lf 112713566560397) (lf 1144014369366736950) (lf 112713566560397) (lf 112713566560397)) (node (lf 1144045712696983726) (lf 9076626823570268815372) (lf 1144045712696983726) (lf 1144045712696983726))) (node (node (lf 12013723795) (lf 810740302842593320) (lf 12013723795) (lf 12013723795)) (node (lf 1098979476296204436) (lf 9298077833243826683932) (lf 1098979476296204436) (lf 1098979476296204436)) (node (lf 65426915254343) (lf 1130531059214909452) (lf 65426915254343) (lf 65426915254343)) (node (lf 2072701) (lf 9076861016248450646038) (lf 2072701) (lf 2072701))) (node (node (lf 121506572181645) (lf 963877534855512118) (lf 121506572181645) (lf 121506572181645)) (node (lf 94905178124558540946620442) (lf 819747497601056808) (lf 94905178124558540946620442) (lf 94905178124558540946620442)) (node (lf 14832738461) (lf 1130511270958104632) (lf 14832738461) (lf 14832738461)) (node (lf 3473693) (lf 8560262135479863541828) (lf 3473693) (lf 3473693)))) (node (node (node (lf 1089541) (lf 3211625) (lf 1089541) (lf 1089541)) (node (lf 57728185999397) (lf 918820090991050768) (lf 57728185999397) (lf 57728185999397)) (node (lf 48933703852103) (lf 117659421818926) (lf 48933703852103) (lf 48933703852103)) (node (lf 1108016365787996326) (lf 675614715594063880) (lf 1108016365787996326) (lf 1108016365787996326))) (node (node (lf 15944059559947) (lf 139648916504592) (lf 15944059559947) (lf 15944059559947)) (node (lf 1071961176664227982) (lf 13690830864) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 14966988943) (lf 112163608428616) (lf 14966988943) (lf 14966988943)) (node (lf 16980549861) (lf 1153012773601722382) (lf 16980549861) (lf 16980549861))) (node (node (lf 3691241495) (lf 819749701120606252) (lf 3691241495) (lf 3691241495)) (node (lf 101717107859607) (lf 774706003769131038) (lf 101717107859607) (lf 101717107859607)) (node (lf 1108004270019068054) (lf 1130538755930636302) (lf 1108004270019068054) (lf 1108004270019068054)) (node (lf 14093884496544365527102) (lf 8781587017975575740452) (lf 14093884496544365527102) (lf 14093884496544365527102))) (node (node (lf 1294492) (lf 105559559266368) (lf 1294492) (lf 1294492)) (node (lf 8389107765) (lf 9371909852132142661672) (lf 8389107765) (lf 8389107765)) (node (lf 12986944728738600517712) (lf 1044942876092203076) (lf 12986944728738600517712) (lf 12986944728738600517712)) (node (lf 3326247) (lf 1153049061915164752) (lf 3326247) (lf 3326247)))) (node (node (node (lf 11074117765) (lf 3408249) (lf 11074117765) (lf 11074117765)) (node (lf 828755251310133384) (lf 864783491727163408) (lf 828755251310133384) (lf 828755251310133384)) (node (lf 119311039013061) (lf 105565196386356) (lf 119311039013061) (lf 119311039013061)) (node (lf 16040943819) (lf 7969822176946659196936) (lf 16040943819) (lf 16040943819))) (node (node (lf 918828891447050372) (lf 13087506460) (lf 918828891447050372) (lf 918828891447050372)) (node (lf 7717969971) (lf 6641602571436743295004) (lf 7717969971) (lf 7717969971)) (node (lf 14027432137) (lf 1135024762163822678) (lf 14027432137) (lf 14027432137)) (node (lf 140204310421687) (lf 7231952420594004721684) (lf 140204310421687) (lf 140204310421687))) (node (node (lf 963870385950048390) (lf 963877534318641198) (lf 963870385950048390) (lf 963870385950048390)) (node (lf 35737953558581) (lf 7896071241543333707806) (lf 35737953558581) (lf 35737953558581)) (node (lf 761939) (lf 140754333892628) (lf 761939) (lf 761939)) (node (lf 3187075) (lf 1153049059096592422) (lf 3187075) (lf 3187075))) (node (node (lf 88255274414891845003001860) (lf 1135017065582231619) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 12953575599) (lf 810742497369554988) (lf 12953575599) (lf 12953575599)) (node (lf 1876131) (lf 138005084799046) (lf 1876131) (lf 1876131)) (node (lf 3375425) (lf 9076870070726705397868) (lf 3375425) (lf 3375425)))) (node (node (node (lf 9597689991) (lf 3408255) (lf 9597689991) (lf 9597689991)) (node (lf 3020201997) (lf 819750793317302288) (lf 3020201997) (lf 3020201997)) (node (lf 1679563) (lf 7379562420672666271798) (lf 1679563) (lf 1679563)) (node (lf 1135037413930598604) (lf 8560262102494514708488) (lf 1135037413930598604) (lf 1135037413930598604))) (node (node (lf 11745353871) (lf 918841536971112478) (lf 11745353871) (lf 11745353871)) (node (lf 93091568025196665124454420) (lf 98966515908636) (lf 93091568025196665124454420) (lf 93091568025196665124454420)) (node (lf 16443482329) (lf 137997836664840) (lf 16443482329) (lf 16443482329)) (node (lf 7986815033) (lf 1153012774138593302) (lf 7986815033) (lf 7986815033))) (node (node (lf 1261056277933637640) (lf 963869287243235380) (lf 1261056277933637640) (lf 1261056277933637640)) (node (lf 106115288719529) (lf 7527046293573482151976) (lf 106115288719529) (lf 106115288719529)) (node (lf 2056403) (lf 1130517866685792292) (lf 2056403) (lf 2056403)) (node (lf 3178765) (lf 9076861034940148318264) (lf 3178765) (lf 3178765))) (node (node (lf 88859811084653856798556166) (lf 117660831187030) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 1597507) (lf 9298077842039919706156) (lf 1597507) (lf 1597507)) (node (lf 7852630117) (lf 1130533264412213352) (lf 7852630117) (lf 7852630117)) (lf 3342663)))) (node (node (node (node (lf 1335429) (lf 3318163) (lf 1335429) (lf 1335429)) (node (lf 22542605918217) (lf 16913031292) (lf 22542605918217) (lf 22542605918217)) (node (lf 13758931077) (lf 100067235512366) (lf 13758931077) (lf 13758931077)) (node (lf 7986864231) (lf 7969624018563054534664) (lf 7986864231) (lf 7986864231))) (node (node (lf 109962438189190) (lf 109964249595920) (lf 109962438189190) (lf 109962438189190)) (node (lf 61026049777679) (lf 1144014369366392848) (lf 61026049777679) (lf 61026049777679)) (node (lf 130306155323533) (lf 7527172407557188288576) (lf 130306155323533) (lf 130306155323533)) (node (lf 16443662515) (lf 8707800028486463782924) (lf 16443662515) (lf 16443662515))) (node (node (lf 3557007381) (lf 963877533915988008) (lf 3557007381) (lf 3557007381)) (node (lf 65424767508503) (lf 10469769244) (lf 65424767508503) (lf 65424767508503)) (node (lf 103366625961301253300994070) (lf 1130538755796418572) (lf 103366625961301253300994070) (lf 103366625961301253300994070)) (node (lf 114852565098911132447113276) (lf 7674593222366639472676) (lf 114852565098911132447113276) (lf 114852565098911132447113276))) (node (node (lf 10551960965571011592206) (lf 12215148598) (lf 10551960965571011592206) (lf 10551960965571011592206)) (node (lf 1466539) (lf 864783493874843688) (lf 1466539) (lf 1466539)) (node (lf 8523620447) (lf 1044936279022436408) (lf 8523620447) (lf 8523620447)) (node (lf 3408159) (lf 1153051260133146692) (lf 3408159) (lf 3408159)))) (node (node (node (lf 4630585349) (lf 3342697) (lf 4630585349) (lf 4630585349)) (node (lf 7046766601) (lf 783713199668314128) (lf 7046766601) (lf 7046766601)) (node (lf 48933166964745) (lf 1144009971320225838) (lf 48933166964745) (lf 48933166964745)) (node (lf 128108608430249) (lf 7674584199774221926408) (lf 128108608430249) (lf 128108608430249))) (node (node (lf 24740957888517) (lf 756694358065217564) (lf 24740957888517) (lf 24740957888517)) (node (lf 3154485265) (lf 786448) (lf 3154485265) (lf 3154485265)) (node (lf 130856783577290) (lf 13422559304) (lf 130856783577290) (lf 130856783577290)) (node (lf 1135041812513980596) (lf 9076626824669780443150) (lf 1135041812513980596) (lf 1135041812513980596))) (node (node (lf 47832447049751) (lf 94568939520044) (lf 47832447049751) (lf 47832447049751)) (node (lf 135801968418983) (lf 783713203023888414) (lf 135801968418983) (lf 135801968418983)) (node (lf 53332287348809) (lf 1130493676355878932) (lf 53332287348809) (lf 53332287348809)) (node (lf 9445881521099734106302) (lf 1153049058962374692) (lf 9445881521099734106302) (lf 9445881521099734106302))) (node (node (lf 303139) (lf 13087801408) (lf 303139) (lf 303139)) (node (lf 1564735) (lf 138549740404776) (lf 1564735) (lf 1564735)) (node (lf 1585320401323098192) (lf 1130537660042870852) (lf 1585320401323098192) (lf 1585320401323098192)) (node (lf 3375413) (lf 1153051260938453072) (lf 3375413) (lf 3375413)))) (node (node (node (lf 13221798021) (lf 3539321) (lf 13221798021) (lf 13221798021)) (node (lf 1044936279962452104) (lf 11274616848) (lf 1044936279962452104) (lf 1044936279962452104)) (node (lf 119310502109321) (lf 109963242962996) (lf 119310502109321) (lf 119310502109321)) (node (lf 68726792478797) (lf 882780298453483528) (lf 68726792478797) (lf 68726792478797))) (node (node (lf 1171471) (lf 756694358199435294) (lf 1171471) (lf 1171471)) (node (lf 12282388627) (lf 94568469331996) (lf 12282388627) (lf 12282388627)) (node (lf 1761491) (lf 16912449632) (lf 1761491) (lf 1761491)) (node (lf 140204310192311) (lf 882786895523250196) (lf 140204310192311) (lf 140204310192311))) (node (node (lf 3825393685) (lf 11678277678) (lf 3825393685) (lf 3825393685)) (node (lf 4362543159) (lf 7896125284738862252062) (lf 4362543159) (lf 4362543159)) (node (lf 778267) (lf 137998776188950) (lf 778267) (lf 778267)) (node (lf 3326211) (lf 7969876246530466807864) (lf 3326211) (lf 3326211))) (node (node (lf 99517145063557) (lf 1144024269602144328) (lf 99517145063557) (lf 99517145063557)) (node (lf 12819292319) (lf 7084369473998944649260) (lf 12819292319) (lf 12819292319)) (node (lf 1892515) (lf 1130531063778312272) (lf 1892515) (lf 1892515)) (lf 3522881))) (node (node (node (lf 11208351879) (lf 112163272884259) (lf 11208351879) (lf 11208351879)) (node (lf 95119232770189) (lf 963865983540641808) (lf 95119232770189) (lf 95119232770189)) (node (lf 1663115) (lf 9298023804341949300790) (lf 1663115) (lf 1663115)) (node (lf 1957999) (lf 6789041407241773760524) (lf 1957999) (lf 1957999))) (node (node (lf 1140973577) (lf 86867861594142) (lf 1140973577) (lf 1140973577)) (node (lf 134702591025331) (lf 7896026204447548293148) (lf 134702591025331) (lf 134702591025331)) (node (lf 16443449493) (lf 1130531058946473992) (lf 16443449493) (lf 16443449493)) (node (lf 7852466233) (lf 8781478923887937257494) (lf 7852466233) (lf 7852466233))) (node (node (lf 221195) (lf 98962489499700) (lf 221195) (lf 221195)) (node (lf 105565532897448) (lf 7084333443002902364200) (lf 105565532897448) (lf 105565532897448)) (node (lf 9224371956932425629850) (lf 140754334023716) (lf 9224371956932425629850) (lf 9224371956932425629850)) (node (lf 3244303) (lf 1153055657374416952) (lf 3244303) (lf 3244303))) (node (node (lf 96218610196615) (lf 1135024762163740739) (lf 96218610196615) (lf 96218610196615)) (node (lf 680003) (lf 11543511084) (lf 680003) (lf 680003)) (node (lf 7852564517) (lf 140754334580840) (lf 7852564517) (lf 7852564517)) (lf 3375437)))) (node (node (node (node (lf 1335431) (lf 3473761) (lf 1335431) (lf 1335431)) (node (lf 7046766631) (lf 1144052854756982908) (lf 7046766631) (lf 7046766631)) (node (lf 12027736542807803314182) (lf 105564793733166) (lf 12027736542807803314182) (lf 12027736542807803314182)) (node (lf 7986798631) (lf 7674485120582419595272) (lf 7986798631) (lf 7986798631))) (node (node (lf 80396297311661228071944203) (lf 117660831105040) (lf 80396297311661228071944203) (lf 80396297311661228071944203)) (node (lf 105015105872015) (lf 12885426192) (lf 105015105872015) (lf 105015105872015)) (node (lf 8707854109071898132676) (lf 9298077853035035983936) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 9224480056519836713138) (lf 9076861010750892507148) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 12147925139) (lf 13087604776) (lf 12147925139) (lf 12147925139)) (node (lf 93696104730989123407855638) (lf 139648446742556) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 135804653084887) (lf 1130504671069667342) (lf 135804653084887) (lf 135804653084887)) (node (lf 1153060609606975724) (lf 8560118002699601379364) (lf 1153060609606975724) (lf 1153060609606975724))) (node (node (lf 10671546511) (lf 1135014320695902262) (lf 10671546511) (lf 10671546511)) (node (lf 2056363) (lf 109962437656616) (lf 2056363) (lf 2056363)) (node (lf 8523603999) (lf 1130537659237564472) (lf 8523603999) (lf 8523603999)) (node (lf 3178789) (lf 140751447654470) (lf 3178789) (lf 3178789)))) (node (node (node (lf 2483200005) (lf 3211631) (lf 2483200005) (lf 2483200005)) (node (lf 128104447402149) (lf 900806791724777488) (lf 128104447402149) (lf 128104447402149)) (node (lf 57730333745221) (lf 7084369478396991160372) (lf 57730333745221) (lf 57730333745221)) (node (lf 1049465172316979368) (lf 747672309632122888) (lf 1049465172316979368) (lf 1049465172316979368))) (node (node (lf 112710479093899) (lf 878300893853155356) (lf 112710479093899) (lf 112710479093899)) (node (lf 4362444841) (lf 7526983236581629083676) (lf 4362444841) (lf 4362444841)) (node (lf 130856783577230) (lf 963882476886474828) (lf 130856783577230) (lf 130856783577230)) (node (lf 8523800663) (lf 1153035863346249742) (lf 8523800663) (lf 8523800663))) (node (node (lf 118209782145171) (lf 13087637548) (lf 118209782145171) (lf 118209782145171)) (node (lf 135801968320663) (lf 98966650126366) (lf 135801968320663) (lf 135801968320663)) (node (lf 729175) (lf 137998641971220) (lf 729175) (lf 729175)) (node (lf 141304359002305) (lf 8560118003799113007142) (lf 141304359002305) (lf 141304359002305))) (node (node (lf 1351843) (lf 1144019866924638272) (lf 1351843) (lf 1351843)) (node (lf 8523358271) (lf 7084333445201925619756) (lf 8523358271) (lf 8523358271)) (node (lf 827459) (lf 140754334285892) (lf 827459) (lf 827459)) (node (lf 3359031) (lf 9003056061838852423768) (lf 3359031) (lf 3359031)))) (node (node (node (lf 2617319431) (lf 3391869) (lf 2617319431) (lf 2617319431)) (node (lf 11745468587) (lf 864785690750451728) (lf 11745468587) (lf 11745468587)) (node (lf 128107132035209) (lf 963869282746941492) (lf 128107132035209) (lf 128107132035209)) (node (lf 13429720636300764741676) (lf 1153029265873731592) (lf 13429720636300764741676) (lf 13429720636300764741676))) (node (node (lf 9961448974183116652550) (lf 878297595452440606) (lf 9961448974183116652550) (lf 9961448974183116652550)) (node (lf 1482805) (lf 6715398554930970476572) (lf 1482805) (lf 1482805)) (node (lf 14430134419) (lf 1130485978969063432) (lf 14430134419) (lf 14430134419)) (node (lf 1144050111280234678) (lf 9076861015148939018260) (lf 1144050111280234678) (lf 1144050111280234678))) (node (node (lf 5973155863) (lf 1135014320159031342) (lf 5973155863) (lf 5973155863)) (node (lf 4362543157) (lf 117658348077086) (lf 4362543157) (lf 4362543157)) (node (lf 1810643) (lf 1130537656955863062) (lf 1810643) (lf 1810643)) (node (lf 3514795) (lf 8707800052675719594040) (lf 3514795) (lf 3514795))) (node (node (lf 125906229502117) (lf 112163273048140) (lf 125906229502117) (lf 125906229502117)) (node (lf 17114325151) (lf 100067101294636) (lf 17114325151) (lf 17114325151)) (node (lf 1990851) (lf 140751448268880) (lf 1990851) (lf 1990851)) (lf 3227973))) (node (node (node (lf 1140924423) (lf 107212987154448) (lf 1140924423) (lf 1140924423)) (node (lf 95119165653132) (lf 819754091852234768) (lf 95119165653132) (lf 95119165653132)) (node (lf 44535388872717) (lf 918834385984782390) (lf 44535388872717) (lf 44535388872717)) (node (lf 1648378493627318318) (lf 6789068428839538032652) (lf 1648378493627318318) (lf 1648378493627318318))) (node (node (lf 44531361882121) (lf 13087522846) (lf 44531361882121) (lf 44531361882121)) (node (lf 101716973625493) (lf 9371765730346996776988) (lf 101716973625493) (lf 101716973625493)) (node (lf 16443285653) (lf 1130538755527983112) (lf 16443285653) (lf 16443285653)) (node (lf 1693418338057388088) (lf 1153029266813255702) (lf 1693418338057388088) (lf 1693418338057388088))) (node (node (lf 1269899) (lf 1135006070465912884) (lf 1269899) (lf 1269899)) (node (lf 499739) (lf 95668786282536) (lf 499739) (lf 499739)) (node (lf 6510321693) (lf 1130517866820010022) (lf 6510321693) (lf 6510321693)) (node (lf 3375385) (lf 1044942872669372484) (lf 3375385) (lf 3375385))) (node (node (lf 100617059360903) (lf 786467) (lf 100617059360903) (lf 100617059360903)) (node (lf 1613893) (lf 139649520484396) (lf 1613893) (lf 1613893)) (node (lf 15638241477) (lf 1130538762238869612) (lf 15638241477) (lf 15638241477)) (lf 3211601))))) (node (node (node (node (node (lf 90117) (lf 3473751) (lf 90117) (lf 90117)) (node (lf 8486322024707362447522) (lf 138546787385411) (lf 8486322024707362447522) (lf 8486322024707362447522)) (node (lf 11953940561512599404548) (lf 98967723868206) (lf 11953940561512599404548) (lf 11953940561512599404548)) (node (lf 16443547845) (lf 1130538762775740532) (lf 16443547845) (lf 16443547845))) (node (node (lf 79791760605864921497911300) (lf 98960543219728) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (node (lf 1433647) (lf 1135006070465789968) (lf 1433647) (lf 1433647)) (node (lf 100344827885064449117683724) (lf 9371909859828724056118) (lf 100344827885064449117683724) (lf 100344827885064449117683724)) (node (lf 140203773452463) (lf 7674674273965792755724) (lf 140203773452463) (lf 140203773452463))) (node (node (lf 10134659219) (lf 1144021518340046878) (lf 10134659219) (lf 10134659219)) (node (lf 1098979476296319140) (lf 7896125283639350624284) (lf 1098979476296319140) (lf 1098979476296319140)) (node (lf 1098999269451923604) (lf 1130504670935449612) (lf 1098999269451923604) (lf 1098999269451923604)) (node (lf 2089211) (lf 8781623039076013375510) (lf 2089211) (lf 2089211))) (node (node (lf 10478164998020038606860) (lf 864791188510081078) (lf 10478164998020038606860) (lf 10478164998020038606860)) (node (lf 417835) (lf 7379517376979811090472) (lf 417835) (lf 417835)) (node (lf 2072797) (lf 1130537658029604902) (lf 2072797) (lf 2072797)) (node (lf 3375389) (lf 8781587035567761784900) (lf 3375389) (lf 3375389)))) (node (node (node (lf 1335443) (lf 3195235) (lf 1335443) (lf 1335443)) (node (lf 2751766537) (lf 810733698323546128) (lf 2751766537) (lf 2751766537)) (node (lf 48933166964805) (lf 112161863598126) (lf 48933166964805) (lf 48933166964805)) (node (lf 16577847527) (lf 7674512142180183867400) (lf 16577847527) (lf 16577847527))) (node (node (lf 13624270987) (lf 1597456) (lf 13624270987) (lf 13624270987)) (node (lf 1071961176664260774) (lf 13422362640) (lf 1071961176664260774) (lf 1071961176664260774)) (node (lf 16040730827) (lf 138551351017536) (lf 16040730827) (lf 16040730827)) (node (lf 16980549875) (lf 1153003977508569102) (lf 16980549875) (lf 16980549875))) (node (node (lf 810733704834072708) (lf 810742501865848876) (lf 810733704834072708) (lf 810733704834072708)) (node (lf 135802102669491) (lf 92369580261406) (lf 135802102669491) (lf 135802102669491)) (node (lf 1108007568621101266) (lf 1071941932995690510) (lf 1108007568621101266) (lf 1108007568621101266)) (node (lf 14093884496544902529118) (lf 7969930278730879074340) (lf 14093884496544902529118) (lf 14093884496544902529118))) (node (node (lf 8191210140077751713934) (lf 918839882200670272) (lf 8191210140077751713934) (lf 8191210140077751713934)) (node (lf 8389140541) (lf 9298077839840896450600) (lf 8389140541) (lf 8389140541)) (node (lf 1826975) (lf 138001863196740) (lf 1826975) (lf 1826975)) (node (lf 3211559) (lf 8781623070961850581072) (lf 3211559) (lf 3211559)))) (node (node (node (lf 11074084997) (lf 3277175) (lf 11074084997) (lf 11074084997)) (node (lf 128105521160357) (lf 1144001175226662928) (lf 128105521160357) (lf 128105521160357)) (node (lf 57730333745161) (lf 9371765743541136310324) (lf 57730333745161) (lf 57730333745161)) (node (lf 16040960235) (lf 7231952413996934955016) (lf 16040960235) (lf 16040960235))) (node (node (lf 112711552966797) (lf 918841536836894748) (lf 112711552966797) (lf 112711552966797)) (node (lf 1369129474180055056) (lf 92369446043676) (lf 1369129474180055056) (lf 1369129474180055056)) (node (lf 53331750395921) (lf 139651667968076) (lf 53331750395921) (lf 53331750395921)) (node (lf 69826975031351) (lf 1153003977911222292) (lf 69826975031351) (lf 69826975031351))) (node (node (lf 819742003734659206) (lf 819750800632234030) (lf 819742003734659206) (lf 819742003734659206)) (node (lf 9076653869361651826838) (lf 100066161770526) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 14564384969) (lf 1130534358286712852) (lf 14564384969) (lf 14564384969)) (node (lf 17249059008) (lf 8707800042780114944038) (lf 17249059008) (lf 17249059008))) (node (node (lf 29140078370853) (lf 963880284506996808) (lf 29140078370853) (lf 29140078370853)) (node (lf 8523341871) (lf 7084360466799689891884) (lf 8523341871) (lf 8523341871)) (node (lf 1925349) (lf 138004279394374) (lf 1925349) (lf 1925349)) (node (lf 3506491) (lf 9076897090125446414440) (lf 3506491) (lf 3506491)))) (node (node (node (lf 2617434119) (lf 3539325) (lf 2617434119) (lf 2617434119)) (node (lf 8633859947400709554314) (lf 1135001672419213328) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 1044953874296242312) (lf 138550545711156) (lf 1044953874296242312) (lf 1044953874296242312)) (node (lf 139104127590573) (lf 8560226073697495678984) (lf 139104127590573) (lf 139104127590573))) (node (node (lf 96217938911367) (lf 900806791725080606) (lf 96217938911367) (lf 96217938911367)) (node (lf 93089501971846011145191444) (lf 9371729701549977747484) (lf 93089501971846011145191444) (lf 93089501971846011145191444)) (node (lf 14161584277) (lf 882790748243132424) (lf 14161584277) (lf 14161584277)) (node (lf 7986913369) (lf 747680006213517334) (lf 7986913369) (lf 7986913369))) (node (node (lf 1261038683465875464) (lf 900827139937992756) (lf 1261038683465875464) (lf 1261038683465875464)) (node (lf 466985) (lf 9372080983420424912926) (lf 466985) (lf 466985)) (node (lf 2056415) (lf 1130511269615927332) (lf 2056415) (lf 2056415)) (node (lf 3293449) (lf 1153040264211398712) (lf 3293449) (lf 3293449))) (node (node (lf 1368103) (lf 1144026463994478659) (lf 1368103) (lf 1368103)) (node (lf 17248559295) (lf 9371846803936382615596) (lf 17248559295) (lf 17248559295)) (node (lf 7852597349) (lf 1130538760896692312) (lf 7852597349) (lf 7852597349)) (lf 3227975)))) (node (node (node (node (lf 1106053) (lf 3391835) (lf 1106053) (lf 1106053)) (node (lf 1384489) (lf 139651063988320) (lf 1384489) (lf 1384489)) (node (lf 13490495621) (lf 7527091332868290822190) (lf 13490495621) (lf 13490495621)) (node (lf 7449944167) (lf 5239505895649074839560) (lf 7449944167) (lf 7449944167))) (node (node (lf 109960357789828) (lf 107214597963792) (lf 109960357789828) (lf 109960357789828)) (node (lf 7449468943) (lf 918834384642424848) (lf 7449468943) (lf 7449468943)) (node (lf 130306155323589) (lf 138550679928886) (lf 130306155323589) (lf 130306155323589)) (node (lf 7986913395) (lf 936825693676290060) (lf 7986913395) (lf 7986913395))) (node (node (lf 7748434236364146507923) (lf 819747502097350696) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 1499191) (lf 963856088607408156) (lf 1499191) (lf 1499191)) (node (lf 48934106488855) (lf 1130533258238197772) (lf 48934106488855) (lf 48934106488855)) (node (lf 14020088513050675347516) (lf 1153052356557783062) (lf 14020088513050675347516) (lf 14020088513050675347516))) (node (node (lf 990878240020267148) (lf 100066497658934) (lf 990878240020267148) (lf 990878240020267148)) (node (lf 1564851) (lf 100066832859176) (lf 1564851) (lf 1564851)) (node (lf 16980353181) (lf 138001057890360) (lf 16980353181) (lf 16980353181)) (node (lf 3490077) (lf 1153040265016705092) (lf 3490077) (lf 3490077)))) (node (node (node (lf 872488965) (lf 3228009) (lf 872488965) (lf 872488965)) (node (lf 57727112224777) (lf 10469212176) (lf 57727112224777) (lf 57727112224777)) (node (lf 57729796874311) (lf 9371909855430677545006) (lf 57729796874311) (lf 57729796874311)) (node (lf 1908841) (lf 7674521149379438624776) (lf 1908841) (lf 1908841))) (node (node (lf 24740957921293) (lf 139646432993296) (lf 24740957921293) (lf 24740957921293)) (node (lf 8781505959233624260750) (lf 1135019264605519888) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 16040730767) (lf 9298077857433082495048) (lf 16040730767) (lf 16040730767)) (node (lf 139104664461493) (lf 7674674275065304383502) (lf 139104664461493) (lf 139104664461493))) (node (node (lf 5838725143) (lf 864785690951942188) (lf 5838725143) (lf 5838725143)) (node (lf 135802102669479) (lf 94568603549726) (lf 135802102669479) (lf 135802102669479)) (node (lf 1108007568621101206) (lf 140747891392526) (lf 1108007568621101206) (lf 1108007568621101206)) (node (lf 115457101795695841518534718) (lf 9002947946860493013028) (lf 115457101795695841518534718) (lf 115457101795695841518534718))) (node (node (lf 12886196380) (lf 107215269396544) (lf 12886196380) (lf 12886196380)) (node (lf 4094009373) (lf 11275075624) (lf 4094009373) (lf 4094009373)) (node (lf 1585320401457348696) (lf 1130531062973005892) (lf 1585320401457348696) (lf 1585320401457348696)) (node (lf 3178801) (lf 8781713142954398154832) (lf 3178801) (lf 3178801)))) (node (node (node (lf 13221601413) (lf 3424633) (lf 13221601413) (lf 13221601413)) (node (lf 1044936279962468516) (lf 900812289282998288) (lf 1044936279962468516) (lf 1044936279962468516)) (node (lf 128107132035269) (lf 9298023803242437673012) (lf 128107132035269) (lf 128107132035269)) (node (lf 16040943787) (lf 8560117987306438590472) (lf 16040943787) (lf 16040943787))) (node (node (lf 918828892453707914) (lf 1135014318951071772) (lf 918828892453707914) (lf 918828892453707914)) (node (lf 12282405043) (lf 6715389547731715719196) (lf 12282405043) (lf 12282405043)) (node (lf 14027423944) (lf 1144031961552781398) (lf 14027423944) (lf 14027423944)) (node (lf 135805995245751) (lf 7674674278363839266836) (lf 135805995245751) (lf 135805995245751))) (node (node (lf 963870386419851398) (lf 95668451147822) (lf 963870386419851398) (lf 963870386419851398)) (node (lf 3825655861) (lf 105563719991326) (lf 3825655861) (lf 3825655861)) (node (lf 761931) (lf 1130494776001740822) (lf 761931) (lf 761931)) (node (lf 3195139) (lf 9076861025044543668262) (lf 3195139) (lf 3195139))) (node (node (lf 99517413531813) (lf 1135017070347386952) (lf 99517413531813) (lf 99517413531813)) (node (lf 12953575583) (lf 98967589650476) (lf 12953575583) (lf 12953575583)) (node (lf 1925351) (lf 138005219033158) (lf 1925351) (lf 1925351)) (node (lf 3408193) (lf 9076897092324469669996) (lf 3408193) (lf 3408193)))) (node (node (node (lf 10134560903) (lf 3441023) (lf 10134560903) (lf 10134560903)) (node (lf 7315234853) (lf 864786790262095888) (lf 7315234853) (lf 7315234853)) (node (lf 15772262603) (lf 7527136373262611120182) (lf 15772262603) (lf 15772262603)) (node (lf 1135037413930598572) (lf 1153040260990173192) (lf 1135037413930598572) (lf 1135037413930598572))) (node (node (lf 783713206178758790) (lf 963857187447791646) (lf 783713206178758790) (lf 783713206178758790)) (node (lf 93091568025198314593222676) (lf 9297969746852769595420) (lf 93091568025198314593222676) (lf 93091568025198314593222676)) (node (lf 14832836757) (lf 1130517864806744072) (lf 14832836757) (lf 14832836757)) (node (lf 7986683961) (lf 7674674279463350894614) (lf 7986683961) (lf 7986683961))) (node (node (lf 1261056277933621256) (lf 963869282075697204) (lf 1261056277933621256) (lf 1261056277933621256)) (node (lf 106115288703145) (lf 774711501327269928) (lf 106115288703145) (lf 106115288703145)) (node (lf 1728667) (lf 1130531060825522212) (lf 1728667) (lf 1728667)) (node (lf 3244301) (lf 9076870042139403075640) (lf 3244301) (lf 3244301))) (node (node (lf 88859811120682653817520134) (lf 14362001475) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 565315) (lf 9371864818334892130348) (lf 565315) (lf 565315)) (node (lf 7315693637) (lf 1130534363923857512) (lf 7315693637) (lf 7315693637)) (lf 3375433)))) (node (node (node (node (lf 1597573) (lf 3375457) (lf 1597573) (lf 1597573)) (node (lf 57727112241189) (lf 17046986878) (lf 57727112241189) (lf 57727112241189)) (node (lf 8412634141899923931268) (lf 9297978763947629002798) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 7449927751) (lf 1152998479547695112) (lf 7449927751) (lf 7449927751))) (node (node (lf 109962438189188) (lf 112155286855696) (lf 109962438189188) (lf 109962438189188)) (node (lf 96218744414351) (lf 918839882200645648) (lf 96218744414351) (lf 96218744414351)) (node (lf 121509793800333) (lf 900825485033406528) (lf 121509793800333) (lf 121509793800333)) (node (lf 16577880275) (lf 8781587004781436207116) (lf 16577880275) (lf 16577880275))) (node (node (lf 10182836931262867980292) (lf 92369916264488) (lf 10182836931262867980292) (lf 10182836931262867980292)) (node (lf 65424633159703) (lf 1134992876326617116) (lf 65424633159703) (lf 65424633159703)) (node (lf 103367511432038939215151126) (lf 140754333827084) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 141304224719085) (lf 8560036937906308562980) (lf 141304224719085) (lf 141304224719085))) (node (node (lf 10551960982613777399830) (lf 13087719478) (lf 10551960982613777399830) (lf 10551960982613777399830)) (node (lf 1466523) (lf 105564391079976) (lf 1466523) (lf 1466523)) (node (lf 6510338079) (lf 1130531062167699512) (lf 6510338079) (lf 6510338079)) (node (lf 3440927) (lf 1153055658179723332) (lf 3440927) (lf 3440927)))) (node (node (node (lf 1409392645) (lf 3178861) (lf 1409392645) (lf 1409392645)) (node (lf 57728185999369) (lf 810734797835190288) (lf 57728185999369) (lf 57728185999369)) (node (lf 57729259986953) (lf 138550143057966) (lf 57729259986953) (lf 57729259986953)) (node (lf 128108474212521) (lf 8560027915313891016712) (lf 128108474212521) (lf 128108474212521))) (node (node (lf 42334217805837) (lf 774708756574732316) (lf 42334217805837) (lf 42334217805837)) (node (lf 4362461225) (lf 16912449552) (lf 4362461225) (lf 4362461225)) (node (lf 122059750981774) (lf 138551887888456) (lf 122059750981774) (lf 122059750981774)) (node (lf 2023543) (lf 1153022669206519822) (lf 2023543) (lf 2023543))) (node (node (lf 84023517546408279781031942) (lf 107213927219244) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (node (lf 135801968418967) (lf 95668115193886) (lf 135801968418967) (lf 135801968418967)) (node (lf 6510288983) (lf 1130494775867523092) (lf 6510288983) (lf 6510288983)) (node (lf 9445881521099733975230) (lf 9076861023945032040484) (lf 9445881521099733975230) (lf 9445881521099733975230))) (node (node (lf 319523) (lf 1135012670153392192) (lf 319523) (lf 319523)) (node (lf 4362592311) (lf 139649252048936) (lf 4362592311) (lf 4362592311)) (node (lf 843877) (lf 1130538759554515012) (lf 843877) (lf 843877)) (node (lf 3391797) (lf 1153052360450097232) (lf 3391797) (lf 3391797)))) (node (node (node (lf 1105927) (lf 3187075) (lf 1105927) (lf 1105927)) (node (lf 1400875) (lf 783720896249823248) (lf 1400875) (lf 1400875)) (node (lf 128106595131529) (lf 7896125296833490157620) (lf 128106595131529) (lf 128106595131529)) (node (lf 68726792478765) (lf 7674728314962298044424) (lf 68726792478765) (lf 68726792478765))) (node (node (lf 25839664226315) (lf 774708756708950046) (lf 25839664226315) (lf 25839664226315)) (node (lf 16308953267) (lf 9297933718055750565916) (lf 16308953267) (lf 16308953267)) (node (lf 1990867) (lf 17046683744) (lf 1990867) (lf 1990867)) (node (lf 135805189939383) (lf 9002893894868871446548) (lf 135805189939383) (lf 135805189939383))) (node (node (lf 5972877333) (lf 11677491246) (lf 5972877333) (lf 5972877333)) (node (lf 3825655849) (lf 112160789856286) (lf 3825655849) (lf 3825655849)) (node (lf 680011) (lf 1130517865746268182) (lf 680011) (lf 680011)) (node (lf 3350935) (lf 8560172056890246201400) (lf 3350935) (lf 3350935))) (node (node (lf 125906229469349) (lf 963882476215304259) (lf 125906229469349) (lf 125906229469349)) (node (lf 17114325175) (lf 7527091331768779194412) (lf 17114325175) (lf 17114325175)) (node (lf 1990891) (lf 1130534362313244752) (lf 1990891) (lf 1990891)) (lf 3547567))) (node (node (node (lf 11208417415) (lf 89620666875920) (lf 11208417415) (lf 11208417415)) (node (lf 130303739125925) (lf 11677319184) (lf 130303739125925) (lf 130303739125925)) (node (lf 15772246155) (lf 9298059833138968330294) (lf 15772246155) (lf 15772246155)) (node (lf 69826438324271) (lf 7674485122781442850828) (lf 69826438324271) (lf 69826438324271))) (node (node (lf 44531361898505) (lf 107212987695134) (lf 44531361898505) (lf 44531361898505)) (node (lf 99517816152213) (lf 819740900531290140) (lf 99517816152213) (lf 99517816152213)) (node (lf 16443482309) (lf 1130533257969762312) (lf 16443482309) (lf 16443482309)) (node (lf 7047159865) (lf 9076626829067826954262) (lf 7047159865) (lf 7047159865))) (node (node (lf 1286299) (lf 107214464090164) (lf 1286299) (lf 1286299)) (node (lf 105565532881064) (lf 7379481348182792060968) (lf 105565532881064) (lf 105565532881064)) (node (lf 1810525) (lf 1130504672680280102) (lf 1810525) (lf 1810525)) (node (lf 3457297) (lf 1153056756886061112) (lf 3457297) (lf 3457297))) (node (node (lf 127005338443943) (lf 1135024766928781398) (lf 127005338443943) (lf 127005338443943)) (node (lf 1614019) (lf 1135001672419639340) (lf 1614019) (lf 1614019)) (node (lf 6778560549) (lf 1130534364192292972) (lf 6778560549) (lf 6778560549)) (lf 3391821)))) (node (node (node (node (lf 1597575) (lf 3490145) (lf 1597575) (lf 1597575)) (node (lf 31338833174537) (lf 1144052852273938499) (lf 31338833174537) (lf 31338833174537)) (node (lf 98531217821732469624815622) (lf 9298023799943902789678) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 6912794663) (lf 7969633025762309292040) (lf 6912794663) (lf 6912794663))) (node (node (lf 9597722763) (lf 6442999824) (lf 9597722763) (lf 9597722763)) (node (lf 131404458746023) (lf 1135012667535654928) (lf 131404458746023) (lf 131404458746023)) (node (lf 8117504253868195217548) (lf 9371864829330008408128) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 2007157) (lf 1153051256375050252) (lf 2007157) (lf 2007157))) (node (node (lf 99516339626117) (lf 1134999476013858856) (lf 99516339626117) (lf 99516339626117)) (node (lf 93696104703966975552176150) (lf 9372080982320913285148) (lf 93696104703966975552176150) (lf 93696104703966975552176150)) (node (lf 122610110881943) (lf 1130511268139532302) (lf 122610110881943) (lf 122610110881943)) (node (lf 1153060609606975708) (lf 9076626836764408348708) (lf 1153060609606975708) (lf 1153060609606975708))) (node (node (lf 12819095703) (lf 1144014369366499382) (lf 12819095703) (lf 12819095703)) (node (lf 1126004372394033306) (lf 9371846801737359360040) (lf 1126004372394033306) (lf 1126004372394033306)) (node (lf 1827031) (lf 1107986671322202139) (lf 1827031) (lf 1827031)) (node (lf 3195173) (lf 1044953867785797702) (lf 3195173) (lf 3195173)))) (node (node (node (lf 4630683653) (lf 3285391) (lf 4630683653) (lf 4630683653)) (node (lf 101716168335497) (lf 918821190502694928) (lf 101716168335497) (lf 101716168335497)) (node (lf 48933166948361) (lf 7527091336166825705524) (lf 48933166948361) (lf 48933166948361)) (node (lf 1049465172316979368) (lf 7674593206973476683784) (lf 1049465172316979368) (lf 1049465172316979368))) (node (node (lf 112711552835723) (lf 819744752848519196) (lf 112711552835723) (lf 112711552835723)) (node (lf 3020234769) (lf 86871887822876) (lf 3020234769) (lf 3020234769)) (node (lf 130856783528078) (lf 117661435084876) (lf 130856783528078) (lf 130856783528078)) (node (lf 8523800631) (lf 1153040261392826382) (lf 8523800631) (lf 8523800631))) (node (node (lf 100615985488007) (lf 1135001675037114412) (lf 100615985488007) (lf 100615985488007)) (node (lf 7010591510958326464662) (lf 9371756724247253647390) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 6510288969) (lf 1130517865612050452) (lf 6510288969) (lf 6510288969)) (node (lf 17249059068) (lf 9076626837863919976486) (lf 17249059068) (lf 17249059068))) (node (node (lf 1368227) (lf 918844280247222339) (lf 1368227) (lf 1368227)) (node (lf 4228309039) (lf 7895990184446622285868) (lf 4228309039) (lf 4228309039)) (node (lf 843843) (lf 138002668585030) (lf 843843) (lf 843843)) (node (lf 3408183) (lf 1153049062452035672) (lf 3408183) (lf 3408183)))) (node (node (node (lf 4764803079) (lf 3416479) (lf 4764803079) (lf 4764803079)) (node (lf 11611234443) (lf 900814488306286608) (lf 11611234443) (lf 11611234443)) (node (lf 128107668906121) (lf 117659824472116) (lf 128107668906121) (lf 128107668906121)) (node (lf 139104127639757) (lf 936823494653034504) (lf 139104127639757) (lf 139104127639757))) (node (node (lf 9961448981879765196806) (lf 810737553727979550) (lf 9961448981879765196806) (lf 9961448981879765196806)) (node (lf 31339638464533) (lf 7527055294175667142684) (lf 31339638464533) (lf 31339638464533)) (node (lf 14564352197) (lf 1130493675550572552) (lf 14564352197) (lf 14564352197)) (node (lf 1112522164304265398) (lf 1153052356423565332) (lf 1112522164304265398) (lf 1112522164304265398))) (node (node (lf 3825377289) (lf 1144009971319988270) (lf 3825377289) (lf 3825377289)) (node (lf 4362543157) (lf 9371909846634584522782) (lf 4362543157) (lf 4362543157)) (node (lf 1810635) (lf 1130538756467507222) (lf 1810635) (lf 1810635)) (node (lf 3547567) (lf 9002947957855609290808) (lf 3547567) (lf 3547567))) (node (node (lf 6641602578041397330052) (lf 13690830915) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 1581121) (lf 9297978762848117375020) (lf 1581121) (lf 1581121)) (node (lf 1990819) (lf 140754334384208) (lf 1990819) (lf 1990819)) (lf 3293509))) (node (node (node (lf 1140924421) (lf 94568939094032) (lf 1140924421) (lf 1140924421)) (node (lf 129753983303844) (lf 864790088797028368) (lf 129753983303844) (lf 129753983303844)) (node (lf 59928820162573) (lf 112162400469046) (lf 59928820162573) (lf 59928820162573)) (node (lf 17114718443) (lf 7969669056758351577100) (lf 17114718443) (lf 17114718443))) (node (node (lf 5435957261) (lf 1134996726899245086) (lf 5435957261) (lf 5435957261)) (node (lf 134702591025317) (lf 7527136358968959959068) (lf 134702591025317) (lf 134702591025317)) (node (lf 1098999269854691524) (lf 140754333794312) (lf 1098999269854691524) (lf 1098999269854691524)) (node (lf 1693417238545760312) (lf 972859988790263830) (lf 1693417238545760312) (lf 1693417238545760312))) (node (node (lf 1286173) (lf 1135014320561684532) (lf 1286173) (lf 1286173)) (node (lf 1007677) (lf 9371729708147047514152) (lf 1007677) (lf 1007677)) (node (lf 8389369933) (lf 1130522264866586662) (lf 8389369933) (lf 8389369933)) (node (lf 3408153) (lf 140750642266180) (lf 3408153) (lf 3408153))) (node (node (lf 127005875364007) (lf 1335392) (lf 127005875364007) (lf 127005875364007)) (node (lf 11953940561512800755778) (lf 9372080991117006307372) (lf 11953940561512800755778) (lf 11953940561512800755778)) (node (lf 15638241445) (lf 140754334613612) (lf 15638241445) (lf 15638241445)) (lf 3244369))))) (node (node (node (node (node (lf 286725) (lf 3490135) (lf 286725) (lf 286725)) (node (lf 8486285992611741450374) (lf 138551552344160) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 13758963909) (lf 9297969756748374245422) (lf 13758963909) (lf 13758963909)) (node (lf 16443547813) (lf 140753864188020) (lf 16443547813) (lf 16443547813))) (node (node (lf 110512261111943) (lf 107214463729680) (lf 110512261111943) (lf 110512261111943)) (node (lf 3154468903) (lf 1144013269854748688) (lf 3154468903) (lf 3154468903)) (node (lf 100344827939109294114947084) (lf 12214599734) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 16040911023) (lf 7969822179145682452492) (lf 16040911023) (lf 16040911023))) (node (node (lf 12013707411) (lf 774711505823563816) (lf 12013707411) (lf 12013707411)) (node (lf 1098979476296319124) (lf 918820092333621276) (lf 1098979476296319124) (lf 1098979476296319124)) (node (lf 1098999269854576788) (lf 1130511268005314572) (lf 1098999269854576788) (lf 1098999269854576788)) (node (lf 2056435) (lf 9076770944255903072278) (lf 2056435) (lf 2056435))) (node (node (lf 10537312397) (lf 900827140072210486) (lf 10537312397) (lf 10537312397)) (node (lf 417819) (lf 7527091329569755938856) (lf 417819) (lf 417819)) (node (lf 1810589) (lf 1130538757541249062) (lf 1810589) (lf 1810589)) (node (lf 3391773) (lf 9076734940747651481668) (lf 3391773) (lf 3391773)))) (node (node (node (lf 1597587) (lf 3342691) (lf 1597587) (lf 1597587)) (node (lf 7046766629) (lf 819740897712504848) (lf 7046766629) (lf 7046766629)) (node (lf 57729259987013) (lf 9298077843139431333934) (lf 57729259987013) (lf 57729259987013)) (node (lf 16040911015) (lf 6124994647185017716744) (lf 16040911015) (lf 16040911015))) (node (node (lf 7453250302387237781643) (lf 138546787147792) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 1071952929991475342) (lf 1144024264971190288) (lf 1071952929991475342) (lf 1071952929991475342)) (node (lf 14027415695) (lf 139650862661696) (lf 14027415695) (lf 14027415695)) (node (lf 139104664576181) (lf 7674584203072756809742) (lf 139104664576181) (lf 139104664576181))) (node (node (lf 1237015) (lf 810742495423397932) (lf 1237015) (lf 1237015)) (node (lf 105015777091751) (lf 9371702681051725103134) (lf 105015777091751) (lf 105015777091751)) (node (lf 999917878962176150) (lf 1130534357884059662) (lf 999917878962176150) (lf 999917878962176150)) (node (lf 14093884496544902529086) (lf 8560226089090658467876) (lf 14093884496544902529086) (lf 14093884496544902529086))) (node (node (lf 12953313437) (lf 963875879145463872) (lf 12953313437) (lf 12953313437)) (node (lf 4094074925) (lf 9371864816135868874792) (lf 4094074925) (lf 4094074925)) (node (lf 17114587295) (lf 1130517868833275972) (lf 17114587295) (lf 17114587295)) (node (lf 3227943) (lf 1153040265822011472) (lf 3227943) (lf 3227943)))) (node (node (node (lf 13221568645) (lf 3309943) (lf 13221568645) (lf 13221568645)) (node (lf 128104447385737) (lf 774711497837576208) (lf 128104447385737) (lf 128104447385737)) (node (lf 99135164195684672269221896) (lf 7527136372163099492404) (lf 99135164195684672269221896) (lf 99135164195684672269221896)) (node (lf 15906726091) (lf 828737102924939272) (lf 15906726091) (lf 15906726091))) (node (node (lf 774704907278172292) (lf 10940022812) (lf 774704907278172292) (lf 774704907278172292)) (node (lf 1466419) (lf 9371702679952213475356) (lf 1466419) (lf 1466419)) (node (lf 53331750363153) (lf 9372081008709192351820) (lf 53331750363153) (lf 53331750363153)) (node (lf 113039213249465437307715638) (lf 6789140490831622602772) (lf 113039213249465437307715638) (lf 113039213249465437307715638))) (node (node (lf 963857191810515078) (lf 864786790463569966) (lf 963857191810515078) (lf 963857191810515078)) (node (lf 9076653868811560468630) (lf 9371765731446508404766) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 14564376776) (lf 1130537656821645332) (lf 14564376776) (lf 14564376776)) (node (lf 17249042624) (lf 1153035864956862502) (lf 17249042624) (lf 17249042624))) (node (node (lf 88253503491431971867082756) (lf 109957605818435) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 8523341855) (lf 7379508371979579588652) (lf 8523341855) (lf 8523341855)) (node (lf 1990885) (lf 138004547862598) (lf 1990885) (lf 1990885)) (node (lf 3522875) (lf 1153055660595642472) (lf 3522875) (lf 3522875)))) (node (node (node (lf 4764917767) (lf 3359103) (lf 4764917767) (lf 4764917767)) (node (lf 1417261) (lf 1144008871808172048) (lf 1417261) (lf 1417261)) (node (lf 1044953874766045320) (lf 139650057355316) (lf 1044953874766045320) (lf 1044953874766045320)) (node (lf 130307497500845) (lf 8707800026287440527368) (lf 130307497500845) (lf 130307497500845))) (node (node (lf 10671480967) (lf 900827138461597726) (lf 10671480967) (lf 10671480967)) (node (lf 93091568025198314593337380) (lf 7527082315773431414812) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 16443400341) (lf 1130511267736879112) (lf 16443400341) (lf 16443400341)) (node (lf 7986913337) (lf 7969741119849947774998) (lf 7986913337) (lf 7986913337))) (node (node (lf 1261056275651919880) (lf 918833285130903604) (lf 1261056275651919880) (lf 1261056275651919880)) (node (lf 106115288719541) (lf 6420241649148895789096) (lf 106115288719541) (lf 106115288719541)) (node (lf 1826971) (lf 137999715713060) (lf 1826971) (lf 1826971)) (node (lf 3326217) (lf 9003056044246666379320) (lf 3326217) (lf 3326217))) (node (node (lf 30239724216359) (lf 1144026468625399884) (lf 30239724216359) (lf 30239724216359)) (node (lf 17248559289) (lf 918828888426643500) (lf 17248559289) (lf 17248559289)) (node (lf 7047258181) (lf 140751984877656) (lf 7047258181) (lf 7047258181)) (lf 3260743)))) (node (node (node (node (lf 1138821) (lf 3490139) (lf 1138821) (lf 1138821)) (node (lf 2751782949) (lf 16912769148) (lf 2751782949) (lf 2751782949)) (node (lf 125907571875973) (lf 7896026214343152943150) (lf 125907571875973) (lf 125907571875973)) (node (lf 7047274567) (lf 6789032397843495747592) (lf 7047274567) (lf 7047274567))) (node (node (lf 900812293645844612) (lf 105564055535632) (lf 900812293645844612) (lf 900812293645844612)) (node (lf 25841409253391) (lf 12214255632) (lf 25841409253391) (lf 25841409253391)) (node (lf 114912724033677) (lf 139650191573046) (lf 114912724033677) (lf 114912724033677)) (node (lf 16577896691) (lf 7969930265536739541004) (lf 16577896691) (lf 16577896691))) (node (node (lf 1220629) (lf 900812295390167080) (lf 1220629) (lf 1220629)) (node (lf 31339772698647) (lf 117658213859356) (lf 31339772698647) (lf 31339772698647)) (node (lf 65426780905495) (lf 1130534357749841932) (lf 65426780905495) (lf 65426780905495)) (node (lf 14020088513050675216444) (lf 1153056754604359702) (lf 14020088513050675216444) (lf 14020088513050675216444))) (node (node (lf 1302559) (lf 100062001127478) (lf 1302559) (lf 1302559)) (node (lf 1564843) (lf 9371765736944066543656) (lf 1564843) (lf 1564843)) (node (lf 1826911) (lf 1130517868027969592) (lf 1826911) (lf 1826911)) (node (lf 3522845) (lf 1153049061109858372) (lf 3522845) (lf 3522845)))) (node (node (node (lf 1409359877) (lf 3260777) (lf 1409359877) (lf 1409359877)) (node (lf 3825541129) (lf 1134992876326060048) (lf 3825541129) (lf 3825541129)) (node (lf 44535120453641) (lf 11677728814) (lf 44535120453641) (lf 44535120453641)) (node (lf 7047028777) (lf 6125057697579801018376) (lf 7047028777) (lf 7047028777))) (node (node (lf 42333143965709) (lf 734173611149213724) (lf 42333143965709) (lf 42333143965709)) (node (lf 3154485289) (lf 1144026463994478608) (lf 3154485289) (lf 3154485289)) (node (lf 16040681615) (lf 9371864833728054919240) (lf 16040681615) (lf 16040681615)) (node (lf 16980549813) (lf 7969822180245194080270) (lf 16980549813) (lf 16980549813))) (node (node (lf 5838659591) (lf 918841537910636588) (lf 5838659591) (lf 5838659591)) (node (lf 135802102669463) (lf 9371720695450234617886) (lf 135802102669463) (lf 135802102669463)) (node (lf 1108007568553951382) (lf 140754333843470) (lf 1108007568553951382) (lf 1108007568553951382)) (node (lf 141304358953199) (lf 9076734923155465437220) (lf 141304358953199) (lf 141304358953199))) (node (node (lf 1573022) (lf 12886237248) (lf 1573022) (lf 1573022)) (node (lf 8389107757) (lf 1134999473396383784) (lf 8389107757) (lf 8389107757)) (node (lf 1585320401457348688) (lf 1130533261996294212) (lf 1585320401457348688) (lf 1585320401457348688)) (node (lf 3244337) (lf 9003074071839315427408) (lf 3244337) (lf 3244337)))) (node (node (node (lf 11074183301) (lf 3449251) (lf 11074183301) (lf 11074183301)) (node (lf 1044928033423917192) (lf 918826688060915728) (lf 1044928033423917192) (lf 1044928033423917192)) (node (lf 114912455598217) (lf 9371810779537410097204) (lf 114912455598217) (lf 114912455598217)) (node (lf 9224444023324234301610) (lf 9002839845076273135624) (lf 9224444023324234301610) (lf 9224444023324234301610))) (node (node (lf 7527046286980775231620) (lf 1144003926019784732) (lf 7527046286980775231620) (lf 7527046286980775231620)) (node (lf 12148170899) (lf 7084324429206577840156) (lf 12148170899) (lf 12148170899)) (node (lf 1728595) (lf 138552827412566) (lf 1728595) (lf 1728595)) (node (lf 140204310323415) (lf 8707691946493453205524) (lf 140204310323415) (lf 140204310323415))) (node (node (lf 7896026205551422750854) (lf 95663954616366) (lf 7896026205551422750854) (lf 7896026205551422750854)) (node (lf 3825655861) (lf 9298023791147809767454) (lf 3825655861) (lf 3825655861)) (node (lf 761883) (lf 1130504671606538262) (lf 761883) (lf 761883)) (node (lf 3227907) (lf 1153052357631524902) (lf 3227907) (lf 3227907))) (node (node (lf 95119098552453) (lf 1144024267454660680) (lf 95119098552453) (lf 95119098552453)) (node (lf 17114341567) (lf 9297969755648862617644) (lf 17114341567) (lf 17114341567)) (node (lf 1990887) (lf 17181925446) (lf 1990887) (lf 1990887)) (node (lf 3440961) (lf 1153056760375722092) (lf 3440961) (lf 3440961)))) (node (node (node (lf 11208302727) (lf 3506559) (lf 11208302727) (lf 11208302727)) (node (lf 7315234829) (lf 900815587817930768) (lf 7315234829) (lf 7315234829)) (node (lf 13758980235) (lf 7896071254737473241142) (lf 13758980235) (lf 13758980235)) (node (lf 1067481769849749676) (lf 1153049057083326472) (lf 1067481769849749676) (lf 1067481769849749676))) (node (node (lf 9346855575561) (lf 963877533244899358) (lf 9346855575561) (lf 9346855575561)) (node (lf 101716973740197) (lf 9371756723147742019612) (lf 101716973740197) (lf 101716973740197)) (node (lf 16443449541) (lf 1130522262853320712) (lf 16443449541) (lf 16443449541)) (node (lf 7852597337) (lf 7969822184643240591382) (lf 7852597337) (lf 7852597337))) (node (node (lf 237595) (lf 963877534721294388) (lf 237595) (lf 237595)) (node (lf 105565532897460) (lf 94569274638376) (lf 105565532897460) (lf 105565532897460)) (node (lf 2056395) (lf 1130533259848810532) (lf 2056395) (lf 2056395)) (node (lf 3162383) (lf 1153052358839484472) (lf 3162383) (lf 3162383))) (node (node (lf 88859811120685952352403462) (lf 14362894422) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 581699) (lf 963864884700430380) (lf 581699) (lf 581699)) (node (lf 7315693605) (lf 1130537662458789992) (lf 7315693605) (lf 7315693605)) (lf 3424585)))) (node (node (node (node (lf 1138823) (lf 3408225) (lf 1138823) (lf 1138823)) (node (lf 3825541159) (lf 17046683715) (lf 3825541159) (lf 3825541159)) (node (lf 12027736550504451858498) (lf 9371765740242601426990) (lf 12027736550504451858498) (lf 12027736550504451858498)) (node (lf 7449927719) (lf 6124958618387998687240) (lf 7449927719) (lf 7449927719))) (node (node (lf 1138699) (lf 112163272884240) (lf 1138699) (lf 1138699)) (node (lf 131403384971431) (lf 963875879145439248) (lf 131403384971431) (lf 131403384971431)) (node (lf 130305886822541) (lf 7896125303430559924288) (lf 130305886822541) (lf 130305886822541)) (node (lf 16577880243) (lf 1153035863212032012) (lf 16577880243) (lf 16577880243))) (node (node (lf 99516339626131) (lf 92365419733032) (lf 99516339626131) (lf 99516339626131)) (node (lf 93694038668630720082395158) (lf 1144000075715575836) (lf 93694038668630720082395158) (lf 93694038668630720082395158)) (node (lf 103367511432038939215052822) (lf 1130484879860072462) (lf 103367511432038939215052822) (lf 103367511432038939215052822)) (node (lf 141304224719069) (lf 1153012775078117412) (lf 141304224719069) (lf 141304224719069))) (node (node (lf 10551960982613777399822) (lf 1135007172595253302) (lf 10551960982613777399822) (lf 10551960982613777399822)) (node (lf 2056371) (lf 7527172394363048755240) (lf 2056371) (lf 2056371)) (node (lf 8523604055) (lf 1130533261190987832) (lf 8523604055) (lf 8523604055)) (node (lf 3490079) (lf 1044949469739221062) (lf 3490079) (lf 3490079)))) (node (node (node (lf 2483134469) (lf 3244397) (lf 2483134469) (lf 2483134469)) (node (lf 101716168335525) (lf 819741997224149008) (lf 101716168335525) (lf 101716168335525)) (node (lf 57729796874309) (lf 139649654702126) (lf 57729796874309) (lf 57729796874309)) (node (lf 128108541542600) (lf 1153011673687425032) (lf 128108541542600) (lf 128108541542600))) (node (node (lf 81000834017446539126980612) (lf 878296495806578716) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 3154452497) (lf 17046683664) (lf 3154452497) (lf 3154452497)) (node (lf 130855844003982) (lf 139651399532616) (lf 130855844003982) (lf 130855844003982)) (node (lf 7986896983) (lf 7969930266636251168782) (lf 7986896983) (lf 7986896983))) (node (node (lf 100615985488019) (lf 11544059948) (lf 100615985488019) (lf 100615985488019)) (node (lf 105015642742935) (lf 9371729702649489375262) (lf 105015642742935) (lf 105015642742935)) (node (lf 6510288983) (lf 1130504671472320532) (lf 6510288983) (lf 6510288983)) (node (lf 9445881521099197104318) (lf 1153056755543883812) (lf 9445881521099197104318) (lf 9445881521099197104318))) (node (node (lf 352291) (lf 1135012667535679552) (lf 352291) (lf 352291)) (node (lf 4362592303) (lf 9372080988917983051816) (lf 4362592303) (lf 4362592303)) (node (lf 876645) (lf 140750642249755) (lf 876645) (lf 876645)) (node (lf 3424565) (lf 1153055658985029712) (lf 3424565) (lf 3424565)))) (node (node (node (lf 1006706695) (lf 3219847) (lf 1006706695) (lf 1006706695)) (node (lf 3154485291) (lf 810742494416699408) (lf 3154485291) (lf 3154485291)) (node (lf 128107668971721) (lf 112162266251316) (lf 128107668971721) (lf 128107668971721)) (node (lf 68726792429613) (lf 7969876220142187741192) (lf 68726792429613) (lf 68726792429613))) (node (node (lf 25840603766799) (lf 878296495940796446) (lf 25840603766799) (lf 25840603766799)) (node (lf 16308920467) (lf 9371720694350722990108) (lf 16308920467) (lf 16308920467)) (node (lf 1728659) (lf 139654889193596) (lf 1728659) (lf 1728659)) (node (lf 1144050111280365782) (lf 1153035863748902932) (lf 1144050111280365782) (lf 1144050111280365782))) (node (node (lf 3825393673) (lf 13087653934) (lf 3825393673) (lf 3825393673)) (node (lf 3825655849) (lf 9298077834343338311710) (lf 3825655849) (lf 3825655849)) (node (lf 104576584825608356753915930) (lf 1130531059885998102) (lf 104576584825608356753915930) (lf 104576584825608356753915930)) (node (lf 3416479) (lf 1044936275599605816) (lf 3416479) (lf 3416479))) (node (node (lf 125905424130181) (lf 963882483530252364) (lf 125905424130181) (lf 125905424130181)) (node (lf 12819226783) (lf 7896026213243641315372) (lf 12819226783) (lf 12819226783)) (node (lf 1925315) (lf 1130537660848177232) (lf 1925315) (lf 1925315)) (lf 3178821))) (node (node (node (lf 747680011046158471) (lf 89620801110032) (lf 747680011046158471) (lf 747680011046158471)) (node (lf 130303739125901) (lf 1135002771930857488) (lf 130303739125901) (lf 130303739125901)) (node (lf 1679437) (lf 9371846809433940754486) (lf 1679437) (lf 1679437)) (node (lf 69826438291503) (lf 7969633027961332547596) (lf 69826438291503) (lf 69826438291503))) (node (node (lf 5435957263) (lf 10603487262) (lf 5435957263) (lf 5435957263)) (node (lf 134702322573477) (lf 100066027552796) (lf 134702322573477) (lf 134702322573477)) (node (lf 14832672917) (lf 1130534357481406472) (lf 14832672917) (lf 14832672917)) (node (lf 1693418338862825560) (lf 1153022669743390742) (lf 1693418338862825560) (lf 1693418338862825560))) (node (node (lf 1302683) (lf 12080930868) (lf 1302683) (lf 1302683)) (node (lf 516157) (lf 7527055300772736909352) (lf 516157) (lf 516157)) (node (lf 6510321741) (lf 1130511269750145062) (lf 6510321741) (lf 6510321741)) (node (lf 3178773) (lf 936856480001867844) (lf 3178773) (lf 3178773))) (node (node (lf 100616656707719) (lf 1144031961552699459) (lf 100616656707719) (lf 100616656707719)) (node (lf 1663171) (lf 1144008871808598060) (lf 1663171) (lf 1663171)) (node (lf 15906709733) (lf 1130537662727225452) (lf 15906709733) (lf 15906709733)) (lf 3457357)))) (node (node (node (node (lf 1204363) (lf 3514795) (lf 1204363) (lf 1204363)) (node (lf 57728185999399) (lf 1144052856904466556) (lf 57728185999399) (lf 57728185999399)) (node (lf 12027736550504384708614) (lf 900815589428756526) (lf 12027736550504384708614) (lf 12027736550504384708614)) (node (lf 16040927463) (lf 8559928836122088685576) (lf 16040927463) (lf 16040927463))) (node (node (lf 11476770955) (lf 13087014928) (lf 11476770955) (lf 11476770955)) (node (lf 131403384938639) (lf 1144019866924613648) (lf 131403384938639) (lf 131403384938639)) (node (lf 8707854109071898132620) (lf 117660629778496) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 8389566579) (lf 6789068429939049660430) (lf 8389566579) (lf 8389566579))) (node (node (lf 10537312389) (lf 1144006675268616232) (lf 10537312389) (lf 10537312389)) (node (lf 93696104730989123407757334) (lf 7379454321087469649950) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 135804250415255) (lf 137998239318030) (lf 135804250415255) (lf 135804250415255)) (node (lf 1153060609606910172) (lf 1153022670682914852) (lf 1153060609606910172) (lf 1153060609606910172))) (node (node (lf 14966579351) (lf 1144021519950659638) (lf 14966579351) (lf 14966579351)) (node (lf 4362575925) (lf 7896125290236420390952) (lf 4362575925) (lf 4362575925)) (node (lf 17114587351) (lf 1130538758749208632) (lf 17114587351) (lf 17114587351)) (node (lf 3309861) (lf 140751984590918) (lf 3309861) (lf 3309861)))) (node (node (node (lf 4630814725) (lf 3342703) (lf 4630814725) (lf 4630814725)) (node (lf 128105521160359) (lf 963857187447488528) (lf 128105521160359) (lf 128105521160359)) (node (lf 57729259970569) (lf 7896026217641687826484) (lf 57729259970569) (lf 57729259970569)) (node (lf 128108541313192) (lf 7969741112153366380552) (lf 128108541313192) (lf 128108541313192))) (node (node (lf 95118293049477) (lf 878301993364799516) (lf 95118293049477) (lf 95118293049477)) (node (lf 4362444817) (lf 6420223628153316507676) (lf 4362444817) (lf 4362444817)) (node (lf 1712209) (lf 13690994764) (lf 1712209) (lf 1712209)) (node (lf 7986667575) (lf 9076861011850404134926) (lf 7986667575) (lf 7986667575))) (node (node (lf 118208171532423) (lf 1144008874291871788) (lf 118208171532423) (lf 118208171532423)) (node (lf 9076653869361651925158) (lf 7379517371482252951582) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 6510288969) (lf 1130522263658627092) (lf 6510288969) (lf 6510288969)) (node (lf 141304291885248) (lf 1153022670817132582) (lf 141304291885248) (lf 141304291885248))) (node (node (lf 1400995) (lf 918844288233209928) (lf 1400995) (lf 1400995)) (node (lf 4228309023) (lf 95669054717996) (lf 4228309023) (lf 4228309023)) (node (lf 942147) (lf 118755510911046) (lf 942147) (lf 942147)) (node (lf 3424567) (lf 9076861052532334362712) (lf 3424567) (lf 3424567)))) (node (node (node (lf 1543626759) (lf 3441021) (lf 1543626759) (lf 1543626759)) (node (lf 15772000427) (lf 918828887084204048) (lf 15772000427) (lf 15772000427)) (node (lf 1044953874766045380) (lf 9371909858729212428340) (lf 1044953874766045380) (lf 1044953874766045380)) (node (lf 139104127639725) (lf 972852292208869384) (lf 139104127639725) (lf 139104127639725))) (node (node (lf 96217938911371) (lf 810734798842003486) (lf 96217938911371) (lf 96217938911371)) (node (lf 64325255864357) (lf 783712103512260636) (lf 64325255864357) (lf 64325255864357)) (node (lf 16443449555) (lf 1130494775062216712) (lf 16443449555) (lf 16443449555)) (node (lf 1144050110474928310) (lf 7674584207470803320854) (lf 1144050110474928310) (lf 1144050110474928310))) (node (node (lf 5972860937) (lf 1144021519413788718) (lf 5972860937) (lf 5972860937)) (node (lf 3825639465) (lf 10603986974) (lf 3825639465) (lf 3825639465)) (node (lf 2056413) (lf 140754333909014) (lf 2056413) (lf 2056413)) (node (lf 3383707) (lf 1153035866164822072) (lf 3383707) (lf 3383707))) (node (node (lf 8412490009117514285188) (lf 13691805772) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 1441187619047702584) (lf 9371765739143089799212) (lf 1441187619047702584) (lf 1441187619047702584)) (node (lf 8929278100447367282850) (lf 1130531064315183192) (lf 8929278100447367282850) (lf 8929278100447367282850)) (lf 3342661))) (node (node (node (lf 2751602697) (lf 107213926793232) (lf 2751602697) (lf 2751602697)) (node (lf 129753983303820) (lf 900818886352863248) (lf 129753983303820) (lf 129753983303820)) (node (lf 59928551661581) (lf 9298077847537477845046) (lf 59928551661581) (lf 59928551661581)) (node (lf 140203773485231) (lf 6789140486433576091660) (lf 140203773485231) (lf 140203773485231))) (node (node (lf 5435957257) (lf 1134993975838007326) (lf 5435957257) (lf 5435957257)) (node (lf 134702591025301) (lf 9298023790048298139676) (lf 134702591025301) (lf 134702591025301)) (node (lf 990910679371776148) (lf 1130484879725854732) (lf 990910679371776148) (lf 990910679371776148)) (node (lf 1024123) (lf 8707800033984021921814) (lf 1024123) (lf 1024123))) (node (node (lf 10478020865789331144716) (lf 1144013272338382900) (lf 10478020865789331144716) (lf 10478020865789331144716)) (node (lf 516147) (lf 810740298346299432) (lf 516147) (lf 516147)) (node (lf 6241755165) (lf 1130531060959739942) (lf 6241755165) (lf 6241755165)) (node (lf 3424537) (lf 7969930296323065118788) (lf 3424537) (lf 3424537))) (node (node (lf 127005338427527) (lf 786499) (lf 127005338427527) (lf 127005338427527)) (node (lf 11953832472922519257092) (lf 7084360467899201519662) (lf 11953832472922519257092) (lf 11953832472922519257092)) (node (lf 16443613413) (lf 1130537662861443182) (lf 16443613413) (lf 16443613413)) (lf 3359063))))) (node (node (node (node (node (lf 548869) (lf 3539287) (lf 548869) (lf 548869)) (node (lf 8486322021408760414342) (lf 139648916504672) (lf 8486322021408760414342) (lf 8486322021408760414342)) (node (lf 112713432342661) (lf 9371756733043346669614) (lf 112713432342661) (lf 112713432342661)) (node (lf 15369543845) (lf 140754334679156) (lf 15369543845) (lf 15369543845))) (node (node (lf 110512261111941) (lf 100066497314832) (lf 110512261111941) (lf 110512261111941)) (node (lf 3154436111) (lf 864791188308672528) (lf 3154436111) (lf 3154436111)) (node (lf 100344827939109294114897932) (lf 1135007169977778230) (lf 100344827939109294114897932) (lf 100344827939109294114897932)) (node (lf 17114718383) (lf 9002839847275296391180) (lf 17114718383) (lf 17114718383))) (node (node (lf 14161191059) (lf 783718705078321192) (lf 14161191059) (lf 14161191059)) (node (lf 1098977826827436180) (lf 112160655638556) (lf 1098977826827436180) (lf 1098977826827436180)) (node (lf 1761367) (lf 137998105100300) (lf 1761367) (lf 1761367)) (node (lf 2056427) (lf 1153040261929697302) (lf 2056427) (lf 2056427))) (node (node (lf 14832345229) (lf 918834384642531382) (lf 14832345229) (lf 14832345229)) (node (lf 1007667) (lf 7896026211044618059816) (lf 1007667) (lf 1007667)) (node (lf 16980353229) (lf 140754334040102) (lf 16980353229) (lf 16980353229)) (node (lf 3440925) (lf 1153035866970128452) (lf 3440925) (lf 3440925)))) (node (node (node (lf 7158066364012550996100) (lf 3178857) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 31338833158153) (lf 864776894657298448) (lf 31338833158153) (lf 31338833158153)) (node (lf 40136939708425) (lf 963865984212058158) (lf 40136939708425) (lf 40136939708425)) (node (lf 16577781927) (lf 6789077433839769534472) (lf 16577781927) (lf 16577781927))) (node (node (lf 1155085) (lf 138551552344080) (lf 1155085) (lf 1155085)) (node (lf 1071961176664260750) (lf 963882476215304208) (lf 1071961176664260750) (lf 1071961176664260750)) (node (lf 16040845521) (lf 9372081002112122585152) (lf 16040845521) (lf 16040845521)) (node (lf 16443662517) (lf 8560036925811680657422) (lf 16443662517) (lf 16443662517))) (node (node (lf 2080563219) (lf 878300894926897196) (lf 2080563219) (lf 2080563219)) (node (lf 135802505339063) (lf 7084324430306089467934) (lf 135802505339063) (lf 135802505339063)) (node (lf 9076798002144061571222) (lf 1130537656418992142) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 14093884496544902398014) (lf 8707800041680603316260) (lf 14093884496544902398014) (lf 14093884496544902398014))) (node (node (lf 12886196380) (lf 105564055797824) (lf 12886196380) (lf 12886196380)) (node (lf 4094074909) (lf 117659019165736) (lf 4094074909) (lf 4094074909)) (node (lf 12986944728738600517712) (lf 1130522266879852612) (lf 12986944728738600517712) (lf 12986944728738600517712)) (node (lf 3309863) (lf 8707908152260916215888) (lf 3309863) (lf 3309863)))) (node (node (node (lf 10000375941) (lf 3375481) (lf 10000375941) (lf 10000375941)) (node (lf 128105521160329) (lf 783718697226534928) (lf 128105521160329) (lf 128105521160329)) (node (lf 99135754527523827993837576) (lf 864790090944610356) (lf 99135754527523827993837576) (lf 99135754527523827993837576)) (node (lf 15906726059) (lf 7674674271766769500168) (lf 15906726059) (lf 15906726059))) (node (node (lf 918820095354028164) (lf 10469531676) (lf 918820095354028164) (lf 918820095354028164)) (node (lf 3691421747) (lf 6420241642551826022428) (lf 3691421747) (lf 3691421747)) (node (lf 1513254010118275088) (lf 14362083414) (lf 1513254010118275088) (lf 1513254010118275088)) (node (lf 140204310421719) (lf 7674584206371291693076) (lf 140204310421719) (lf 140204310421719))) (node (node (lf 963870386419851410) (lf 900827139535339566) (lf 963870386419851410) (lf 963870386419851410)) (node (lf 1515577) (lf 7527136360068471586846) (lf 1515577) (lf 1515577)) (node (lf 778333) (lf 1130538756333289492) (lf 778333) (lf 778333)) (node (lf 3162371) (lf 1153040263003439142) (lf 3162371) (lf 3162371))) (node (node (lf 88255274378863047984037892) (lf 13423370312) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 12953575607) (lf 7896017206044386557996) (lf 12953575607) (lf 12953575607)) (node (lf 1876163) (lf 138004682096710) (lf 1876163) (lf 1876163)) (node (lf 3350935) (lf 1153056760107286632) (lf 3350935) (lf 3350935)))) (node (node (node (lf 4765048839) (lf 3383707) (lf 4765048839) (lf 4765048839)) (node (lf 3020251173) (lf 810743593928343568) (lf 3020251173) (lf 3020251173)) (node (lf 1663051) (lf 9372080995515052818484) (lf 1663051) (lf 1663051)) (node (lf 139104127393965) (lf 1153035862943596552) (lf 139104127393965) (lf 139104127393965))) (node (node (lf 11745222791) (lf 918821190502998046) (lf 11745222791) (lf 11745222791)) (node (lf 93091568025198314593337364) (lf 810733701276532764) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 14832836805) (lf 85221278531592) (lf 14832836805) (lf 14832836805)) (node (lf 7986815065) (lf 9076545764274534137878) (lf 7986815065) (lf 7986815065))) (node (node (lf 1261056277933637652) (lf 918841538447507508) (lf 1261056277933637652) (lf 1261056277933637652)) (node (lf 101717107974313) (lf 7084324435803647606824) (lf 101717107974313) (lf 101717107974313)) (node (lf 1728715) (lf 936838892849070116) (lf 1728715) (lf 1728715)) (node (lf 3522827) (lf 1153049060304551992) (lf 3522827) (lf 3522827))) (node (node (lf 88859811120685952419553314) (lf 117654187327555) (lf 88859811120685952419553314) (lf 88859811120685952419553314)) (node (lf 140750441922744) (lf 112161729380396) (lf 140750441922744) (lf 140750441922744)) (node (lf 7047258149) (lf 140754334449752) (lf 7047258149) (lf 7047258149)) (lf 3293511)))) (node (node (node (node (lf 1204357) (lf 3539291) (lf 1204357) (lf 1204357)) (node (lf 31338833174565) (lf 16912449603) (lf 31338833174565) (lf 31338833174565)) (node (lf 15369609413) (lf 819750796135940142) (lf 15369609413) (lf 15369609413)) (node (lf 7047274535) (lf 7674476113383164837896) (lf 7047274535) (lf 7047274535))) (node (node (lf 900812293645844612) (lf 105557613084688) (lf 900812293645844612) (lf 900812293645844612)) (node (lf 61026049810471) (lf 1135007169977434128) (lf 61026049810471) (lf 61026049810471)) (node (lf 130306960662733) (lf 9372080996614564446262) (lf 130306960662733) (lf 130306960662733)) (node (lf 16443662547) (lf 8560226075896518934540) (lf 16443662547) (lf 16443662547))) (node (node (lf 1946329107) (lf 918841537642201128) (lf 1946329107) (lf 1946329107)) (node (lf 65424767508519) (lf 9371909845535072895004) (lf 65424767508519) (lf 65424767508519)) (node (lf 103367511432038939215151174) (lf 1130537656284774412) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 14020088513050138345532) (lf 6789149506826970382372) (lf 14020088513050138345532) (lf 14020088513050138345532))) (node (node (lf 10551816850382935736334) (lf 107214598307894) (lf 10551816850382935736334) (lf 10551816850382935736334)) (node (lf 2056383) (lf 7527136365566029725736) (lf 2056383) (lf 2056383)) (node (lf 6510338135) (lf 1130522266074546232) (lf 6510338135) (lf 6510338135)) (node (lf 3359007) (lf 9076861041537218084932) (lf 3359007) (lf 3359007)))) (node (node (node (lf 2483101701) (lf 3309929) (lf 2483101701) (lf 2483101701)) (node (lf 7046897705) (lf 1144000075715018768) (lf 7046897705) (lf 7046897705)) (node (lf 57730333745223) (lf 1135002771931267118) (lf 57730333745223) (lf 57730333745223)) (node (lf 13282128667113555558440) (lf 6789140484234552836104) (lf 13282128667113555558440) (lf 13282128667113555558440))) (node (node (lf 42334217707533) (lf 878288799225069596) (lf 42334217707533) (lf 42334217707533)) (node (lf 4362461229) (lf 14362001424) (lf 4362461229) (lf 4362461229)) (node (lf 16040845455) (lf 117661166649416) (lf 16040845455) (lf 16040845455)) (node (lf 16443547829) (lf 9002839848374808018958) (lf 16443547829) (lf 16443547829))) (node (node (lf 5838921751) (lf 963877534184423468) (lf 5838921751) (lf 5838921751)) (node (lf 100617327796375) (lf 6715398556030482104350) (lf 100617327796375) (lf 100617327796375)) (node (lf 1777753) (lf 1130485979774369812) (lf 1777753) (lf 1777753)) (node (lf 141304358953183) (lf 1153035864822644772) (lf 141304358953183) (lf 141304358953183))) (node (node (lf 1573020) (lf 12885450816) (lf 1573020) (lf 1573020)) (node (lf 8389107741) (lf 1144006672785342504) (lf 8389107741) (lf 8389107741)) (node (lf 1585320401457315920) (lf 1130534361507938372) (lf 1585320401457315920) (lf 1585320401457315920)) (node (lf 3309873) (lf 9076861048134287851600) (lf 3309873) (lf 3309873)))) (node (node (node (lf 13221666949) (lf 3506553) (lf 13221666949) (lf 13221666949)) (node (lf 1044936279962468488) (lf 963862685005709328) (lf 1044936279962468488) (lf 1044936279962468488)) (node (lf 128107668906181) (lf 7527172400960118521908) (lf 128107668906181) (lf 128107668906181)) (node (lf 1941613) (lf 1153022668803866632) (lf 1941613) (lf 1941613))) (node (node (lf 918828892453707908) (lf 1144021518205829148) (lf 918828892453707908) (lf 918828892453707908)) (node (lf 16308936883) (lf 774704904257503260) (lf 16308936883) (lf 16308936883)) (node (lf 5839151123) (lf 139652339056726) (lf 5839151123) (lf 5839151123)) (node (lf 140204310323383) (lf 9002839851673342902292) (lf 140204310323383) (lf 140204310323383))) (node (node (lf 1543675913) (lf 11677319203) (lf 1543675913) (lf 1543675913)) (node (lf 4362543159) (lf 109961766567966) (lf 4362543159) (lf 4362543159)) (node (lf 778315) (lf 1130511268676403222) (lf 778315) (lf 778315)) (node (lf 3293443) (lf 882806686732550200) (lf 3293443) (lf 3293443))) (node (node (lf 125905692598437) (lf 1144024264971190339) (lf 125905692598437) (lf 125905692598437)) (node (lf 12819292335) (lf 9371756731943835041836) (lf 12819292335) (lf 12819292335)) (node (lf 1892547) (lf 1130522267685158992) (lf 1892547) (lf 1892547)) (node (lf 3506497) (lf 1153056760912593012) (lf 3506497) (lf 3506497)))) (node (node (node (lf 10134610055) (lf 3539327) (lf 10134610055) (lf 10134610055)) (node (lf 59926403915789) (lf 918829986595848208) (lf 59926403915789) (lf 59926403915789)) (node (lf 1925323) (lf 105565330604086) (lf 1925323) (lf 1925323)) (node (lf 9298226494919463764140) (lf 9076861008551869251592) (lf 9298226494919463764140) (lf 9298226494919463764140))) (node (node (lf 1140973581) (lf 89620801650718) (lf 1140973581) (lf 1140973581)) (node (lf 101716973740181) (lf 7527091322972686172188) (lf 101716973740181) (lf 101716973740181)) (node (lf 14564237461) (lf 1044920334828765192) (lf 14564237461) (lf 14564237461)) (node (lf 7852597305) (lf 8707691947592964833302) (lf 7852597305) (lf 7852597305))) (node (node (lf 253979) (lf 98966986031156) (lf 253979) (lf 253979)) (node (lf 101717040857256) (lf 6715398561528040243240) (lf 101717040857256) (lf 101717040857256)) (node (lf 1663131) (lf 1130537657895387172) (lf 1663131) (lf 1663131)) (node (lf 3211535) (lf 9076897063737167347768) (lf 3211535) (lf 3211535))) (node (node (lf 100617059377319) (lf 1135024764781297750) (lf 100617059377319) (lf 100617059377319)) (node (lf 614467) (lf 117659287601196) (lf 614467) (lf 614467)) (node (lf 7852564549) (lf 1130538761970434152) (lf 7852564549) (lf 7852564549)) (lf 3457353)))) (node (node (node (node (lf 1204359) (lf 3440993) (lf 1204359) (lf 1204359)) (node (lf 2751782921) (lf 17047249022) (lf 2751782921) (lf 2751782921)) (node (lf 12027664485213765386246) (lf 864786792409727022) (lf 12027664485213765386246) (lf 12027664485213765386246)) (node (lf 7986798663) (lf 6789041405042750504968) (lf 7986798663) (lf 7986798663))) (node (node (lf 1006739467) (lf 117653516083216) (lf 1006739467) (lf 1006739467)) (node (lf 131403384971407) (lf 105559559241744) (lf 131403384971407) (lf 131403384971407)) (node (lf 130306960629901) (lf 112163071557696) (lf 130306960629901) (lf 130306960629901)) (node (lf 16309182643) (lf 1153040261258608652) (lf 16309182643) (lf 16309182643))) (node (node (lf 10537312403) (lf 107213658783784) (lf 10537312403) (lf 10537312403)) (node (lf 93696104730989123407855654) (lf 138548935098396) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 119311441748119) (lf 1130494775464869902) (lf 119311441748119) (lf 119311441748119)) (node (lf 141304224653533) (lf 7674674287159932289060) (lf 141304224653533) (lf 141304224653533))) (node (node (lf 86441664369572064459407374) (lf 1135007169977540662) (lf 86441664369572064459407374) (lf 86441664369572064459407374)) (node (lf 1400987) (lf 7896107275837910876200) (lf 1400987) (lf 1400987)) (node (lf 6376054815) (lf 1130534360702631992) (lf 6376054815) (lf 6376054815)) (node (lf 3522847) (lf 1062963868517138502) (lf 3522847) (lf 3522847)))) (node (node (node (lf 4630618117) (lf 3309933) (lf 4630618117) (lf 4630618117)) (node (lf 92919941079177) (lf 864777994168942608) (lf 92919941079177) (lf 92919941079177)) (node (lf 44535120437257) (lf 9372080992216517935150) (lf 44535120437257) (lf 44535120437257)) (node (lf 128108541542568) (lf 6789149491433807593480) (lf 128108541542568) (lf 128108541542568))) (node (node (lf 95118293049483) (lf 878297595318222876) (lf 95118293049483) (lf 95118293049483)) (node (lf 4362461201) (lf 1144052852273938448) (lf 4362461201) (lf 4362461201)) (node (lf 1071978771065159822) (lf 9372081006510169096264) (lf 1071978771065159822) (lf 1071978771065159822)) (node (lf 7986896951) (lf 8560226076996030562318) (lf 7986896951) (lf 7986896951))) (node (node (lf 118208171532435) (lf 11543273516) (lf 118208171532435) (lf 118208171532435)) (node (lf 135802505322663) (lf 7527082316872943042590) (lf 135802505322663) (lf 135802505322663)) (node (lf 5973401673) (lf 1130511268542185492) (lf 5973401673) (lf 5973401673)) (node (lf 9408965512754617893054) (lf 7674674288259443916838) (lf 9408965512754617893054) (lf 9408965512754617893054))) (node (node (lf 417827) (lf 1135014321366990912) (lf 417827) (lf 417827)) (node (lf 4362592287) (lf 6715398563727063498796) (lf 4362592287) (lf 4362592287)) (node (lf 942181) (lf 140750642700356) (lf 942181) (lf 942181)) (node (lf 3506485) (lf 1153056758496673872) (lf 3506485) (lf 3506485)))) (node (node (node (lf 1543577607) (lf 3375485) (lf 1543577607) (lf 1543577607)) (node (lf 3154468875) (lf 819749693805658128) (lf 3154468875) (lf 3154468875)) (node (lf 119311039013001) (lf 9298077846437966217268) (lf 119311039013001) (lf 119311039013001)) (node (lf 68726792233005) (lf 8560172030501967134728) (lf 68726792233005) (lf 68726792233005))) (node (node (lf 81604190059559036492267526) (lf 783715955963707422) (lf 81604190059559036492267526) (lf 81604190059559036492267526)) (node (lf 8929043885775664726162) (lf 6641611578635998052380) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 16309215443) (lf 1130484879457419272) (lf 16309215443) (lf 16309215443)) (node (lf 1144050111280365750) (lf 1153040261795479572) (lf 1144050111280365750) (lf 1144050111280365750))) (node (node (lf 5972877321) (lf 1135002771931029550) (lf 5972877321) (lf 5972877321)) (node (lf 466999) (lf 963857188119035934) (lf 466999) (lf 466999)) (node (lf 1827037) (lf 1130534358420930582) (lf 1827037) (lf 1827037)) (node (lf 3449251) (lf 8560226100085774745656) (lf 3449251) (lf 3449251))) (node (node (lf 99517413499013) (lf 112156629106755) (lf 99517413499013) (lf 99517413499013)) (node (lf 17114325167) (lf 819749696624312364) (lf 17114325167) (lf 17114325167)) (node (lf 1925283) (lf 1130538760359821392) (lf 1925283) (lf 1925283)) (lf 3195205))) (node (node (node (lf 1122313) (lf 86865915133968) (lf 1122313) (lf 1122313)) (node (lf 130303739076749) (lf 1144009971319816208) (lf 130303739076749) (lf 130303739076749)) (node (lf 59928820162629) (lf 7896125297933001785398) (lf 59928820162629) (lf 59928820162629)) (node (lf 13503584176538450182190) (lf 1152999579327774732) (lf 13503584176538450182190) (lf 13503584176538450182190))) (node (node (lf 1140957193) (lf 10603749406) (lf 1140957193) (lf 1140957193)) (node (lf 134702322573461) (lf 9297978754052024352796) (lf 134702322573461) (lf 134702322573461)) (node (lf 16443482261) (lf 1130537656016338952) (lf 16443482261) (lf 16443482261)) (node (lf 1693418338862694456) (lf 7674728322658879438870) (lf 1693418338862694456) (lf 1693418338862694456))) (node (node (lf 1269907) (lf 13087703092) (lf 1269907) (lf 1269907)) (node (lf 499763) (lf 783718700582027304) (lf 499763) (lf 499763)) (node (lf 8389402717) (lf 137999849930790) (lf 8389402717) (lf 8389402717)) (node (lf 3277079) (lf 972885277557702724) (lf 3277079) (lf 3277079))) (node (node (lf 127005875314855) (lf 1144031966183538774) (lf 127005875314855) (lf 127005875314855)) (node (lf 1728707) (lf 138550008840236) (lf 1728707) (lf 1728707)) (node (lf 16443580645) (lf 1108015261108060268) (lf 16443580645) (lf 16443580645)) (lf 3178833)))) (node (node (node (node (lf 1335435) (lf 3539297) (lf 1335435) (lf 1335435)) (node (lf 57727112241161) (lf 711654505045000208) (lf 57727112241161) (lf 57727112241161)) (node (lf 1646665) (lf 109962840309806) (lf 1646665) (lf 1646665)) (node (lf 16577798375) (lf 1152999579059339272) (lf 16577798375) (lf 16577798375))) (node (node (lf 13624254603) (lf 1335312) (lf 13624254603) (lf 13624254603)) (node (lf 131404458745999) (lf 963880277192015888) (lf 131404458745999) (lf 131404458745999)) (node (lf 8707854107422429315212) (lf 9371909865326282195008) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 8389566517) (lf 6789077437138304417806) (lf 8389566517) (lf 8389566517))) (node (node (lf 12147990677) (lf 1144021519011135528) (lf 12147990677) (lf 12147990677)) (node (lf 101717107957927) (lf 7527028273677414498334) (lf 101717107957927) (lf 101717107957927)) (node (lf 135804116164759) (lf 1130522263255973902) (lf 135804116164759) (lf 135804116164759)) (node (lf 1139548161054703836) (lf 7674728330355460833316) (lf 1139548161054703836) (lf 1139548161054703836))) (node (node (lf 12819095695) (lf 900825483422752832) (lf 12819095695) (lf 12819095695)) (node (lf 4362575917) (lf 918826689403387944) (lf 4362575917) (lf 4362575917)) (node (lf 14967038111) (lf 140754334187576) (lf 14967038111) (lf 14967038111)) (node (lf 3326245) (lf 1108015258624950342) (lf 3326245) (lf 3326245)))) (node (node (node (lf 9463472261) (lf 3482023) (lf 9463472261) (lf 9463472261)) (node (lf 128104447402121) (lf 10603446288) (lf 128104447402121) (lf 128104447402121)) (node (lf 48933703852041) (lf 819754094670823476) (lf 48933703852041) (lf 48933703852041)) (node (lf 128108407095464) (lf 8560036922513145774088) (lf 128108407095464) (lf 128108407095464))) (node (node (lf 112710479093893) (lf 864780749122306076) (lf 112710479093893) (lf 112710479093893)) (node (lf 4362412049) (lf 7527028272577902870556) (lf 4362412049) (lf 4362412049)) (node (lf 53331750395977) (lf 1135019264605683788) (lf 53331750395977) (lf 53331750395977)) (node (lf 69826975260759) (lf 1153052356020912142) (lf 69826975260759) (lf 69826975260759))) (node (node (lf 118209782210711) (lf 1144021519279570988) (lf 118209782210711) (lf 118209782210711)) (node (lf 9076653869361651925142) (lf 7527091324072197799966) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 794713) (lf 1130531059751780372) (lf 794713) (lf 794713)) (node (lf 141304291885248) (lf 936839987327451174) (lf 141304291885248) (lf 141304291885248))) (node (node (lf 1466531) (lf 963880282359513160) (lf 1466531) (lf 1466531)) (node (lf 8523341879) (lf 9297942734051098345516) (lf 8523341879) (lf 8523341879)) (node (lf 106994141370981130044981282) (lf 138003205521478) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 3359035) (lf 9076897081329353392216) (lf 3359035) (lf 3359035)))) (node (node (node (lf 2617368583) (lf 3473789) (lf 2617368583) (lf 2617368583)) (node (lf 11745452171) (lf 963864884028997648) (lf 11745452171) (lf 11745452171)) (node (lf 972891882211803272) (lf 12080382004) (lf 972891882211803272) (lf 972891882211803272)) (node (lf 130307900154029) (lf 1044909887320539144) (lf 130307900154029) (lf 130307900154029))) (node (node (lf 10671480971) (lf 878301993499017246) (lf 10671480971) (lf 10671480971)) (node (lf 64325255864341) (lf 95667980976156) (lf 64325255864341) (lf 64325255864341)) (node (lf 14564352149) (lf 828747552714588168) (lf 14564352149) (lf 14564352149)) (node (lf 9372058511608756486326) (lf 9076536757075279380502) (lf 9372058511608756486326) (lf 9372058511608756486326))) (node (node (lf 5973155861) (lf 819754092724666420) (lf 5973155861) (lf 5973155861)) (node (lf 466997) (lf 138549069316126) (lf 466997) (lf 466997)) (node (lf 1827027) (lf 1130494776941264932) (lf 1827027) (lf 1827027)) (node (lf 3178761) (lf 9002983986652628320312) (lf 3178761) (lf 3178761))) (node (node (lf 8412526037914533249156) (lf 1135019264605519939) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 12953575609) (lf 105564659515436) (lf 12953575609) (lf 12953575609)) (node (lf 1876069) (lf 1130534362850115672) (lf 1876069) (lf 1876069)) (lf 3162439))) (node (node (node (lf 4899086345) (lf 95668450738192) (lf 4899086345) (lf 4899086345)) (node (lf 1062944631225090188) (lf 918833285130780688) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 100344827939109294114947140) (lf 963870382258569270) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (node (lf 16040943791) (lf 7674584201973245181964) (lf 16040943791) (lf 16040943791))) (node (node (lf 10035389073414974177288) (lf 1135014319085289502) (lf 10035389073414974177288) (lf 10035389073414974177288)) (node (lf 134702322458773) (lf 109961632350236) (lf 134702322458773) (lf 134702322458773)) (node (lf 1098999269854691476) (lf 1130493675819008012) (lf 1098999269854691476) (lf 1098999269854691476)) (node (lf 1040507) (lf 9076734915458884042774) (lf 1040507) (lf 1040507))) (node (node (lf 10478164980977407000588) (lf 1144013269854871604) (lf 10478164980977407000588) (lf 10478164980977407000588)) (node (lf 516123) (lf 98967321215016) (lf 516123) (lf 516123)) (node (lf 8389369885) (lf 1130533259983028262) (lf 8389369885) (lf 8389369885)) (node (lf 3490073) (lf 8560226106682844512324) (lf 3490073) (lf 3490073))) (node (node (lf 127005875298439) (lf 1597536) (lf 127005875298439) (lf 127005875298439)) (node (lf 97926681079912863791333380) (lf 7527082325669036064814) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 15906676933) (lf 1130538762373087342) (lf 15906676933) (lf 15906676933)) (lf 3408215))))))
set_option maxRecDepth 524288 in
private def p38279 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x3b1a8a8c12f0835453e81187e0a26b215489a514d82aa3b728a5c8110f4d44be0d981eb225e07a41858f2d05064526311872d21ae145e2e98688800f146c28b8570800b106484c8826800701cc7888f210c3601bc7528003000200140038287223607a40c687a90f8e1fa420d85070a12051c894c32d1e5914860168ec700623c7c89680291ad2359c0c284e309ea1014063809f0ae214848945147851207a28a2c3eb0bde10028a1c76522831f1c3f48418a27f0584791513d8e5a3cba89dc3ed082d44e636b867d0bb914ae0788ea5219a0a4c87b849504f514a6294855f0a5544de268852687ff015c01883ff010611d40a780f101ee3b1c75291311cfd44d63eb8400a267011c898c185219944be1899110a25b00bc0158e7ea257185c286841aa2530674875512790221d8a1a1c06b011d0d061a0838b0685449601f90e0a24717dc31d512180ba025c00451118366444288fc7130cd211a4274849aa23b0524007808aa23706cc14381e901ae44663d2911790821dc288ac00f0016050a889c00b02894446307806303d5443e123910d88b6024a885c1d102420c22884c16f0dfe16441e287271fb2064a883c59b0a45409e1eb9026a20b112c0a5c5f90c69051e0a58017028d440e23484b2a203040c09150ff897212c405180eaa1fb1f7c7b750fb8c0e078287cc4e30ae143de04d80c4a1eb1a3435850f38d1a43c630186b0a1df0c1c1b64327864e0c8c1cd50ed879e0cea875c103028943a62e085c38b861a22582c0af160920c63e38830a1cf214c3ef84189e7f18343078f3e838f06c401a826f038d439608f8304a1c7026c07550e18136032236ec7030e021cfa36cc6d90b9a1b7286fc1bb21bb189c10450db879240b23e2c86f07121f4c3e250d9863221ac3dec84d0f79435e311872d0dad4356381839aa1a709ec140825b018d434636b86d506721492867c32d0a49433604d80c6a19705e40b980c6a193134c34c50c7837a096c01350c58e5a1a22861c05b215d430618781ea9f7f00642ee4f6f8c3610661f684189ec33dbc37786ed1ec13dbe7b786f31f7d42fe1f68067083542f6165839aa17706ec31285dca1731f443af50ab885a42aa85bc06921211e6e041879b216b21543b047ad90821eb2859c62f03d21f4441347ab90a61eaa855d0a12156020a858d0990fed42be1f68419215b020c3ef90ab90a61d7a854c441085633a2853c259054142966cc82db1a89428e34380eb096542861f681b30f421f7c0f586bd0835427e227863498d3187431b485986ae0d84634475590b21d5440a85aa9097217437b87578eae212a84ec3eb07fd10561f68414a1371e6484cc8530fbd425e0d881c68e171bf4385509580d6022a347c7050d1d424e1f585e5086a0ffa347c68f0ae1424612c80a101d5423e356871a819f16941ec87348197032c00680cea11b1604202849aa1171c0c2ce86d10e6542260b783bd0252064a843c6a90d461772842c6ff0d721c8a2a5c3ad0cae1c3a243c81b103a1f3a241c4830a96121a841c3cd0e6942062cb816f0256064483fc51320fb20043c9471d8b0e1c7283dc7010e361c7434685fd0bb941e60dc80430c0a0bec12081de8127024c0058090a0ef01ac04850758a3e15c2839c5ad0e5241c67eb8812a0df205c3bec84d0ef941b61eb8736a0d717ec11c8638a0d306ec194823d040d419e2f381c689e713842798570a0cb0ce4824506381420a4c07550618bee18da82fc2d307354176165833ca0b70664075801d0289062e0b9818aa0b3040c0a447378e061cda82bc3f303720144013505589a215c2829c5810ae1414612c82789a4734946918570a09f181c02884128fb720443ed504d8332050c00e80eaa09721543cd50498d1a1b6a3cfc10507351d4e3a9879e814b05e40525035815a02bc568478fa06a1e3a823c671054d1d763c7875d102616b2822c6010cd9410e38182090c4a189c39b50418c4e081a814c687205140fe0dd8208a07b04240a1503b8206050a814c469205140e612c90378d0e03a4153503590ce204a819c11d022e009a818c5d30d6140be074902d84b20a9a815c58109f940a626484b6a04f1c0c2d086870e691dae420876aa04b1c0438e502390aa1f5a41ac83510821f623fec8670ff940863c28814a03f3f7c40a4805903a2012400c757100140763ed88110f39406e2c3849ea0331ed442687868e631c0c39850178fae215441450158d3e0ea438650138f6a213442e486590ca219c3d8501184b20a8a807c61f0c69403612c8665039e09ea31fc4e50ae118f631e85c10c7d402e3ac8860a013029c3278ffea00f188c36b50059fae215a7fdc3a71ff5400e1a28391055540060de81bf07353ffe12c827c9ffb1c04333871e9fc71bf47f14ffb8dfa15fc34f870c9fcb0ecc7f24fe99fd20f727fcc7cb0f0b216c3c24ff7839609e23d9c85b0f653fd61fa83f70ae13fce1768fec9fe3043434d84fe9fdf0b2c7f6c25907353fae0b6857f03013fa67ef87ca9fcf1d743fe85129fcb0b1c18c4fe38afe1c32410c7990fa3214c3d0475b8eb61f423a4c749104216fa7f0c103004d3f7e42d88589fbb1f247edc8670f1d3f664368795903a1e527ebc86710c93f56053827c9fa7219443387c88eb31d643c54fd182da15e41d081808b6305bc2c983b7032516be2d885470b5d) (ReplayFast.packedGroup 6 0x478e049845b1e46057c8f0cec723bf010404451d59e2e082c11f8f1123aa116c791861b00ce0fb41ab85392312459c20d51d59e2e022c1ab835f0082475454451dd81b2445c3f1514ba29607b28edc5f723b3187c31b51d78ace158429151d594fa474e1658300a3431f5c42a80672341474601f8088a39f07a416187ab8f561e828e5c61b00ce45028e3c03f01154696310823f082f114c8d241a19e4a068420b519d8ace148a8b2c3f3009645920d0c1a11e4114ae78891412311069e27784f1233a3c7a0d0c0f101ee3a9473f81a11e4605840ae81571e2e3b1c76e8047030a0664880903b06ca069a0d0d1cb01ee39fc0788ea500fa06846b48d67238e3c5c8e48f2d0a563c440dd8621040a081c14c8293239b0c7c1cd51c99ad2359c8e451cb81ee39fc0788ea523963c8c0b0815d02ae3c5c7638edd008e06140cc910106d6069a8e5c0f71cfe03c4752807d034235a46b391c71e2e08f4788852b1e5a47268d88f1f0bde3cac2788ec7029e3b740cc851d065a051a8e3c15502b63b7476391c58332470e0c281a8a3830cb41b851bf85de0e6a8afd15f22ce43028dec469096d43060d990c0a377190432c51b9830a031a8dbc6950dad46d62fc8636a337141c36c41a180fa068479043ff89aa15c20d0c1a107fe3c428ccc3ed062644ac8c49167a2961f9a1ffc3ff0a563cb2834c30b22d24622295c1b30c2e016c0788ea523261f9c40887a7231207a418583130506413476e41a187fe3cb40dd805b1ad2359c07880f71d4a39fc04d91930fc221543eb9069005200c40168f1f1d8e0fcc8988185004e124c24481070ae2068429590e2a0d318841f691670c42466478b906923363b728c9c61708310ffe1ff8f20a2cb125420943ffa3263c441ff9164a327187c0dd919301e23a9489f81551dba0ce428e8199028d459679180f101ee3a948b28e7ea367166c2b843ffa2f6186c1f68059036603c407b83ff1d4a39fc78b91b3231207a418682831dba066487151b38f4621543eb919982b646628b2c61b00b206cc8b2828303d245a68b487a8a2cb438c0cc916487ff03dc73f80f11d4a186c02c81b31ad2359c8bd91b11e3e46cc89a81e905063dbc3ef88530ebe0ffa89ac3ed226a1e8a1ffc3ed00b2413476e8f6f029e1f847638855008e1f5c1ff51b387da0164185832d23123b743d187a110aa214c3eb875f07fe053c0238ec6a3630fcc2fc844f0096104c249848909b615c428c8544a35f0fac200514da29a3c5a8d1c613083144c602380f122623a92271c185008e031a20bcf25082e138c8d791a2a28345043d451af89c6082c2ef91ad8c4218da8cec5ef1e55460602d8418a2df016c8af516b8d220e6a8b1c5a10e6d1486389873c866f0cc419b839a89c716cc79085210c42187c788918109c51486790919d0a4246b42718f1122d6458a290cf21233a46b4791916f1e3e0fcc02d85df235e020c0ab8029225a3b7424a8521082546be2d99142a2df016c01885ef010645bc79551ad8b6646028cecf270bd63c7c2f48f2b1e424674310861f1e2213b4271519d80b63c9c2f58f1f0bd23cac2768f23231a1d943e387e922be3cb48b7c68d22dd4636041816102ae0574014912d1e2e3b74763818505fa44028b7c5b90b661d943b187c710221fa43d3841b22de141c285918d1e21105e792919d082d46ae42a88230b7d46a630b83ed225614343f386c5102221128d3c1bb040d459e791816122cd46962fc863aa33b3c84105822d1e2e46748d1c2171e2146863f08f6ea33b016c1f681bb0c4241a41038edd06563cb489587e110aa1f5c8ce919f82ae3c8a8cec3ed22f6466e0a79199a2fa3b1a8b5c5f522d5465e0d980592183186486051958c8619b28c9cf17047a427e1958206882f105c792909f1e223c842fa918f005200c4896917b1e3e3c8c27183f3092a104c0ab85211db94646283830b0291427e7928621082e17d484f916b1e2d427e89f8f250c42105c790805b07da17d48bd80830ec221543eb909ea31f186c861516b847a18da84fd09f22d5463636d83391db9052e0a58f1ea3170fac0188400a2cf459c78b517384c20e6a85ad0b50fad105e7938f251e4245cc20b8f24a31306cc30d81eaa30f18848345185a27a3ca220bd17b082e3cb430b90c2a2fb13bc8b5c4011e3d105e8b58f1100b645ec04187650f8e20f43f4917d1dba105c195918382aa3c5a8c0d17b2185105e31081bb07da08241418f2f2302184c794872d0db2141c20b518187da106c28386d90e421cb4794917f8c8219da8bec62103760ce428e82090db20a0c3908f2f0e5a3ca432086130ced45ae02d917b22d6020a8bdc031005a3b1c8bcc4ef1e3d45de01690c2a2eb066475251739e46058478b91731e2218848b351739e463c84271916502c23c5c196861b0366016c1f6815d0a723b1c20d903b0fce06644088ea50f4e45c614381e8a2df0fb40d9861b03d6106c18585070db5138e790861b03663c8c02d8f2d22be1f9c3ef881110a61e9c3af81eb01060c2c189815d00623b747638f1f020640ec0a4819d09c6148a8b6c7e7229607a28b5c76522d31f1c3f48f6ea2cf41a48b2c1571db9458e791916182c23c5a8afc3ed0c2e142420d50ef87a243ba8aec4d10a59456e79686e109da3caa8acc4ef1d8d455e28e8544a2ab4124795515382ba)) (q (ReplayFast.packedGroup 6 0x20c43b244df8d0e41b225cc4df0ae1105e33c85bf10722154411414b8b0213fa06bc59120e5000e06b80531e420fb4792814b1c6201ac03680691dba3c4475281b30c36000c30e861f1e523cb4148850d062612e2001c0031e4a052c7188771048e3c8420b8f1f0846443c79147719e42035c0a58e3100da3c4430d806b1dba014c1f68f251e2e08540d087a90f8e1fa43b8861f22991dc606b814b1c6201b4788806b1dba3c5c790861b00a60fb410a81a10f521f1c3f4914d01ae014c790814b1c6201ac76e806d1e2208540d087a90f8e20f43f480691d4a0a1c30d8f250ee217d479391351e5244f42e283ed22b21b5289ac6410cf11dc6001841f0c6a3c920a5c0d700a6002c00d8f210006107c7928d691ace10c42138f231e3e17e427784131d8e16040a586090c4218747888f290366085c144814f03d23b743d2806f10823a943b880f101b2025c73f84892269052e0a58f208ac3107c31a44b9a2d207b225ac4690ae1128625a85610971035e7908003083e3c9425080d71e4610c42118e311e3e091c8bac045011d45c606c876d90a61db206bcf25221e035a8afc26d0bd611f48dd40d79c623c9400184271e3e13bc76391750c423c4410b814f1dba182402d81b30c3a3ca414481e90f4a21043b885f9083e45c40258e7f01ee457c0c681991d4a025c06b515f8006107c71884271e3e3c942fc91750c423c4430e8f2909de3b1c10b814f1dba45c4007860900b606cc14481e90f521f1c3f4915ea2eb38c40a5cf250006107c213814aa2e30fcc6b48d670826160423491348f571eac1605135800e1512250cf21094244d28b4c7a90f8e1fa420e5151883e022a89ac003083e3c8c2118f1f086244d4718514b8366473a250c4a11e4144fe020808e812b025406c44a19e4a12842fb8f2b22a23c5c001841f22ae1b9479647d783320512250c4a10fae38c47888f17042a186c03381b30006107c8b48ea5050e07a43d288410ee2452c06c8097227d45a625087d71c6245447888f17042a019c001841f1e4a403c79690c10f521f1c3f4808b001e066430d806722bf0fb40a291598a0e10728a8c7d71c623c5c001841f22be3b728a6cf2d0a1a10728a5c0ef227f471c73f5135808a022a87ec5a11fe91f5e00184271e3e069c78b44a18fae128479147d780063c9421884231c62469478f44a19e2e3c9487e87d71e5a12842fb86e51e5543f676e8f251e2e000c20f91831c6208fc8b444a19e4a188478b8003083e128431d47bf90ce1efc1c447d79e4a18840dd80030672081c250c23f1c62109c78f81a782b64562048c5810941000e0488f251e42069c001806d1e2201a4752828700a601ac76e861b0366091c1f6800b002a443c791850b08361f843f3885510221f5c3d381ed06160c4c1b78f2d0c3e105c78f81531d8e0bf479591450bde00dc1fd8e7f08ea46e23d0c30b06e21d461f28f2e80073c940488f2121fa3c4430d8e31034e1d440378ea500a6085c07887630f42214c3af808322f6000c79147638366085c8b84751a1fa3c440298edd1e4238c43b1807d23323cb40ab8f2322f6053c76380750c36069c1f680f71cfe47242778f1f0ea21f5489a885323121f7c8a847639c623b740ab8f2322f643f47908f1100a6085c041861b07da1d943b187c710221fa43d3841b025e4622890c68d0da943f671880731dba467c0398edd034e08f43108f2100a600648bd814f1d8e43f41f6832b1e5a29f489550fd87da35a46b3836f06e2080c17783c907360a5479491a314fb44843f04a6d87ca409a0d3cf21034e44fa2dbc20b0125069e78b806b1dba16dc0368f1100d23a940358edd1e2e0fb4029800b002a35a46b3845b02a23b1c049820b14da466487e8f2d10a603bc3ea8e7f2362061478f80c7034e11d41fd4a6d80da3c4478b806b1dba0c340348ea515120a1c1af8a6d14fa0b2c876513f9e2e3c84718913f1e2e014c8a680731e2245ec1f6815b1d8e43f442987d50ea1448642a87d70ea141a62fa91948ea3069c8be45218b6610620d0c30d2311024629081a11c623c947908091048e022483491870ea23c42834c1a11c623c942908091048e02240208ec7221e3c8c0a98edc81233c8478b91e31e2e024476e83ed041608fc78881b300ce186c3a8808b08b64484834841b0fce20443d3918903d20c2c1439175207541a62838f1100ce040c8348148a2433c5c8908f228ea3186c03381b3001a003c01f8e7f01de3a940cc80eb02863dbc141830b22961f9a048d1e10ea202428f0c06507da082c11f8f110c360c348c487a90f8e1fa420d850b1e46116c8afd15f01154756020808aa2d3023c8afc04102a23b1a282c4f11e55140628085590a0944a6033915ea243057c763484580ce45a4860475188b616de0ac8f228a433c841f681a11c623c948ea824722423b748c38f1100ce186c3b7845b08a63c8c78f8089001e00a401f87511cfe106c3f087e70fc6215440888410fae21143b8914508023cac2db85eb1e4e148488a818d03323a9404b828701ad1486185832d1e5a1b143908f2f07ca1482890c2470ede116c791815323c11d3e3a787e28edf091c04947518a0e142489481488e9f21043b880d68e97186c03381b307da025c14391210ea21d3c3a587c7102221543f487a70ede106c0f6813101ad47567908f1723aa) (q (ReplayFast.packedGroup 6 0x21043fd474790a61d1a2dfc8250b7d155640785548f8720242aa47c1901a15523b3c80b0aa90e263e183888e9b1f041c440998ece0262004c74d00111d1e3a380089ffb01848d14fe380d647427b7c06723113cbe218916e9e5b06e487d4f2b8e0a43220e3c5ed038d3ca60338f6e8e3b1c0438e4f258e06420a791c62120d53c860389062821705dc08546998e0a1a62131c1bd04c51cce38187328e6b1c0c39a420583760812101c1bb040507860dc81e083bf06e40ef41dd83720772100c1bb04011936383864c8e371c0438d47198e021c6216bc1bf05ad076e0dc81da834705d40d1471f8e021c7a78fc3af1fc5104e1f984129e2f01cc82044df8b42137a788c073230d3b1e1e9908a819f1c0c0674ea587e6413a3efc5871ff90b0e246841282670e441c6833c800f009c2e782048007001c3ef806b026602240018f1f1d4a001c31580450a861172099cf210266019c78887df000e08ec1618f169d4b3c8409980611d4a001c3ef806b1e46066476380889e473c8409980671e22018475280070fbe01ac0cc905b03de051a78fcf210266019c78880070fbe0b0c78b823b20ed3b7626885229d8f003c0a24d69865a41226b3c5fd223d1f962ad84b68fbf04cc76e80651e411dde21c84008b6b00ec200452b830a048c00e80c48927086485942078476024a099c0031e4204cc103841f085e10947918f1f09da3cac3708f24840f04cc79080070006124c78b82071e461b9c3768f2d1e563cbc897832d0d1a16d47884207a13e000c790860d0a563cb41038f1104324284429882722d1081e09984931e2e001c00186e11e563cbc0358d691ace06ec11d832906e20dbc100820707c20bc431291548a57427c2498f170266000c790860d000e44bc28e832d1e221b6410c90b32309124e09980031e4218341b183570a560b0e00186f30fbe3c8a099c0031e42001c6b38edd05863b1c0a881531e2e3c8c099841f084a3c7c02284ed1e561b847968f2f07ca151428c808b035a01a40d1838b21dd04ce76e82c31d8e054c791909f02a23c5c0808f21000e124c7889153225e08ec3f28f2d107614343bb8f2f07ca0dc41858133104706340d642c39e42000c161842f084a45e479142c39dba000c1618f111046124e7908f291e5d0b0e16184931e2d0b0e00186f30585124e003823b225e124a411c5e30bca208a8abc5ff22c93fbe1e78fee8f171e2c1c4881d0f8519de0818676a2a7001c8978f2d047601b40018f210c1a0fb420d912b0a0e3b741949152a13f427c001512f80da08ec7934f298006183410c90b31e52455c89747a98f8e1ea28b4c2190c5d38c6117862e8fbf1ba479686270a3a0ce43ef483d87aa06b233bc339029116d600190d71e5206cc30683ed04320a2485981e90b6a1ea43e387e9107a106c33b85071c614586234849ca2b701a404550738c4641ca859c1b3051242ca8acc04508a20d0a8abc003228318348a0515587360a4c2505153800e45360a4800f0111451e31186430bb941060dd8339208144f6002862ea26b159c296513183760cac31382029e4f06ec793440187d61794200482390463c7a3d0c3ed0f4143e6237866889eb13d487c41eb836607aa84fc5e3213d44b60d991a3052245b286ec60d2285427e79585e509da3c7a839c72d0da939fe07680829c631c8436c4a7d80e606ec19c90dc8fbf000c37791548ea3183420c40079c62001c3a885071e42000c221823107da183402d841b0fbe214c0b0815702ba1d7c78b8edd1d8e040c3768f2b05fa463407b8e7f008e21560c28122904713e479547af81c2009a3a8c0031c62001c297862b08ca1d443d7824d000608c42218539172d1ebe8a981571dba01cc19490588f43142c20d47519c62458400345058366451a249cf2d00061b847958f2f05fa0f941b942c39e46000c377850484131794305862e800f001c79141a781ee020a003ce311e42016c00184330c1a0fb442a8231000e3c440d38f170412141c20d87e710221e9c3d091888413069c78b800310aa18ac53e8edd0a8a1184104915a8533183400242098ea24702003cf211c62016c00184330c1a0fb442a82310c5606ec0d38f170412141c20d87e70fbe204442987af0ebe208c76e80730652001c14c83710402118476383db0506124c16148239e4238c402d8209029e208c7634f278c4e427a104c1a71e2e3c847188a7d04123b7253ece31000618ac0a78ec714fa15120d3cf21000638c42198855046218ac5cc81a708c12a26322857090ab000c315825110aa3b741268e311e42001c2a1820980b6000c219832900e606ec6b48d670292051c08181091d8e0a643b2819b0f8e1fa48d18f290c4a0824418c2950735146e13a839a800f016c00184330c1a0fb4194807303762a24283841b0fbe214c3af82991d8e040c28d805b1ad2359c27580071fea20c4014912d013e009a14cc05b000610cc1948073046235a46b3802d010603c47528199209a40f4831829907352a260a381991d4a03c454f8a890d7a3c968ab8f2c90ab38c40a78ec700ae000c315885514fb13bc2304493809e0fcc0dd8d691ace03c407b8ea51cfe01c404d9131004e124c2448107236521562a2882390aa000c790860d07da10cc4114855806245e2418c0030c1a0fb421985451047141c53e841a8ee31d94418862e8cf3) (ReplayFast.packedGroup 6 0x46343174537a04614da3bbc0951f7a010c3bb8fc10de63da412091a48eef010c04a82452349142e105850b1e66010c8d2450b844a08341108fc11e96049e7888f6881b7089421c8866812b3e7c78487771d7a049c74c803f1f7a14a404a80db1e9601b48a9808d154e3f0206dc50b00ba00fc143861b01b63f0454f87e90f5216dc8bc4a9f8a16106c54f84230b6b3ebc7c785f90585036e30d842f0432413420d40959e12142c75e805d083e02547e0860d08361fa43d480db1e9608648bc40db883e3c242858ebd00ba02547e0860d08361f84811806d01b63ebc2268f8f0b6a3b648ef8aa7847647d206dcf090a163af407a8aae812b107c784850b1d7a017422c8faf01ea44ec3f187e90942445c3d4861d01b63d2c11f806d094208148ef82830129036e02e82870c36036a3bbc1271d3200fc03480891e123ef455387771e9608ec11f91fc8eef107c7cf87771e66082c30d91fb2312091c4138fc1240f179c317520389563eba553c1271d3201a48e34a9f8a1610a420d4a4f8c3a18d23bbc24123f5049e7848fbd024e3af43bb8a4e952b010c0454a4f80d2483251ec0430501219e2f99097203a46ba3bbcf9f1f7a3c240938ebd00d2219c3bb850b0a52293c54a8a3d1f812a56053845308b23e3c7d7809108f22a9a51ec22f044a3da49018f328eef107c07d8faf240e11647cf8f8f1f82019428580370c1a447c3bb48679f7a082c20f8f09152a3d2c0ac8f690482091c7998fc1006a09a42f3860f10221d3e8258537905218ba093cf091f7a025c0778537083e049c0c68a3d0e9e477c10588671e962a5611d91fa90cf219c538c61b1f3d1d3e02e806d1f3e3d2c285861b050e1d3c20d4a3da4163c223a5c6210bf6469c10281df1fde0772093c537083e03bc7848fbd1f3e14a42858159147a3da40a981271db229c43a58f4b00da08ec8ef4a71808200d401b8f331f1e090417c8a398c0e077a29bc0ef01a2029c7de85370a523c242a08a9f025628e229bcfbd0a5214dc29c8a9e8a6f14dc8f14a5f848e3da229bc38d07aa0f2c13e853714be2a541578a70a41b022c020920b82a63b62904c4570125481e022844d0119481630381dca40741e4900c6ed1f9547fe2778f8ea3fb47d47e051fb82b23da28d0d1a1235d47e60218088a3ef00f42f3862f1052408c825909d212e11d41329124a3eb1bcc7b451f3807a46ba8f8c61b00ce47be144906aa3db0a748e7c625207d410614e9040a25b009c09a80eaa193432484144b989d612e23d0c0650f41419631390648c7f0fd431f4899865e0e6a04ac061227622643f19063222e025489647f984ea191c8e747f78b561d9c40a4521898e1fe43fb9023213214828eec0611ffa0a2c8ee51eb8c4e08128f4c2610bb912de2af8567096d479e1ed8822a3cb11a423891b88c7f13dc31f50b1a16210622b7c5650ade12ca8f1c5a30345478632591cf813a098a3ecd08308f21f628e4c2150341470630e85f50c6d424e23b90928fb31f6426351bb88d212628d8c3d30735036e06d812903d946a60bd81a8a34b01ac04451a38f0a3f428cfc17b035d46663e18782a32b0f940d74005800a427a164c2c9235546364139189a1323ca2858d0b1098d461e08c810aa10700dc84151858d1a41ca8c1c3c707cd2cf6097812b1679405e80b83faa2fb07ac8b3841aa2f7168c1e881a2a2f30a1c0f45175847e024a004c00901b145be1658302a09f0a1c827516d8c3e18ea8b4c12b0839459601d9144a2ab0b340855153847e453e036808ca273187c890512d837618948d3802722570b440855043a0863c6410c8f0e8013445c004511fa29e106a88ec4fd0ace126a88dc46909351f663fd87d8a23317fc8b050fb8b4a068a877c46d0149400e1e790028a43148484e50d18b46440a864d017213d42ce84f85e5007620a4855d023235d428602f82870c1e07a284fc5e50c5d423e794908ba2ce3dba842c287012e186c827508388f2424a83bc06120b541ae8268f28a0cf17fc20950638abe159c259505b9e52186c143904ca09f036488c81e8a09b1fa43d481e8a08708bc10a8f12a083189410250158aae156c25946198c3242aa3a5c0ef0e953f9631191389c63189c868486780be446a42dc06f223914ae023852a8927183c24948538bc238c2426c6132259210e2279174908301948d4483f80de413241dc06f20b520960dd904285870fcc161467780e619da3b1c0590ec52076033919890370fb489541a180ce0682408c1b120cd152e37e854a901f1c04847480d8b2a42120c0c16d0301063e0b7818e832b05bc0ca47118dfa1c420e2c1b1038907260d881c8830705b40c1417d82da05f20bfc16d02fd0fee1f583fa87fb0fac1fe440387d6100a405c3491fc9065e0b78196832705bc0c9419182de06420f6c1b303d9106e1f6841a83d306cc0f441e78366079a392c6ff0e491cae37f872a8e4f1bfc39347238dfe1c8a3e9c6fd20291c3637e870c883b0fb420e470f8dfa1c3a394c6ff0e5116d621c85b481331f4c04c47978fa61e5a3c6c7d30f191e063e987808f8320743e047c7903a206a3bfc81d0efd1d963e387648fcf20443f347f5907e1fd23f7c83f0fdd1dce41f87728fdb21343f647b5909a1ed23b3c85b0ecd1d3642d874c8fe7216c3f947c390ce1f0a3dcc8670f71202641d88428ff7)))) (q (q (ReplayFast.packedGroup 6 0x425c16c82650a563b640a79211024e3c227fec5f908960b0a5b4c0d9006a39bc7cf8b690b6a10c42138fbd1f1e13bc76c80351cde053c78481990352139c0c54b699f923e7c2908b6923e23d2a5b4cb691f1e3f247cf8613006a39bc06c85211bf237dc0388ffd1e6600bc8614ffd80a21d2a161c04b05852da67e48f9f0c2600d473785210edb00c48614769806a39bc21f843723fe3ef23a5c2390e95141630a850481b33f2401a8e6f1d7a015414580f10ed242643b680d9012e3ff474c476996d23da490f80351cde03c402a85211f921d7c3b4808324463a6404b92031db2053c7cf8f090c263c448278f4aa407488c74c841f006a39bc9129202a44f109c7cf5225a43e17e4027921d08263ccc23a82690169488e2da8f9ea4430994295521f806a39bc014802f005a3ccc76c921d848617ec82dc2f903bd2da601a8e6f20b600c40168f8f1db213bc5b4505ba0b63a6401a8e6f01e23f2402a852124321d7c84c8ffd9f3e16d47fe51a185ba468290dc5f70c69416e01a8e6f01e23f2414580550a4200ac04b905b243300d4737808302c2056c7de8ed909de480e7cf84271f1d47f62f9909ca34317c40e440f98c2600ac07c90c2a2eb11ac326517185960cfa2dac0351cde16d4213804b1f1d454e0ad8ed8a17317e47c745b7810642e40f445218b6e14828a8c5fb0c7516de2db8fc1006a39bc10b822d04463d2c7b48f331e220134886c0951e11421622a863ca0b745c43af4b6982c23ef23ecc20b006a39bc6fc8df70bf6077c52d8f090fb229c6039874a94b700d47378155029e3da417c8ed88b6f00d41188e6e8a4300d4737852104463cca2dac0351cde107c21684270b69148601a8e6f0b6e3da429087d9842e3d2a2dbc035045a39ba290c20b006a39bc1188fc10bf63c440ef8f0905f202560a78ed8806b02542db80350a42082c22d8fc104323d2c03691d08b6f16dc290cf9f006a00fc04a8a5b1ed21484306861b1f823d2c22d8247229d148604a8a5b1ed214848878fc08a4300d401f809514b63da48fe8521002a01b40348f4b1d7a42843d187d12096209c42d8faf08ae024c1208f330fb210947c7848d019213bc1328ed9007220423ecc09523fa14840368f4b00d23af485087d1104e216c7d784570f4e1f9c02992170835148601a803f011647f404a841f08ae11447d78f8f10b6468490a8826806b14841058a5b1ed208ec7a587d91e12018c1238fc10c1e09047998e99006a09a440887990fa245e475e81e905123f24825882923fa3e7c901885b885618ba290c0950a4248247d745219d320254290885b14e2023c20f845108b63e7c7c78fc10c1a4322538c5211d3201140218f8f1e660a041348a7090b703ec029806d00d23e7c7a590851d79148604a8521008a1144047806d1e96086431e8fc08a433a6407d87d91e123e3c01b84790126107c7cf80650a411f6674c809510b645647c78b69083e115c22d8faf1f8203ec3ec4b699d32216c0494a71897a11e40488b6890b7296c7b4820b0482091c11d8f331f823d2c2f3860f24261e6482587d11052428475e885b1f5e18bc2158f9e90b7025422b885b1f3d296e04a905b08b645d47d78a711d3203ec886824522a23ccc1408f0904d2425452d8f9f008a10847c75151824a45d47d78a711d3203ec82d8347048a08fc79982811e960d04134830d14ad29c604a905b08b600fc84a8f0914e23e3c277921a94e3416c01f910d048a3ccc01e85f3012a116c8a98f4b22a229c490587a32096425c90881c904ca3b6416c852aa2a3416c6fc8df70442085479991511e95443604a910d20b545d68ba8f4b042a025482d845b14e2486475e805f22f21e9c3f385450a0e10747cf521b82a23b6290cd1751e96085404a905b08b629c42558f9f1f92019c14481e90f4e1f9c20e92178a0e15128bac09520b6116c8ba505b812a3f043778fcb09da3e3c7cf842520b63d2c0368fc1012a485c7d784570dde3f2c2768f8f045e29c48ea90b31db114de29b909ca0b73f0404a92171f5e1bbc7e584ed1f1e47f41178f9f084a019c2498fc90956416c75e51b380be46ca90bc0950dde3f2c2768f8f045e29c421a909f104e3e7c8d09215a3123d2a8d0c43521923a6401f909f104e426403691a1083129c65388fc10c1a3e7a538c09508b629c48ba8f4aa42700d41349096a42300ec16d81c8a41f116c02182450685216e033806b011600a4021803f1e663a6413490970f321f4484c8f6f0616216c906c5070839482e031830d03d547f604a85e523ef178c7c784ed1f9546ce04b80ef209d46860308ebd23ee022411b8f32a32313c476c518d8c0a077a8a8c245008601b43a5504d8bf60772553c5ef0076468252fc4d123651dde3ee87530391142e123808e812b3ef404a8f9f0a161ddc7998a5f0052011401f8f8f1d32108c134886694bf025403591511f7a02547cf8777154e3f04799806b14be17cc8264a5f954e3f04799850b00d646348c88f8f020600f476c91af0fba1d4c0e482db14be02228fdc0670c3614128fad1890f314646285806b23ea1e8c3f08089047e3d2c033861b1ede464420d51f580d6408c8f9904da09a3e3a8c6c06b209b114c0454aa79e66413455391f4a22f13e47e5504d8052011401f8f8f01b73a6413480da954f179c217860d0a16469411d8f4b153f) (q (ReplayFast.packedGroup 6 0x3ebc07e87631e66001402a80951e96186c31c80351cde00bc02c8521215d1f6631c852117311da63b48639806a39bc7cf84331f82001430e86388ec7001401a8e6f0ec6107c7cf84331f8218748a847639f3e1d8c7e085fb18d200120a6c19902991ec6283830b22f91da60028055012a48523b1c0351cde1d8c7b4815b1db242c45b44763800a015404a8f4b0c3600d473780590a421d8c52d8f090ed23dbc0f4830b050620fa3b4c00500aa02548e58f4a8ec70dcc1f28fcc82af0014255805481b3181c22482c2812b01c48204055806a39bc04a8f4b01b201541088157009a3cca093c7b105cd01563b180351cde3af402a81271f1e00c43b480830ebe1f4404a8f4b22f21d8c01a8e6f1d7a01540938f8f00621da40418761204616cc8d747699d7a00d40788e6e8ec7049c7c78035244e39ba093c0d9009e055c09384ef1f79055e06c80951e9600d473782110436087c7998f69243a3f02093c7631d32036475e80351cde055c7e08ffd1f5e03cc3b4812682af00d47378ebd088603c4093c7d90ec63a6406c804f006a39bc75e80550106055c0b0802f1e123da40938f328fb320c43ec8fc090631d7c84c87631d32036404a8f4b1ffa3ebc3b48f291f3d1f6606c86ed222d1d8e06c87631f8213e47e587d90dda3ef23ecc4ef01b11d8e75e80351cde03b401580d9009e02547a584ef1f7a3e7c30d8431218608443ec8f3281b300d47378ed901b247fa06dc04903b9036676c80d91f8202547a580351cde087c0168ebd00aa03c485087a7224e44f404140d9806a39bc01680951e963af402a80050c3a036479982111f3e186c07891790f4e449c041842d084e3ebc8828f8e81b3090c2fd80050c3a00d4737802d012a3d2c75e8055042e03c47cf861b0ec618ec3d3841f224e020a04ac0351cde036c7e080d91ed23c44784809501b63f0406c8f691e2200d4737910d1e66088c4188e7f1f1d4436026921c9cff3c2401a8e6f09de055c7de483181b63f0406c8f69047a487c01a8e6f1d7a03c402a88310f3a449c041841f0c7920c600280db1f8203647b488311f9617c490f80351cde3af4078805524263a6491191ee81b300d4737822d01b23ccc0178ebd00aa03c490c8761209646847e5816102b646447de4a718be647ca06cc0351cde036c7e08df91bee08e406c8a71009a454a06cc03501b239ba418c5f7047a31a23b6c39b0d231a4416b40db8eda00d473780050c4a036c76c88310e9e47fa418c0351cde036c886474f80e60ca48d340db8eda00143128df91bee036c0398205234e0a6c14a889881b746e43b680351cde3af407880551e12036c3a78831005200bc0188f3314723e3a418c0351cde3af402a80f123723c2406d874f0462020c3b0904b10623ccc8fb881124423a62418d1b9006a39bc75e8055046203c4041876120461db478480db0e9e3f2c2f1804d03be181c8d78f8e8e9f3f2c2f180351cde08c416c8e7f0ec2412c41881c90e9d20c601a88311cdd39fe01a8e6f010620c6017874f94b63cca06dcf09006a39bc06d82fd0e9d036e75e876d21623ccc73f883101b539fe01a8e6f0462011c0278e991f1e47dc21e879d224e39fa06dc0351cde00bc09184f909e206147c780db1f7942c6026860505fe077a418c76d000a18946fc8df7002e0414102829b10611db67cf80351cde08c475e80f1086618348588fbd0eda45dc7c7476d8c1a00d4737843304623af4078876ca16300d473784330c1a3af402a80f1228642c28bbc0351cde13bc8bb8ed8a163082c01a8e6f010600bc0b090b11e6547de2f39212a3df020c8558760a173098c1cd4fc98c96098a3a7c1551ed118e601a8e6f083e109c85c863881b3055478440059f92148406c8fc1000a3a648f791f71e66179c305874f242539fe01580551cfd47fe0ad8f68a3ef480c7de91f723fd480e8ff875f0fa23f2429080351cde480c7a580590a09480e8ff9127105e47bc7e480d91f82182c290909f0c5e3e3c2ef85e30de601447e58f6905f608d40ef51ff806a39bc8ff920180b63e7a8ffd1ef006a39bc0028e99005614840d351f7a24e20bc8f78fc901b23f0430585210c5e427c8fb47718ee2020a8f7c0d91f8246e601a913d1cdd001606c8fc1006a39bc002913d88663e7a873c777235d42c611a8f68800b00147cf504f806a03f4737474b84e20e6a093c18502060be40914005806a39bc02d8fc901b23f043058521024e012c0028f8e824f00d47378fc901b23f043058521024e3af43a580f121852da63778fca8e97128406c8fc1006a39bc0178031005a3ccc7c78ed90c0e0b0c22485b589f248047de4127813600d4737805b1f9203647e0860b024e00c40168f8f1db246e423a848d1f5e03f48584127813600d47378df91bee049c7c7874b1f5e12342da91b91f7a057476c474b806a39bc7e480d91f82182c29080fd218516d627384db094a12a42b8452b8c1644f2093c0d91f82179401a8e6f00b63f2430585212279036601a8e6f16d203f47d780f71d323ff47c780311f3e16d429080d900923ccc2f991af00923ccc2da87d50fba46243a981271e95036601a8e6f16d203f47d780f71d3203647cf85b51f92184c02d85210a5647bc7a5452b806a39bc7fe8f8f1f3e16d402d8df91bee01c43a58f33024e439c3cc41278be600d473780310392) (ReplayFast.packedGroup 6 0x1d1481352d38aba062a968c58f0af216aa967c13f22f541fe83f8192a59b165c0958192a59716ac964d0710e4d041e1e78106a58f16941ec8732a58b0e440e5827a9dc70a8c153809b1dc54b0e7128302a58315fc0c152bf8252063a95ec18325771e34431870ea57301c486f52b78cce1c7295ac75d03294ace0568182a5630c0408a90c6a55f072c12850fb87b243ea88fc04904ee078282cc5fd24fd0c7630680310bca14e488f91ae86370c741be831a820b0414348484380da08fc4214ea78b0211a452f4e1d80d641623d0c7a122ce482a70ace150462085c7534e159c2a086470e52ad8e261cea955c2e1039114ae033852aa15700f485552a98992440a953c48b0cd140762f9901ca0d7019c835501d807a4072426c06710994a9601e85f3212d3efe00d8fbea547132433452a183e20a8280ed09d203a425a93dc44b24f541ae30d906aa53f19a4060866aa42317cc908529d822205f294dc82110214a66307862ea52f179484e529589163a926c8c2311b21370602492949b5337042138da8a52b180413b81dca52701a42594179872e05cc0bc80c70196012413d5291807e0232939c17302ea49ca947c59903294a362f0821f0c5d4a2e2bf83af0e1d419e2cc90671fb2422207cc42d01f11eae14487ab0a09338e6718ceea3b317ec8ec52758bfe01142269274a31f085c8c74e998b323a626c8c22d1b214a265398a99250f0abc5305031a06219aa928c45509f542b641081e89e5f01349284da180b642b47974ce79b42338e671842519cd4a160598a529b4310f42198da08927019c24951dd812e03bc8ee51f7844a47da941c04f22014a0602d841aa4ff190c85d527d87e6118a93dc5ff24e949e60eb8278a4ef17fc22492758916104a939c3e5035549c629784fca4df113c31d5267a4ce1e72936c045008213f205ac09701de02d2935c17302ea06a23b8c05b0bc208c4219860d0ee142d685a8082906f20dc3ed909ca47b164c91e5269851603bc16052678fb6100a932c3b707b9498e1358938a4c304ac0c8480f8b06203a92fc0b3030549761fb8524a4b717fc2fe84faa4b31c1c3248570a4af15e473f5255826e04f4013525389a2150c27e525185fe489a927c3f307ea1262926c6a50d561772925c591100a41c42d552498b1e164464f52478af248da402c3bf100949162bc9237204216aa921c579246e40842d652418f1e16ba91fc0bf031548f60ca923b8f1e16aa91ccfd71fb60f1490a81950ce2034425d51358b3644d425d510989a2166c2a191070a4a1acc0929108a46f0eac0558182a46b0f2c1ec8742a46711a424f52319efe398c2138f94a45f10dc21a8e6ca45b3e1c72c84411f1948ae0f782a4a453162c81252278c0a078276cc59b09750aa634382a585520e34152454b8aea3b642a5522583de0d02911c1ef244304cc15142038c4e080a90fc5770fa5487626c810aa43301c41005215878a166439452038b3a3c92900c47101493c260868f088a2f173428b47c58dfe1aec16387c50e4d47fe0f881f906dd47be34a85b4a3db212c78f41978e563f640cb51cb81a2411a8dcc5a11e49464630286010e3d20162c88804a2fb15ec2a542e58706099c172517783e2009a8a9c1f921d93ef62ca8fbca2a30ee439351458f36144a427c7c7109d450e0e582cd060144f60e58248a22f0b2c18251058d6604941a050af83ea0cea833c59910bd418627f8567093939be1d48e6f0e19413e1de859702621af40cb831920831ef43c9501384061a0425050058c4a080a7f0cfd70e513f361688fcb89aa042a7e0c75b10a13ef635c87269f5f09e430081de9f3f0ebc2bf864f0e1d3e3e0e58f4b1ed31c4c13d4f4b83960c0a799c4d10a493c2634d83049dc701c40134ed990c21f1c2d34ebd8a6616ba74cc3c50e4e3f640ca4e7f82220602737d01305cd38e64348e299fbe1f4a712c39104f537e6802870c89bb13742b84df78d861c9a5b4c12f0631217e1df88058d761c9a3c4c4810fea1e223cdc80510d91d8642f87f5090918e63c2877a8b6709e4290c25d0cd113d60279066831317f435885d30cd1055e09286b3067d041e0f782a080af015c083806700ca3892083c0571c72018c714405780ae016402d8ee280ab17cc909403580de3f82002c055000a00d47378df91bee12bc2568107006200b47c784f51db1041e083800500aa3e7c01a8e6f09563ebc216879b0a422da2083c00500aa3e7c01a8e6f09563ebc21684ad095e1e6c0ab86390a4237e46fb87610ebe408c82590991e5210647a585b3037601c411c823d1e663da4909802f2342425c0e48e991f96099416d809b1db2011c27c8f8f213a11d406681891fea15c4083802696d303f40414a5b80de040c82b48318c3607a23cdc035240239ba0abc0351cde48040ab8f9e8b6b041416b4157806a39bc0ab80311f1e00b476c8fc109de16d20abc0351cde3f04219860d2286055a3b4c07123d9055e29080351cde020c07e81571f5d1d8e01780f70f3647da31ccf9f14b61d8c7e08831000a015404a8f4b0c3618e429087690fb3209c3174763800a1f6431c80351cde1d8c799802f0c3a112c7c787690faa45148308fca94b73e7c0028055012a3d2c30d8639006a39bc3b18f33005e01642908faf209e42ba418c7d9006a39bc3b18f330be6179c7c78fc10896))) (q (ReplayFast.packedGroup 6 0x1772a0dc3c31f7950663dc8782a82f119c242541586a63cf29eac06b27aa0222a09cf3d1c82089c78a54118eb24b02a07c33f0c4e081403891e2a7ab075c9ea540d84024864a05c07323c550260eb811b06014fce05e93f2a80f188c28b86d6a80b00fc13c5279a4f20222a01c0e905411cae359872aa80301bc8484fd984b20a8480880d10ce23f6494753ff83b24b0a8a6c06b22994ff60078148a7f73fbc9fcc7030e7549e68e89278a7ef0b2c180811f03514fd63829368a7e7061405b936b0601470e18091c31fed4fc600a80c6a7df19c4392c7bd10d61c929f6c73b07cd4dfe128824b25f701b486f51cf80da473a857c0e921b53f667ec921498f304ec857485f87b6334442f8259074606bc9bf83b925f60d1c1ee87c90f963f5c7ef931b03960d9c13d93ed0c9e31e29d7d25525b54bee9bf83b9074606bc98d92fb023e4eba97bc58925ed4fb69b280c305f209e29f5d11523494fa61ea8fec98f31c3c2a3857b0e4e1aec63c53e7817a09e29f0c13f067d30be094831890bf217c15b8c2e90bf4dfc1dc83a310be4bee431875b2601217e9bf83b926720e8c0d793e106c20f743e48fd7056e303c42f8547023e4bea9f2cff727c70e4418053e186ce072c165939ca5f71c3c386864f0d364bea98fc585263d4f7e03491e2a7bb1664844447b8af611ec38753db80e644d29ecd0630a494f5e71a82131cd90d461d98350a6c33fac78f810d26c141862c09060a7ab010418053838b4a0f649c153d387220c1a9e8c3a30e194f3e3688736a79b154439352ab82e64aac1cd428f851e1c92836c68320d94f2e38f924d0c9b098432653c99fea41ea9e3c1d106014f161eb86830546189c99053878d66137a9c1d38727064c829e1c713061142b61d092b280c7018c85653c196ee03545905313a62621ba96bc38b07224b5a9dfcfd90325055e96e815703254ef62ac8567093d4eee0df936aa39748548e5928ea773130465853b7814e4af29b7c68726dd4ed61c58300a7671c1c12e839aa68f16649a353af83964eba9b2c0c326c94ec61cd830103ae431a9c4c0e527114ebe1808309258a1a6c327870aa75b01a412443838afe1c3a147c383051e0c5a9d5c3c103291ebe07387aea75305dc1668feca74f15fc1d793a103014de60719378a74b1b4419f53a3823648fa987c0d507824c3a809d21920254e868058f1ea73f2bcc9598c78a73b047c180539b880a494a9ccc5851fe94aae13892aaa72f01cc1024835906a19629cac1150236009a9c9c39105454cae2c0932aa6ff4dfc9c253918c8609ea9c7c39105e609e29c6c11f035d4e2e2c08ff4a713037c013538794fa209403890faa70b0adc61653838ed2209403981a2a70304bc0b3537fa5aa334a9bec391072e47a29bdc39106054de606e8026a6ef19dc182537586060c1402681dca6e724c449985dca6e327ec4ff85dca6df0f5c817536d823e16140c5827706111936237864ca6d70b3401353699fda400416785dca5f3160420292f909f54aee1d6857f25764bca9b3c68d09bd4d962c4818a88d70e6c2358570a6c7370418353618d360c1a98cc6cf26314d7e12f8026a6bb07c407182a4a6b7160424c53598ace12c29abc2a326a20a9a236c17305964d4a235c46b08da098a9aac3d903590aae12f82aaa6a70f5c38186cf0d9247a680091e907354d4603891a6a69f0ad45c8534d839609327e5c2cd022a3f2a9a5c11f060d4d26167839aa68f03540ca53458b8a170436d52e1a5c20c1a9a1c58503154d060398824973f2e7c9598ac0a67f3fd4863533d8112118299dc01d02914ce615f82b716ed4cde34985dca66b01a487d53338b4a06b2998c06d04014cbe12c926b1fe609e2996ccbd01862c42995c40509314ca615e8bf0a64f150c799532584f64c8e176839aa64316941ec8736a63f047c0c5531d8d06177298dc2bf17554c6636485dca5ff160497f531784ba45d298ac4c901213fa61d98fe8a6271d6c1ee53119e3e043434d8500a61f165c0ca530d8f0a4aca985c4c921194c262649160a60f030c13e52bf81aa4afa982c67d22e90d461a883dca6070f441cd530186c20f7297fc40523754bf6098859703254bee0e592c5060d4be62b38498a5ef047c061818aa5eb097c08352f38afe48da978c1d30bb94b861c8827ea5570614180528d84b209ea06bc6ff01ad4a1e2c292e0863b109418e47a18c361e82295c42b0a5549be307928c9b4310c46d042e5874a0b923b1c2250ec5216e306885aa19310d4864511988d244622f8c5f12555498615b9286a3cb165c93051798bf249ba73fc3a71cfd219e02391e48faf01bc3eb4171807a219a02fc05f22f102660b88098a5df0eac92f52dd8b324b726fbc3bf1bed4b061d792c0a3fb00f48fe483180ce20c2976c06b21d54bae28e9064a1430864850481b80ca206a7b0cf610dc21ba43738f5ea5b7168c96d511f8c02447a082c2f7020948160289204a5d3162c38d4f2d80a23cb28a3c3cd1e4a451c39952e7878a3f6c7eb859925ba064c35981250a4d4b961eb868303e6404292fc57d24bd4b8e2bc83a70a7e16ac8109256a5c3370430081df25bf04740c552dd878a1c9a784c3af0afe1e147ef81811e123c7a876c1ef21d937de2ca8df6a56715f495952db87aa03a40d152d98b2216aa88cd11909354b5e1668ee2a5ab) (q (ReplayFast.packedGroup 6 0xc2286fc2f31d6109ce1cd8273060540e638092c7019e169431193c89ed71ab438f4c17a672305a758c2770315146e090851b06d6072c75883c904b20f9c7c78ff704f60b3c33186670e260c2489984e3054e0a84010927e9d63048428d836b1d620b2c3568f4a9d63048428d836b20720f9c39c81cb0e0249ac80092b10cc6197433387131e964dec18482cf1fee011c89984e3002a00842ee91c31fe6437c6428c2d19a60d5c35d8f6b05163ac2958c1210a360dac0e586ad2585470e12582490c62022a81cc1cb06d60e2c1c683cb2385146e95883e520710bf6380858b25d248a417e82f10a36062a9a8d1a527be0222176c2ed13554ac60908701286649ac7f792b0a663049496d52b1824250cc1e483e70e72096438092b1037e0b3c9989351034a4d5414e8625234e006c03993f7034649fc2ab93bf04f54d561e483e70e024ea412c90db26ae173c9aa5351a8660f2409083e70e724cc438092b1059e06fc9d482590352162c9d893510c4a469c00d93bf04f6198c93f53bf859e076417a927f0e3d4ec60eb93e6a663096415080e926614d569bc81d704f209ec060913327854d4612c83c921b64d5c2e787aea6632d747ec8cd2a563096493cd26b073542be39c880ea073203c0904ff38c4a1a22774c5a10e6a1ccc33d93189d471a049264e278d56198c38c4d91a7661a2242fc0ad02fd0486090885f079220f2677c0b701492ebe1d792b296ef08b411882171e71217e090885f079a4d52598c3af1fd5217e42f8ca102420f7c09083cb071a0e2c6778121078e2ebc90c8201266201cc1e383cb1b220f8c59893c1164204a47514b31856a2cc47138b76975f04841e5838d071633bc09083c7175e364660782b517112ebe09083cb07c60f1c5d7812107c6505409083e307960e2c0f28b3106a601f40948ef527aa393a5d7d3c116422ebc74c81291b2220fc754830f1d653646a0f8ee899df072c8e141218242217c6504731878a16649df9214824304847f98cef06d60d946c890af02e64d4495886270c4a07f43108731276209641b5927902e601f481c52b186d60d948d3801b04b24d5c03690270cfe4ec495881d904f6470403e8e6d044a38d29a8c3e519dd42be0d48d91834a04847f98cef06d60d946c88625215d40e667d8e6d1fda08941768e349b2305d412c874f26a2469c9ab81a300364fdc95885630c864c92677cff30376048412c903919de072c7fb81f104f606a49f980c30b8e17543344cefa07204841f381a902e64fec0908ff307ce09649fa873a99bf3644677822f19bd4fd634384df0c4e4d5a9dbc18504f14ac69fa90baa07304841f390390e753fce9db92b106d60d94a058ff3024150362128e5a9fe7096415080e7035205cc12c901124f21a1c7f993b1a7622ebaa05c3e5256304841f392b120214fde005801503b209ec13c8665018d4ac6343873a9fb30f147ec4ff380fa4ac467d8ff2a7cb0b2c19d53b782420964a0153b19642419c5c4539d80fe15040b4412190be0484650533580d64cd29b0c3af26c14d3e0539410824304841b59432a57b0ad461652b19c82083471a50f9875e15fc95e4e17a7424b02388c8630e2126ae139839a934f33ec0788d2c8243217c09089ab134e43e460b81cb1c2e0b2c0fa8301035e046c9584e17824206b442f812121f2305c0e5934f1c2d43e609090f9039609240d6934fa7ca217c4d389ab035e50b4958c1cb256143e642f8121182f4d3c60b463fa712478a090c63f0242072c9ce93f703960f9c9d882510c4240fc03881a902e64edc7a5830128524ecc0c282810cd2486c39d85a1099243e29dbc1cb27620944310903f00e606a400d8391059e4b147fb85f524fe0614184921b0e76458c36d872f264d4ec60e581bb00da4f9481f85cf03524ac69f98ff707224ac29ceccd102424edc0d28b109c2f094431093b1207d048631f8121273a50341658e170c42502a70bc1210c7e06a40b9939d281a0b2ca188b7700fa50ac955839b1e420d8c70b80ef1c1950ae670822f19e1503e2ab855b09755036100807328622ddc6078b311c4f01f41a981291c4d502ea148636a76301c4a0541218c7e5034165940f0c7e5034165817500e606640ce8135040a173c312942b27620e6c09090c6a87711a425d542b8ada12ea9cec06d285518fea1981cb0492092c9ce863f03514ede0e583af276e3d2c180869b021a3c7c8058feaa76f15fc1d78391258a3fdc32793b6a73b072c9ce93e5037e0e4416692c51fee17d406180b70cd217542e58027010a18d2a1cc06b028518fea1981cb04924f9412583e7034a50e4a1d8f4b060218fc03490fb0e7518fe2fb817528764ecc04586310e761c0c2d290010c7d50ee0ba81bf07220e5416692c51fee1cec2d290fb00d2026c8668027092e3fd2a1cc175039609249f2824b00d606640ce808b08b218cc318873b0e064004a1c8f4b06024ecc31fc6a70c7d50e696290f98966440c87c54378c3e1cdaa1ad09121c609f2a19d43118593a7e09483571d3d50c615a8baaa85f166c258542d80d64f7aa15d1df23a202240eb8301072209e29f2c1cb008200fc9f253d7a7ae3902a14c1d90bee0c0aa13c62700e20812a12c06928420222a11c61f0dad508600680eaa83f16641e28ef503260c3c3ca886d25b950762cb83c51bee04c49df463f8c7e) (ReplayFast.packedGroup 6 0x40042d18ff527951a9616487150d561a94380904f277d470e1ab8c84a09f400407485a31fea470c8f448f38d5a0b22155c0d10f5e23cc4c7904f0555511e00a800b0191511640782c8a8871ce4813541da88623cc4c7941d0555510e01387af03e201d2a20d10b0606074c336543f8042004c06253cb8e3e1aac35290f7054607cc9e551c3a1ee470aa1ec599078a064aa1bc6ad0b061c7a947c3c5251d4f662c0849f0ace140a9afd115212927a61ee8fdd27b90aae4f4859b1fe904d619e8199027e04d415585db0ba21b52155c2ab0daa17649af93488557173c31182ab004d390610e8e40a7ab195c65e53ad8a92144a9b3c5a501d21a1ca1d531384be02e4877530580fa2eaa8bfc5fb0bee0c22777c59b27b10b261648eeea2a73214669906716b9174e2e985cb0db50b2616490df86d650b2840c54309a23f2e202902a827704ec8a94ef1a6523282164c2c91ddf3284090932893f317f433549338c4e1b6a388d3130e510a56396829488db097c90042c98e220b2416590e505924efc1e4871107ce27fc39d84df0d5e11b241cc1bd03760a8a164ccd1277e0f241f3873b0d0e0b249df83c90e2205cc1f3873b0e0640042c2931f023e4394a1890df25ad0b269df83c907ce1cec34393bf07921c440b983e70e761c0c80082c907220b3c15185850d5e168426f93f51fea189c98286db0cab11bc52f42c992660eb49df83c90e2205cc1f3873b0e06400439086fd034a0a0c090910b0736094c12f80db28163f2c335931f0d4e03244fc89fd16ba4dc40b7860903e60a940689081190a0d5c1de8129031e3bc4777879122fe194c32a874d059220e2840cea7028d3f2e2e3908081b74c7c08f80da92674efc1e48711034a04845948bd702520d5c1de8933058a0e4415382a301a2078c0c79041062924ce09093bf07921c441f3873b26ce3f2449981730e0640041cd8fcb04be4206a0593e10c0a04549d680269f971c4409081a51f92502c9df83c902e60f9c39d87030736097c8858b29126640042ee8585263e07cc06482a501a224cc0b9870320021ebc8408fcaa75b07c49d682a4a78f0c049f081dca60b05cc9a482a303e617728bbc7af054248048bb51c383e60a928b9d1c30e51442e3839172852b0a5419e50f78cfe1a142ee4e7d89a2150c2c0840509f52fce09d8135004d27ee07492db17ca01cc1504711835e4efc0908bf305963f248768e7d0e2227fc4fd869b060a0c0c026810324d606a49bc8c79020e0e649e34e7d87920b2c0f7833d21da0f9c499873b0e061cb436486cf0da20a8c152937d0332074c9f092ed04912fce9df83c907ce04845f9926b1f921cec381900121ee1c4466889ff190a2c4434d80ab2576193c1358657221632f40d483571cfa074c982839b278e09849ae86830e5a3cac9b8530587220b3c9e293050bb94f1e1e49001060a0e6c08c935ea1ef04845f850d78db2435c2cf85d9059e4d24182830304be01342ed829727a92fce9df83c90242029ca1b8fc9278e2fcc34d943121ee1a1c1535437a77e4fb61e493eca6931c149a45431808e01241844bf38e222fca9e3c39104be031402393c69c2f2bcc35d8b148e2333443888b1097e72fcc70b8acea85b04847e4cbab05762fc25f2c2a7054218948d34b05960a2b3c0568be4814302847e454298b1605cc91490390c86033a38ec5870e3a196c81c4b0581562c1299ad33501154e8e2c493a2a83f477c8e8818aa74b0f6409f93a496d31af45b4541589a2140c27f854322ad1e6e3cd850ea82313642b8540b82364f1a9fdc2cb27ef1ab487253f38f264fc63be8166a1031c0c2d084690ae2133439b86b30a3e2fb429c908081b74f8406d830082af16641e28fdb1fae055a9f0c3010c0a0c129efc6b30a5931e61e88c78a6070b2c98153d5a4aa068a978c11f21ca0c2416792f087131e541c45375860618049ba53c384960944036903ea7830f9c1e581a8a77f0484716ce2d18594ede7de93a190da1e5496653698e023a9a9abc06f02854d561b1807d02d50a3e1dd8fd70f720a3c3df534b80d2022299fc59f03454ce616593e0a6370d8c0b452e58b3e04fc0d14c8987760f0c64452c38c4e1b5a8e1c75910d938b61588bf08e234e84979451b8f1a1c42177ce371c5a08a471f41fd8ad2157427e412182421c0428d81fd238605cc2c5931b25d21c7c331865d05de1d0c1eb92e525864da2177c1212386162c98d871f0cba198c974817303fa072c28d870126720d9c3a1933f0b4a4e0c91a8ff520024d2c2d281cb059e0b3417785dd03164aac05e80b7049a4cd4013533f8a3606b299cc1212386162c98d936d0e3d4cce9009254a6371ab409052c3a6663fd2958c5a51fe94aae30e9436a387146c0d750df87ee0fcc2814ff99ff20f7283fc59720fd3a8e33d8ea28c7318e40b54f6ba1c6002c8664c17a636328241ed1d1007e4fc217ac19d027604d499f41fd8a3607f4090870106e249ac0d781ad05960f441cd82f504ea4c7a17ac1210a3606bc2c58f6a84e701a403682a083fb305c28d81210e0220f493581af035a3fb4800858b04e60bdc17a818b03fa168c7fa41fd8e02162c86f865d04b24ec49d4937927e649340fe82a0907b305c28d883c982f146c60b50dfa1be4aac1c882f504f5437e14082ff031509ce2c587010e3e09cc1c890df276e))))) (q (q (q (ReplayFast.packedGroup 6 0xe9c9598b13197d0e0e12c811b070631844b9896f283a3f5c86c8a05187e09e46fb81cd18b24b6c0749332940b02ec060896f12e6436461f8df7275e31621c1d00d04b20e0c9e580a704f206e41d381111fd628129e5c3a725394c76338872287070e9c1e4873b07ce1e34431900d263a193c1c18a01140b2814972531d87920964946823528054b962c081750b4603a423490db21ee1c149e550d984b203a4083501b873a2ca2093c127035140662a387d29ff70d647fc8e7e9c5b06e40dd824a97af12ac8f14127835e049c5d5455187960dbc1f34127a63a2c4438e8e2d0aa20d7c6168cd3074e05b40938c85197a0b1c9598bd70f05049e1d3816d0fbe1a6c64282c702222f5c0934e2d99a62c441af871d0aa230b41e581750e02400427083a702220f0c2d18cbd25661e0c3c38fd70efa3ef4663813f09a21494297854302d601fc6584c0f895a297a270c1750e02168c2c384690ae23fd43ef866709aa1384607901a8aa3154498e4c87807e031a607c0c101762fcc31f4bf58b821a225f6c12f21b12dae168833e8aa31cec2a84b1382223faa2a8c3cb07ce51c41a38c0f16d62c4c56e8b1515e6385c37e83a90d3e0b1ca2087270a8e1544386828f10ad2f5e37f86bb051d2f26a258c8696d7512c668471d9ff638b438e94431de11c7638e81ae96530ee4567c35b07b91dfe3e48fd71f791c760d4811b0e3a2f247168b6b0efe2f5c1a58acf02222fd41df82c707921bfc1d3816d25b603a409290190ef21e0c0b180f702f91dfe5fa811b17922b3c0f79469165204441af92db01d2049409f82a517da19c429c880d02ce1dfc4364e718256059a3c5c24b28c2093a38ec1af16223f247fd8e2d0e3a06a439c811b25ca032c62f80ab07564a743c387b51ce20d7c6698c850dfe044416383bf05c6099c3c54e71875602ac94e87870efa0da4088835f25b603a40928e7101e2058a972c11b18be161c05583ab02da1ce43808cd30dfe04441af817d0f061e1c3da92e5190a0b1ca2f52e586d205d42d184690ae203a41e481ef28ba4b9415286930d0a1b5238ec71d1621497e34686d68e3b06a41d58e2d07923fec08d871d1f9251c41f38c5f197a32141a3925f058e1e1c088946ea0331ee43df831504a6078c150471d87921c040ba900101560eac08d85870e3a1c6c34d8fc928e20f9c62f8cd3190a0d1c37f83bf0f160444172901902f94f3e1e993cea8e30f1c644c36907cd303e6448c0f077e30c23c5c16d190a0444163878b02f951be3da82e70d3651b62c1871aa00707bc801546b83de041c152829587220a52a34c3cf03de0da4a34879510da4b7490a86b30ce24882a34c369078a1664947819301a20494a32d465020d4e4e0c88125244a43b43969392a8cf0ef43dc8fdb062a063c0f180d1054151961c890eca7e34fc43c3546389aa134c16b40a1852e02827fdcffb19a1517e1df82e304ce1efa7fdcb1128be4bcc3c688631ff64c72a30c043244d517e567811b28962f22a2ec1ef026648940cc8106a8b71ee43df825325b603a409282a103c60c5286cc3bf0d8643646fb50318bfa40c25d6cbad158215fc08d90df16f90cbe19782a0a8b30124a2bc5fb03bd51567ed8fd702ae0e448e548518a7205ac3c088510df1514e9828cc7022239fc31cc5390c71514631b85f70a01513e2fd8280a89b1d6494e544b8afe437e86f8ffaa89315fc73f544787660f72804c3af0afe1e147ef9008a85b0f24a1651cb878a472aa20c2c710d221ac3d987bd0eae0b9c18c81530ded50b612c942ca5fb0ef497e542da7ea1a1c808541d875e15fc3c1885720134b04804870ea7fb09649dfc3d513f54dd63c28180a63b046c62f4a3980a228e2098c1310b2e0c648208192a3871a4408492daa31b17dc358517787920f9a86fc8610eb239fa86bc00f002e0222827c57f1cdd146e2bf83af0a364b0281bc27d04f623ce024918c8e2f08941118e4a85930fdc1f984fa82770124023830082431aec35e8cca823704ec98f82c9027623cc090811b285a51149df81ad0e861c5c1c88e8387aa40da38bc70107aa4d9c38b4b058cfa4c72505d44727fa032238bc173030a0e6c183825f03a20322352c645097504ee0d7811ba1be4efc1649443023504d6034846082374efc164812102360b2c9fb82cb035204ec1e4926b22161c04800871714161a9487681ef0269282e009924d131f0c1402683028e2f0b2c0fd93e5067a066431182a48d4b0b2c155c6ad26ea50da08dc6a5263e046c4c782cd059e0b24352858b11e60694a1693bf07921c049359001030a50c418481d307220b1415582a1054e07c411b90f7207a0084a0e8a0a8237263c16683910d4a0b242c5942d277e0f24380926b20021c5c582818b023645da582c2c90d4a1c5c4c782cd059e0e44479942d277e0f24380926b20020614a188ee30612074c87b498f85924fdc352471786ae263a352d42d288a0b2493593bf079204840d486a5209e0e4416782cd160a1c5c380900101d2168c15082a71fea49fc33081d30bea032c1848251008245da582c1a924d61c7c2ac858701962c148e180e925b60a841538e7103e2435c07a80f102923a0c70684cb08ae441a827c6a505924efc1e4870102420c0c0e994370e2e51042d1904f08d24f2e26985708d4b0b249df83c90e261c5435283910e02) (ReplayFast.packedGroup 6 0x15d458454738d4e3caaa37c0710e6d519e2bb857515555186006800b01d5137627484dc9923130c648545f8f0a060a809c1bb04911cde2d0901323d60f4c39b46c987a61b2470b51b18f1e064a789c5932476064a787c703059646c2177cf1328be3c3c109822b05dd517e7898233043a0bba787ce2f043e3c3a789cf1328be083c11382eea8bf3ce41088e4a9e273c64789821b1c65293626284bf14994f4e2fd85f721a60a0413d804727a5297653782af14b950ce2bb857516a929262bb93d0948b291452454298aee15d464c4cab898a32aa9b5c17320024dac1cd53c98f8e16b29d6c55b09614cee3c78194a57f00ac3b8c0f70ee1413e1e0923ca08323a446a917d11fd2ee62618b9496cb159c25d4a478f8e16ba522cb65148a294c15c8a4696cb0af415b82bf16c92dc629f86f896cf14f403f84c50889213e37b884f0b5d29265b38a6b14b20ab45244b6796ce2ee415d8b709913005499d4a45855e0acc5224b6785620ad45b3418f878205bc0c74bada75a1f4a502c175140a068a4fdc583210e1c6a3ddc1fb0d0a0a922e1cc690c3a170a293cc2f058e4e043dd43898a7204ac9f992cc851b1a7c827418f9fb61ee43df818f051a0c5218bcab1024f149c093902728650a160b993c8824f32244fd812702e6149c38190270b422eb479283cd07ce19ec34090010e660d1c1b586b3279230b45ae8c8518be0e2414283bb257e0b1c8208316871330b45ae8cd1190a317c1dd816f0dfa0ea41c492be9913149c1e98c8928514f262c593c8a88b10940b853b7877a4edaa10c6050d614d5e79083369fcb0da41b582d697232e44a2f85dc9de301a4a10808a982f18040f04a058aa20e6a4ffd46126ad27ee09381a5182e049ca228527034a4b1c067862307b205cc3818ef1200227fc1b68bad04b219f41cd89fb0aa21a5450290fb1fca1da40e794538bea092a4ffc127034a149c38183d902e63bc48008bad04b2041c1cd82d113fd4f9e0e693e693ff27fc96f9378a853409c5d64ef19de2049a95ec3d902e61c0c80094288aa30ccca294297807e4332093c1af0352149c1e683e7024e082c08d8175258e033c2a882972579518600e801701d54cde7fa93370ae1517e7df802101d5516e255845ca8ab0b5c1cd54538212513634a82d682630ef409842978e060c8c196839b052e43ea996c58309f5202e09494668a4f334c08d8c5f1016149c60b52df8b0a02f496f53098b024c22982c07320793f2694382788a4f4cb4380880b17563f2408d852702e64af40d2825907922d741cd83e71fb20c7c1b7452790162eac1ae93051f924cb495b8cbd0e02046c58883a702224acc2be87870efa05ac0b1852f024a50cc12c83c907ce49ac0d4945306de0e6c2cf84d10646149a996ccd107523f24405944b0d3e2c44a198259079206945ae838310ae1f4c385857b0c9e4cb47ff5441831642c413c534787864d1a994c59f226d3f264058fc8a2a70f3ca2a41c39756070c5f8480b99a6082c8a9811b26525104a268c5f190a0e7459486bb0f923f5c3dc92dd10164cc45ae544d84b20f6c08380e9035951069c29152a6534ca48a9541d82e63a9aa01c3db03594f3609f92da851f3f5c37f93cd051d4fbe2c28a5ea7ab1acc37b53cb808642529dbc7930f7b1ef461753af8a8205aa9cfd3dd0f261ef435d8c2ea70309541d2874c985f0b1c1a58c2ea3ab115c8ea4389858e0e22999c5c10c024f0a972c3c5276d4a761a582e6a2a7049c94e81ad28e2454a94ec1a519413bc60d28ef0a39733449ea8bf08d2f073434b5039895645825d6d38519412e7e30086689723007c00c80ea96fb0f4c2d089130cf61cda38ec3d90e0605d48008b90824f06bc0d48b7d024e1c742c18b9e86330d2c18c4b9f879a1c0c0ba90010e722e46812865d20712df65be8b10971305d47534b7d99a2046ca258c5e9643193c1404ac18a724e024fdd001073609ec5028695039e1772489c5a10bba4c6434087368d2f030413c42e98d2e136416b412799a61c74093825902360ba45608b7d074e2eb44898b2113f62e447f58b9f0f061e143e58383079e2e241a4c349288d27ee4898b210e3a046c5be8ac1074e09641e48feb173e0e0c3c1491387aa046c5be8ac1074e1c7412c8feb173e27ec1af811112253fae33390370fbd244e38083d504b205d41cd82d3058a0e9c48b89130f0e1ed417181c104f6197433185dd03f6500a5d6c2e9175927a61e289e89c2f0b4c19e4c6183de0f3c7ec47e58aae1f9261fc1ef079e4042388c3b90e212f2657380fb01fa384a589ceb901e2399a573ce9501ee399a174c2e9035d0b5638282d5073528162ec802505ad219600e800f018d1ede00e80c685d30ba40d443839fb63f5c8e542e98e3a049c08d82e915ce0d7c86c8af31c2e0b1c1df92db01d2049486d93ef06310ba608d8c5f02361c74093838302ea0f2412c87010736436417482c5074e0d7c3db929d273e1aec05383bf022239fc13c854703821c9c43282e28f6f1c74093838302ea0f2412c870107364364162878306be0e9c0b683c90dfe32141df945a85d305d41e482590e020e6c1629001201a199c3ef8fff251a1a6c05381c105d225cc97242e9874e0ba4a2687b685d30e9c08882e88707046c62f838302da0f2437f83a7140a1e0c86c835f17920efc163945a940b)) (q (ReplayFast.packedGroup 6 0x100420f93ca8803091411b8d7d0482364c6aa830d071e0e64105804303ce107c6e18395067606848ad82a11a420a1c2b181a3165e1e9c3f3861b00ce45a20f3c24503ce370c0f38245108a08dc8c48d7c83cf211484c87d10482082c0f3840110763ca46a8483b8c1e482c7948d8a880308dc0f388452132352ca848d7700ca10620f3c2372a12082c42287d103ce100485081e903d60a0c41d909904161f4428281eb061607a414190a10ada1c142b1855d0e0615a468b86df0c4620fc6914d178a0e106c41f8d1c90770c2c120883b107e346241dc20b108a1f44860883f1a5110060f38237108a426420c8d7683cf542c000820b046e090442294f71052408c3e8883b00ce544c20081e70512371c31195031b4612ac94b950d08ea424c8418dc51a0e09dc89241e78416079c185883e88030e641c782a30c46540c2008da2907708dca858245108a42641cc838f10760a8c03580430116188ca818d7700c2345c382870328b6544628e86d4907735dc0308d172a2220eaa85c2370482211484c87d12a16544c6bb80611a2d544e85080671a39542ea87820b2a160a0ca89806703ce0c3c6e55513872a0e3c19e8d770332051ca88c5070829542e1ca838f2a15543e6c580671ae554366bc80671b75542e19e883eaa0f1ba43738d8e908b209c1208237048a082ca7b8d931afa370c4228245046e082c120882729ee35f46e1906b048a37bc6e182371afa082c3828703051237ac847830b200d540e383870503720fcc30385dca9fb1bbc37994fcaa033674a8186e11b1e13b46cc54f787320e3ca7b95012a12541c14182a12a1635dc6ba85e510b612ac6bc550ba0d6427c6d15507aa12541c6c58d731b12179442d8d8d095641dc68c55098c1a183c6bb55078e0e1c0ca8386230d11541e37788530e061ba40028e03255a3822a80c7070e0a06e41f986070bba188ca8095058de6540e3738d9caa0354046c78d9d09da1b846cc55018dde53f6a7e94ff8dd2378aa7ec4ed0dd2380aa7dc4ed1b9153dea7b8d8b1b8e082437786f31b4637242768dbea9ef1834a7b8d9710a61bbc6f98dfd0e064ab470054f78c1a082431785e329ee47c46ba54f7a3e253daa7ccd9524ea3632a7bcd731b061bcc2768d7a9a3f35ec8508d1ea9eb370c6d5842719e153ce2f285e31b6153c61359096a9df1874312824c8b6b0bcc2da54ed80ca143420e432f87220cbaa23c487288d4f461dc857727a14a46094908906964fca829c46920a523ce22b92908f4b0bec47947a1841e1e823b5c041212902d602f80b50ed61e92a09c30b1edd38d6a09821b041e38d2a75c30b0fa23dbaa74c0fd1545069e0158217034d457e02c8217010542fe30d90be906f11f401b883722bd539e84c841ca9cb01b489f53c98b224f248a841c38386317aa71c5930b5a41c496e54e18ace156c27d54df82461402a6ed4dd154612fc55454dd898a130c65452c98b224b22a6dc38d07cd536629f85aea5c304a41de8f12a4b7072c9704a89a4b619a43838a8897db0b1c5f653d187464b6471b8815103e3f7c3ad93d10dca0f72425c84b27a14b5e16790f725ad535e52383dca9ab49ac7534a47948e1f3aa69c5af090e2ca2a68d215299f41c42d754cd8d02168425854cb8af228aa8bac65b22e9532633086a90e3d2b3e1ce8acea98f1ce476354c58b1e530e29985aaa2f7509c8bd54c1878638da969c17305f24b4c991549f82e60bb42ae949ea97f0da4a2e485f8afa217a817c3d5205d0c7602d831c8be300e42f85257874e495a236c0e108d9193633f864c9acf13b46b34ee390723b8a91cc59924711f161df87c4a25b01bc896461980ce18627fcc3a11ff10b560bb82d4a7ff17dc9ff4fe18b223f842d554bd87720ed41d98c14a977239497289c2a9730eb438654b78aee15e446554b58756060aa59d17d1599001e0dd80069ff33fe40c154b19fae2012526c61f14992d064028b40a95f16442c9858f16b552b62b184b2a95713bc9ad54a989da0c12a53c0d5209d52962c885931485402e805917ca9470edc96650eb80e643aa7eacf0925820e447ea53ab81aa4eaa5fdcbfb175e2b52a50c0f101de03d47074e758b361492705c0fd01f6382a5b2c55f16c9386e8d885ac9c23384470d80f71ce93d5678b85229c8b390c2128e449ea73d4c2138f54a93f0be47584e1181de03c4708549d8ace156c27f53c9a79221b2964d2c90b593f867f08812a93716448a85499857a2f028bdcf1722f6080a8ced19d0975525e00e800f019152561678f2aa92708341118e3aa6b306e49ac54918b161c7aa47c3b901ad4f1e2b1856d09610b3600782cd02324f1aa46c3c516f5461e26a9186a91701fc0b45473859e51ca981c175260550ae44a84bf11213e6ea15822d0462364a7c4c3f70bb2173c36b852297732ee47c484271f354d660de827a9cbb2ee472a84251cb92ee6219843d1eed29369ac852c949729345dc8a4aa91317dc2fd830294bb297454954878bca124aa42c36b0e7d4eb680f870c944b492c51252cba49a1c7a71fc557275938de2c892ca96ef2ddc71f8219045e38da71fcb771c7e08547255483a7760c1418181b9272952062c48498a02706e4809547f85960f4c19d5187859a461a91dc59324760642a3ecf17054951ee17d8502a8f304ec06354778d5e0c0aa3ac5770af2) (q (ReplayFast.packedGroup 6 0x34543118dc90dc2372a68ac60f03660e641c787010e060a8c6e382890c82254c61a8adf186630448d586bb0d3a47b24c2cdbb088218ba36ec057029a026c3d19023016a53cca768da2813702d4105809b083e1104221843d086636fc36e81d11b4636ec75280590aba49dc06c90a10a0a371c81c8d1c8dbb36ec6d186799e5a0a660288399130907ae2f18dc88137015c382870114b602d404d81eb0532026c41391891b450a6605a809b03d620a481194f3231507aea79820b25310536382870114b5026e02c80b50c1e015c10585050dba05346e980fd01360bec17c8dfd1a86178c01681a78c5e19e48af409b80b214148508d250c1e07ac1858703053237fc6e38859034e343488f8df324de209c84c90bf025e355c037809a90b31d7c84c919b217d0a6602c85050e0a1c0437088588137016488f809b1be6415c9378103105e350c893802d0105053636e80b52142540c105860f00b207ac02b87050e02188c68a90dd034e053414c926f0dc2347c693911f2842343a693c7050e0250846fa4d1f8c0e1c1c38082fb039637d468784950cdd0a6605a805700b20a6468a414d80b2069c1858d291bae344407e8083005a351c17c911f000a49bc4139099217e141c097814d1ab53456a8186230e0a1c046e586e11b92296e17d94208dbb082c02c8505016a428436e882714b634542558d1c9a2b02d402c82990db9296e8c48dc68dbb082c02c85052a06181c02880b500ae090c0f387070e0a1c0493786dd0c4637cc93b848b1bbe19bc376934d10b350846fe46dda4de428430387070e021b7495380048dbb1b84a8186290956349c27c84ed1a2a057468f461587ca1b7205ac0b500ae090c0f38cf11afa016410587050e0621646e880fd1a9618546f58dc3211e463c1858031005600b48038dab1a1234fc6f7809b0626296c6aa46158e021c0c30a828922960f6c39f8df09a97015c121820b1afa02d442c8d238ada52b242ccdc323e241dc42c8dea816b015c12181e729ea107c02b824303ce33c46be80590416181ca818ea50c1211d46e18431085a37746e884ef05864a5468493f91bd209b407b80b51a421eac2558dea930b036493b827c90b312ac690414d80de040c0a647b18e0a1c0c36a86d70a0e0c2c6a2405780ae079c12744139b86079c105808329ea10c40ad8d231bb90c3e0b08ddc80af104c8ad81e7071e0e5402b861f0c62187419e830f1a2e0f9c42c45618d723822187c395071e0cf42b18569061e15846e58d4b0a461b94a7d4561886210b468b805107320e546f38ddb09de13b493d8ffd060a09f4796430f9a2e270c6e64057837217ec209915b00ae1c1c38295030bba1ec46d180310ac2082c3828703061e1b5428e920a861f35dc02c838f072a0cf46e59197061e1e9c4c2912702c2020c6df80fd08aa36ea3d8c7b1084e422c84e8395071e0cf41058703133a430668b8d86933b0c3c4ce86b91a8942761058d85224a47c46ff508b8f62109c10587050e061b5436b85070a3a0c2c94b8d45a11642fa3d8cd171b71104e84e915b00ae079c67885fb19d21ec4a8184128f63337430d806704160e641c78703072a187c30e833d19f20a8c67a90c1061e0a243d38d450fce4832209cce919ba1c1438194f719f21ec4a8884128f63186c033820b0e0a1c0c36a87b10dad53de6748cdd04160c3c2b0908ea9db10f48c5545b82c2056c69e53f9805600b467e53cb82be335a94bc1611af5482e0b08dbea2d31ba46e5515b9a2e367a892c7070e061a24141906aa13b079c315824ea10711f484e4d97886610f46d14d2389de34fa422c15519e10c466ee843319d9015e1ca838f0676079c10585630ad2093c20088450c12187429680571a2e382202bc057071e0e5419d8d230622352e1cc838f05461c0c6bb8dc7061e365a188c399071e0a8c8418d4b0622143464050838e06430418787a70fce53b46ab8d978512351660686b91829348e1cc838f05460e5419d8d731a9a362c6cb83130a1a348a4e1cdb9084e33ea422c1b9072a0e3c19d81e7049e17ec20087070e0a540c2ee85630ad214b41ca838f0676270c4228d45210633e46e584271b65420e3818989061e0c4c6a64d4599ba35dc2138d7493870e541c7833b0416107c4e18d171b0e158c2b4852d0e0638241878989933a1ae44c44d178e024fe24e1cd731a9a362c40e8d9c908b158c2b4852d072a0e3c19d8703130a270c4e886c31b3a36141868d5a8827104c6768dbf084e369a209c41319ca10c46d14413884610ec67444018e0a1c0ca1141e7846e09040f38401108a104c68b8395071e0cec2b187030ad2149436c4d1780860e5468b860709da13bc18281e11a8a362c8418d509a8b345c27784ed083e0e642158d4529f23634327883a9a8b1bbc6a281511ab1345e68b84251a9e36243778db102a2424e2788d369a2f362c6a881511a721bbc2788dc88827211420081e7083e090411b8d170826424c89286e91b15449621286e91b11424e6e584251b65104e2b185690a5a010c1ca8607082613b4277830503c24d948498d9d1ab605446a35093872a0c141c7833b0dd235cc6a68d8b1a6a0c4c2868c3d02222bc2841c1511a71345e68b95051b7d348e1448c0c9a33367c3748e08908b010c42281e69a2f10bc597d4ff1b1d211620f909490770b0c13e440183ce) (ReplayFast.packedGroup 6 0x53430280570e0e15b43828563071e1c0c1ca821d0d66214c4888ba90d762e1c19e90bb0961214e35987070e0a0e3c38183950d721af448f8b8d067a0fee85d93c6843b181438387010cd21c0c6f49139000907ae30690b280030684224831100ae1574381856903d642c427d884d000200dc23c8b95121e2e941fe85430faa408c5ce87d110521ae41fd8853043a183486448538e0e1c1438081b90bf6177430f866900090fee188885b10a608763818def01b21b64a098d7c8003213402b81eb216215a42ae84fb0342112418887010e06087452d800108ee0fec811882910b61cec6f8485b8c1a427a000c0572162087452d8311154e355c3008de910b620a4413902321320002553c05721622a9c10e8b3d1b82340c3778d08967b36543778de8954f015c6fa8dc11a1d296e2f285ef1bd9087602b90b110a62a9c10e8a5b1b8217bc6fa4aa7a21a17ec18880570ac60e3c38183950ad2116c9078b9b227e45b42968069067e2e5c0d18b83167a1b0c6ad4a5b8622015c10e8dc119e6016c018918b01fa42d2429c5fb0622015c38387050e021c0c0dc8477172a243c5d285430bba2e7430f86b90e763822426c1a10e021c0c39d8dda908b00dc8414765a3e237ca10ec5fb0e0e1c043348d0a83d7068469d876508920c4402b855d0ad2140c0fe821d029a34fc0f58d348ecb015c23b84791a82370467e421d8e062e545d28543173a44e435c8d4683d718340f590c919f907ae2f2831100ae37046a08477202e214a0d0c1a103d614bc52d41eb834214bc67b41a18e061c0439d81eb03422a9c3778d9e83d734943b28def1bba2a9c02b8705071e1c0c1ca81eb0b821b5436b851d1aaa0cec10e8d4319e108760aa8d9283d734943b28def154e364c6ee81a100ae1c1c38281eb009a087431386dd1f7e35546938844843b364c18880571afa08749048cf0843b086c3d886231bd6213469081551aaa147408187d683d71a6c6ac41a19a5e1c0c0d085e50bc207aa000d1af00021d420d0cd4b154e0c4402b8d3d2162087468b8db91b3e352401d91af0faa1f440ad8cfb1a5235740d08d431b0d087602b90b10c1a2a9c6928311043a36746c48d35007646bc3ea909919ae4bac06c8d4d0a0e019420d4cd78c1a0c4402b838f0e060e54a878d730836087c2838ce10db234a419d421d80ae08cc10e8cd72412337266bc0572162365c67c8cd725d6054466c4d9780ae350a69ecd171c0d2a9e6928aa70c2a3822553cd3d154d35e638287030c4e0cac36b4d3d8c2a05342ae85690a061d9418880571aae0be42e0836f0656482469e8cf11afa085c3d84d3d99f6361c10f87b0954f349418880570e0a158c38185691b4e378c0a68de1154e34f46ab85c10daa433c36b4aa78e0a15a438185631c622a9c6bd4d598aba15a42814d298086115c1a14d259a5e34a46924d57809a416a6a5ca5b1bc1350e0218457229d34be3b28d171be134a60a686b31a2e3462692c7651a49349e22b808e9a4b345c68fcdf11a2b1b847034cf78ad2157427d4a5b80ae42c40fe476580ae15742b4876524a218f23b2c057216242140fe473d8e0e1c0433446799a2e3732224c0570ada157424d8dc109310c46188841f00ae18f2188c679089253d46788dc3086210b418882991ba11b7e6cb8ce9084a339233cc4490cf21b7c674842f084a33b414c8ce48dbf112433c843d0866110c6d182991b7d19e68548ceb086636ea224c41f00ae024a14cc057053248120edc0570732076c0ef860104f90c3e37486e11b1205346d841eba9e636b49568db883cf1b8467b405780ae0c3c0f581e7046a362c0b0815b1b7e13c469c44139b2636248598d34863b364c6cc86ed1b1d0c3e18781eb00ae08d46c586ef1b910c3e0f580570472370a0f5c1eb03cf079c68b8cfa85ff13bca5441eb80ae08d411c81e7072a07ac17f8431085a53d46ee8dd109da13bc182867885ff015c11c81eb046a364c02d82ff08261fa43b2831d005a34fc277830e88270bfca81860923010bfe02b823903d6016c6d5803105fe0c7602b8239046a364c20980f701e2056c0aa8d091a4234fc8e28d5485ff016c3af909905fe464c6f742ff80b60364283913a83d7015c0f595030c4e53f402b81eb2a06189c11a950083d7015c11a915b03d6015c224831d05fe37840aa8d590dd2380c36ec51d01b10bfe02b86dd05fe0c740ad81551a7a34bc97586e91a8d1b763828701284111260f58db102c2056c8498da684131c14381862706721b7a0f5c057046a07aa06cc7050e0603620f5c6ef22b5036631386d480af015c86040b58c0e02d46bc844905864a5468092bf1afd02d60a68d830bc610cc02d885b01fa20bc8938083005a13bc699409b884a459202bc0d9104e1f440f38057013602d4105814d19ee1b8467c81eb06160cb48888cd883d71c14381900719d247ec67a40d983ce015c04d80b50c1e082c380870301b233940a68cf70bc61bb43178ced19f642a467594850cf103660f38057013602d406c8cf70dc233e467d81eb084a33a20f5c20b0e0a1c04381820919ea1cf41b4900681b3053402b409b816a026c06c843300b2450206cc0b500ae0364382870114b637243768dbe81b3026c3e888270f4602d43078057068e082c2ae852f029a1b74028950303d6261433c927701b20d9c17c818b1b8a)))) (q (q (ReplayFast.packedGroup 6 0x5740d3c05700021134049415d82ba33820d0cd9f0de637c20a5c057000248140d08057016a42c4028800114720bec6c7814b1d4906861cc848d091609f20a5c44d28b633b205ac0570002014405a86071aae15742b484fe816b0144000814b08960c74000814b0896113402881a100a202d20d0c6ef034237820a5c0570002181c9028399252a20ea05acddd02c233c2028c05100ae000451c839505fd014630a802b1bb60a64000402b8002015c028856d0ac612f4015814b08a202d20a5c0012a06052c25e8623278d0536a8395051bc5052e0a5814d2a0a052c597814d8056000430380570aba15a40d3414b8056000402b86070aba15a40a58451029a069e83c830e829b00ac000814b08a611446ee8dc3097a540c30383f306221c1c3828d93029a0fec6be414d842a44a48f88def0c4637aa0a5c4bd000200ac02b80510ada158c05ad293011d00ae0a580010c0e015c05a802b1aae05340d380012a06182418880571b8a370c69c8dc10c3a18840168d071b8e07f46bb41a7829a015c00086070056355c51c82fb016a052c25e95030c12481413283f306221c1c3828dc51b9234e46e085e3005a341c07e8231034e26146bb882b21761eb46e382c124d2053c1418d1d1aa20ca490c414d816a33a2015c0b519d202d40009503005618843138dc322d2362a07cc17b035500ae07e80b500ae000490282652a0600ac6e18d8b1aee187411680590f56371a015c0b502960004a8186090622015c6e28dc11a0e362c6bb802b029a1ba41448dcb0c46371a05ac4bd0e0e00041f987050c0e0fec18880012a0602d40f580fd0296182402b80f90c3a188c6f48d7d1b82085c0ed90c281f303f402d80012a06182418881e71afa03e411684191ae61f8c88687fb1a66131c0ae84751af6113c75241e781fa052c000950300ae0c4410b91f11be637ac6e0861f03ce37fc015861883d712f40f58cf0816b0c4405a82f919ba33d410c91f085f318ac00095030c52052c02b83110e06016c11880f905f203f4041802b03ce37043b242f98ebe53ac42c41e7a3e2343207cc14b00ae35fc6c08dc101f2340205ac62b02960004a8180570c46079c11882f91afe36146e080fd03b636846bd80b50dd235ca17cc0012a06188c0a5841300b60c4407e82f922bd104e31580010c0e015c01681db1b8200146a086e91aae365217cc31121b9076e000860700ae00ac9fc8d5703b5079e00095030c46015c51c8cf90dd2338417d81e6829712f400095030c120c442b6856302960be42098cf10bc233a4258862519ba086454f4413897a000402b80510ada158c9a584b285f3000425e81eb2a05076e6848d110dd2340a0a5c1db00ee193c25e80012a06052c30e82f88297119400086070622015c2b6855d0ad23a945cc849d1f361e946ab814a861f355c27f41db81fa076c02b823114a1076e02b80012a060be43118625061e113c0ed83110e06370c6be8def042e2ecc5d386c3211d0c3e18894e885f312f49e341db8c9e12f4000950300ae481402883f30ada158c2ae81b905f2127405d80c303b6188c18741db80020be402b92050ada157432784bd093a02ec2768a39072a52ac18280c30a5e0e641c784130d6635e415181da8827000402883f30ac606e4187c30f22b9076e380870301fa2acc55a8ab103b629ca187d25503510be62a18ea4843b14fc9e841a7843e183c07e81a683fb0a240a641b3a27e140a0d0c6ed0de63662000c0010cf1053610b80f700b216da030c06d01110006426814d0002068422480570e0e15b438285630e0606e40d980610bf618747df85dd0026413439e86890966025407481fd1afe085c0448cf283fb0e3c381847713ca3f644744061829a015c030847708f207f46f48dc11a1101860d084490622015c6918ca900c211820fec1b3034215b42b184b30002015c04a81fd0462018466e41fd843200020edc3c30aee38da0a6c14d036706849e3414d8366015c0a68dab0bf61c14383861d012a35d47df8001042e47e467241b38342348a0a6c00100ae08bc11882191b1233946ba806d1e4e0872030c06923f100060d084490622015c00081b31a6e42c40a68dab0c1a53cc0ed8d050c5e209c84c80612266346a030c0610ea1076e053814d00ae00040d98d37216201340ed82f91b1236c43778daa8367068400084490e0e1c040d98b9f1b5906ce1888057173200040a68dab0c1a0c440d0845d08c207f42e081b31b660c3c3d88d74861f043489786dd082605446a741b3800205346d585e10c1a0c440d0862f104e112402b856d0ac61c0438181b3278e35d404a84b283fb05340008dab03fa08761878db2836742643e883ed03663dbc85f86c10d861d245da8651174907f6000814d1b5617840d08da50e0e1c140dc81fd0bba189c3118d750a5636ba0fec0571231053600080570e0e1c140dc85fb029a36cc30f89190bb907ae30e93c6829b015c18880010bf61c0c5d991ad0d761ae46a28d7480030684224805703d6214c10e85fb03d617ac000803b021a0684188805710b607f48d7814d0faa363484c815b19d6010c22d834322da354c40d8dd690b704346ac421d83d606842248057043a3744429c477174108763068001062242ca0f5c001021a07f4000810d03421124188855d0ad2140c0f58057062208742a18b98843b) (q (ReplayFast.packedGroup 6 0x16ba2f6c3a306a1178e1658365078e0cea2e5d2ef0b6f40842d7453b81a20642295c3c31fc10b26164926b1fe9142e1dc8e3685930b241f98db9000235c401e85ef1b9a1c0c1ca85cf004a006c2ec83f70a0614ac16c8303023e142c20f854323e61b543ea87dd1c1242643a9881b0392357468f81490652116c6c3821119f5142e38084491b9a0fcc6dc801b002610944e1850b1be114ae295853b0a86146c4b1453b8e0626042e785d90daa15844b6452b800235c41f98db90bde373438185cf004a006c2ec82dd1b3e14ac20f854323e61b543ea8e092132206c6ae814906523ca46c3452b8e02146c34f89ca8a3737341f984c78036004c04589c2893b0fd41fb8e051c0e15c2246c4c30b59122e092814f0346034407f4477a0e2169a228c02d119d113e4f2917d127d11264e5802d1181110e47c80d512a9110648180d512b910ee4ee8657127110e61e490a6886f17b4a78441984d64a92201c3d328d50206009841f0036022c1f98081034e100a209c129025e23b2201cbb90862110c21d8f7887d316742b843258baa173c2e385d926e10c461f983f7265902062e385cf083e02041f98e5d0c6a39a2040c5c70b9e107c18884230872020218cc3f7220d0c462e385cf083e0fcc72a8e51085e18d472b42fb8b260ef470d410f869e0e8ca2385ae8153190441a40338a32114a016c033005a14bc29d8412806700b420f85cf0b8e0c440198437084210d417d80818c6a397a019c31101520204019810f014e4b043c68863089107ae21e940c821f02a4040802d0baa173c2e385d903d6043c3c68863251645f4327847d26e63a2c21384250502383c1228e8e821f02a40f583af089d00ce10583f30b5e20543c28fdf021e2cc49608f1f251600cc05385ef0c9e024420187dd0ea6071c001944912ce072c49692f311290c46054802d083e173c2e383f306223dd41608e53086618d47bf4311805a107c1f9831906223de422082c11ca10c66016842b085a107c1f983110582395a188c02d034f107c0aec5cf0b8e18d2040c02d083e006c009808f015200b4040841f0b9e171c1f9815d1ca6396c21281a682bb107c2e785c702ba108421a863b1cbd057620f85cf0b8e0fcc728842b0c76395a040c0a9005a107c2e785c707e60c64040881502ba16bc21b842d088218ec7bc415d88760572040c02d07e61e147ef831125824a2c053864f012202044874319805a020448b4311805a107c2e785c707e60c440878f750866069e31d9230815302a40d342fb883e0b020fed00b25dd02a625e83f305f602a440a87851fbe2cc49608f1f25160434053869b03f902a62d7852f01510bee016841f09950be623b8bae8583006c009808a805b00b40d3d44b064904b616583651e1102a61f983f720560be41604057858e0c62016c451138e00b402b80a90b5e14bc26481a6815300b402b89c707e620543c28fdf25824a2c053864f262900b601680a9102a043e3c28fdf258211f494540a988a2536203cc41913ed015e22894d9005a271c2bf83f3102a205c3c28fdf0efa2cc49608f1f251600ec02b869b0c9e0bec3ea852f0a861f4c4ea8967112a2cc408792c1014e043443883e925e602a4496874724b601e4096931b121d11de056878885831604164402d88a211dc24580a7005a271c24682c1015a228a160c45107e600b47ba8f8708ee271c01285d929b20b044098815202a38fc7eb8fdf05f619c478f85430d3a1f5c4ea90731dee20347c2812f108112361fa908c805b00b4228847709174b04055c785102a5362016c8a3014e122c05680ab0059122e4e387090baa171c951402d938e13242288477058200b44e3817b07e624b4a6c881505f6115c2a184eb13aa163c24584e925c6243c92d8966891701f41b191951c850b06160810d16621e143c6881510c616bc78f852f0d360b22160c3f307ee0b0443087c724e216ba160c3f307ee0b0478f402d87e63dec2288477138e122c297845708aa16bc72c8f8d102a1e147ef8b3125824a2c016877089170fcc7c5853f08ef1c242e385d9113a0c9408d869f0d6205ec012801307e604440918ed288a7173c2ec872f0da911464e382ff08a212f40f5445185fe0ebc22488610eb2113e959889c889315fc3e9832485ff0bfc297857f089e0c4440a8448889f0bfc2bf8451102a113a228c7851fbe12f41f992c1014e4a2c327809113b9113e29784498a860fea0f5c9d90b0207aa1fdc3fb0b5510fe1dc83dc85ff0bfc209c3f302f61c242e380250026176444e811b0d62537a192c89d023625ca17fc3f308260bfc1924419a4ba3e2409f8902882716341fd8593097a104c92e83f510f206642594413897a130c0d389dc87f7163c4f643258afe0c7629f85aa86230ebc187c7851fbe11ec96042ff902a0bee3c28fdf26222cc217cc69b021a4e9a160c69b0a050a663818ea683fb193c9ec41eb87ea0fcc927849b03cf193c0edc0a721f1069e1fa83f307ee160427d935b09361a6c32780a70a3505761f9843f08623dd20a5c325239902d62e085cb0cd9015e2f5884480a318b4591402b8c862fd4334400180a200ac05a8dcf0002540c02b8a3902ba363417d8dd50dda1b8c0a5415d8dd61bcc0a5cdd70c3e374205ac1a702ba052c02b80b521620144a2d93ca82bb052c02b8001147202d417d90b11a6a) (ReplayFast.packedGroup 6 0x104c91284798c6e4cf2209c5cf0bb21b542098eeb1dfe0d5c4c4431f8a5e11e438085d50b9e171c012801b0bb20f24812866d04b20e6c1f382a1063e3f948d3447988f215d4253c9e511d24b944ea44798b56204c7eb8a171fc24854391444f8b9e175434484490c1223b40d44449894e0c4423c8449083e0b04265844f0eca0c9425e852f07ea0fdc2d7881308a248e43ac817520a5113e20f85cf0b8e0fcc2c38ff50c6a339c6d48ce2889311e419284a7097a0c44297844f09961d9422485af0b0e204c7fa81750e5d113e23c85d50b9e129c34483110ce21324263844e8ca30fd41f983f70972137432844c789920c9425e852f0baa171c2d784c70cd21b7c0b981a51fea25740c38ffe8dbf21e446444c7a4d6264a227c479064a129c25e85cf0baa1a24188852f0ce216bc40988151fae3f7c2278609035d113e1928619097a17542e38669035e25b40b98ff5030e3ffc227843b0b221ca41ba870e88f30c9425384bd0baa0c4433885c70e020e6400084790e82131c48f86190cd225ca28dc41f05821b7a23cc3251a2e1c0429785d50b8e146c2638449099219a443c895908f1131e6e683f3083e131a28dc4bd10e2132428d891e90e31c042ea85c70cd2259a36fc6df29e91cbe1fa89d124722392391c3b911c1186643887010f1d0c66380899286230c4448781ae8623243c461808106220c6426488c086330c444618081005a0c6426489ca86330c942bc831111860204380858706321ce437984a709561a1c2648ff5128e224447280d51a550c662c38701118612f419280810ce2129c2648ff513a205d406b83c511c90c4648788c3097a0c94338872f0e46129c18c887900f216b440988151fae1e141888181021a1862188c375074e1ca44c086ad062101e619285910b26163c03c4879805a1cbc25e845113c2164406b85ad06ea229c98688148633173c2ea87230d120f2448788c3097a020433888c1119e21e418c8bd68e471c8c39c890f004a004c30c880f0245264e2c18ff48e47243c4884319864a1cbc2e785c7004a006c00985910b5a204c7eb87230d660c640a494bf130b022431b927c90f30c9425e887888a3114450e490f918605cc2539399064a230c48784a70c1219c404085d5123e1e3c2e38669097a0e6400089670e8225ce6fd896d04f610ea4b6c9b7291e28724b3c78f034a25644ae85ad12c716442c9890292bb204c40a8fd71fbe410490a844f14392566000839904f5247e26489c6922f030c13c490f8e0605cc46184a72731230e04083f31186117c4e348c3864a243c2d1853f0b9e175447686890e06006c00983f30116022422e8247118606bc3b28609116a1d147d248c3921e173c2ea88ed0d1206944618739122323240168a10921f0c942ea85cf0b8e009400d83f3035a243c22f845d0c6e082c11f8247108a06a434483c907ce1cec304859b095e114c0a2853f28ca104c0408f051dca3bec4ce8eec921f02044e348ff87ea0fcc2c480c3093523b61fa85a301d212ca461c3cd07cd22de2ea85c707ea0fcca1f849b012222be2c3866a90f31cbc2c880d70b5a0dd41e2881510f222bc98688e8916b216c19247898af21e2244ed4a31fba499244ac53525c1222e2bb92e090e315cc39781731fe9216e4ee84c31145216625e884490a722dc0168958909b23b44a4859307824cec2d448458b42006c1fa8021214612c2420c8a3098a271a41ac3f3106a48c4212883b8866394a41ac3f31eea07ac7ca482b8b521fd63fa88188ee314d43b894a28ff714d40958f128fc705cc38185a127311eb624383dc8de705d437947ab87b606ba3acc759115d1e9671488148f1f15dc2ba89e08f1316a43bfd02124ad1dc63c785a88ecb05cc2c48ff48ebf0fcc1fb85810a051d6601688fe8e5f15e42ba88c285df06941e483e706d623e44c98977077a04c49cf89ed0b3a285a102c2ef256e0694102872e8ea33f6c40994d88e5f006c01080eb0baa098c304858d02e61c0401288f91326228c4aa893902de0ef406a81950f221d4439781431d3d1d464c980250bb20b5c4bb839b058e0f349c086ff142d0816a3885cf0b8e006c0098205034a1d62397d2e902e61c0417883df07350bbe914858b02e61c042ea85c70cda0694397818b0ff209dc3a885cf0b8e006c1f983f709fa1d7c1f383c7207e0bbc9e1824908b618d2177c5cf0b8e006c00980890c6e0bbc48c475f8036173c2e38025002617641ef839b05ae3f9418f8759811218dc48c801b004203ac70a84438886228a3a8d2290b16062c13b81730e7a0f7c17e473da76a0f9a397c10d003600840d280eb25d2182419281850e5e107c27886ad0e7a477ca38903b0036008407585d50b9e16842cd86890a7e1d44209c41313251d467818efb1d42477473d473d8b1a0c942e785c724fa18dca38853f1c22221443c929111151cbe97489c709e20202379c70325611bb638190fc8dbb05ac3be87cd07b91a7634e8f531c9519061dc86408d830d948c1469d9c8a10cc21e8f4e8cf30fcc1fb86ad0ca3160c2814641873a1dfc594463b8e86049a098c2c7069a1af409846298d760d540f28f3a8c330fcc1fb86158b0613f2304c70102e6162c7fa46079f0e11f474a45ef85960d9418244799186232c2ea85c700260fcc01080cd0cde22d48be865710c23e4474d87c708f2))) (q (ReplayFast.packedGroup 6 0x148c380865080430d9482e4007834e1acc99083cb02ea00142e780250036004c010903f000e0da4a38873b0e021054165930301523d2c38a82f4887714fc2244415864a232450b8977063f16449714311800a069c86d82ef81d206a2160c3cd22c508ae1e49010840b0ad448c40798b221232019c477100900c6a5b84510a7e492c45e802d1331001601888c9064a08142bc8079102a1e1492b8005110a21f41d58181021a19e2002c325006215e403c88150f0a204c7ed9237000a00cc2d281a8806724fc2cd85a3125e08ac46a4005864a15e400284bd00f220543c29237040a069c1378033127d01e61928205000a12f40d385ad0b5e1634297807904df1ce4792420580622442064c4af10c102a61b29170806302a41028173006216147fa8013004203240d2931f000a0c943c7858d097a0c7c2d0859b0b5a204c40a8fdb1fbe4104137870f07520eb4493426f943a27cc115c3c5259908160548173006216147fa8005097a0c942ea85c7004a006c00980210cda409438f8739099603240d2818b0b3612a40a284f10a7e114c10285af10263f5c4f68a17100a069c35c822b25ba400c46f422ba8362552054c173006216147fa8005034a08ac2d0859b0a8a020405489d08457132400242058b9e171c00d8013130905769eb821104563d22066c3e504a102a6264859b297502468218221044a083479c4037878623e4221923c806716442d688150f0a491c49c4005834e0fd4258800500660fcc1fa8557093222dc0c285d50b8e19ac01b83110ebe1c4c102947105dd00de4e38037064a173c2e388410c6a20d201bc0050066006c8e3403387ea0fcc24d841501210016192800508f2001401982c1138d00ce0ae80058baa171c00983f30042107c45a866d006e1184002800303ba08dc06480cd006609bc7bf80a91d1d00ce0d38e9304da00ca137c5e10026008406489dd1272228c0578e8b09263a02066c1a707e63e5c7d58f811f4e521c7a140058baa171c33688b50876033493180048067069c1f98f8300260084496847d01923a4a002c3f30baa171c33688b51f0217cc01b8fa7034e3eac7cb926b0876118422e841f006209bc7d687151fea0f947ac86e90066001221dc3f3006e117423085d50b8e19b445a841f0062069c012801b07ea0c7c29b926b1f2e3eac7c08fa70be61cec1378fad09d2150c26e91f30de6114c3ea8145000a426440d8efc84df1bbc3708f59000a44bc2498f42806f22d419280370baa171c336841f00260084064853f0a35033600983f3004248a47d880cd0c0e09bc74a40378baa171c33688b5034e00dc21d85378baa171c3368536806f004c01080c908b614bc2ea85c70cda22d420f81a70b9e0fcc31b820b0b6e0c7c7cb8fab1f023a447328613006e03dc86145b78026008406488b5064a1ce42d78813102a3f6c3c288a3116a0c9449c92470b6e02bc4ee45b79c1e232450b80f1034a4a3c47c4537863e3ec228dc1a707e63df47d08fa301523a3221dce3f20490b261348170815317ac41b4031834e4f1c0188081123e19ba018c5630aba173c2db803108aa345c90d82c880631c042ea85c70cd619bc23a85b70aba0fd41f9849f0dbe146c23a800107e600c49318d62806300040d380a90062371c6b2860b087502a62f580011bd635ac8fe826b015100c600d860d0bd6000421d80310a6e082c11888f319b500c600080310076336c8ea8d308dbf00040d383f31b8a37cc6b68dad1bd20894309803d0be6109429b466f8baa1c042e3866f063e345c6fd45e58eaa1c3a137c26f125916de0d393c6893b524c00142c9859212722b2c86d095f1f1ca6c4479a856130c26289bc889f13c418044279f0e3e642138e6685830b0441a44498b6e495a21dc5e5007a089429b4419883210ec7e386e51ecd10ee37086ef1ee510667b88fcf0dd23f1220ac5d50b8e22bc336431f8876284214fd1890f3210620d3c1a70fc60a7a188c5cf0b8e006c00983f308f10bfe00983f702ea39fc4bd81cb20a6434a178c739256d0a7e0d386870b4223240168a110e060c4414f8955064a23242bc852f11f2110c827429f82ea19420d3c1a70b9e1754344844911da23e450b83110a5e19c4a688324834f17542e7844907ea0a7c0d384b30b3627b434488ed11f2285c1e28671274248520d3c1a7089217542e383f507e612bc45b94810c1219aa14fc5cf0baa1a2422488ed11f2285c0d382f1053e0a747ec42f191fe23241fa83f3202a1264333832514220bfc420429ba8be20520f6c9890d761af44fb41a7863e11242e785d50d120c4433881a70e760c942ea85c70cd223b4297885b1bb637642d7895d035a09642e3801307920f9c13d93250486077a0d3c32510b6069c18f83250baa173c344844911da0a0c18886710e763e647d4860d03da3edc178829b1e8a086483541ed9f320a0c2e783f50bb21b5436b85070b361474185841509663c043f4829d00ca1ea40f68f4485e337646ed878f0a5e171c1fa85d90dc21ba47da8f5d0d621374178858d1fda25742d341a7863e0c94224844f034e1cec1f98f871f3210947d4444f897e2772209d22f24590c7e2ea85cf089e0c94257859b0b1a15942ab8689089223b41888671063e06b41f28412898f0434053817e8827173c2ec86d5064a171c012801b00260fcc42d81450a8a) (q (ReplayFast.packedGroup 6 0x36e485587e1217e361c0b0cf111af214b2041c61d0e0e1c0c11e8d870c36019c85f87e90f5207a4141868880ab01546f3816100be35e46c38dcd0106380402a8de7085e00046b885e70925020e6e680551bce1c142b187030ad2020c6c38e3100aa05846f34083810605863738e08810700046b88213085e0c4202acdcd000235c42f3805f0e0a1c0c18680551af2361c0418cfb02c210942158db91bb649d40d8900706163dbc3d1904b044d06c60008d711bf609ac1cc827b1b0e0e3c70082a305122ef20b0c05f00aa35e46c3830d000235c42f38dcd0f62188c2498e0081070c346e6860d0866020c90b9280810700040478d7080ab0c346e6860d000235c4704805519f610cc0418d5d1036023e3f3882f240d020e6e6805519f610cc0008d71005e3824186860d0bce18ac1f681b10e021c0c0418d871a3e0584185808f1ede35146fd87a30f521ae435a904b0b7e32dc329881082c3373421980011ae200bc30685e70e06058410386bd03924a0484d9096840f351435c8c74839309943158d1f086600046b8802f0c1a179c1f681b10e021af435b92810fc2412c8d581c90ca60b648188dfa82c31c043818cb70d7631ca047c0011ae21c1c38089f904ca13b40b88db88107373402f8329086618340008d71240e10cc0008d7100b61d8c689802f0c1a20a4413882f2096426489388112502020c132826b0a0e03f46fd8c89141612446ed40559c120c3402f808f040e37346c3806b061a00046b88161041236e48e38d1323ea01520b0cdcd084a05846dc408f9c1237340008d710732158c1c783950ad23574296850d011e361c1a2881d062610942158db91bb649d413d8dfb04d62f52047cdcd00be08ec0368b97011e10940228db8861b00041128d70844f0c640008d7100721c1438081c90be20b648788e06841313b468a41b3a246140a0d0c76f19f50586022909480bf017c6cf81610802382437286eb1c0e10546f341619b3e000438287010e060e546f881a10dde34646f38e0707ee1b5a02fcdcd000a05840dd805f1b3e00046b8870707321c141ca81b31be218842ee85f70bf217d4a448e07138637ec13d82dd04d62f120d9cd9f00be33ec0d98161067234620b0c30b1b3e00046b8805f19f6089c017838f0e060e546c3833d067637347b787a3209646840b08e071bce082428e81c92272179c6f841b382aa357202fcd9f000235c41cc8563071e0e542b4822100be01a4036806b1a5a0a846c38dcd1aba0cec143830d064a3824296850d1819017e02f83f307f615742b484150852210c11f81b288531c141c78703072a0cf419d861f2a21105600087050e020e5420a43fb87e6017c00087050e020e541fd8415889e46321fdc4011c12367c3728e0687e7367c02f820907e50fde2e0844f21e908260008d7105ba0b6c1048e0687e737c402f8dcd000235c42f38d9f04420fcc2768db9007a109487343f39be2367c3778e06841313c46a4405f80be361c38285630e0615a41048e310a4508266f383f71b3e08241f943f79bce367c0ac8d5c87eb00140dd87070e0a10bc2118df11b7218842fc85dc80bf379c0008d711b3e088402f8d5d1b9a47243d087a32096071a1f9c6eb1c11017e6cf8de700be1e9c3f387a3209600046b882211b9a3ca40e3c0011ae210a421784231bb637c46dc8ffd24ea344c0e38dfa864b0004382870316de508c9bf405f800235c41108dcd0c363dbc418805f06160a0c41f8d2c863313bc6a443118c461ec217fc20b000235c4111820d19f653946c342c186b2227215cc2b917cd0816002860124fd07b6007911281030e74a69403787420d4200dc6b922a10016192853f000a26c401b88c903da285c102801b10b216bc40f875b06c202041d18a10840b07b4002858b142e1bcc0d641eda7a2284430485a3000a06b20d3c59f035905162f684c3148d02a63a1880e804b0d840124081a4ca23e2012c57925b2121c0124037800a467a018d1a3102900b66ae850d1c1100961d0843e8037069c06780050e8a1d0c2d28608802716941374005800a228a003c3c5259a14d49204005800e05cc002832507ea0fcc00985730aee15d40d286ed0036166c25380c311fe132424f85450cce02044e5401b8ae605cc0028325034e006c1fa84bb1fea18648488001122d004e00381a5000e0c94009802512c600c44098fdb005a23e2012c1a7000a08ac12c90db079205cc2e780250036176438188450b42137c1cd8ff50c124d5c16b80a9258a469a018c31d064900b60d3800521b603449478a1680270c940d385d50b9e171c1fa85d9172212ec25085a10b3612f429f83fb10263f6c009802d088203549728948805b47944264013864a240c01b88d8800f06a41928013000e069c1fa81750b4612ec0748319296e1144429853f2981004e19281a7035216941378703079a05d499086f30062214c29f857307ea12c425e85af102a1e147ef80a927160814002801321a6072c01688cb0fa622e2016c005005a0bfa054c5d50b8e123c3344031800a069c2e780250036004c2ec90db04b208ac1cd833705ae469c7fb92c5092e4332003c1a70d660b042e785d5062217642e3800717221acc0d3802500360fd420a84bb0b3607b40a28021878e02a2003c3250622001c0d386b326420f2c0ba83f7082a00840f680310b3e) (ReplayFast.packedGroup 6 0x3232286ca8d030a32141858c6f098631ec9b2850c8ac32a341858c6f25b60adc608450d857a2f62185c5dd034a2d0c0b983e3190a2a342db8bd9056230442ea8c8d078a0c2ca6c88131fb60e0c9668399190214342b0430b89860c2c63d45d5834a2d0c6428a8d0b6e2f641588c110b2617741f283e30e72322c29f85770b5620547ef917d29721f4c63d869b18824e8c2ea931f21ca0e442f545b7834a2d0c6428593151a17741f185b7191a1ce4645853f0aee16ac40988151fb63f7c9d587d31822310412c93b10e064ea498f85eb8d0e0c4a2dbca8d190a06945a1853f25ca17ac2db8c808bd70f147f0923d0ce2034406a90db1821179634390da8bbb321454681a51686164c2ee94d910263f5c7ed93ab1822409c64683c5251e485496e92cd0326034433886b31902178609291348bbb06945a18173132212f454684c318f61624234830b191a1c0c1e691b90b421a0481387330cf6304499b82b12232030c5ec430b88d20f142c984bd0616065496680d11902166c881430b8b263f6c3ca881310da4854338942f19020c2ca6145d9890e1cca2eac01d002e114a2e7c6cd0d8e08222e3c53525a116fe2c993aa8963162c08e923e826b11a4264840520a6134c26a8209004e12c4954861d02690c2e2ba8c7b0aee322c2b9857915ea53244c885bf191a1ce497492290d46168418545bf99024b940d28b428b6f15dc64587010af22bd40b985750ac33a9c63d4537856e2a32102c25905423ffc10282788a37096405b80e1240114362c88575151a130c2d688131fae3f6c2868b43078a064c947921525ba049406886710d6644d2286c5910aea130c2d688150fe61e140ba850d034a2bd2286c0ad175e39fc6458c410e02160ca1b8a5f0c9e505a284c4ff250613ea282cfdb0b6113a6268910689bb009c1fd92a0895f4fcc0c944a98f0a3f7c5988ff10e19129e34f835b10951266340867b0411125e30f86950411124e8319106891f085c282448d8d5a5054a1b44878c464094321822288fb101c05f849a88f3164c8d885a8806b1b6c78786d4800b001401a4477800a4b5a229c0052905114600292ca889f00149dd4443800a4daa220c00513f510c60029394885f00145f9442d800a244a215c00516f910a600290f6884700145824421800a3a8a20dc00525e11056002863e8803001477443fb800a1eba1fbc00527110fd6002937887e700148f44343800a4df2192c00526310c660029352862700147714311800a49fa186c00520b10c2e002914685ff001492a42e1800a493216ec00520650b0e002912c853f00148634227800a42ea112c005210d088e002907a841300142ee4027800a009a103c73b024d07262bb85911c6e16ac1ba93ac838f15dc2c885e4838b040c42a41b3a1e613f20d8cc631796195c62a41a180020684670822119b506860008223045a35820b0c7070e0217d433440d9869e27a2041c001010635846b782df1a61020e85282dd05c234d2033c5f50cd500b668b802c80cb000411282191abd017e112820d1af9015646888d7055a234a017c00100aa00bc6b6405584d609a4685402f84da33fa016c0551be200bc01682ff041600046b8855d0ad208346c38621036500be016820b00aa37c40008d7100be45e4310802e80bf00146e680551be200b410585f922da382417f8d49000235c438387050ac615a46f385230a12017c4df85dd0c42361c1088cfb008a0d0c0a98d5c80bf379c0168dcd000235c41fa802f841a361a016c06500aa37c46e6805f005a00bc6f38431034100be02f8dcd00aa37c4032802f000235c41cc870300ce091c67d842d1bb63ff4689827901ee09a4532406780aa37c402f8dcd00ca00bc2fc85630e0615a48b68e0900ce3574296850d175100be6dc89c30842108c1238ddb210a379a016c06500aa37c46e6805f0ac615a401680830c3e35e420080d91b0e0cb430d8525005e0722041c02d00ca01546f88dcd00be158c2b48e090c2e020c0b085230a5a361c01781b100cf456467d842d210a376a017cdcd00ce019402a8df100be00046b8824719f6270c017842d0bf213bc6ed82c31a92344c13481c529ce1e620e2c0011ae21c1438085f1038a381c16c86b081073824016806500aa37c46e6805f010635740e38de7040e091c67d89c3029e0c62103c05f1b9a01546f88065005a382404181c71bce0e3c1ca86bb170e0d1431081c9a2f206c20e3cd5d1c120e3c1ca843107ea33ec6c38345048e0c4c5c3408380ca01546f88dcd00be3c446c386bb1ede1e8c82580831bce10c40e38cfa8107019402a8df11b9a017c04181b1a21e270a041c001036235c2016c06500aa37c46e6805f000235c4283802d1b0e036470485090d86020c6f38f6f048e1e8c4e1904b036313b42778e070be2352206cc7050e06187c36a408380aa18f46f8402d8a0e3c4406c802c80cb01546f8805f0e06019428380831b0e08f406c85611735020e0028dcd00aa37c403287070e0a1c0c0418e010c3a06c42ee89cd0a0e1c1438186d50ac106c60008d710bf217d46dc829f1bf5020e8f88dcc80cb01546f88dcd00be32bc0418e010c2601943f487a902c247ec6c341618ac615a40b04065a17e106c6c380651e223572041c005195e01546f88dcd00be00046b887070e0a158c2b4861d010624342ee85df0bf2)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x31c0a685d70b9206f40dc8083117d031e0a680c702f61eaa063c5d70b9206f40dc802f118a020e9ac8279018619a2017c01910e618641e783d707aa221c454906710e9008e1eb839a803f0f2437240198e021b940cb814d0bae17440dd80190046007c063856307be0f8c1e483c7005e1adc0cf868909c6149c0a1808300ce0a4478581511db5020e1e4808311ad031e0d683d5018e26b231fc6bb051d065e0cb866b079a18fa335c1970359067e00c801f033e03aa31fc619035118a61d392b2852306ec79e8f6d1d663bd414888d70252250a063c2b712a10156008801f0bb6015435b80c68bb706f40dc802f04f20152017c1bd037209e4017456382ea1c0435a405f841606ec11583c926b21b948e0805e8a4f06fc0dc830087c31e1440a85c6874b0e8c7f4870c86ab407ca6242e58a7e492a156c5390d7a1bda0cbc175032d09a67358f07029e3b5a133c5930a7e09562bb85aa841b00b475341978e060f64800414d805e0152032c58b031501564d68679113d00be01783cd1426176c01783cd078e174436b825500ca0f241e583b103760064011814d06d6050c02a8599041a241c35d81291dce0a1c1448196841b06ec0dc86bb02523b7c1068ee6829b06e40178065037e0c0418185db079a0f1c2e886d704aa0f240dd814d04d2099c314890484d306ec0dc89070d760d5479d820d1e35099e15686ad021a1a6c377891a829b00bc03285c9202605341e483cd0796175c2e88019003e1a2431a845901d6128212ac065005e0f1c0df81b912520954485836b06060c04356810d0d36265408f863e84ab0f1c1e482ad1285019601783cb00ca0f2446b88d3056221d2032c065005e0f34509406580ca00bc1e48255005e0f1c1d8826712520ac4443426784ce0ac49cf892284cf1bfc0b7888110f61aec293425592420f1c1e4894312821bfc0b7812904aa1e44a1e4255878e0f244a1834b058e0e941d887b305ca1d32041c941078e0f244a183cb0032008c0a1812906960f7c77a406785160a247544065805e0f1c1e683cb0762019449e892311a624a449886bb100a1ef443540658dc2176c01783cd078e174436b869b28da0f2c1e683c7079201941f08a13132216440dc86bb12ea0d346cd86bb074a0d343e282671e35019650388ef1316252c4b783a502de166412a87c4805f1b9449a85c90e02175c008801f005e1b94016866b00ca158c38087030ad2069403386df0aee1a7c4be88db0a7e164497285ab12d2204c2a192e680cf24d403285c90bb61b9438086b10bae06ec0dc8d6f1b06381c134820d04d60f946878df5030a019c0418e2d121119ae37289350e021c0c50c8a01005a19ac0d288fb25ca44244f7466b8b921c042eb8011003e00be062866b005d019637287010bae17240df81b900ca0dac18183010cd61a6c086811f0dce00bc49d93a71165019603285d10b9218da032c6e50e02017c0a686f306ca0192379c91b037e06e418183010d360434377c11f274e22c20a6c36b1c590196381891d0ba2176c0df81b90dae242c35d80651bde0c0c18084f10299019648585db0e06174436b891d0d760f94704405f837606e4032805f1ad51bb629f92e08dd3113422b85008dcf004400f80c48dcb06f40df92788dc325d434f8a0c8dbf25bc34f8a008d6f199c9ac46b58796400233cc2bd126919be0168a5e8ca33f2c0c2908c8c7f4e9c45d461b874e3fea30cc1730e02400230bd0950681182603f93ae8c0f1b4426f45f1879e0964153817307360b441698205016e02f40134477839a0922227d4a11c16386407b8e7285e702bc0568ad485df49ac2f883c904b240047f6844f05de11da14dc3750535056e2bb8b1682ab05547158eeb02b63b020aac2f31c46055476542f382a2053c72342ef87920f9c179844f04ee0c2412c93490bfa17c4286860727520c4c05e82ee8c0f09dc18485fd0e2640049d48643253e19a41fa85dd818606a2286c2a706220a8223bc27b03b2012423b444f8be23fbc1e48fed04b23fdc13c81d70a1a113c0708be48a1b096413c83c90be23ffc3009349200210a486d807104550bce12c85f107920bcc9c7927885e70964286827b079217c417992788a1b011c2f883c927520964189864324d64d2428684950bfe44cc2ee450d879217c49358fef04b2400402393a906260f9c0c28607092217548998be50d0e143439d46078be249ac7f783c9030a096430385c10cca44cc15086090c0e17d430b83c9255e09643329133054207c4023845d0115185e12c83c90c0e199489982a10bea198c2e085f124d63fbc1f381850c124abc64381a9013e1cec2d284b88c1317548d3422184421824117822d1c6518261108f19046238ba110c2210e2d181e1e485f124d63fb4800804708ed17e64568fd9119917c6380870327d917ae153883907e9177611382a08bab005400580c68a1b072c12c928d1fee3e3c3318713286211da26ec59b255111b6333930684c309848ba430b951a14341858c6f13220adc15e82bf18222f645c5846d061606b2236c25904f2073423680e907aa0a9c10282d509b91436185850d035916de356936d286d158626285ae8a1b0614642830b18de05cc4c88a8d0ac2066c0cc850d056e0af415f8c1117b22e2c12c902d26ca02dc05e82a10ce231ec17f81f10aea0524a47810921aa) (ReplayFast.packedGroup 6 0x47408b8167106b049420a43ff895a0ffc1fb4831834a21da417c0a7105720ac2404829834a26a2413c9711047046c44d481d86be1bda40dc3eb07de02b42be848085f30fac1f782f890232cc42bf91988fab0fc41f687d48fff1ab43ef444587d60fb403f84448dbb01fc36e47e98c9e1a6ca4847a18b2e1e8483e94a28fcf102c92947e387721e6a3f0c3eb07da11c43cc8f7708160bfa3ecc3770ac51e6e1f883ed0b2a1ae43cd8fbc8e5f254c9b7893683b71014397869b25f2538432781db21191f563a087ff0a211f160b783f107de15543cb81928f7b17bc4cd47b189a21b4488347af88d2193c99547ad8da244da301c60324a51e861f883ed025614423ccc59f1e651dbe03e835d02d50d0e138834282770f4498f81a50ede04ec3cc87a114891ea61fa81a28f4f046c54b40dba63e047c06d87a384e20c0204ec09d085e1e3a3d0c0bd0f1d04ee96d83d103324c7c09d842f0596047c02483070d5e1a9c3cc817322161eec1044799a63e04ec21780bd0ede0694522413b82760ca40cc876f263e06941e880b7013a0a84522413b8ede4c7c16580db027602dc217476fa63e047c165836728160c040009303013a1dbc21791868f1f461c20a4777a86e1ab49b1476f85960d9ca058c79004d086e7b38e6d04363d223b2c58505ba140a3b1ccab197d1d7e234866b096205cc2c187010ae21b5c21484d507f650ea3acc1730b4603a436b842928751d3637990210c5101e62bd807880af39fca0c80568e830fbc1f887668e5f16049d38f1f021a21849a7911c8e531a8c16e8429012d186630f832d0c3235a492f836d0e47160c09a443d8aee38e4402403d807a10f238bc3cf06d2488a38ac3c721da48940f783910d664c74151468f87720e8c9e8857707ba1bac3788df92935198623481730b461624380857126ce03a43a1902525d219843478429237a124427280648de715d403c46a5879a161c00841b98c861a92008c011037100660088018826b004409a42238022088a063c011018d16c600885b08933004424c45cf8022173a243c011090d17c600885f0800b0044002445180221142377c011266d1106008844088630044218428580220a12217c011085d10b6008842c8857004421544e180221382214c0110851108e008842288430044210441b8022106a20ac01108290a1e008828687f700441fd43f780220fda1fac01107e90c96008832485ff004417f42e180220b8216ec01105b90b0e00882c2844b0044112420980220822013c011004d10f653885f30eed05368b5871a80230534132801085f715d417d4413a45a104c7d4843d1ccd084671a8f3d1e3a0844727415d82ba4f5c78a821f1e611b9e35990190e4d1b867eb8fdb0b321b840c946e5824a4f7a370d10525b90cd61ea802e812f07c407382a480bb0cd444c400980ba025c00446df85a248722f3c5e70fb11b5e2699052801f003c00581488d6f11542a243e187c2495a2d8c42f25b5054e1d087c90f963f6c3c285b102a6060235ac3cf07220b4c286429587a60a5224bc001135511f62c4847c891b160c24642c1873a0b0200dc591003510d60ba93e883d710d40f5432f87160cba247c34b17d9016602c848e837f06fc24b4679808246920e2c047038919ae2c394c88c3317dc87a426f871a09ba2fcc30b15e9176e32f9316872f00046b842858e020a12147c3bb051d0bd61cb82f489c30f4427045d99912282a2ebc3d727e917461de939e885b0f4c21645c98bea4cca2b1c35716d1149e1ab8ac085fb05cc17e42ed80020bb2200c5f527fd0d0e000932285230ef4617428787a61002137c3990685088e2ce85cf0e65001e0c68007035904d62ce8019879a06e2003c5791586088c02a84b102e615cca6480190e023a9c00384050992446c8dd80b90cb604d42d08ba725ca2eca003c055044615cca6485470a7e09842d788131fb642242df800716f109862628b98800f14fc2d788130a8a024c00c8261172e2e0c00380c71735098603f8e6b07ca1ce45d991531715088e02a85750a8e088c5258b950a7a16bc4098fdb1fae16fc5ba882304c20f14a218ba484c342245c292cd03262e74092859b298e2e9496e86b322b9088e02a8575003215cc8f38b8f04462e749728ba5079a16840dc42238aea15e455f91e7171e01540b980190e0215cc268854314be4424883846f174a1b3439c8222837b13440ddc5431ce906e639c85d904dd067e380941c832f42c414040c789be1a1c130832480bf442410640558aee2ec200fc7ad0b5500460a685d70ba206ec0de81bf0022007c935805f00aa0064017868907c621fc0cf808380ce3afc1438f4c80ab4d640de81b904f2015406185d70b9219a202fc1bd037e1c0c1e6839a80ab28340de81b904f2029c9ac864f21f2231200fc14d26b2004400f8951056e227a017c7010735007e327814d0bae17242ed802f1366007c334402f8032223200fc0a7018643e445f4011818e05340de81b9005e05ec02a80111366007c3c688632516193c13d401f837a06e496080a704f1004614181bb002206f40dc801f087225640168279219a107c23a849500be06ec0dc808320d6357c80e8d748107359480e8da280ab1c0400f8054805f00bc0a681bb037a06e404183c9003e10e4381895904f2175c2e481bb01d219a406185f88107)) (q (ReplayFast.packedGroup 6 0x67e37f87210b22067c4e98577107216ac475881f0eb64c7c0d280a7105617b44d2419f8aee1c241f583ed01e623ac44b85ab10321fbc5b389c1080a069439f884281e715dc41c405f818e27ac0a280ed0b221bfc46380f300be06941c286c511ba0d7c0cf88e7088a1e6c0868378888b130c418438582e64da41c2889307d60fb488487ed13750e1637f85751071017e46380f3028a03b40b981a511fa0e1402f89de870b05140b780ed0b221bfc1f883ef0aea1f0c40985a909862292079c14501da164446380f3136a0e144ef857510890e161dc8173070a043408f8979159e0d643e487cd0f9e3f5c3be87c72936059c2d786b3024a017c47e88a5265213142a189c8870b16240b984ee81e7051407688c701e60e140cf83b9021a111426886c512ca0d6456787c90f9a3f5c3be949b02ce1acc092859b0a5911162ba8444870b03cc086814501da164437f88c7088e268c1c286c512c20d7c1bc43858986223a1bcc57507d60fc41f785a7102620543e187b30fe60de41c2847f0fd20b9a223c701283a231a079c8c7028a03b4079819f0d8a111c2ba8965073a406ca6987c91fae526c40286b3130e06b4449859f027e131489b85431375111e0a280ed088b164442240f380ca029c380859102e603cc75389a281e7144444740ed828a231c06389e701da0d7c41340ed81da1b740d640ed8dba23c444d811b12e203b42e8898c81db03cc44d86dd11e20f142cc816f0dfe0fc41f780ed088a1f0c3a087c50fd61e44092814f268e2534a34859b122a111c99389c4888f0fac1f6862d088d11162c2889b09a205cc24492530a06271410684d10f2e275c50184c10e0211142cd8a5f08de1fac1128fdb0da650f4092852c891316140c584d102e6122427f84ef0f2e280c3808a5f08de441c337c6d3044913be9cd820c891316140b9854309da1f8c5018797091219ba076c0f30b0a226c36e88f102e60fac1f686e701da1e5c50187010fc61a8c3548a5f08de082436991d709da3b42079c6dd11e205cc08684ef113603b60b786ff0b321d043c8928f07de0fc43e1877902d61fc41f586e701da03cc24089d689df226c08686dd11e2166408f8971252226342c2817307d60fb4373879714061c042cd8a5f08e20b740a08f3309e213bc97483e51e9d1b9e9b48721040d1b76414884d021a05cc373858b104625c444d839d0e020ee42cf84d10ae21b74425839d07721b743f089c48dcf0ee41ed884d021a167c3908a0307460f743e487cb0f9a3f5c7ef877d023e25c40b3812510a61b9c89b485394060fac27884ef0e7e1a7c7c9484d90520ee41ed872110a6280c39f83a307ba1f2c7ef884d1bce150c016484d82e6226c08d8971109a1f4a429c3b909a2167c3f188230d3625c456787cd0eae1bdc35986bb131a04fc2964145828a27f2416c04b24a520262a191068fc701942c5941529211bee368852c8d8b047c2468064828b1bec2ba89db0d8a231c37d80c7028a067c3f148038b3a134417f852c8fc715d40b98a1b0532277a37dc0c7118e051450786c5118e162c37d8135034a240445583eb07da164c41c85ab10321fbc5b389cf0a8636f237dc6fb135d1d9e2c584d10d5a047c397c54309fd1bee50a83610cc2164c45088f7057a0adc39746c5818e27aa2dcc58b108105164f589fd0d8a1d9c48081a5115626e42dc897f100604ec4f1814513351b164fe876711ee069436287090e891b16381817307da033c3f190fb0c5f161460745bd87b21b4499c45bb8e8a1cca2dcc5770b7a16ec2dc869f094e0d6c3e983a50d8a217443088090eae1f1c41686fb0b5e0afc262862e909b3a9c3cb484b8a86271241cc3f107de05bc2c987f690074e8c5048767120220bc40188aa905f136409b811522a9200e50487671202167c40187cf0f8e16bc25e83f72205200e15b85ed12b6266c1fa92ce8fdb13145b385af0fda205a3b3c5930ecd1f8e963851d1f391f5640088170b5d1e6e2ba83eb07de20bc03247978aee15ec4eb476782de0fbc1f886fd0aee1d9c40a8254818f031c463466187e20fbc2d587d510260dec1bc87c2818f27f40638797025e049440188390fc6260c09d89610cc226d41aac57706aa1f4a330c9a302e61c042588661109a26e2330c79b078619844a247e3824a04bc41c884b0aee283c09287e313b612c43808173142a21362d290fb0f431e84829484b8b1e21162d5881f0eb60fc41f788450fee0dfc1bc9300908b0e041bd930090870fac1f883ef1b6e36d43fb48398b1e15d441580a7263e210c403895f07a2220c2ba8807014e4c7c2c280af10722492421c0a70b0a260c44783d1015e24ac41cd2df0316045c20a482b8aea144444788890276220c403c39d06b21f52401c0c70f2e06b23eac3f107de007c1bf83810fed1e5e09581a511ed14461f583ef0aea130c41540c793fa231c063851111ee06944d747818d361ae440e451193fa0fb41f8858f0a22200440b85af100e1e043cb47a189aa0fda3cbc36102d203f445040198b060062063c3ed07e2163c28888070f2e200c3f7816f0f42064c97e83810faa15cc2ba8577018d06462d086a4818f064c1e0943d0322285406883eb07da031c41c8b671082255c4ef89c90b4240a2420c5a10031031e4da8983128a268c33580c69073224c44488a50cd61ce41434837821a) (q (ReplayFast.packedGroup 6 0x32023d7c7af1939201e5d382bb17dd1fde61482b5174d1a5680883370d2a24ca03ccbaf204201e23fac2bd19391fc661482b719391fbe32793bc8fdb103c28044118e06169436b84108fd715dc2d6901f22f91fa63c28fd4869b320c1a68c5c8f9b13149214233846639023aec5930eba16fa3d7c2bf174d1c16382905e8b6b1c1436b427f82e6030c9b2839b0b6a09fa02fc2bf199e2d645d380d918c23202004c05f00111d1e02f87468e93017c3a44711a7564224606461181f639da25bc4b709aa0fea0f2c1e5198d136e1e891e30f5e10bc2b6839919dd07963e68aaf09b6079426184c5197632bc2bf82bd17dd0fae1a7871083cb1f340f282bd155d07963e68ccd03ca18443f480e907aa15dc96a8bef199e09641f547e9955e0adc61447cd83ca32723e0d2af269a0d9c9c147af885e0bd4329c47119dd120605383f9090115fe061862c89b707940d741e7876a186a0f2c1e5199218440d28aaf161615fc08d90df18b107963088ccd03ca194c0d283cb0d0e03a426f902725b60a941f282a720ca19dc1c8830503cd0fc62c887bc83cb33343088653034a07940f3cb0d2896316a0f2cb0d18522abc0f284bd0986131465d81e7195d079655787af0b4a1c0c0ba853f0b5e20543c28fdf25822cc478f928b014e043434d864f0bde496c9c18fdf2516193c78f869b0f0a2cc408692c1014e2abc5d78cbb0f822e9c82993d907e2079403e84db012638f23d7c53f0f9a12f426184c517de32ec65787af25751f362d788150f0a4bcc5f747c5880a1514a4e4035a69200d2329cccd0c222abc0d28ccf0aee164432984c3098a14fc5868cbb195e16ac1f888148ca716442bb86530b5a205429f924b0f832c340968c8083cf1604202911b03ce46ea3dec53f24891d062618cba8ca715dc3768b0f18ba1dfc32946ed8b2216b4345c8150f0a316c92b8b0c8ca715dc2d68591199d03fe14580fe8c231bb40d645e99fb60e0c9ee83cf18d9105e02f83ad078a15dc2d680d7102620547eb8fdf25ba52e4387868b0c2217a432984168e43402440a46ed998e1c8493581a90f7a33345ac8ccf0e82164c2bb86ed0aee14fc64085ab102a3f7c3e987c118b51d062bb83c90dda1d041f287c48f8707bc3e147c58b2615dc29f8c810b5607bc201881501a23f7c91d87d3024a51fc62d47c3880603449c947bd955e33343de8b588f830d9478782cb01b51ef613388131fb616fc614474184160f9ca3887408f4b0d8c3cdcf631c9e48247ae475581aa0f043aa47218e42331a39ec1cb1fee061439e4721999a2d642bb87210e76419c1338c81102a1b047ef87d318b51e365f782b118511d5629f923c8e8315dc5c3826706d620547148c3c8e5f15dc3d282668e3b4edc84446f18f424342330c671205d11ee3a192b68213042423d458d8e724af207cc53f01f115563aa87d2893f042421c832f08f701cc0a443f18f0a3f7c960928b014e193c98443ef8b061c721f5d047291d09563e4881310ae0f7412a86f114910e1e2c586670fbe11a4061936509f2127a1c0c29f24010dee12c846c85f3045c7e541838d660494010416da3ae297a07cc361003d017e02f919f0f8a27f402f857907e20fbc0c18a0f0dfa05b43fb80f90f860dec480879b02ea22ac17c89e31d4e00b42a184c903b50dee0c18a0f06f646a402f437b93fa017c2bc83f107de1bf40b687f70b1e27ac1bd81750e063a9c4ed437b91420be602f89fd0af2130c17c418380be27f42bc816d07e20fbc3e2818307d600642c687f683071f143e180f9120205d438089fd00be060c75388ab13c6130c2d787f51035060e3e1805f13fa15e40b683f107de1e6c4fa85ab0fee4b8c409881507020dec1c3897f0f721e140c086ad0ac604343de40f980be27f42bc859301f2060c3e288390b561bf41c08813102a3c4c7ed8785024a479c4da812b1cfe42244f88979132e1b44010418381f227f42c987c300be15e40b683f107de286c37e83af0e5e15543e08741107204343c68861102a14bc0c18f1f0e1e16b4053847b0d36193c25e906113c503e64fe85930f86017c2bc87c5107216ac1c0837b102620547898fdb0f0a060408680f91cfe42240a8897f1336198435685ef137103e60c687cd00be160c09a80f88fc3121c29147cd831a1f0c02f89fd0af205ec3e2883907023c4c0d583eb025627d23e2c53f13f90fae2c183eb0e721b9c6db84ed1bc91f0e4fe859100be15e41f883ef0dfe05b429f87f68f3727f42c7859113e91e5e33d82228f230d94177472f80be05b41f883ef10211b9e39c871a8dbb263c217462d88d24c2a2ddc4d10b4a14b2208c40f0822144624c87a1287513be371870c898311a4264942e89131d14093447f8b4216ea02fc05f13f9111e29783ed0366441a222c4691f96132426a847d07ee418a1c2c59f05fe068a1bfc4c92655067e26884dd08d23f2c8e2908c828b187c079c0c70c6d03b605c80bf004d031e2fb85f52921017e29f80c7118e0514076805f01e615dc2c886ff07e20fbc41c819f0fee0dfc71b86b30aee16ac40c87ef07090fb62c284d10e5d0e161f583ed106206945b388e306f31344404419f8dfe15dc079859107e20fbc3fb837f1c6e1acc9e88577111e16ac40c87ef09a20fac1f68b671012267a079c5770b221bfc0cf896b01e623ac0d288071349) (ReplayFast.packedGroup 6 0x8943cc852d0a5e150c27886b30c461b4c1b686b501ca129404586ed0772526c436886f0f8e1d6c2d784c5159e313a35ac5910b3e068c25083b1097a533c393410ba5be06b4085813707e1042e0d6859f0216068c1d8839589a2167c3cc852d0a5e1acc71b410ba5be161426881ad0b3e05cc06f80e507ee0b740c5810b072a0b442b886b5094a1e642a191c706da1bb2378c0bd05fd1bb60aa84c519211b8612c93e68daf0104032469989ae1a6235ace750a5a14bc359850a8d532d9473a468b89ae441a1a4c39d0691194e90080268bd702dc2f5460585a200ba2e8c671226915963a192e8887b28cc21e8a348a430a7c1cd44e184f20a042fa852087e30fdc09e838385fe0a7c329428f802206a4008838302420794407828e87df0dac9e0438383ca04841f7431f802206a2090ccc7155e004402f81e50e7204845868bef07e2333a147cb0d199e0c7c62d412180be0f9409082ef07c6079439c8011155e06a49358cc704b21c041cd828f0e0a0e0c7f587410d1653621c1d45d20e630fa147c56523861f7a090c1e5002206a409084e100be07940088739155e0a3c663874110522c34376843b18b90a3e557801100be0794090926b07ca0f8c38082cb217a096ca3c83828243331c557801100be079439c8b0d02421ffc3338579199e1bb425e92ff108504860f2805f0e720044557828f024215963a08b0d1976536440988151fae1e1431487af18b90a3e0088aaf03ca017c14783e50aca0d3413b94368acb004402f85d503520f8c0238119029210521a6d3e31ed20c22147c7390aca0d34090cc59184e332c63f8cb916160e9c31482c706be04841478782869b174436c83e5161a32ec4088e89069a1d3462d45d1961a02b465d456587ca0e0e3fb815783963fdc140871326f504161ef836b0ed900460f2805f0b16055c81292e90bfa2abc082801100ca05cc38088070fee02f413a9177079205341cd82fd0a1a15941b74157820a07940088065155e055c3a080c3100d055e663805f07ca04140f28aaf02ae524440387f705de1b5a0abc05f07c6079439c8105002201943fa81730e022abc40387f70cc602f413a815707360b441fd86b4820b017c3fa81e50b162abc082812728e22d64640859321121e5443688051082333a0abc2750705041602f87f503ca2abc39c8cc7020a206c5ac8ccf20ce3204a34878c820b1fd402f81e50e722abc66383e3002201940b98701020a52442e88157009218140f0827129b20e6c4098fdb16b216fc61486f1020e159616883fa82af1ce46638b5902ae1e3466794690aca21120abcb590e72331c1f283e3018609ec94694d907221c444098157199d174655781e500be1fd40088cc7286e041639c810529b2204c7eb878d199e2d64a34884488db187412741058e721c4c1f283e300ca05cc06186630cba09dc13a94d90612204c7ed810516b21c442df8705185608241e281f70dc1041601787d705a21bc2008c1e50b162abc0c2846d00224ba4354805f08da0f240f2801125d2162c81285fd02e61c04a3881050736097c394401188da06140f2858b155e00442e886a98ea2201a2e8c01100be0f9423681e5155e524440383f3830a09641778fc88023017c1f2801108da06143fa81e510621c4c7ff8f2f07e607bc124824b25da44e491243f390622abc0f287f500be061423683c900220f943898fff1e5e212c27c86a30d52162c42681730e0204142e8839b07e6097c0f982dd0492021403492331071212e0b9870105ee0e6c885825f1095213625e91610e81212e2c58451086207cc124824b00d21874152483180be0f94008846d079206143fa817303ca2abca48931f022e04743eb8c17106207bc12492ed067648941c882d320e60a8a418d31f0ba220c43a0862d108520c629f85af10263f5c42288308faf1f7c12c87410de230fc08387050fae41cc91246f18ba20e0ea5794d910263f6c7eb883107061bc22e8cccb18b22d5c2e88c7e908b333c40892dc90632d045ad475184b25102008c05f08da0f240f2858b002111b602f87f503ca2abc418838d079a0f1c1f181270e2211b43c64711a95e1d045ac87510e21210e2628cae906320c43c68aae9063061498f8aaf0fea079402f858b00220e1c6638741021a2d64a6c8813102e3f6c3be85bf1062210c29f80f102d5210e1af8c009073132c29f85451d1a03bc75a4381822e0e0416e48318b7e4a3c61547418e82331a415c17308624e3c12d802e8023168400847f5834a017a3f8d227223e5242084c10905411ebe4028c3c804b14fc01246f1a112320a36bc259206d17ae05e802680bf2abc02f87f48a2316940b98701096219ac36b851085f3135417c45e982e61c04378437b8b461d7a02fccc7155e1fc412c87af03ca1c0441585e9199e0ee41bd8b0d074215e430d805f18b64c0c7fb8c81014e0d3c7fc437b999e0794557837b103632ec2ba86f3291e204c3388fd7187e2044a4d45e9835e20ac64f8aaf0fe209640f2870102e6162c1bd8c950de6204c2f48b4907aa1d0c914814d0cc603a428643d787ae09640b9802f0e024ec496293a92692198c21185ea905706b4557936f0fe120a62bc85751605209e03e835d02d1208e331865d041104561b381cb05964c0c9f18c792812096c08a802690370e1c3a047f58fea2fba408cccf0d76)))) (q (q (ReplayFast.packedGroup 6 0x21ec883888f0c6218cc22591491db211bca7085cf044a1cea45fc08107c621d426588a324d6132c26888b90e76160c45ec59b0942225c92c8ff29177002c0e6889b019a188412448b98b3a4d0412792ab0e7d22de0068477222922b600581cd115922d657087d315ad22ce1c8825d067e1b2c10448b18d12082476c86cb23ad1a2e2cd93cf0da21a2c24c48af8b3e04dc14f889e915b03341248631207d22ae2948e7522922d9223bc47707090d360e5834c9143030445048a986820cfc11c8e2485a70d0419f86211e460e44169882304f511de9c18476914f214c25048a58b36405425090630a5a0e9436988529147166c2509063229214b2450c0bb0186218a44fca0505d2148a052c3e310c606a412d80a50b3e3fdc2b68a0523ad227696781a90bd6061409c86de913740fc39f488f8b36128425991d708de223a44cc5c90c8619a439c86888e7f093c39f8248912f093c12485fb149d224e6b3850291230934a77903e911f188c86241b3836613fa446c24121a5050e88a85d502851ede0e7824c8df7136414f82e8846727fc73a422da77e06a2114cfff0df609ea10ac06701ae2dea08bc117045a08520a1c7b70285086e3938eb88427086c1198e4f043e3cf2107c003042608a41078f4084273d5c1098f3691134f349fe46f18b3e03a496d8863026e11c425986f10995221e9708b6e910b01c4034824e813f167c0d1813d01160e1404f844e91070734125488185aa082243fd1f904f1215643f90d30bfe215243fc04b081a16ca290c3cb23c604dc16b852090fb4b3c0d4487b849e166c2688f3314fa441a046c25904e60234021940490f32c8c3ae948d097d21de0cc81a890eb0f940404873805a5352438c39104b651e2437c3e307351e7e0bb879e90c706a41f183848b6716cc140420383964dec7fb40678eba2c941e1806684034864802820104064f6a033c06701ad206e40d8e1f01ee39da42ece6b01e23aea40dc0f101de384a10ac2151c7511ce12e802708e6206a42dc44f030a055242cc83b04fa21560dc866890a74964344484da9ba0552425cb790eba2c8a422c2791076355a421c27323a120ee13e860104f120e65e487271de23ae210bcf45042e399a418c21128b22dda32fc5170d12197c1ca4569a20e0ba62b482e90735206e01385eb014920469d98208900f130c611480382720a7c02e47f7817a518422747f589862e823ebc2c702224a723d7c0cf258e1b1c24c47a987fe0fea3c6c3b3076a29a23b6c0c10de11d8e1dc83b316891d062618b068e7f17ec31a433584b20cd237dc04921991bc61fb810a87ff05dca084081810206ba085c10b0176009a1cac25d04f9008e38182590045045e72382171e6d020604081ad02e61c0c2ce84d10b0a15c4238846f25be0f644018385072a1b341ff8117019e1d1411287e28d6b09f4140804d053d12fe2c992b487e3208c7ff43a58b3a1bea1cac3f108290e0e1b0830186ae0c021adc0950ea109fe32f827e86030d7c61c410f8986325a040c08106022a7408792df07062ab42b2853f0d8a2a141ad839d0aea0e54a528a43076e007a1cac6c5150a0d6c34d84d10b161c040b9859f0ae211c417f92db0a5a29dc35983b50dee3f045674301835a043c36292df09a20e941dc858b0e020e0c04081730b3e15c423882ff072a14b42ba86b306022b3c53f43a581020e0c08786c514f6159434d81ad09a22a4c2ba85910b3e14fc1af85ab2496205c5438757027e4f7c37b41a7a662059a087c3a5034e02041c186f10a7e519c35a8a9d156e2ab45528a91097e043a1d2c1ad034e02041c19467259e14fc2a1873f0d6a2a7455b8a910e820d849c683a50d360fb2378d2cf03591ad62c885ab103e1d6c9258a870d1e2a3a253d25321e60fb20d3c78d0a5e0344040838328ce13443788763094e1db435981a70a59129e253850b15361ad453d44a7953a2adc2538a848ec74b7c2c2818b022e1d8a378c6f1263d1e360d681990f311db60408125071648ec51b8a4127a2290a378c0bd0de11d8e1fb81ac8ea30b2c1a2465f8cca197c104410b8216009a3a6c6d30d963efa180cfd32935020604092f7060108ce119821a8e4f03d40778e948de306b441783f684333e747a38fbb043241da0f5d23103d620ec7ba43dd827a0bfc14f80a4871702dc3784301835a0204417859f25be04ec9c686c5263e02dc17f80270e521e6429785430f1e0fdc1c583b122ba1acc1ee8e370e9a16bc40b87570e4e01d404981cb060e0c0434d83470ded1c9e8bd86270396497c18343dd8aee15d464c82b7184902060408383818605cc3764081810206b41c192db0b3e05cc268858525be1e642978543005a1d3452f85af08e2205440b881f1fbe1d5c3ad87510e4e0f7496780e507ee0b7489543dda97a0f72393cc4d243e329a1eec72707ba2b3c1d18c668ea305cc2c2802d14be11bc2b2869b044a457435986d30ea2207462647518e4e1bda1c1c19925be04f409b83828e9b13142618cac8e830db43938f628e530f543d44727869e0d64621408182e60204388c0c30ddb3a9c316802c8d6b1a7c0e4410b853e43ba040c591035a134408585770aea1ad462b8c99073a0d641dc83dd0f923f5c393853f0d76020463e8763027e06ea35ac10b0aea4b7c2c284d1035a167c0b987010ae211c423782ff0aca) (q (ReplayFast.packedGroup 6 0x1c04502880900a24b6c09b93cd01020f9417783c904b249ac2b5873b005e0b5c2e2813d205e22240d28a4f0de2073411980cc8c2b475c274456b80a202042f280e70c0e0964741870307920f94935839b207a06f413fc08105de181c26f870307920964935839b23de17940738e83207a50b40d486e10d9a1b1c13f808b099621320d9c4d10366441a274c70109d113ae19188108663166c29485250d520cc4313856b1b2113a62c18a5e87d31c0c1f44117a5561cda052c559281e45248834051822e0144275873b0e0213a404083e5014a49ac2688543037a160c8838a5f14fa11c430181a925be05148d28b768c07150c2689107037a04f417f86030816185423144eb81021ce43818051022e13242cd84e907c60f94052926b09a2150c0de910708be29f43968ed9281e11bc54485cf09d610245bb8615a3b613ea301c45923f20242274c11709d2129493586030352345c9f7460380a2098427445d1904609f2274c4e900a202942e881a9037a4b7c8d245d180a2045c2748457089a132404083e307ca02949a891e3008600fc02084eb04f24f8c30a81890dd113a60288117099212f4052926b09d206a4003853f1a2e16bc4098fdb1fae174426885430b0a4fbc8838e1108de219ca4e86030b9d1746591875d16f6538ca1e92150d6604942e844e980a20294450854301020f8c967859b114a0e142388ed9229213a2452c0470096118c452873b0c2b134430a48a587c64aaca2848a181020f8c02883dd0a860144052840b08c613d431b8c690c3e2d9488343dda3c604dc1c2847107b91cde31b84f58bea513a0cbc667032e1f7a003c575000e2c7a279c59d279d08be2b788a51145045e11780a5022e01a4028808904c25182275cfe3147a469222fc19909d508be117811701020f8c02880a50e761c04130926b09d606f2130c199037908be04083e300a202940f5c5430b36119422f92ab2369045e08b805082ab150c23241178a86223a04fcbb51e122b12028c22f0b360294049802d00a218f404f94dd04c211a433387df0b0e46ec279927319bd027e052809f03d6020402883e507c6024c2cd88a1022e00b4935815509d7518441f940100de42f4a1a90e31f5d07ae0408051014a027c049859b07ca066439b81558c7a14fc5cc807f02aa398427584f10e3e1f7c27a81ea80a3014439d48a1812a01c487f4737822e0156a13915c80a3020405280930e72029404f8055010218f4028826107ca2dda028c0a5013e015404083e50e6e045c0284055812a51ba028c63d00aa14fc45085af00fe204c7318fdb00a216fc5bc473787ca069407288a7022e025439b48a78a7e16bc40a878502ea00b4753885b97622b0c5d78ba0813f0294049809f045f21cc265409f8b36027c88194dc813f029431e808107ca229c45e822f01020f94052809f117a113c0d4885b06ae230c5c548bd9d5603c472348a79cc603c475b409f889e18f404083e30b3612cc04f804b03d62e62450cb730eba2c72388c543117908ce0e69404814b0294119806924d61c440d490b721c603ac13c889b814600049f74711814a0664040823300d20f8c43a87110e7e06ee0dd808a8fef1b4c1a041bb83761cfe0e6803f04f20a041c893a506761cec0fb866311651c46119808110ea02942cf81990a32021c1f181bb882a13640dd451980d2022c0e6803f0502172428c92fb22b91466441900f22b908ce052808110ea49ac119820d0e2206a2106d26b09a206640dd820c846749ac26883e305a6166c28c85430466148c73a86d106665004017873a8a33166c93584d109961bb428c889b0a590b4e2688199037606642cf926b07c600b417c87f711360b4c39f489b805a1b44463873a8fef06640d283e3019a093c0e681cf03ee4334459870504fa0cdc411873f8b761cea17cc2f922b91bb62cd86ed00e201bc4428897149a1cfa376c89b21fe189444b4519a4d600b443b806f03321fdc07588030146225ca1742f9a572093c30f873e814b020437680a50a32150c04280870216007417c88628f631b4439d451990e6029605292cf0dda14640428087035222743d84519814a4b3c37684d110ea132c3b588a124d606a42c292df011607d41a086d10da6146445348a189a239d23b5d2cf11861dac9a181a8912733143148c668aaf021c0429439207640f48a1818b24a60e6c20482710aae092a052c6ed117e02942cd8543099649ac2c1870109a215c42a184d1114211bc0e6803f008a01044498280814b020405286ec8d6b160c268925309f6040c38986b4917f1bb40408875117d23160358f32917f0f8c39d859d104a02942a184cb1141209601f882491434254451482580160734412828128a616ca052c4d1014a00fc73a806b0116441c8a4888f1db2503c226886724a5029644784cb010a021c05287b18b0a0e040c546ed81021ec4450926b0dd922f6112863108c51ec643a85cd09a222f42a187b10e76160c45f887b1cea441c318844b028204e446186cb10461ad492948bf8a86113c4618eee8f63150c3d848bd8996113c45f873b118a22f2463c5830d961b4c411873f0e3e0cdc12e8224917b432c2c184d111792316005889c9187050444e48bf8b3a4f3c44e81f5112d173643a88c1117d155e2688a7d00e649ac291903f115e155c2e6903b0d6213fa460c54309a2) (ReplayFast.packedGroup 6 0x7ac0cc808100a200ac9018433100e0852219c199034a51c410a838f89861d046618c7b064f15e4172421595ce44cc39341eb810206941e5805100563b642ad8471070a07ac265821500820114929421580563b640288081034a07ac26583cb08e20e142ad881b10ce20b20f5c21501e905363fa800710f1050e0a688228137537457340898c861874344402b8286020404d802b012601a40449461034a21dc0de402b8136050c2558081005607ac25585c302a907ae1e681ea8057050c93584ad00a202041c781430956026c04a843324d6166c04085170baa0c9c380802b12b10c9e1ef845f22ba1b4c193825d0d1110ce0288081079a3b1c30883e706de537431e81d9000612747d48e671f3210cc2ef409b8286014404085e7013517c684890e304f1179ea3885f08bbf3ea47a28f991e7e46242f344199f0e3ea4a228f988137166c0a180510102106477883cb034a21dc8ae862307ce091c034808b039a0d1401f8281008a0104014820b09560994a6e8689000618442ef85fd212e1e743ed8ed51f0e3ea47da809b1f3110660a1808100a249ac2568419071f0f9c9e0838f27dd10660a1808100a212ac358841902a91ac6358861d0102050c02894710956537431a84f5226620fc393ced51e02053c73346b18286020402894710ed209340e786110a2e17522f8c83f037917562cd9007107e4572111c959264a0f9a0efc3cd0445050e028808103be4f040a1887d06de17548e093d318d117560ef81430baa20f42f8809308ae014404093c106de1ac402181d9234a1844a0385288d63050c028808103be4f041b785d50b3609e41408391071a06a40d18679060e17f440785b28bab077c35885d5113a1ac40a180510102077c9e0926b06de1c9c1a1c3df06851c9e0a180510102077c9e0836f0be2132c2cd87270a2e401c26885430a451c9e2cd83cd0e6619ec11181a91c4e068c42a851d08c51ac6028881a8be301440ef85f1042b124c10a45f180a203d20a1c0510102077c9e085f10996050c20cc61d048618cc3088689068b09749c84143868a17c425184cb03be1754040805107de51c42cd926b028609dc13a889108ae1064290c4e90055106638183cd113e06a20a1c5f10996077c1a285d5010201441f79471278249ac4ac8419112201240e786110a2e14840a181bc8c230f343cb45f1868a01440ef80f50927166c6438471096510de3d793830f6d106601f888c876309f4140838d039a0ec21a2c0510102077c9e083450c3a090c27a8279071a09741118688868b0204028947103be4f042cd834509960ffc0d483df03460f7409e81cd11210ffe120808704f20e341d8c3dd03510d160288214848b1b2c1a2421b878e1c1207ed06f291503d658980fd01ea387a10ac7270c22086a0efc0510b3649ac3fb90e903be31a430e86890e0e0974321846f04f612cc12284bd0be1077e3fb851721d20204028859b0ce20ffc20c81df2452162c13b8311090e08542688345918614b210ac1a5109a08541b783df05f908561f380910762001c10a41df87fe106405e87f701020144015843721d21b041e381df04f62274461839104ba3fcc3a68344886f1fdc015895907fe145c0408051034a166c9359007109a17c404993eb0a5214b422b90628833166c02884190e6e4ba220cc7f721d20204028859b005616cc13e838d04ba0f9c3448d570c46062c2ac90150a46132c22b881a87ff1fdc28b90e901020144a38900710221064a3881a50b361c04914858b04ee0c4412683ff0926418c2a1935f0a5910660408051034a1fdca38884d24d6204428b900721d200ac4ac843703961ac42f8824108312136261830b1986419c5a9443792b2145c040805128e2401c105859b04f609743448ff3030e0614a7783ff086e124c2a194dc9023166c40d851728e2401c408806525d213c476e4811a1d200ac2d9827d0482536a3fbc0510fee1c0c408884d100f201c15a87f4909b49ac2f880931fc606f22f8c5f1162520460408051079a0f9c76387f7263e0dba3fbc0810b3601441e687330cf6088c35983e71d8e06941b588110fee091c31984cb16251fde0408051034a3b1c2cd83cd0e661acc33d83e706d6204411181cf0fee00e48e79341162620860de84ca807306140c3820b0e06099412683ff00063ae47a28fa91daa428401c929a87ff132c251808507fe17aa21bc0031d723d147d48ed51f62428401c8821086d20462618b53061631542c9871c8fef0144381926b0be2086a10cc2191d751cde2c5806509e213443f0420f8996537431e820e8de306f404945f189464fba2b5c259201a1a5c0f9888107f514962ce872d0a5908161e490db087208140fc889c866710e40fc85f085af07ec3fb422984b208a2085c43923fe042a028c56b0102014416b81f187ca0bbc93583c904b206a40f8873b005e13442a181bd220e0ccc292451b8b360f2412c82e90ae21b7c07384ad07f6146c11546df8b36436c21c8685260a46dc29641f187ca07c439d451b85aa0fca0f8c3c904b200b41cd851b0b3613449f792df08de07c407383fb095a0b7416a822b07e6200c36f43f3a07a4b0c29641f18a36436c21c8685044a52443f183f303e20b72363c1f9087114962cd856905d2154429242d780a202041f282ef24d615ac2cd83c904b203a49e6873b05d2))) (q (ReplayFast.packedGroup 6 0x5e427441038b36405425090630ade214c39686c90855029604083c7201e0cf4099834105a2230c0a0865280db014403680a502060204036805100d203ac0518875286a49ac2cd84cb02aa43fca668520814b0294028810300d90556a1a889921fd0296028806d10ea132c376406d90ea01442e680a5239e08dc11f92fb27861704036859b0942115c8ce406d80da022c01f8041035201942d940a58b9a058443a80510102021404383e324d606a4052815508ae1164125800103961bec8838e7500a615441cd827100ca1cea0aacd2302a902960d4926b07c61c0c39c815508ae11640528557115505560429015111e08bc22d903b207a055412541bb818e18d20b0c4cb0b9a01449af88a282bb166c250901520c6214a0aac74b0315050e5378a3105f629a2085c44b0c3213ea028c081079601440858369027e05540a1806903750556085813f01020da402883cb0e7e0b4a085c0510102167c43a81990216050c03481bd0115050e040805110ea0b4a085c10b010e1462085c8ad05f102260e6873b270620941244051810201440d292cf07ca02244318175021611c4274408984660222085c3cb0b3e068c09e8137034a0f9496781750e761c0c1cd810b10c60f742388ed90d02226496291010d22050c04586e90925050e46088b8821708cc45b405181020f2c2cf81a3027a04dc1f292cf04ba0a7c085873900a1022645688ba80a307340288249007e0224140405194fa40fc7f980510c420332044c1cd1106092404480870429042e2cf81a3026e04f414f825b259e1cec412847680a312845b2852308ae132a015c9592649001e0408051000e45dc12c802b0216050c0d4814da6ca030c4224143800e2224085c02b01020144003917700c70f2412c869700c603a40d4936501864144000879f07f5018e1b582590d2e40341e490db0872042c312823505aa0d14104405984b209cc0a1402b8102001c1e4805901ce018c0a1802a8137096410d83c90736052c04d822b107610a20a1c259108621fa015c06300b20204003926b00a2141c015841f011e09641e4839b01d2039c07091770352050c04d836f25a609e2047c95902c233ec6f88dcd072e08c402d860d011e44ea0a1c0e901ce03848bb83c904b20e6c0a5809b045612ac5e440f58b3645dc1e482590446527c9d8827907f6061c26c8543151100ae031800700b203a407380e1010249ac028917707920964015802d0736026e0d480bd0bd6110c168836e80c7001c02c80e901ce0144813808124d645dca38836b03521b8404680630482022c9469051031244cc1f6408d84b20f2407487010b16146c01740638102001c1e4825900b203a402881a90dc20fec16a926b28e245dc1b582e901ce409c2cd8063011a08ac0f98235047a4b0c1f9928d073637c4704806f03123452046c4ab085218cc0aa4063800e02041e4805901d201440d486e124d651c412c917706d6409c015802d030e146c1cd40598102001c21c805122ee436c31280590e9e0f240de806280df1c04914858b0285018e046841c80b30204003843900a2409c935917707920964083836b04760ba402c86df134e0e6a02cc0590102001c21c805122ee08ec1b58259020e49ac1e4859b134e150c44f40598102001c21c805122ee08ec20e400780de0144003808100c6026ca1280588137167c0d28093013601a49a5887708d2130426491d123f2101c24d82810ab2199429686110c46197a04dc0930796167c0d186792101018e04d8051000e018c26485dd1791026e0288081000e0f2c106859f0346206c09b813d0ed901d60b9829880df016404080510bce018e439800680b3001c26e887280a7021422b903b1ce900ae265809a800f020402880530d820164031802b000e4faca1284a124121aa2003c0590102014402986c100c600ac901800701a227fc0de8446800f018c0d4808100a200ac90180530d82213402c820124d603d440d8ed9099606140c3856700ea01bc003407581ea115422584fc80df084c1a1815c80cf12842cd8455028a4672029c05300b2018c0339461269601440158081240603440a6946124d601d41e383e700de06f203ad21906de10ca033c05900c606a401584a1281e019c904941f00d61aa2033c02b094212f402c806301020144901881b00ce0f1c44e88c307ce44d4195807480cf206c100838f000f001c591853f00ce221a037c06f064217c424b9434888f132ca6e863d029a399c1188fa888670844a2b8b76883b132c07a438f86de0804418405980c606a4028808100b20a161b594db0e7909de914859b0d52441c10c8a7d0aa20a1424b863107be093a02cc05301020144a38806300b2040e4ff81bc80b3018c0d480510056014c2508ed90ace156c238846f00b209dc0428087089a115c01386a90206494a13bd229103609dc2a182198b361aa48838a7d050a18c412640598942107c02c8085010e116422b80270d52441c0818a7d088e086202cc81b030a111c2a1885c80a70144031802b0a0e132ca6e8fb31072085477890e31cce014c0388f991e8a184c20e916700b1085626584a083d71b2c36984ea80c7014404083cb07ce06940f5819901be085464388210102014401592030de2082ca388247047609041c78fb31e023a547d48f45000647dc305828900c508560f581991042) (q (ReplayFast.packedGroup 6 0x14400180810b3603ac02a92b709a2160c407902500ce4f049438091041e051440440678b064094331871b101e1344380926b07be0dbc0f585230a5a13c422f88c300ca21f202ac0eb0b3649ac02880030102134402a8543220e019c9e080a50b0a2314a0f406789a2000c028926b01d6001c02a8543220e06f404083df065a0dbc41f84dd28ce019ca038083014729a41728a7680cf06f42a1859b0e6a019c30884090d5e028c2314103951a4b8451f40eb800e000c52840a58426476410840a38cf2140202ac093005a3a9ca6e84cb042d0146001808100a2134493583e301461cec38085831d4e01ac7f98055037a150c78b910680ab166c93584cb0942117c02a40a38402166c9e78625272e1492033c59d0c7a4aac2a186370bf613d42fa84090bee09ec2808e7d04b6138a029cf9f0fd1014604083e50006001c2cd805114a2014c5bb8091012602948fc4053a4d61cec27484710b061c041f183e50c7a170c0de854308be223c0338603035101462cd808107c60f9402980a316ee024c02880a58a862312051c59b0c7a4aac31b81bd0a86100427a84090bee07142804053800e2942028d1f923a2045c0484039897e28fa001c007000602040288053299651c429f8a8d24962ad2001c08100a2014c9e0859b007251c410582650e060f3439987350cf606a4935883f0b9e12ac25681cf037a3a9c3cc8a5f29ba12e427380030832091c3934053807202040289471034a27fc0de84d1014605cc2cd800700a600b475393ef0a5a132ca6e84ad25723d141448fb2814700e4040805102e6166c38183cd0c5e1cd2029ca3114d2419c53b40398102014402993c107be020402880390096014c9e080a30b3651c40d4926b034604f426885430a4629f4a038ed90942503c2b6810b115e0734043824c814713742cd94710e060f3439987350cf6077c0d48633140a10dc12d8c8707fd014e0408051009600e42cd947102e6069405183e7071a13442a185850a4601ac0528487094209dc226805324a50296268859b0a86148c2c284dd094e061442c40a381020f7c0288039010206940b9804b0b3651c426885430b0a06f4291806b0aa2028c9148487005e128424b821904ea014c0c540a389a200e42cd85430a4606f453e812525be16140408051034a05cc26e9471000e2a242538959030a0e049f78281010a090c23284bd0946020c0a1406b8e0e195201cc8730071012e14283ee807349ac02584cb00a202042cd803907ce4f041c683cd27ce01ac80a9063014900e62cd926b00965374265805101020f7c11d8241048e028c0d4803909a24b7c2c2806b014b128431188528073166c10587351d723d147d480390c1e46cc74a40a3899653741208003048e0204028820b04ca069424983dd008a1062025c08100a249ac02583e7079a132c2cd8215202a418c874851710a64964113846c8097012c0d484cb00a2166c2688585014648a4974865d044a12843f094ef09e23ac2051c051000e14fc040804b03525374265947128ce399c5518a3f0146061476a814f08f20f040a140a3899603ac75280a30501012e003808100a206941ef8aa3014a03ac752804b22ae434a075d4dd0996109a052c08100a2069426583b107ba073413c825d01461104a7784a0814713842d985ff0825014602880a5014608342bf81a8814b014426e80a280d7022c035915c814700b4a6a805080db28840888a6680a30204028806d078e0da405280a301d607dc0388f21286a438c935883b0e0a0c4441184f30e7503ae081806901d617c4935889b0351040e0bc94610492093c00081cf0c620574104873b08de05547b590cb27dd028e02880a5005a040c03880eb24d6028c9f781a882070294040806d06d20f1c028810300d242dc0b090e310761b4c36881550e75040e0168051014a5184040806d06d20f1c124824f039e403c19e834107260b0c43b80a327dd0296040806d06d20f1c0528103010e0214935889d037207dc11b827905020e441cc880311660cfc33187b083730da41e38085113a021c0bc81b9039e07d4369833d02660b4432941f58b3605e40aa820904ba21620dcc24b05021384318882282c304cc1a082332129040e052808100da0da41e3810303ee07d411b81610446471c0dc85b28447471c14086630e750586052810300da1b440fa808106d20f1c3b5833f072208cc045410389960294040806d06d2040c02184a102c21b4c30b41798d96385a0b0c06d01020da408181cf02ba166c26586890c9212ca0aec59b279e1b2424c41038b36132c1b4824b02060574369900f243605e20aec1330682230c13c4103878e4aac0b040a5810201b4052815d020506e613c8281072222cc389882306721a620aec1f503ee0f1c0dc86330472088c39d815d08aa112c19888c30d6905762b7815c8447166c39c93cf0932138426b824483730da42a1887a8207132c03680a503ee02040818f232436058431a81798bea43a439d87e50e3d05861b483c70e721b4431a84e10bea230c4544103805a01b405281f503ee02041b483c700a203340e781cd24d6200c459821b07360824168847303510296040806d06d2092412781cf039a040c052415582aa1b2c10488230729055670b81330ba1040e1b4824f0c6209240e7859b02061154345873b1162097423781b904fa) (ReplayFast.packedGroup 6 0x2ec201cc53f0006020401c8ab502aa30d201cc03929ba16bc40984cb00b2134407a8003034a035c5998151848a28fa07ac5910b3616bc40a8785000615d40658221047a0f0ca6090351fc21acc1458e7310ee14b202ac5f925de2f6201cc57500b2000c0f58591007212f42618a730a7e0f0c2d58055102a28fc3c281a5047900e60f58591000615d42d6881301ae00e40a880f504750546001805902a2000c02c81a5019600e41208233047d00e60f585750b2216b440980d7000601643808243047605cc2c580390a5e13440de86c509d201ac883847104c6154443740398aea07ac2c885ad1026035c01c8b3282a314bc0a840d79fae3f6c2cd9239287a035c96e42478b2216b44098fdb0b3648e4a71943d01af159c37240398aea07ac00180810786530406b86b30ce200e43ae824585622caa01cc5910b5a204c7ed8039147e03442f0943c8487000c02c854302a109062ba81eb0786530406b86b30ce2150c883852903322d9211eca2b25de29820f5c081047a07aa11fc5431d2d08f62618ab483d714fc0f5415189a2441c0de85830e0205d41e58137027e13a4035847104c60bfc1cd840b02a2513417b84fa83d7020461a8081047a000c2ba823f078207ac789423f82aa290a11ec5af102a1e1400180810aea01640d2823702aa2f0491b8ae2847715d42c885ad102a1e1411ccb2b25de2aea11bca2f14ca08d629f85ca846708cc05680af158d08ce9428a2081670bcc51780b314c908865398adf248a2ef20aac2b117f105462c187e681031c8c02cc155010201640fb403182a200c20cfc543033d054e2bc815281cf0f94110405988ea0162048c09101cd038615b80e0846305cc9f7422f874e1f5a116c0490fe1088e0ba841084331c240f240db8722036a10bc3c7217908561db87628427000c147421184b2041a107c3bb0c7d08361cc82f4840b0d5c15642018b2e1dc20dcc70102ea4fbc238859b027e06e496741f7812229720fac3b507720edc59a41f1876a0ee453b405980b2130c001928883d704940de41df8aee077a0f0c5770746007a0efc3a301f107362bc83a1003d06ee1e281ba838b0ebc18788148377166c7ed8fd7032a064c06881250942418c338872b0a59015691e8fe101a201520c4c2e10e35055602c810f1531042e001810a81eb05cc07a410b82aa2a4a04dcc7122fa2f4202cc1ad00b2026c00181bb039a0e8c085818929320ee40c3418994a629bc0c48a768217045c0dd80030136042c3c681c4839b29d415e8bbe8377026c1da81bb0746061a0ddc09b0006016415b82af14c505763f5917d0cae153c3b0409b82162a6202cc15d00b2026c00181bb0772042c0e2ca53073e061a0ddd49914ed057604d859f02ea05740dd8003021607142ba8a5c838b16442d68813055e3f5c4028a5682bb000c02c809b055e057204dc09b021629aa04dc0590b3e05d404d81bb827e4b3c0d780df037303942c584d105ba01ac296866f0fc5026e0858a8715262a741dd809a80b306bc95e811700b1068e9778e7f178506262c887ea830f14fc1b094d682c317b42fc415d856e29920aaca9b0fd629620a7d4b315f905163558718828714fc019c5910065042e00180e70006024207ad22925d2162c2fe806b0cd9039e60c80e185622f7a04dc6bb0aea4b22048d261057a2ef2047c43100c901be8bf863680b301bc02c87450ece06ba046c063049901be0d6806f04c20162037c06f21f61d0a037c059000604f41b6859b0e861d1491a9383035e01bc95580c70c6e020c124845b08b2223a041c1e1009a0124032406f8b160db4037941f00c61e2c1258c17292101be1b6824f1489018e01f86d680b306b43a287430b36000c91a938300c64cfc072805880c7000c09e8743270648d43a2859b00b306bc02c86c506da001c5224059a55606ea003c24b152a093a001c0810006042c1e483e704b2001c031947100b1018e04080030792042c1f3800704b2018c0a6822c80b3053444481a8800f0204001810b000e49ac1e482590e0a08141f3947100b2141c9e680e101ce026c016841f011d001e0408003021649ac1e483e704b201bc07480e101ce06a400382fd2762110c07a802c800f0204001810b01d206a4068902724d60f241f38259000e0dbc370808d07f6519c048808305aa10f47ec83c5258648f4297856880df042c00190270b36020493583c907ce096486d84390d0a01bc02593490e9e401c8ae406f8216000c040825907920f9c935843921b61a141b78235251a41440a181a900de061c0c281892829050e040800302160f241f3843921b61a141b7823520a24a3433f81a525b6071422088650102000c93583c904b2062433494150b8a1574a2a4117827e1b442dd410b8102000c1e4825902160bbc1b2836b285a1cec380926b265e46fc246410b8102000c08581170e7207c208bc00301021cec26f83e524d609fc01185510379042e26883c904b205d444481a501d24dbc96d902f07ca1a1433f873b09d208942c184710e3e14241c286630a860734119863504a1014e7ef805281d729d490f8a66814b28cc90f8a408123290c55b872f1509020e5208ab720ce2a3a033ca4325c22a4202ac671094101467b08fb8807328fc01c83c5078229da001c0810006015410083c700a213441f382010b3644c4194852c80ab))))) (q (q (q (ReplayFast.packedGroup 6 0x15d42d3881504721e4412a8a2a8473164429a85750b4e204c7eb881514563f7c11e812d047108a612c8fbd101a0dd433881c7054e193c11442738b2214d42ba85a7044320543c288131fae088212ac78920122a0a11fc591046e14d42ba85a7102a3f7c4098fd704aa08fc360941b116908fe2c885350b4e20544098fd7047e205c3be8fdf07ca1ae4a0d88b515c20b2c0e482618d36445c7a5810d26aa2af212ac5910a6a15d42d3881510263f5c11f878504430884959423f9fbe08e41b2823d00a6506c510423da83629d211cd41b01d508de2c88007155e130c1098b0d24862fba110c3751f7908166468ccf112a2d82101c5351ce107f65de917d186507560e58203098e0c220e8c6bd1e1a0f9477941c596c202ac61a41bb8d3608120c9c3c50ff506360e285c682a714e4059c6b9298102ae1e087fa80730e8c1dc859127a21a3c12a87cb1fae3f7c277949a800f00e40c680ab02a6001c2c58701031a167c001817301ae02ca003c18d007202ac0038003032606ec29f93d1198106ee55682bd17d5064e06b80070a7e00e4549810f0b5e204c7eb818d032631ac40280ab1935064e0dd818d81ae06b20a9c0d7035d00c61d085790b260edc0a985ab003e00c4789417f9cfe31120aec3b303bd050e2bc92e0827b01f41a9816881af00e400380d7027a02ac661413d81ae001c2c88003034a04ca06bc00716a6035c00380390352330c0c9853f0aee4b843038c7a82672c1c55487bd17cd035e0038b530a7e04cc06b85ae8273043435685ee81932ae473f8b368067032459b4007800e00e401980ab8b3e4b6c26f868701d2128476c8137027a147428f84cb08de11c401385cf01563d5415440ab881a021c31984628067001c01c8003006602ac25e84c3156a298407493cd0b220e7c2508a8d0ce20faa055c033015604e415e8ab48273000c5fc40ab806615d42c885ad103e1d6c0e880ab073e0af421f834f151902ae0e880330aea16442d688150f0a000c05590ad15a2050c18540ab80060752019c003000e00e401984bd09862ad454c859101d24f340d284a1151a08f433883bf22e500ce01980ab0b16001c0d287010006167c0ba80b38e864ba491485fd0cda191482a40ab827202ac0d7800700720634059823503f902ce2ba85910de6490c4098fd7057616445618143044217e2055c139006606bc3808003000e167c01c83d50aea05740598ad5087653645e788151032205c05587850ee61df45ee817f06ae043424584d10b061ab427f939d0a862f8a0aec0030e0200e4003857502b9088609f817882bb2b4421d8143179602ac5ec4139800615d411b85910b5a042e40a8785047902ae0ba92cf027e085c14985e28067001c2ba803900660694055810b015e05746538143279a31c2085ca9d0b22042a055c0030aea4f3409c40338006001c2ba8039006602ac057815d279a322c0a18cd4815708dc2c8853f047d00ce001800700724f34055803317f608da019c2210a7e00ca110c57503ab050c52b41d1800e06ee9e6803882f30da438a41418b220ee407c413997c2050c5e8413586d645da003c1ad028204e40038003098614fc59585af015e20540ae878516be04d411c4141947e04e609c8007000600e42ba8593098616b430380548273001c0d68593000615d418e88151fbe0154a63824282674424a6e4007800e09cc1304007828206b45b08039000620540a08133035205cc1e485911fbe204c7eb8575047614fc59587010b16492c15d8b43000e2c8a099c141147d001e1b481ef0e2a05e409c81bb000e0fec031824903aa0744041400783de1eec083828b000e04ca0ddc59b06d206ec25284ab0ae2147c38b41bb83de041c1428132828306b40dd8593000606a402a80390006035c2c982210511001e36981ef020e0a94a32826f20d2050428e85ff08ba001a142c1ef0b360a94a3284a320e908860b983c90986164c40a87f310263f6c2ba8bf9015e0aec5d9836903de0a140bc86d30516193c110428ba92219341708209018e1e2a144c4c30006091e5fc87eb19a9035e06b88128377204c1238593097a06ec55a42478aea091c55a428583de489419e81250a760cba110c22109090986130859116c1057e2c59229016a06220acc7eb17bd054e1d0815f02a649943c181590a09057e7e883a102a6057c932427f969a152c59342779cfe4bbc5e64055902620547ed878521120152139c59304c315d418e422188ce13a20fecb19034a2d820cacb2305762caa01cc039032a308a09ac58b0269064e0c9858b1981065601c8aa900060ac45f34193998204d466140c9a5c62ae202ccbff1cfe2b6a01cc0590aea00e406484bd098609841328ab314e6090c0fe885710c228ac7ed87c70326069451f41938b260f040ca81930b560344092822084c303242618260819300e41398277019202bc619815d8aea0572064c27704e600e40648a7484ef09cc0018bbc84e7016401c8273056209cc0018bf704ee06942ba875d165509de29f85af102a1e145d78ad084e7098455980c9819245f2130c00314c1090e559917d14c108fe2d788150f0a08fa120cfdf0f0a2ebc90f8ac8806715d4019807924962f6a019c033159508fe977854b145908ee5af917d165508ce2ce87ac844314bc77741eb8aea4b842fc40f596c61f4c59d4081a2fa) (ReplayFast.packedGroup 6 0xadc60a401fa97a14d42c7801f056e0ddc2b18c14827b001405a800707b6017c26182bf0aea080404c813d16c243645d9413d8042001409e813b280504f60028099000e0f6c05a805f0aea130c1008ebd103e1d6c09e80670041053e2c2818b0902140a09ecb3b03ea2b3a06fc535003d034e3dc8562816b026455a409f8dc20fd4108409b800e2aba04cc00507b615d400380990986017c35c93c8813300142ba8007155e00f629a86b90a150016002803d1949012e12b80d3013100f6002803d015200f40258007000a017c9248a990de6204c7eb8df7102a3f7c04d87850aea064c29a84c304fe3ef41ba92b30276053a01ec04b000e001402f8535249215d43a1809f1532130c3798813102a205c3fe87850fe61d5c0d180df015e0aec0d792e924521a6c32780b50bfa120c24286a30106154c36a86b90dee1bd42878f3506be109401e40df959a2f0c3c092e8813f2a642618159194501e61658367281610bc8764067a5be161404f404b8042001c002804b0de6204c7eb806700be37dc0d6813b18dd019e002800700be012c37988131fae205c3ab80210a6a019c2b2869b035a037c09e82590b1605cc1e8802f05a24b7c1fa84da80cf001c002805f00961bcc4098fd71bee01e4406867118de00143a184c3000e017c29a8067187e2e4a03cd41b00f22ff209ec6b906021bda06fc5350d72506c37b835f17f9027e26d819901ca037c1fb82dd1f9901e6a0d83551835019e105836300fa0dcc3cd404b800a2a62010c1af000b001401081a5013e15d40038021002214d42c78ab5098616a440b877d009601e40338bb3040a0dac9fd409f800e00840088ab50096019c0d2857518ca08142ba85350986163c2d481951766205c3be835f06d214d45b081c50256080c0f78169021a01dc032822d049101e615d807d165a0d8c038c12b02d1019e2c784c3048d012e00380210aea01c40338079013e06940088535031a0dac09e804a813f01e400380110a6a1cec02581a5031901e600380110f22027c39d807906ca04f61108156813f1e440258079834a04f2033c071000e008400880670aea163c29a85ab102e1df40858c8d0f2201e2038c00700420044033857500e2027c36c81a5028e07ac59d8b4506be04bc0e841eb8b1e14d42d588170efa204c7ed812b25c2479407a8c42813f1c040d280110aea14d42c785ab032a205c3be88131fb6027c5b08535261e04ac8f280d10422301c07ac35f01e205a204fc58f0a6a16ac4098fdb164a027c09e40718aea14d42c785ab102a3f7c0bd807103d603d20cac8170efa01f41b18169034a04ac5b0418d964a4b845c6413d96f602ac592410b825e04f207ac1a501e901c629a858f0b5620547ef88170efa01c408588131fb6069407a930f23ca03441088c3706aa301a085cb8106aa2ed204fc09f23c901c603e8363034a05a409580f480cf15d40038021002214d40338071156e1c0408540718aea0d54542813b00e1019e0d280668217163c29a85ab10263f6c0d28a430156479453b809f81a20cca010cab500422c64261823517f101e615a8c34804315d455a82130a6a130c2c785a9102e1df440a878510261ee403c8021013e042c0ca8af9158a06342934195a566217c1ba8377021a158c5c683ef06d60d320c6c3ef06d604341a6410b80fa0d8c0b4812f1919027e2ba809e804301e42ba8ab5042614d4261858f0b52205c3ab877d102a1e140858365059600840c683ef02ae21c47c7418d958a04e442f402180fa4d541b1810d02d217bc092869b27aa0082085c5750426027e29a84c30b1e16a440a8785163218a463240798aea2ad410985350986163c2d488150f0a204c3dc873b00f2012c04f810b1631027e1b282cb013e01f43d2410ba5662ebc1ba83770ac6323a03cc07916360d545764079975e224a038c5351486019c055879114ed001603c81a5031a042c038800700221bcc4098fd71bee15d40c98b43000e00442ba81930de6204c7eb941b166616441e3880d0ce206540bc81ef03da0a8c152825f21c200140324071800e063408580110de6204c7eb8df70aea064c5a18701002205cc1e3823704b20ccc017821b05a22034338822b00e207ec11cc5eb07e108de0c9941b166508860c2834c831b069400385750022064c51f414b8d864512085c1a50216001c00885750b2214d42d588151fbe064c11d410b834a001c00885750b2214d42d588131fae37dc0c9873b28362ccc185917704b205cc35c880d0ce208ac0a5832b1c1101e611b85750b2214d42d588131fae37dc03c810b031a17e408585750b2214d42d58ad10576204c7eb880d283619c4561822115bd042e2ba85910a6a042c2d5422182f221dc915418d8aea164429a82210b5501e611b857500f2130c51585c7102620547eb87851bee39fc5468a810f22063203cc07903520f2c0ba80070472096401780e9093e4b6a11cc1a9046e08e42ba82730479055e0ab804a847b164429a85a710263f5ca0d8ade847315d411c85910a6a15d42d388131fae198440642398b2214d42d388131fae0632114c181021a1ab488b418da83629ca03cc23700f2130c559818d145501e611b85910a6a15d42d388131fae37dc1148a8d0bf201e46454229846e06a41e5823f0472164429a85750b4e204c7eb827304522c5a11cc5910a6a)) (q (ReplayFast.packedGroup 6 0x169400f84c30aea001c029805f0a7e163c2d78813102a205c3fe87f30eae06bc03792bd011e03a434392db09be049435985130aa6133425d847108de026c05784850c9e524434d86ad0319026e359809b0e2619b40a79345023a16c204dd491286e1a6c40e8bc2811f007c0178053012101be3a290270121014e02a81a5000a01542d280190aea001400f80550b4a00bc02985350986163c2d48815000e01bc04780e9204e4b6c26f83e51d060aa41c8906526ed023e00f800500aa169401780530b1e15d429a84c30b5220547ef878503fa0ac45688baf17ed022601a80a104c6322487d406f9fbe1e14261857500de2c5c3f5824080a7001c00c81e4805f03d40298575003e084c29a84c30b1e16a4002805507b2001c04780bd0b164af401786810cf61cb4044842108a252544114089902e1df440a87f30706162c1128837292201943278823014e134c04d8482805f4dbc26182130a6a15d42c785a9102e1d5c3be88150fe616941ec8703264200bc006936f07b205d42db9437271a1e3c1a3837105da04940b4808900ee1f02017c6b3042614d41c186f70d3652443278175106e019405380b70ff2120c0178a0507f2518c0728764817b014c0d7408f80aa014c09e400d801a002c05e808e831b2074624413d80ce06ba07ac053003e084c02a8005000e1d1496380cf0d66188c0d780670db61a3434985750a6a130c2c785a9102e1df440a87f310261ff4637812f0a4e144c0868553029d01b603b824e80a7001402a813d000a01549b78055034a00142ba801f042614d4261858f0b52205c3be88150f0a0154029806d01ea4e0c2fc812f02160d5c0b4885b00ee0dac89e40f58e064c0c040825d0d5e1a9c216406d8aea084c29a84c30b1e16a4036881480a700142ba801f042614d4261858f0b5220543c288130f720154959885f175e0dd41bb810d00a602d42b18c8a80a715d410985350986163c2d488150f0a2ebc02940b5814a0d948e94081814a0d948b74055803e06b400280f50aea001c0f285350986163c2d488151fbe02d4002823b0aea14d4261858f0b5220547ef88131fb64c3c09581fd204e0f9440b877d102a3f7c4098fdb00aa05640c682bb010106360818b6c816b001405a80f58b7206a205ac00501ea02d453682ee816b00140d4800701ea05cc2ba82130a6a130c2c785a9102e1df408f931f031a051c185812f02160d5c425836b0169063616583650f463c3a081c07d263503d60d48173000a0f34381800701ea096401186870d2a137a07ac0f516be15d410985350986163c2d488151fbe040a07ac575042614d4261858f0b52205c3be88151fbe204c7ed930f025647940c680f51809063690f8c028207487c59c401f803e2a6204dc3f90a050266165811f263e4fdc1b38776803f001404c801f013642bc0814159879a1f0c8bb4099803e026454c8005000e2abc2dc81038aea163c29a85ab102a3f7c121406f84ee39fc0d8928a80db3f7c3c28053243e2ba200fc01f00da01bc54c408987b2169495593212092174c9a281bf060d01be003806f034a15d45578535020501be00281a926de00148578007000a06a42ba8aaf0a6a163c2d588170eae1df440987b9151a04bc03783ef258e29443598353063605640b4406f955e2a3409793830b4a0f34037836b03960224869824b0b924aac33488990ba64c82037c5a5079a29441a9816702d2043403b83e516ee4aac0374159843e2dc205ac1691dda3bac03b86b7255d01b600f80050aea001c0368aaf0b1e14d42d588130f722a1c53d92e1146e02d41dd936f14d502d6163856280db007c036809b016a069429a8575020502d6002936f035101b6002800700da16e45578575034a14d42c785ab102a3f7c05a413d8b4a0062029cc6324ae2c5a00fc0050e06007c16580530f223fbc21a81730355014e00f8575000e014c09e8aaf14d602ac09d8a36827b014c0d740eb9fbe1e149b040a583961c0c981825b07a60b2c0ba93b303b2075c192842f26420d6c87d40538136014c0d280a5147d014e002801f0136014c39c8e27050d014e1b28a2b0aea14d42c785ab102a014c55940a58aea02ac539401f800a15d4003801f01322a643818333155e03442c785350b56204c40a8fdb1fbe47940d285b9014902662ba800700da2abc2c785350b5620543c2809880db0014003806d155d007e003801f01d62abc09e80050aea163c29a85ab102a3f7c2dc81a5016903ae00f809b01d604f61af8a7a81d70014036c06d0351007e2ba8007003e03ac5578a6b0156019c51b40eb800a15d40d28007155e14d42c785ab102a3f7c2dc80b5814a02ac075401f800a15d4003801f155e163c29a85ab102a1e140368099944e39fc53d406d8b4a00642ba858f0a6a16ac40a87851502495c1aa8a2c803f15d4557858f0a6a16ac40b877d102a1e1400f8a1f1cfe28ca00fc0ab00da080a002c005013202d400f8021857a2fe200fc005016a001c1ed805f09863af440f875b057e00840bd8099027a007c0ac940302c209640b983d526922ecc66a86e103961c0413d93a90cc60fd4286415984b2130c75e881f0eb6204c3dc8575040205cc0ac83d5032a00bc162818d18860ecc2b14195831a310c2f68c66831b0d241854159842a2b3c59d401f87b6017c2618ebd10261ee42ba801f069e) (q (ReplayFast.packedGroup 6 0x205c3ab877d10261ee429a803b1452042c35e835716e22afc18d81690c560dac0f1806c807700140098019000e07940199475298a20547ef8f1f0d364a2c32787851662043496080a70b1e00ec92d8132807714d4a3a94c5102e1df440a87851552042c42d4033a8ea531440a8fdf0f0a14d42c78c7d15de2a2c92292c116624a2c78f8bd3014e0434327869b1ffe496c60582b5170900c600c800703ca004c00281a902f617e404c85350062026429a94c50066204c40b836b0f721df43ab86bd06ae0c6c5b8816903c618ac03640318a92068ca1940198062001c00c80110a6a05ec009800d000a00ec2fc8c55058e034c64b403b8b160044381858d0e721b9c0a3809924523c1c2a284f109da107c0328ec31df2447c01d83fd1dc21f743a980531dea0b6c90883531875014e91485fd02e60dbc105817104ca525c08286470cd900c60028031000e006400880130b1e043c0298c3b02ba315a029c183058e034a018c019034a001c00c80110026001401840338a6a4b84a628a3b163e01bc40b40318a6a014c0188131030500660098005000e00cc06480f5001a00cc2d2801881930e0c064858f0a6a045461d8ae5188a0ecc0e641158b1e050c163811501a70ecc1a480d30f9104569718afa8193032458140af8346152497040338026001c00280af0b1e14d40198141022a4a440a1d2e315dd050661d814315c90456088813115dd02be0a58b02813304bc0958b3e80a730ec59b888b18ad004e029801302760014006801300a6026408a8141028a02bc0a7cbe7057a2aa20a2c06703ed050604c8005192d027e0b9802305a2027a08ac099001a0014003805f021e045440f875b25aa050462b802f184905062c7835503be0ed45ff410f988a0d5464c409980a606940094053835a043c0098099000a2d4c002800d0026043c1b28053022a204c7ed92cd0782163c0b98f0f1846056406d4115838a5312087c1ad021e004c2dc800c821f004c0068005000e04540f2810f000e0014006801303ca0454a6288131fb6050208ac1e5038a531440b877d102a3f7c4098fdb0a6a163c381803102561fec05591e506ea034408a8c251556040c5d1812d86d2056208ac70f06aa06c41998bfe821f15dca1994290582315a018c17f166d004e0068005000e0454018810f160e1c0c1e985791976163c00983a101f20ed498182cb02ea308c21a81d705720d9c5d04013992e1c0c981873900260d94963864b0d9e0c9417081450c024dea087c115001a00c42d28005000e006458385790192531440a8785021d03262bc8c9518a60d8430d9257022214fc1da878718421df40d3401980320032018c115006206ac02cd0af001900c608a800d000a001c0188b0315722b941608afb00b215cc420405995ca0b0457d87390156409c56d4031800a001c2bc80590062531440988151fb61e1473f812c806332540188b5080b315e408a800d000a001c39c814b298a20543c280c90156409c02c414b96a2164c9718c52814b0b2c05280ea822b04540d7414196a6528c64b412d988a528c0644115a8ea04b207ad475000e00140f294c5102a1e1407a810f9cfe315204dc36b03760752006c0051986026c0068005000e017c63d803d8a6a16441df86c30282152471b400d822a06fc002809b007a162c380874324524ba434d814b07a2043c981864702be06240068275041a0bf4032882b03fe4f92087c10f0c823152087c535188a2a4c35c835f021e213a0a5c14b0132065208ac09b000e017a01ec18d013606fc00280070e86203c01e8579029e2bea01ed4c5007a408408a418d813600140038c95004a2c0a04dc09b034a00140c68c7b064e2c1a0c6c18d0136069400281d083af50dc35686470606125c82241d1960e15e42e388150f0a39fc62a8b070b8e204c7eb859102661e44a0d8c22831b001c0028cba8137026c00292e516a5026e0c6800501362d4c58385790325026e0028591000e20a45a8809b160506fe00281c5037e001464b8039198106fe0e881a5037d074600281d1192e009458341d1800e00140f294c510263f5c6fb8c7b025b001400381e519820014a6288150f0a2c1c73f812d18a906fe00281bf038b15dc66041bf800a0714003801128ea00140df81c583262d4a0dfd4750b2200140038b0316a200c404d8c9483470ef435e907e832b4b943208b3682974b945a341419bee04bc0a5403d807a314c1ce8140831b001c008418386aa31f20bfc35516a9058629f8554829f1904572413d97d248dc555411582fe2bea07acb0906aa2b9205bc11106be4fc204dc3c50a7e492c9718e371e2631dc0c18c5280df1df4085401f885e1ca2002c09b003e0f6c002800701ea045403780bd25b6137c07482a9067219dc2ec806480df03d40028575000e007c1ed809b00be14d42c785ab103e1d6c40987b90e064dbc03780b700ce304208ac01f07b6001408a8745204e02f208ac01f07b6001407a8575000e026c02f85350b1e16ac40f875b10261ee40bd870326de01bc05b806702c2304a05bc0b70a6d03d6a01801e817b024494440b7876a0acc15b8acf14a2045454040af87b205cc381825900463fbc38282d1013e4f1441190372921026e3d5801e811f0f6408490fa80df0ecc3ec835080ab0b2c0754053800e0792017c3b5159d007e017800500aa) (ReplayFast.packedGroup 6 0x4e8c0b987010d5a50dc407866b0d8a4c7c08f865b07c60f9424887f9092a02e41848443269214040ee820900ab1514318808508c100961b580c302ad006e0d680198032300c00c801b004a003401280df0102069404a88131fae205410987ff0112015416583651e1230ca044c21301122b82040c08101be294c55781a51442532c2e383ab0146205416583650f0a3c240c0813914e9020606f81a5012a204c40a8fd70f0a2b7c2bc9247178202045dd82cb06ca3ef4784837504522efa04acadf0b8e30a2012c0310b4a1a9406f81a503ca30cc2bb802515bd006e00c801b183102262bb94c5102e1df429a8a2115c600f435c8ad903920b2c1b2826081032f041728bb6806f001462a4025a98a20543c28fdf0049006604080370036025400c801301120bc4631821300260bc404e88151fbe1e140128ae8816711a41bf409da98a171c2bb8aea8113020401b801b012a06bc00cc0890032030c9b28003002214d42d2870302ea11a496f857f09721e8499a8e10810300dc0408a80812b00dc00d809d012a084c63283c315d215e405440958006004404a800d0a6a069405987430aee4adc625409d806e02746328a810b222f2c3de8ae8813b00dc00d8081011102560d28c4c810300dc0404089834a29ea040c2b1179500e62b3810e806f042c01b80950b4a1c0c0ba80130112020404e80130426169435285350b1e1c0c0ba85c710261ff482984cd0072322a04ec1a5002616943528b16811315dc04a80370026084c29a858f0b5620543c28fdf004a00dc04a810b0026169438181750112020605a808109ca414a044c2130b1e15dc29a85ab10261ff400985a50e0605d482984cd0bf200e609786bd0a2500de04a810b011200dc0d2873900262acca65803903ca531440a87851fbe28ac012d2c116623c7c94580a7021a1a6c3278024806f042c04483e5012a1ce40d2870302ea004c07a8037042e07942c78535013a03e49228bf681f30ac4569409d859616941ec870302ea15dca6288151fbe3c24829822315a20b2c1d694b90e1e1a6c327898f013a4ef207ac1a500261ce42d283d90e0605d407a81e50b1e14d409890530b02133408285c7248a204c5ed87b90ffa03e2082c5350b1e2bdc082812f0d7a3f9c40941318a6a163c00985a507b21c0c0ba8577298a204c40a87b90ffa1e147ef90530446160406b80f90bf1035e960928b014e1fba044c09502161c0c0ba80cf258e19ec06b83650111035e04a810b07b20f9a044c0891d4e035a089c1d328ed043e2c087c50a05022631183d902ea0222085c0bd022606ba07ac70301e903e61dd86bd025e158c28982c5099a11aa054c5330265025604a801b015203e408580a9002614fc2c380df0b220f2c38081750b4611a42b884cd0d5a203c26a8121283600f443585f90d72200416583650a26263c41a40a98152042e0858131035e043c0f2853f007a02cc2bb813b18e104c6652810b81f205d40d280130216045605281e48217164429a941b10da1f1c082c15b0b5503e60d28b18812b003400d80df012a037c07c810b101e048496888150f0a041435687df17f1042e2bc80df01f2079496888150f0a3f7c40b877d020a329455a8bf919aa0ebc9608b310e1a1c3c053810d0d36193c2f7925b191a042c5d94105a48e2ad207cc0f9101e14d409040958af202544078153024103e629a81e481bf05d4052cea7005a0266264819f037902560f285350af202ca02acc351bee304201cc175053100de1ec92cf09e616f4368813f0ea20d9c04a40358bf237dc586402584464f6200dc025180604c4012801b14ea00d400181e5043a29dc2bb80df298a29a440a813b014a288201ac3db0179006e09880250036044c3d5401b80360f6c3a280cf0d020f6423f81750f56043c01a91e1263d006e01c82130036044c04c401b8a664b444098815103e3f5c3ad801b057e00dc61b8b7b182a072c02a4039857a2efc2bb803881332b8410e8ae280732efc01c8bc0804b0adc08a80f9076a0f6c0098587004a0e1c05e402586c2532c51183a1004a3fe40c38a85014e12f404c40f9822a0adc54183b502ea15dc01c8a850e060e8c1ed801301f2163c08241338d7238da098c0130f564e8c2d19437263e12442f441158f564984089d2f70025043e003882f2746001c23483f709ba00b411841059d4e017a07acb890025037e2c783b3074615dc1a780de81a714f42b040c98d3e1bdc42388490ffa3f7c5d640b78afa015a04dc62b04950266111911a8107162c8c8808280f70e44167850c80df06d40db87be80db0ebc254405984b2016410d81fb03f208e202dc6630bee1c7a02cc259079e1812029c7030da205b2025c173004500ee7e68026806702dc73f4013801a00640098033006200140d68c97029e2aa415f82b717420f5c6114033835e00c600980590031004e0028cc1000a004c00c800703ca00c4019830b0aee531440f875b0bda2a4c29a8577298a205c3be810b103e1d6c2f689a10eae204c3fe87b9025e05ec2c782d90d7a0d5c29385130a2a2dc418d81690aa6133c02d860f00f64c7c08980a70eea1f443a3804b03d100ce0d780318062069400381e50a6a0064009800528ea531440a88170f0a1df43ab803300762aac584810b027a026c5d1403b800e07940028013003200cc0979475298a)))) (q (q (ReplayFast.packedGroup 6 0x7045904003800606bc00780130a2203aa007c00f0aee14fc90f88610f8e16ac01881730026000c0528034801f004c018807501da0f641af80310006017c23f86b3002616240b98055099a0f642d287030072088c0078ebd097a446c05f80ab220503b600180f500be0b0407640f58006328a007c58f0a7e004c40988170ffa1df43ab8513106e1bdc092869b082a140405f800e81d7000c0d64031835e000e0188003288603ac07880f50aee001c0018b390a7e164c13392e11026205c6208fdb0efa04b45bf81030256181c0f240f5800e318a078c007150103ae07580318062000a00fc2d1003d00c69b3803081d7000ca2180eb000603d40184071a3ca03c403840eb8352000c38180fd01d60794080859309be181c359871d061504060808b5e81d700c42c48173000614d407594c50b5e034c2bb84bd196618b43438055017e12da075c0ed025614d42c780030e06204c40b80eb1fb61df4096882702022ec207ec0fd156503d612c83cd0e06179426f86870456176c2b585d724d64d5a076c35516bd00961aa8a8e8007000c0c88012800700c40018175022a000c00c83550062000c0ba81150006069400c83e1162d000e00180250036318c2bb8a810eaa2ce2001c0ed01ea000c083c35503c903d600181e507c200c458b8c3316be0f049b2835f021a0e22076c70301da040407a41058a6a01ea080c17300620d54753801081fb1cbc51f40f98462004207acbf718660ac455940ed81da03d4a258ad105622b7a07ad44b145503b65fb8b1716be2acc2c987bc81d7204c40a8fdb0f0a4bf42fc924717b101c629a807081bf14d407e858f098a14c42d440db858a4e02002c00516a5035e1e7922080b305cc02c40af8b4602ba055c5a3015500e62c08038819f05d419a401b85b2006a062c599082d02e62c284a6816b150c0d940b1871a22ca057c4b10bd102ae0ba87a080db12f42d688150f0a3f7c06b806c80e72aec51f8b61098a1644921406f8b2601cc2d54023800e2f2a004c8131fb650f440a87850af20eac01194b5016204047ed816f0dfe0f140378008812f1f542894095945e288c3208a26807305dc26a8054805710a41fd82a6801350f4004928e800f001c0d6802b05b2006c009800705de0f941778135007206a2049c081002101ee0528010806b163c02f402b802614fc01a8007035a1b0416c801b026a06a49d1811f24d602940a3918707f600ac2a2809304d100ae2c0840509921284831802b0a0500d600381a905b2006c0d683c924d6345c1f280350e764c7c05c93a30b421a1c82984d5004e0c4c04b80da806b4c7c05c93a3023e50dc356866b0d8a4fdc32d84950612140422982cf00f607742a280351109023e26e859b08d21ea203cc0f11d3901ce9ba8814807309640a64023875615e40c0400f8c5a1512003c2d9003603a416c801b00e6003c003850702ea025403c8585263e047c05587030b4a033c96390fb011e008c33e8683268a176436d86ef0d4e00e2055c2d900364b6c003850705b2006c007809500f21b64a39811f263e0f5405780ab0bb2096481681cb054209ec186830681570b6400d8095023e02ac222802d0eb21abc3f640ab833a001c28392a90a8901e697a8078812b0b6400d800f00e604d40d740358c6218cc104400f806a0b6400d92db000e141c16c801b001e06941ea8175271a04ec1b880af01b64f8488582a1012a0a9a015c6af0d4e10a2007c1af05b2006c074807305b2006c813801305b2006c1ea807307ce05d40078259005619949a4850c801f02ac03982d900360f541f386c1000e4b6c2c7850705b2006c092914d1912003c05780c5103614fca6585ab102a205c3be8a2b068e059c08680b5151e0b9455b40b581d648142c08fdf0f0a035ca3d80ea8157203c039c0730025023e1c882cb011d01ce16c801b00e64d9c3a1407385b2006c96d819905b2006c96d807306d60b6400d80070a0e0f5405a80af26ce044c1ea81750e761b6438086ad07360c1479581191c3a09bc0a480ab03e6225c9ae40b586d60b2ca5f81ef020e0a9412f91850db902ae0f98631049d01ce1f282d900360f54177807321f61cec15594370cd601ea039c2d900360bbc0ba807305960aac39d8f0f052a51f49904073800e141c16c801b05de0b340a4807305de0f541508391055602aa057c3910211001e05a8007015d02d606f80af83ca048440740aba6ce1cea04ad349044d00d616c80e90037025400d8025003200d202ac7030b4212d201ac535016a0f0409580ab0a9241fc3598035078e0b2c1b280af27c2445c35686a7085603b201ac0b50a0e051c05585770026141c8c380f5101e1ce401a87ff00a900d61e092cd0f2a21b405585790a0e00d40448af881eb022464540ed8e761b0202ad31f01da4e8c08f931f101e50dc356866b07ca196c24884950612077420d80550a0102d60a8801325ee06a2057c10d0782163c28380ab02561524257907f068e1acc8b890eb20b9001623a8004812b006404a831e814749ac05240958032025202ecf2100b9025604a81a8813b029400340958102001a012cc030032006c00981a9004a2ccc29f811f010207940448c110bde1a6c04a8577186502562c985ab0ff620541ba8fdf0e1a30ca044c12b0a7e02ba040c173014900960d4808126ca030c01281968103) (q (ReplayFast.packedGroup 6 0x6a001c02d00060002002c0111501000e1098535005500060088c630a7e00b400780010006164400892451795000e0078591005a15e400282130026199c29a86b91ffe16ac71b80a70535000600c800f0b2200b42bc801100020014001800d05ca14fc53c85ab004200245198025279a008a007c011001d00b6008800115d1008e5579245178d002600880050506002452a401b8b0215e4202806d03b5004629f80230b22006c008402b800a084c39092d0802300ac2bb8011005a16442aa402b802200aa016c001000628bc58d8003000200341aa921f10c21f1c02a402b80022c5a008c0230b22004400d8001000600b4015800d005e52c440980d315fe0264586402f8006003400080a315e100b600094cb14490046011859100360042012c591004900460118001000a00ac00893cd161900ae00985910022009635c81750e02001496d80e90b4604948689053097a133404b4023800a000c0118579074e0034088844900de12f45b080e921a1008e0018001163100863808667035205d41e782591ffe0e6c06080bb05a20fd43638026803715e43bf85aa803300040d7401183520006010801b0022000415e80228023004400c8001000e084c01e80671881008600080f0803700640d28001000e312200cc011000600340b9807b000e00049728b3880230004003800f80063192000c003001a05cc052800100221904000800300322ad466a800f0041006600c801b000600341bd80048037000c5b04019a3ce0006000801b00490006001800d02e604140128003001a05cc000802f06150006001800d02e602940028003001a00ac0d28025002200049728b5f004a1ae40028003001a00ac0d28b2b005a001c0418031097a13145a784690ebe157c00c82bb164500c61af80050b5e0aec40b8b230eae0da40f7809b0df100b601581a5000600340b980a5002228fc9728024805700ac3848003001a05cc0168535022900b6001800d02e600b40528c9c805b00940158005000600341d481c70c9e15dc2478193169605cc23480b3005a03a42d1931320a616d425d8429081e4ef405f85b118dd00be01e807a8057328c001800d000a0dec0d64025804a00ac001800d02e600c401783a90aee000c0068535298a205440b8fdf0efa1c34387864f034a2d8409580b3196a01fc06f82df02c900be0528218805700c4001800d0b120014012802b097a131466a8469034a32d4380847d16c2023c00880890616000c002800d070e2fe4003808308d21d7c2af801905762eca015c0930a6a16bc40b877d10263f6c001835f034a01c45b040258006329200cc36903de0924125845b0ca100061e7817304b21c149b280c304f220ec000804d0f3e00aa002c005004a05d4001800d014a30a4002802f004a00641f08ade805f00bc002801902ea069401a809d00be123c01c8091000a06940ba809d00be009400c80671812003c6094039800a000c00681a5006a0e1c0484035800a000c00681a5005e1644012801902ea29ac0f8835920361f3c3e3809d155e14d475e81e1097a02bc53a402f8102009629f80250072034c001800d000a05d40528035034a0f2c01783c30b221bfc00c85ab0a9a15e42bb8b17161a2bfc38080b30c5a506c33387f910d22b4406d839a8073000c006800502ea029401a81a5005e006440988151fae1e1492b941b161900d60d780050006003401a8175014a017c29a85af097a02bca628577005e00643208ca2806b000c0068005005e204c7eb8175014a506c02f4025805e1644002801925c6001401281a514550096001800d000a05d4052805f004a0014001801905b20252012c003001a00140ba80a5005e0064008848f017a00140ba80a5002200640338025000611ea017c005003200bc3848003001a05d40528106805f001401781a50006003400c8175014a333c00183e1163100be0d7802f00063354001800d070e0382017c02f00060034002801902ea28bc1f08038805f00bc0d28004805f001400c802f299600d2017c003001a00140ba8ab7153a00e40028019005e1f3c3e38003001a3af425e80ae806b000c51781e71539006e2bb859102c10016001803500ea00140548b5f01562aec00d8b3907c2084c5ac8b2b013201cc5a740ab8aee11d40018b6116660f0c47a8173014a006c5ac8b39298a14d41d48815103214ac71b81c71fbe1dcc33a86730d7e193c38680b30d422d3c3a484c500fe20cc07f826d0cb102a601a800316c201d459983c301562aec2bc824500062d840548212815700d403a8b33000a0e1c1224005806a001203aca3f006b004c01a80750156253c972821318522ef40758c33018a131404c8c1e81d7164c3808c2908d2026407c8c1f0f9a2b7a049c093002502ae03a8081800630d203ac013015615e42bb80eb00ea07940408b1680eb03ac00980350b7e01d4055857901aa3a643598fdb10261c0429f85af098a11a407c8b0d06f22bfa075c0350b7e1e54436807507823ef2055c755006901d601a85bf1fb6204c009800300ea15e458c80d3196a15fc0aa40758006529c3ae84c5196a026429a8cce80ab000c58780d301322c0201ac013006a49ac01cc0a5155d00d69728031956a000e00180eb00324d9c009400f8aee163c1ce801306b214d4a6293650186078440a810d06fa1ecc7ef82e30e1e) (ReplayFast.packedGroup 6 0x3400481af07c606a40088001002e005400e808b00421dec00fc785003d008641a8162802f00bc0028055001204440058011085e105400b808b0c72007e02a83a702fa18a4053862d00610006004802f000a0154088800b00de00340d7801103520f8c01c8ce11c424404091801d002e0b443cf8027067643b4313803500be097400f825104e2073c7068325015a448400087df0061007e359862b10a10046014801f1c42013c02680471c8638bc0088e0c803f00a401f80410086011473c8ec51d92004605685f324ce484a005c02f000a0154088835d00fa06a4004800504160044005802123a247e415d82b5003d008671082b505760134023801f806a4144028401187a205d4105800900224404091801d002e0b4486b8027067606848f5833705760964028401187a2082c00493511c41002600480110037023c03a40118022019c009c075001a1ce4003401187b606b41ed8013035e43ec0ba8075000a00343a283730036027c0f780dd01c6007c04183230632031c12680630022022a00dc00f00e9004e196807509be003a003c09500aa001c004c3e50101001e16c800900e6512c017807500021a7c1af82d9030a001c74380f701de03ec7268eaf1eb601a4020808b23aa11647af80130a721b4410c400789ee13c4086807302e6069403680750002001c019853900a60862004c08100aa0d7c0398d170e76512c0178173034a161403680750042009400d8031007215ec3e988571fb600dc8f282190b3a13cc2688571094612b405a80091d5500de06880d5080600d2019c07300aa1a7c1af80371ebe512c017818500ea00cc07b80ef01f639347578f5b00d2475201bc05506be13e42788f5100e6043434f83a9289600bc0c2811d00ea00cc07b80ef02d63924756877b00d21ecc04582eb083e0b22019ce8709e23a12012c0550e8a01d40d2806d0e76345c1af817300e63a9c0f28597025614e406486b309be00d41e08389021a4d9402f402180ea00343a2800500aa01cca25802f0d3e0d7c0c583e51d9e008402890311d9a01ec13580bf244e3b12010c075000a01541af800d00e6512c017874500421dec3048023034a01b434f9365006215ec737837d071202d410c402180aa1a7c1d487b31fbe0bac3e9870b04d6009200dc075000a01540868111005e0084039801b0ef63f7c15d87d3004b01442bd93650061008603a8739057e019a00dc075000a0154088802f00e61d140d2806d0036209c092812b0252086401684d10749006e0398055022200bc0b98585021a14bc2a085390046086405c84d10119001e03a800500aa0d7403e820b000e1dbc0b1852f0a7204940948219046600b2003c00500aa1a7c1d487790ef63f6c3d98fdf05ce001c3e982c50a8e012c9d580348023021404382dd085e00ea003c05501120baa001c02102ea001c27484710102000c008811d246a0e12008c0030102008404a8007037205d427484710e02161403580650fc6006c008923523c5006e00380210fc605d42c2806b044a069403a859f0036023a008c175026e066c1c586912171000e01081a5012a001c0dc836d02ea13a4238858500d61344001859f01ca03a40cc82dd1cea06f429680650fc613b48e382250c3e1a740084007804206940038074804301d40108709004a045c0004025805e025c012802128921e1c3da869f045d00960108097289601c2010c175004211a42748072804300c403a809502ea11d40068021019640d401781af07ca00cc97787870efa01cc02a811106be182473c8023057606f401c84d109d2160c2a18025220100ce0108050804b11bc284926d009e1c42010c097009201cc01980e9035e01d4006873906be00b40128125007a00dc08886290f0e1df40de8609004100f601e802c804b015c0128037077e1aec05b4057869600f6163802f074e18a43c1820f005500ce03a800d012e0124039803d005e18a42be87870f6a06bc1e5873923c60494019802d045e1b8c02b83bb077e009201ec701012a167c0ba83d525b606bc9b7825921b6033c21c8125140a19c416281e300b600cc01e8071077e0d7c35d8725062900ce2be803280b714bc30a404980e611d403a800d035e1c0496780e507ca04fc9e683d102ea026436586d3104601241cd833b016247ac0e78281052e03342c1805a80930e44168827b04fa01241fb4099827e167c8ae409780aa0256002807481274b6c07484df06720aa2048c2b700e902368eb83e8804f10bc5b5802680c3018c030405f8562014200fc083264216940ba83d30e0602840cc80dd053a1c141cd83410846007c1b980c70119000e1b0835f0006017a000c001040d023e000863a811300040e1408180020c5a03dc001239501d60008ab080e70004668407180022bca037c001198d01b60008b5c80cf0004650405f8002311a02ac00118bd01460008bf0807b000458a403980022eaa01bc00115b900d60008c2c8063000465e402f80022c42016c001190900ae0008cd2804b00046184023800232c2010c0011839006e366906c8033000415f82b505762fc465090db1859004e0288f611eca1bac7e140118002324c55082b71839003e0009384801b0004093400980024ee2003c00109110016000811a80071e9c000c007002200040078591005a00140018037179649143e68c510a5e))) (q (ReplayFast.packedGroup 4 0x1c01782d910ae1f4c012800880170004016800520ce01b2003c001005a0014036800720ce00aa003c0810006001c04b40058102001404b8003034a00bc003c111000200b41a582c70e720a340394005800200b40158005012d000e0038035012e019c1ce8001005a0ecc56787c90f72000c03680d905224e1c015400380ce025c000802d07662b3c3e487b9058e158c00140078122019a002c48f0007000c0374001800206b40028006801315ec018400580ea0034000806d012a015400487010e7200ac1af92e502420014005803528d200e400786b31d32034419982bb00a1003ea34800d0e02003c1a082d700b20184079808301cd003e0b981250e6219c406b805d0031002e268934701aa1e4c74c877d0d66166c291852d0a8604949ce8022800b06a4000c001002601d4033800f01260006002807500060002002c1a5003500060178009000a0154088800b0072000400a80170022001488081a9033201e200bc35f00a900560d48001001600bc002805500de002400a81af06be01fc01180770072001402a8111033201e4006804d008e033422784550a72384200ac001001600e40178011835e01fc011800500aa0444006806f0022007c4344011800e1ce40158595283605e401a4001800a01541af802f00de001402a800b0222) (q (ReplayFast.packedGroup 1 0xb4002806d02520ef40b78003012e0d2c1638081001600ac1e6873900e61bf41d480070f7e063c129880b0069001e04b80810006002c015873900e6) (ReplayFast.packedGroup 0 0x2)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok38279 : (runProg 6 (evenMask 217) (s38279,get4 s38279 0) p38279).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H1_R1_H4_R1_H1_R1_H1_R1.H1 := by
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
  have Z6 := (m.upC 0 0 [1, 16] (by decide))
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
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
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z218 := (m.lowC 4 0 [5, 6, 12, 20, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z249 := (m.upC 5 0 [4, 7, 13] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z264 := (m.upC 5 0 [1, 13, 21] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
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
  have Z303 := (m.upC 6 0 [7, 4, 22] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z325 := (m.lowC 6 0 [7, 2, 14, 22, 38] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z342 := (m.upC 6 1 [4, 22, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z345 := (m.upC 6 1 [2, 22, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z356 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z359 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z360 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z363 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z365 := (m.upC 7 0 [5, 3, 23] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z369 := (m.upC 7 0 [5, 23, 39] (by decide))
  have Z372 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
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
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z521 := (m.upC 10 0 [11, 2, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z538 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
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
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z638 := (m.upC 12 0 [4, 28, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z708 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z712 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z745 := (m.lowC 14 0 [15, 12, 10, 6, 30] (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z755 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z756 := (m.upC 14 1 [15, 10, 30] (by decide))
  have Z757 := (m.upC 14 1 [15, 10, 46] (by decide))
  have Z758 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z759 := (m.upC 14 1 [15, 6, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z806 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z824 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z825 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z826 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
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
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z925 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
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
  have Z981 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z982 := (m.upC 18 1 [26, 2, 50] (by decide))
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
  have Z998 := (m.upC 19 0 [18, 27, 51] (by decide))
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
  have Z1056 := (m.upC 20 0 [22, 28, 4] (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1076 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1082 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1083 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1096 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1107 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1108 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1111 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1127 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1128 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1131 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1142 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1143 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1145 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1146 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1149 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1154 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1155 := (m.upC 22 0 [23, 18, 54] (by decide))
  have Z1158 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1160 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1161 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1186 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1187 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1190 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1191 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1192 := (m.upC 22 1 [18, 30, 54] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1194 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1197 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1200 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
  have Z1202 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1203 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1204 := (m.upC 23 0 [22, 21, 7] (by decide))
  have Z1206 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1207 := (m.upC 23 0 [22, 19, 7] (by decide))
  have Z1209 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1212 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1213 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1215 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1218 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1224 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1226 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1267 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1281 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1286 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1287 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1292 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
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
  have Z1332 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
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
  have Z1368 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1369 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1370 := (m.upC 26 0 [27, 10, 58] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1381 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1382 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1384 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1385 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1388 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1389 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1390 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1391 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1393 := (m.upC 26 1 [27, 30, 58] (by decide))
  have Z1394 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1395 := (m.upC 26 1 [27, 18, 58] (by decide))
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
  have Z1414 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1416 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1417 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1419 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1420 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1421 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1422 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1423 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1425 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1426 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1427 := (m.upC 27 0 [25, 19, 11] (by decide))
  have Z1429 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1432 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1433 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1441 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1444 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1450 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1462 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1463 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1464 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1465 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1466 := (m.pinC 28 0 (by decide))
  have Z1467 := (m.pinC 28 1 (by decide))
  have Z1468 := (m.upC 28 0 [29, 30] (by decide))
  have Z1469 := (m.upC 28 0 [29, 24] (by decide))
  have Z1471 := (m.upC 28 0 [29, 12] (by decide))
  have Z1472 := (m.upC 28 0 [29, 60] (by decide))
  have Z1473 := (m.upC 28 0 [30, 24] (by decide))
  have Z1475 := (m.upC 28 0 [30, 12] (by decide))
  have Z1476 := (m.upC 28 0 [30, 60] (by decide))
  have Z1477 := (m.upC 28 0 [24, 20] (by decide))
  have Z1478 := (m.upC 28 0 [24, 12] (by decide))
  have Z1479 := (m.upC 28 0 [24, 60] (by decide))
  have Z1483 := (m.lowC 28 0 [29, 30, 24, 20, 12, 60] (by decide))
  have Z1489 := (m.upC 28 1 [30, 24] (by decide))
  have Z1490 := (m.upC 28 1 [30, 20] (by decide))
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
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1593 := (m.upC 30 1 [28, 22, 14] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1639 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1651 := (m.upC 31 1 [27, 15, 63] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1669 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1675 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1679 := (m.upC 32 0 [40, 48, 0] (by decide))
  have Z1695 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1705 := (m.upC 32 1 [40, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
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
  have Z1830 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1832 := (m.upC 35 0 [33, 43, 51] (by decide))
  have Z1833 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1836 := (m.upC 35 0 [39, 43, 3] (by decide))
  have Z1837 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1838 := (m.upC 35 0 [43, 51, 3] (by decide))
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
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
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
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
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1947 := (m.lowC 37 0 [36, 39, 33, 53, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1964 := (m.upC 37 1 [39, 45, 53] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1970 := (m.upC 37 1 [45, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z2006 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2011 := (m.upC 38 1 [39, 46, 54] (by decide))
  have Z2012 := (m.upC 38 1 [39, 46, 6] (by decide))
  have Z2013 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2023 := (m.upC 38 1 [46, 54, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2026 := (m.lowC 38 1 [39, 36, 34, 54, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2043 := (m.upC 39 0 [37, 35, 7] (by decide))
  have Z2045 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2048 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2096 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2165 := (m.upC 41 1 [40, 43, 57] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2170 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2172 := (m.upC 41 1 [40, 57, 9] (by decide))
  have Z2173 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2174 := (m.upC 41 1 [43, 45, 57] (by decide))
  have Z2175 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2176 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2178 := (m.upC 41 1 [43, 57, 9] (by decide))
  have Z2179 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2181 := (m.upC 41 1 [45, 57, 9] (by decide))
  have Z2182 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2184 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2197 := (m.upC 42 0 [43, 34, 58] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2211 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2221 := (m.upC 42 1 [43, 46, 58] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2231 := (m.upC 42 1 [40, 58, 10] (by decide))
  have Z2234 := (m.upC 42 1 [46, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2251 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2252 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2259 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2260 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2261 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2262 := (m.upC 43 0 [35, 59, 11] (by decide))
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2297 := (m.upC 44 0 [45, 46] (by decide))
  have Z2298 := (m.upC 44 0 [45, 40] (by decide))
  have Z2299 := (m.upC 44 0 [45, 36] (by decide))
  have Z2301 := (m.upC 44 0 [45, 12] (by decide))
  have Z2303 := (m.upC 44 0 [46, 36] (by decide))
  have Z2305 := (m.upC 44 0 [46, 12] (by decide))
  have Z2306 := (m.upC 44 0 [40, 36] (by decide))
  have Z2312 := (m.lowC 44 0 [45, 46, 40, 36, 60, 12] (by decide))
  have Z2313 := (m.upC 44 1 [45, 46] (by decide))
  have Z2314 := (m.upC 44 1 [45, 40] (by decide))
  have Z2315 := (m.upC 44 1 [45, 36] (by decide))
  have Z2316 := (m.upC 44 1 [45, 60] (by decide))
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
  have Z2419 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2422 := (m.upC 46 1 [44, 38, 62] (by decide))
  have Z2423 := (m.upC 46 1 [44, 38, 14] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50] (by decide))
  have Z2491 := (m.upC 48 0 [49, 52] (by decide))
  have Z2492 := (m.upC 48 0 [49, 56] (by decide))
  have Z2493 := (m.upC 48 0 [49, 32] (by decide))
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
  have Z2605 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2612 := (m.upC 50 1 [48, 54, 58] (by decide))
  have Z2614 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2616 := (m.upC 50 1 [48, 58, 18] (by decide))
  have Z2626 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2628 := (m.sepC 51 (by decide))
  have Z2648 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2664 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2670 := (m.upC 51 1 [49, 35, 19] (by decide))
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
  have Z2752 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2768 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2769 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2770 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2777 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2778 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2779 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2780 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2781 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2782 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2783 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2785 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2802 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2805 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2809 := (m.lowC 54 0 [55, 52, 50, 62, 22] (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2827 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2828 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2829 := (m.upC 54 1 [52, 38, 22] (by decide))
  have Z2830 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2831 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2832 := (m.upC 54 1 [50, 38, 22] (by decide))
  have Z2833 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2835 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2895 := (m.upC 56 0 [57, 58, 48] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2927 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2933 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2939 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2947 := (m.upC 57 0 [56, 59, 61] (by decide))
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
  have Z3002 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3003 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3005 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3006 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3009 := (m.upC 58 0 [59, 42, 26] (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3015 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3025 := (m.lowC 58 0 [56, 62, 50, 42, 26] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3042 := (m.upC 58 1 [62, 50, 42] (by decide))
  have Z3043 := (m.upC 58 1 [62, 50, 26] (by decide))
  have Z3044 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3045 := (m.upC 58 1 [50, 42, 26] (by decide))
  have Z3046 := (m.lowC 58 1 [59, 56, 62, 50, 42] (by decide))
  have Z3047 := (m.lowC 58 1 [59, 56, 62, 50, 26] (by decide))
  have Z3048 := (m.lowC 58 1 [59, 56, 62, 42, 26] (by decide))
  have Z3049 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
  have Z3050 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3051 := (m.lowC 58 1 [56, 62, 50, 42, 26] (by decide))
  have Z3054 := (m.upC 59 0 [58, 57, 51] (by decide))
  have Z3055 := (m.upC 59 0 [58, 57, 43] (by decide))
  have Z3056 := (m.upC 59 0 [58, 57, 27] (by decide))
  have Z3060 := (m.upC 59 0 [58, 51, 43] (by decide))
  have Z3061 := (m.upC 59 0 [58, 51, 27] (by decide))
  have Z3062 := (m.upC 59 0 [58, 43, 27] (by decide))
  have Z3066 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3067 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3068 := (m.upC 59 0 [57, 43, 27] (by decide))
  have Z3072 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3141 := (m.upC 60 1 [61, 44, 28] (by decide))
  have Z3147 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3151 := (m.upC 60 1 [52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3195 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3196 := (m.upC 61 1 [63, 57, 45] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3242 := (m.upC 62 1 [63, 58, 54] (by decide))
  have Z3243 := (m.upC 62 1 [63, 58, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3370 := (m.bitC 4 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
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
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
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
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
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
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3797 := (m.bitC 51 3 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3855 := (m.bitC 58 3 (by decide))
  have Z3856 := (m.bitC 58 4 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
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
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3938 := (m.poolC true [37] [16, 32] 0 1 (by decide))
  have Z3978 := (m.poolC true [7, 13] [16] 1 0 (by decide))
  have Z3982 := (m.poolC true [7, 14] [16] 1 0 (by decide))
  have Z3983 := (m.poolC true [7, 14] [32] 0 0 (by decide))
  have Z3984 := (m.poolC true [7, 14] [32] 0 1 (by decide))
  have Z3990 := (m.poolC true [7, 21] [16] 1 0 (by decide))
  have Z3992 := (m.poolC true [7, 21] [32] 0 1 (by decide))
  have Z3994 := (m.poolC true [7, 22] [16] 1 0 (by decide))
  have Z3998 := (m.poolC true [7, 25] [16] 1 0 (by decide))
  have Z3999 := (m.poolC true [7, 25] [32] 0 0 (by decide))
  have Z4000 := (m.poolC true [7, 25] [32] 0 1 (by decide))
  have Z4002 := (m.poolC true [7, 26] [16] 1 0 (by decide))
  have Z4003 := (m.poolC true [7, 26] [32] 0 0 (by decide))
  have Z4004 := (m.poolC true [7, 26] [32] 0 1 (by decide))
  have Z4006 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4007 := (m.poolC true [7, 31] [32] 0 0 (by decide))
  have Z4012 := (m.poolC true [7, 35] [32] 0 1 (by decide))
  have Z4015 := (m.poolC true [7, 37] [32] 0 0 (by decide))
  have Z4016 := (m.poolC true [7, 37] [32] 0 1 (by decide))
  have Z4027 := (m.poolC true [7, 42] [32] 0 0 (by decide))
  have Z4028 := (m.poolC true [7, 42] [32] 0 1 (by decide))
  have Z4031 := (m.poolC true [7, 47] [32] 0 0 (by decide))
  have Z4032 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4034 := (m.poolC true [7, 55] [16] 1 0 (by decide))
  have Z4035 := (m.poolC true [7, 55] [32] 0 0 (by decide))
  have Z4036 := (m.poolC true [7, 55] [32] 0 1 (by decide))
  have Z4043 := (m.poolC true [7, 61] [32] 0 0 (by decide))
  have Z4044 := (m.poolC true [7, 61] [32] 0 1 (by decide))
  have Z4046 := (m.poolC true [7, 62] [16] 1 0 (by decide))
  have Z4047 := (m.poolC true [7, 62] [32] 0 0 (by decide))
  have Z4122 := (m.poolC true [13, 14] [16] 1 0 (by decide))
  have Z4124 := (m.poolC true [13, 14] [32] 0 1 (by decide))
  have Z4126 := (m.poolC true [13, 19] [16] 1 0 (by decide))
  have Z4130 := (m.poolC true [13, 21] [16] 1 0 (by decide))
  have Z4132 := (m.poolC true [13, 21] [32] 0 1 (by decide))
  have Z4136 := (m.poolC true [13, 22] [32] 0 1 (by decide))
  have Z4140 := (m.poolC true [13, 25] [32] 0 1 (by decide))
  have Z4142 := (m.poolC true [13, 26] [16] 1 0 (by decide))
  have Z4144 := (m.poolC true [13, 26] [32] 0 1 (by decide))
  have Z4146 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4152 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4156 := (m.poolC true [13, 37] [32] 0 1 (by decide))
  have Z4174 := (m.poolC true [13, 55] [16] 1 0 (by decide))
  have Z4175 := (m.poolC true [13, 55] [32] 0 0 (by decide))
  have Z4176 := (m.poolC true [13, 55] [32] 0 1 (by decide))
  have Z4184 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4186 := (m.poolC true [13, 62] [16] 1 0 (by decide))
  have Z4188 := (m.poolC true [13, 62] [32] 0 1 (by decide))
  have Z4190 := (m.poolC true [14, 19] [16] 1 0 (by decide))
  have Z4194 := (m.poolC true [14, 21] [16] 1 0 (by decide))
  have Z4196 := (m.poolC true [14, 21] [32] 0 1 (by decide))
  have Z4198 := (m.poolC true [14, 22] [16] 1 0 (by decide))
  have Z4200 := (m.poolC true [14, 22] [32] 0 1 (by decide))
  have Z4202 := (m.poolC true [14, 25] [16] 1 0 (by decide))
  have Z4203 := (m.poolC true [14, 25] [32] 0 0 (by decide))
  have Z4208 := (m.poolC true [14, 26] [32] 0 1 (by decide))
  have Z4212 := (m.poolC true [14, 31] [32] 0 1 (by decide))
  have Z4215 := (m.poolC true [14, 35] [32] 0 0 (by decide))
  have Z4216 := (m.poolC true [14, 35] [32] 0 1 (by decide))
  have Z4219 := (m.poolC true [14, 37] [32] 0 0 (by decide))
  have Z4220 := (m.poolC true [14, 37] [32] 0 1 (by decide))
  have Z4231 := (m.poolC true [14, 42] [32] 0 0 (by decide))
  have Z4232 := (m.poolC true [14, 42] [32] 0 1 (by decide))
  have Z4234 := (m.poolC true [14, 47] [16] 1 0 (by decide))
  have Z4235 := (m.poolC true [14, 47] [32] 0 0 (by decide))
  have Z4236 := (m.poolC true [14, 47] [32] 0 1 (by decide))
  have Z4237 := (m.poolC true [14, 55] [16] 0 0 (by decide))
  have Z4239 := (m.poolC true [14, 55] [32] 0 0 (by decide))
  have Z4240 := (m.poolC true [14, 55] [32] 0 1 (by decide))
  have Z4246 := (m.poolC true [14, 61] [16] 1 0 (by decide))
  have Z4247 := (m.poolC true [14, 61] [32] 0 0 (by decide))
  have Z4248 := (m.poolC true [14, 61] [32] 0 1 (by decide))
  have Z4251 := (m.poolC true [14, 62] [32] 0 0 (by decide))
  have Z4252 := (m.poolC true [14, 62] [32] 0 1 (by decide))
  have Z4254 := (m.poolC true [19, 21] [16] 1 0 (by decide))
  have Z4258 := (m.poolC true [19, 22] [16] 1 0 (by decide))
  have Z4262 := (m.poolC true [19, 25] [16] 1 0 (by decide))
  have Z4266 := (m.poolC true [19, 26] [16] 1 0 (by decide))
  have Z4274 := (m.poolC true [19, 35] [16] 1 0 (by decide))
  have Z4280 := (m.poolC true [19, 37] [32] 0 1 (by decide))
  have Z4292 := (m.poolC true [19, 42] [32] 0 1 (by decide))
  have Z4294 := (m.poolC true [19, 47] [16] 1 0 (by decide))
  have Z4295 := (m.poolC true [19, 47] [32] 0 0 (by decide))
  have Z4296 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4300 := (m.poolC true [19, 55] [32] 0 1 (by decide))
  have Z4306 := (m.poolC true [19, 61] [16] 1 0 (by decide))
  have Z4310 := (m.poolC true [19, 62] [16] 1 0 (by decide))
  have Z4312 := (m.poolC true [19, 62] [32] 0 1 (by decide))
  have Z4314 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4318 := (m.poolC true [21, 25] [16] 1 0 (by decide))
  have Z4319 := (m.poolC true [21, 25] [32] 0 0 (by decide))
  have Z4320 := (m.poolC true [21, 25] [32] 0 1 (by decide))
  have Z4322 := (m.poolC true [21, 26] [16] 1 0 (by decide))
  have Z4327 := (m.poolC true [21, 31] [32] 0 0 (by decide))
  have Z4336 := (m.poolC true [21, 37] [32] 0 1 (by decide))
  have Z4348 := (m.poolC true [21, 42] [32] 0 1 (by decide))
  have Z4350 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4352 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4354 := (m.poolC true [21, 55] [16] 1 0 (by decide))
  have Z4355 := (m.poolC true [21, 55] [32] 0 0 (by decide))
  have Z4356 := (m.poolC true [21, 55] [32] 0 1 (by decide))
  have Z4362 := (m.poolC true [21, 61] [16] 1 0 (by decide))
  have Z4366 := (m.poolC true [21, 62] [16] 1 0 (by decide))
  have Z4368 := (m.poolC true [21, 62] [32] 0 1 (by decide))
  have Z4370 := (m.poolC true [22, 25] [16] 1 0 (by decide))
  have Z4374 := (m.poolC true [22, 26] [16] 1 0 (by decide))
  have Z4379 := (m.poolC true [22, 31] [32] 0 0 (by decide))
  have Z4384 := (m.poolC true [22, 35] [32] 0 1 (by decide))
  have Z4400 := (m.poolC true [22, 42] [32] 0 1 (by decide))
  have Z4402 := (m.poolC true [22, 47] [16] 1 0 (by decide))
  have Z4403 := (m.poolC true [22, 47] [32] 0 0 (by decide))
  have Z4405 := (m.poolC true [22, 55] [16] 0 0 (by decide))
  have Z4406 := (m.poolC true [22, 55] [16] 1 0 (by decide))
  have Z4407 := (m.poolC true [22, 55] [32] 0 0 (by decide))
  have Z4408 := (m.poolC true [22, 55] [32] 0 1 (by decide))
  have Z4415 := (m.poolC true [22, 61] [32] 0 0 (by decide))
  have Z4416 := (m.poolC true [22, 61] [32] 0 1 (by decide))
  have Z4419 := (m.poolC true [22, 62] [32] 0 0 (by decide))
  have Z4420 := (m.poolC true [22, 62] [32] 0 1 (by decide))
  have Z4423 := (m.poolC true [25, 26] [32] 0 0 (by decide))
  have Z4427 := (m.poolC true [25, 31] [32] 0 0 (by decide))
  have Z4432 := (m.poolC true [25, 35] [32] 0 1 (by decide))
  have Z4435 := (m.poolC true [25, 37] [32] 0 0 (by decide))
  have Z4436 := (m.poolC true [25, 37] [32] 0 1 (by decide))
  have Z4446 := (m.poolC true [25, 42] [16] 1 0 (by decide))
  have Z4447 := (m.poolC true [25, 42] [32] 0 0 (by decide))
  have Z4448 := (m.poolC true [25, 42] [32] 0 1 (by decide))
  have Z4450 := (m.poolC true [25, 47] [16] 1 0 (by decide))
  have Z4451 := (m.poolC true [25, 47] [32] 0 0 (by decide))
  have Z4452 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4454 := (m.poolC true [25, 55] [16] 1 0 (by decide))
  have Z4456 := (m.poolC true [25, 55] [32] 0 1 (by decide))
  have Z4463 := (m.poolC true [25, 61] [32] 0 0 (by decide))
  have Z4464 := (m.poolC true [25, 61] [32] 0 1 (by decide))
  have Z4466 := (m.poolC true [25, 62] [16] 1 0 (by decide))
  have Z4467 := (m.poolC true [25, 62] [32] 0 0 (by decide))
  have Z4468 := (m.poolC true [25, 62] [32] 0 1 (by decide))
  have Z4471 := (m.poolC true [26, 31] [32] 0 0 (by decide))
  have Z4476 := (m.poolC true [26, 35] [32] 0 1 (by decide))
  have Z4479 := (m.poolC true [26, 37] [32] 0 0 (by decide))
  have Z4492 := (m.poolC true [26, 42] [32] 0 1 (by decide))
  have Z4494 := (m.poolC true [26, 47] [16] 1 0 (by decide))
  have Z4495 := (m.poolC true [26, 47] [32] 0 0 (by decide))
  have Z4496 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4498 := (m.poolC true [26, 55] [16] 1 0 (by decide))
  have Z4500 := (m.poolC true [26, 55] [32] 0 1 (by decide))
  have Z4506 := (m.poolC true [26, 61] [16] 1 0 (by decide))
  have Z4507 := (m.poolC true [26, 61] [32] 0 0 (by decide))
  have Z4508 := (m.poolC true [26, 61] [32] 0 1 (by decide))
  have Z4511 := (m.poolC true [26, 62] [32] 0 0 (by decide))
  have Z4512 := (m.poolC true [26, 62] [32] 0 1 (by decide))
  have Z4515 := (m.poolC true [31, 35] [32] 0 0 (by decide))
  have Z4517 := (m.poolC true [31, 37] [16] 0 0 (by decide))
  have Z4519 := (m.poolC true [31, 37] [32] 0 0 (by decide))
  have Z4531 := (m.poolC true [31, 42] [32] 0 0 (by decide))
  have Z4534 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4535 := (m.poolC true [31, 47] [32] 0 0 (by decide))
  have Z4536 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4538 := (m.poolC true [31, 55] [16] 1 0 (by decide))
  have Z4539 := (m.poolC true [31, 55] [32] 0 0 (by decide))
  have Z4540 := (m.poolC true [31, 55] [32] 0 1 (by decide))
  have Z4546 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4547 := (m.poolC true [31, 61] [32] 0 0 (by decide))
  have Z4548 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4551 := (m.poolC true [31, 62] [32] 0 0 (by decide))
  have Z4555 := (m.poolC true [35, 37] [32] 0 0 (by decide))
  have Z4556 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4566 := (m.poolC true [35, 42] [16] 1 0 (by decide))
  have Z4567 := (m.poolC true [35, 42] [32] 0 0 (by decide))
  have Z4568 := (m.poolC true [35, 42] [32] 0 1 (by decide))
  have Z4571 := (m.poolC true [35, 47] [32] 0 0 (by decide))
  have Z4576 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4583 := (m.poolC true [35, 61] [32] 0 0 (by decide))
  have Z4584 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4586 := (m.poolC true [35, 62] [16] 1 0 (by decide))
  have Z4587 := (m.poolC true [35, 62] [32] 0 0 (by decide))
  have Z4588 := (m.poolC true [35, 62] [32] 0 1 (by decide))
  have Z4599 := (m.poolC true [37, 42] [32] 0 0 (by decide))
  have Z4600 := (m.poolC true [37, 42] [32] 0 1 (by decide))
  have Z4603 := (m.poolC true [37, 47] [32] 0 0 (by decide))
  have Z4604 := (m.poolC true [37, 47] [32] 0 1 (by decide))
  have Z4607 := (m.poolC true [37, 55] [32] 0 0 (by decide))
  have Z4608 := (m.poolC true [37, 55] [32] 0 1 (by decide))
  have Z4615 := (m.poolC true [37, 61] [32] 0 0 (by decide))
  have Z4616 := (m.poolC true [37, 61] [32] 0 1 (by decide))
  have Z4619 := (m.poolC true [37, 62] [32] 0 0 (by decide))
  have Z4620 := (m.poolC true [37, 62] [32] 0 1 (by decide))
  have Z4675 := (m.poolC true [42, 47] [32] 0 0 (by decide))
  have Z4676 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4679 := (m.poolC true [42, 55] [32] 0 0 (by decide))
  have Z4680 := (m.poolC true [42, 55] [32] 0 1 (by decide))
  have Z4686 := (m.poolC true [42, 61] [16] 1 0 (by decide))
  have Z4687 := (m.poolC true [42, 61] [32] 0 0 (by decide))
  have Z4688 := (m.poolC true [42, 61] [32] 0 1 (by decide))
  have Z4691 := (m.poolC true [42, 62] [32] 0 0 (by decide))
  have Z4692 := (m.poolC true [42, 62] [32] 0 1 (by decide))
  have Z4693 := (m.poolC true [47, 55] [16] 0 0 (by decide))
  have Z4694 := (m.poolC true [47, 55] [16] 1 0 (by decide))
  have Z4695 := (m.poolC true [47, 55] [32] 0 0 (by decide))
  have Z4696 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4702 := (m.poolC true [47, 61] [16] 1 0 (by decide))
  have Z4703 := (m.poolC true [47, 61] [32] 0 0 (by decide))
  have Z4704 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4706 := (m.poolC true [47, 62] [16] 1 0 (by decide))
  have Z4707 := (m.poolC true [47, 62] [32] 0 0 (by decide))
  have Z4708 := (m.poolC true [47, 62] [32] 0 1 (by decide))
  have Z4714 := (m.poolC true [55, 61] [16] 1 0 (by decide))
  have Z4715 := (m.poolC true [55, 61] [32] 0 0 (by decide))
  have Z4716 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4718 := (m.poolC true [55, 62] [16] 1 0 (by decide))
  have Z4719 := (m.poolC true [55, 62] [32] 0 0 (by decide))
  have Z4720 := (m.poolC true [55, 62] [32] 0 1 (by decide))
  have Z4730 := (m.poolC true [61, 62] [16] 1 0 (by decide))
  have Z4731 := (m.poolC true [61, 62] [32] 0 0 (by decide))
  have Z4732 := (m.poolC true [61, 62] [32] 0 1 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [7, 13, 26] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [7, 13, 37] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 55] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 62] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [7, 14, 22] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [7, 14, 25] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [7, 14, 26] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 31] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 14, 35] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 14, 37] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [7, 14, 42] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 14, 55] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 14, 61] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 14, 62] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [7, 19, 21] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [7, 19, 22] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [7, 19, 37] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [7, 19, 42] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [7, 21, 26] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 21, 37] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [7, 21, 42] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 21, 62] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [7, 22, 25] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [7, 22, 26] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [7, 22, 37] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [7, 22, 42] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [7, 22, 61] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [7, 22, 62] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [7, 25, 26] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [7, 25, 35] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [7, 25, 37] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [7, 25, 55] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [7, 25, 62] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [7, 26, 35] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [7, 26, 37] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [7, 26, 55] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [7, 26, 61] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 26, 62] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [7, 31, 37] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [7, 31, 42] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 62] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [7, 35, 42] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 35, 62] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [7, 37, 42] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [7, 37, 55] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 37, 61] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 37, 62] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [7, 42, 55] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 55, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 61, 62] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 14, 37] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 14, 55] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [13, 19, 22] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 19, 62] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [13, 22, 25] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [13, 22, 26] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [13, 22, 37] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 22, 62] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 26, 61] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [14, 19, 35] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [14, 19, 37] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 47] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [14, 19, 55] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [14, 19, 62] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 31] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [14, 21, 55] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [14, 22, 26] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 47] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [14, 22, 55] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [14, 22, 62] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [14, 25, 37] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [14, 25, 55] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [14, 25, 62] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [14, 26, 35] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [14, 26, 37] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [14, 26, 42] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [14, 26, 55] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [14, 26, 62] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [14, 31, 37] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [14, 31, 42] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [14, 31, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [14, 31, 61] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [14, 35, 55] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [14, 37, 42] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [14, 37, 55] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [14, 37, 61] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 42, 47] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [14, 42, 55] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [14, 42, 62] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [14, 47, 55] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [14, 55, 61] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [19, 21, 22] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [19, 22, 26] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [19, 22, 31] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [19, 22, 37] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [19, 22, 55] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [19, 22, 62] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [19, 25, 55] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [19, 25, 62] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [19, 26, 37] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [19, 26, 42] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [19, 37, 42] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [19, 37, 61] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [19, 37, 62] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [19, 42, 55] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [19, 42, 62] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [19, 61, 62] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [21, 22, 26] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [21, 22, 42] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [21, 22, 62] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [21, 26, 61] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [22, 25, 31] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [22, 25, 37] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [22, 25, 42] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [22, 25, 55] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [22, 25, 61] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [22, 25, 62] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [22, 26, 37] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [22, 26, 55] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [22, 26, 61] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [22, 26, 62] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [22, 35, 47] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [22, 35, 55] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [22, 37, 42] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [22, 37, 55] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [22, 37, 61] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [22, 42, 47] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [22, 42, 55] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [22, 42, 62] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [22, 55, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [26, 35, 61] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [26, 37, 61] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [26, 55, 61] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [31, 42, 62] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [31, 61, 62] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [35, 37, 61] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 61, 62] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [37, 55, 61] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [42, 55, 61] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5964 := (m.poolC false [3, 9] [60] 0 1 (by decide))
  have Z5968 := (m.poolC false [3, 10] [60] 0 1 (by decide))
  have Z5976 := (m.poolC false [3, 17] [60] 0 1 (by decide))
  have Z5980 := (m.poolC false [3, 18] [60] 0 1 (by decide))
  have Z5986 := (m.poolC false [3, 27] [12] 1 0 (by decide))
  have Z5988 := (m.poolC false [3, 27] [60] 0 1 (by decide))
  have Z5990 := (m.poolC false [3, 33] [12] 1 0 (by decide))
  have Z5992 := (m.poolC false [3, 33] [60] 0 1 (by decide))
  have Z5994 := (m.poolC false [3, 34] [12] 1 0 (by decide))
  have Z5996 := (m.poolC false [3, 34] [60] 0 1 (by decide))
  have Z6000 := (m.poolC false [3, 39] [60] 0 1 (by decide))
  have Z6004 := (m.poolC false [3, 43] [60] 0 1 (by decide))
  have Z6006 := (m.poolC false [3, 51] [12] 1 0 (by decide))
  have Z6008 := (m.poolC false [3, 51] [60] 0 1 (by decide))
  have Z6012 := (m.poolC false [3, 53] [60] 0 1 (by decide))
  have Z6016 := (m.poolC false [3, 54] [60] 0 1 (by decide))
  have Z6020 := (m.poolC false [3, 57] [60] 0 1 (by decide))
  have Z6024 := (m.poolC false [3, 58] [60] 0 1 (by decide))
  have Z6028 := (m.poolC false [3, 63] [60] 0 1 (by decide))
  have Z6036 := (m.poolC false [5, 9] [60] 0 1 (by decide))
  have Z6048 := (m.poolC false [5, 17] [60] 0 1 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6060 := (m.poolC false [5, 27] [60] 0 1 (by decide))
  have Z6064 := (m.poolC false [5, 33] [60] 0 1 (by decide))
  have Z6068 := (m.poolC false [5, 34] [60] 0 1 (by decide))
  have Z6080 := (m.poolC false [5, 51] [60] 0 1 (by decide))
  have Z6084 := (m.poolC false [5, 53] [60] 0 1 (by decide))
  have Z6088 := (m.poolC false [5, 54] [60] 0 1 (by decide))
  have Z6092 := (m.poolC false [5, 57] [60] 0 1 (by decide))
  have Z6096 := (m.poolC false [5, 58] [60] 0 1 (by decide))
  have Z6100 := (m.poolC false [5, 63] [60] 0 1 (by decide))
  have Z6104 := (m.poolC false [6, 9] [60] 0 1 (by decide))
  have Z6120 := (m.poolC false [6, 18] [60] 0 1 (by decide))
  have Z6128 := (m.poolC false [6, 27] [60] 0 1 (by decide))
  have Z6132 := (m.poolC false [6, 33] [60] 0 1 (by decide))
  have Z6136 := (m.poolC false [6, 34] [60] 0 1 (by decide))
  have Z6144 := (m.poolC false [6, 43] [60] 0 1 (by decide))
  have Z6148 := (m.poolC false [6, 51] [60] 0 1 (by decide))
  have Z6154 := (m.poolC false [6, 54] [12] 1 0 (by decide))
  have Z6156 := (m.poolC false [6, 54] [60] 0 1 (by decide))
  have Z6160 := (m.poolC false [6, 57] [60] 0 1 (by decide))
  have Z6164 := (m.poolC false [6, 58] [60] 0 1 (by decide))
  have Z6166 := (m.poolC false [6, 63] [12] 1 0 (by decide))
  have Z6168 := (m.poolC false [6, 63] [60] 0 1 (by decide))
  have Z6172 := (m.poolC false [9, 10] [60] 0 1 (by decide))
  have Z6180 := (m.poolC false [9, 17] [60] 0 1 (by decide))
  have Z6184 := (m.poolC false [9, 18] [60] 0 1 (by decide))
  have Z6192 := (m.poolC false [9, 27] [60] 0 1 (by decide))
  have Z6196 := (m.poolC false [9, 33] [60] 0 1 (by decide))
  have Z6200 := (m.poolC false [9, 34] [60] 0 1 (by decide))
  have Z6204 := (m.poolC false [9, 39] [60] 0 1 (by decide))
  have Z6208 := (m.poolC false [9, 43] [60] 0 1 (by decide))
  have Z6212 := (m.poolC false [9, 51] [60] 0 1 (by decide))
  have Z6216 := (m.poolC false [9, 53] [60] 0 1 (by decide))
  have Z6220 := (m.poolC false [9, 54] [60] 0 1 (by decide))
  have Z6224 := (m.poolC false [9, 57] [60] 0 1 (by decide))
  have Z6228 := (m.poolC false [9, 58] [60] 0 1 (by decide))
  have Z6232 := (m.poolC false [9, 63] [60] 0 1 (by decide))
  have Z6244 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6252 := (m.poolC false [10, 27] [60] 0 1 (by decide))
  have Z6256 := (m.poolC false [10, 33] [60] 0 1 (by decide))
  have Z6260 := (m.poolC false [10, 34] [60] 0 1 (by decide))
  have Z6264 := (m.poolC false [10, 39] [60] 0 1 (by decide))
  have Z6272 := (m.poolC false [10, 51] [60] 0 1 (by decide))
  have Z6280 := (m.poolC false [10, 54] [60] 0 1 (by decide))
  have Z6284 := (m.poolC false [10, 57] [60] 0 1 (by decide))
  have Z6288 := (m.poolC false [10, 58] [60] 0 1 (by decide))
  have Z6292 := (m.poolC false [10, 63] [60] 0 1 (by decide))
  have Z6352 := (m.poolC false [17, 18] [60] 0 1 (by decide))
  have Z6360 := (m.poolC false [17, 27] [60] 0 1 (by decide))
  have Z6364 := (m.poolC false [17, 33] [60] 0 1 (by decide))
  have Z6368 := (m.poolC false [17, 34] [60] 0 1 (by decide))
  have Z6370 := (m.poolC false [17, 39] [12] 1 0 (by decide))
  have Z6372 := (m.poolC false [17, 39] [60] 0 1 (by decide))
  have Z6380 := (m.poolC false [17, 51] [60] 0 1 (by decide))
  have Z6384 := (m.poolC false [17, 53] [60] 0 1 (by decide))
  have Z6392 := (m.poolC false [17, 57] [60] 0 1 (by decide))
  have Z6400 := (m.poolC false [17, 63] [60] 0 1 (by decide))
  have Z6408 := (m.poolC false [18, 27] [60] 0 1 (by decide))
  have Z6412 := (m.poolC false [18, 33] [60] 0 1 (by decide))
  have Z6416 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6420 := (m.poolC false [18, 39] [60] 0 1 (by decide))
  have Z6424 := (m.poolC false [18, 43] [60] 0 1 (by decide))
  have Z6428 := (m.poolC false [18, 51] [60] 0 1 (by decide))
  have Z6432 := (m.poolC false [18, 53] [60] 0 1 (by decide))
  have Z6436 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6440 := (m.poolC false [18, 57] [60] 0 1 (by decide))
  have Z6444 := (m.poolC false [18, 58] [60] 0 1 (by decide))
  have Z6448 := (m.poolC false [18, 63] [60] 0 1 (by decide))
  have Z6496 := (m.poolC false [27, 33] [60] 0 1 (by decide))
  have Z6500 := (m.poolC false [27, 34] [60] 0 1 (by decide))
  have Z6504 := (m.poolC false [27, 39] [60] 0 1 (by decide))
  have Z6508 := (m.poolC false [27, 43] [60] 0 1 (by decide))
  have Z6510 := (m.poolC false [27, 51] [12] 1 0 (by decide))
  have Z6512 := (m.poolC false [27, 51] [60] 0 1 (by decide))
  have Z6516 := (m.poolC false [27, 53] [60] 0 1 (by decide))
  have Z6520 := (m.poolC false [27, 54] [60] 0 1 (by decide))
  have Z6524 := (m.poolC false [27, 57] [60] 0 1 (by decide))
  have Z6525 := (m.poolC false [27, 58] [12] 0 0 (by decide))
  have Z6528 := (m.poolC false [27, 58] [60] 0 1 (by decide))
  have Z6532 := (m.poolC false [27, 63] [60] 0 1 (by decide))
  have Z6534 := (m.poolC false [33, 34] [12] 1 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [60] 0 1 (by decide))
  have Z6540 := (m.poolC false [33, 39] [60] 0 1 (by decide))
  have Z6544 := (m.poolC false [33, 43] [60] 0 1 (by decide))
  have Z6546 := (m.poolC false [33, 51] [12] 1 0 (by decide))
  have Z6548 := (m.poolC false [33, 51] [60] 0 1 (by decide))
  have Z6552 := (m.poolC false [33, 53] [60] 0 1 (by decide))
  have Z6556 := (m.poolC false [33, 54] [60] 0 1 (by decide))
  have Z6560 := (m.poolC false [33, 57] [60] 0 1 (by decide))
  have Z6564 := (m.poolC false [33, 58] [60] 0 1 (by decide))
  have Z6565 := (m.poolC false [33, 63] [12] 0 0 (by decide))
  have Z6567 := (m.poolC false [33, 63] [60] 0 0 (by decide))
  have Z6568 := (m.poolC false [33, 63] [60] 0 1 (by decide))
  have Z6572 := (m.poolC false [34, 39] [60] 0 1 (by decide))
  have Z6575 := (m.poolC false [34, 43] [60] 0 0 (by decide))
  have Z6576 := (m.poolC false [34, 43] [60] 0 1 (by decide))
  have Z6578 := (m.poolC false [34, 51] [12] 1 0 (by decide))
  have Z6580 := (m.poolC false [34, 51] [60] 0 1 (by decide))
  have Z6584 := (m.poolC false [34, 53] [60] 0 1 (by decide))
  have Z6588 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6592 := (m.poolC false [34, 57] [60] 0 1 (by decide))
  have Z6596 := (m.poolC false [34, 58] [60] 0 1 (by decide))
  have Z6600 := (m.poolC false [34, 63] [60] 0 1 (by decide))
  have Z6604 := (m.poolC false [39, 43] [60] 0 1 (by decide))
  have Z6608 := (m.poolC false [39, 51] [60] 0 1 (by decide))
  have Z6616 := (m.poolC false [39, 54] [60] 0 1 (by decide))
  have Z6620 := (m.poolC false [39, 57] [60] 0 1 (by decide))
  have Z6624 := (m.poolC false [39, 58] [60] 0 1 (by decide))
  have Z6626 := (m.poolC false [39, 63] [12] 1 0 (by decide))
  have Z6628 := (m.poolC false [39, 63] [60] 0 1 (by decide))
  have Z6632 := (m.poolC false [43, 51] [60] 0 1 (by decide))
  have Z6640 := (m.poolC false [43, 54] [60] 0 1 (by decide))
  have Z6644 := (m.poolC false [43, 57] [60] 0 1 (by decide))
  have Z6648 := (m.poolC false [43, 58] [60] 0 1 (by decide))
  have Z6651 := (m.poolC false [43, 63] [60] 0 0 (by decide))
  have Z6652 := (m.poolC false [43, 63] [60] 0 1 (by decide))
  have Z6656 := (m.poolC false [51, 53] [60] 0 1 (by decide))
  have Z6660 := (m.poolC false [51, 54] [60] 0 1 (by decide))
  have Z6664 := (m.poolC false [51, 57] [60] 0 1 (by decide))
  have Z6668 := (m.poolC false [51, 58] [60] 0 1 (by decide))
  have Z6672 := (m.poolC false [51, 63] [60] 0 1 (by decide))
  have Z6676 := (m.poolC false [53, 54] [60] 0 1 (by decide))
  have Z6680 := (m.poolC false [53, 57] [60] 0 1 (by decide))
  have Z6682 := (m.poolC false [53, 58] [12] 1 0 (by decide))
  have Z6684 := (m.poolC false [53, 58] [60] 0 1 (by decide))
  have Z6688 := (m.poolC false [53, 63] [60] 0 1 (by decide))
  have Z6692 := (m.poolC false [54, 57] [60] 0 1 (by decide))
  have Z6696 := (m.poolC false [54, 58] [60] 0 1 (by decide))
  have Z6700 := (m.poolC false [54, 63] [60] 0 1 (by decide))
  have Z6704 := (m.poolC false [57, 58] [60] 0 1 (by decide))
  have Z6706 := (m.poolC false [57, 63] [12] 1 0 (by decide))
  have Z6708 := (m.poolC false [57, 63] [60] 0 1 (by decide))
  have Z6712 := (m.poolC false [58, 63] [60] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 6] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 63] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 6, 18] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 6, 27] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 6, 39] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 6, 43] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 6, 51] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 6, 63] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 63] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 63] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 27, 57] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 27, 63] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 63] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 39, 63] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 43, 63] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 51, 63] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 53, 58] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 6, 27] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 6, 43] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 6, 63] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 10, 43] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6963 := (m.poolC false [5, 18, 39] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 27, 57] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 27, 58] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 39, 54] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 43, 63] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 53, 58] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 53, 63] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [6, 9, 27] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [6, 10, 27] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [6, 10, 43] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [6, 10, 63] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [6, 17, 39] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [6, 18, 51] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [6, 18, 63] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [6, 27, 39] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [6, 27, 43] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [6, 27, 57] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [6, 27, 58] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [6, 27, 63] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [6, 39, 43] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [6, 39, 51] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [6, 39, 63] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [6, 43, 63] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [6, 53, 58] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [6, 54, 63] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [9, 10, 63] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [9, 27, 53] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [9, 33, 57] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [9, 39, 63] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [9, 43, 63] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [9, 53, 58] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [9, 54, 63] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [10, 17, 39] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [10, 17, 58] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [10, 17, 63] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [10, 18, 43] [] 0 0 (by decide))
  have Z7330 := (m.poolC false [10, 18, 58] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [10, 18, 63] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7348 := (m.poolC false [10, 27, 53] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [10, 27, 54] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [10, 27, 58] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [10, 27, 63] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [10, 33, 63] [] 0 0 (by decide))
  have Z7363 := (m.poolC false [10, 34, 43] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [10, 39, 53] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [10, 39, 58] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [10, 39, 63] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [10, 43, 54] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [10, 43, 58] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [10, 43, 63] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [10, 53, 58] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [10, 54, 63] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [10, 58, 63] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 63] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 27, 58] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 27, 63] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 39, 54] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [17, 39, 57] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 39, 58] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [17, 39, 63] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [17, 51, 63] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 53, 58] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [17, 58, 63] [] 0 0 (by decide))
  have Z7580 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 27, 58] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 27, 63] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7606 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [18, 39, 53] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [18, 39, 63] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [18, 43, 63] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 51, 63] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 53, 58] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [18, 54, 63] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [27, 39, 53] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [27, 39, 57] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [27, 39, 63] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [27, 43, 57] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [27, 43, 58] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [27, 43, 63] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [27, 51, 57] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [27, 51, 63] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [27, 53, 58] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [27, 54, 58] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [27, 54, 63] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [27, 57, 58] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [27, 57, 63] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [27, 58, 63] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 63] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [33, 39, 54] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 39, 58] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 43, 63] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 51, 63] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 53, 58] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [33, 53, 63] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 57, 63] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [34, 39, 53] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 39, 63] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [34, 43, 63] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [34, 53, 58] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [39, 43, 53] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [39, 43, 54] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [39, 43, 63] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [39, 51, 63] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [39, 53, 54] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [39, 53, 57] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [39, 53, 58] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [39, 53, 63] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [39, 54, 63] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [39, 57, 63] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [39, 58, 63] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [43, 51, 57] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [43, 51, 63] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [43, 53, 58] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [43, 57, 58] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [51, 53, 58] [] 0 0 (by decide))
  have Z7840 := (m.poolC false [51, 57, 58] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [51, 57, 63] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [51, 58, 63] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [53, 54, 58] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [53, 57, 58] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [53, 58, 63] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [57, 58, 63] [] 0 0 (by decide))
  intro h12 h24 h56 h60 h64 h72 h76 h80 h94 h99 h103 h106 h112 h120 h124
  have u12 := posOk (f:=f) (i:=12) ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mpr h12)
  have u24 := posOk (f:=f) (i:=24) ((cell (p:=z) (x:=23) (s:=0) (by decide) (by decide)).mpr h24)
  have u56 := negOk (f:=f) (i:=56) (fun eq => h56 ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mp eq))
  have u60 := posOk (f:=f) (i:=60) ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mpr h60)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u72 := negOk (f:=f) (i:=72) (fun eq => h72 ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u80 := posOk (f:=f) (i:=80) ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mpr h80)
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u99 := negOk (f:=f) (i:=99) (fun eq => h99 ((cell (p:=z) (x:=34) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := posOk (f:=f) (i:=103) ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mpr h103)
  have u106 := posOk (f:=f) (i:=106) ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mpr h106)
  have u112 := negOk (f:=f) (i:=112) (fun eq => h112 ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u16 := (R u80 Z777 80)
  have u88 := (R u24 Z1201 24)
  have u29 := Z1466
  have u93 := Z1467
  have u39 := (R u103 Z1977 103)
  have u42 := (R u106 Z2136 106)
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have good : Claims4 f s38279 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3719,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨Z983,(R Z4702 u112 112),Z983,Z983⟩,⟨(R Z1736 u42 42),Z5515,(R Z1736 u42 42),(R Z1736 u42 42)⟩,⟨(R u113 Z2555 113),(R Z6700 u64 64),(R u113 Z2555 113),(R u113 Z2555 113)⟩⟩,⟨⟨(R u12 Z161 12),(R Z3998 u72 72),(R u12 Z161 12),(R u12 Z161 12)⟩,⟨(R (R Z1147 u88 88) u94 94),(R (R (R Z4834 u56 56) u72 72) u120 120),(R (R Z1147 u88 88) u94 94),(R (R Z1147 u88 88) u94 94)⟩,⟨Z1946,(R (R Z5694 u56 56) u120 120),Z1946,Z1946⟩,⟨(R u103 Z2830 103),Z6963,(R u103 Z2830 103),(R u103 Z2830 103)⟩⟩,⟨⟨(R u1 Z408 1),Z4251,(R u1 Z408 1),(R u1 Z408 1)⟩,⟨(R Z1354 u94 94),Z5156,(R Z1354 u94 94),(R Z1354 u94 94)⟩,⟨(R u106 Z2186 106),Z6052,(R u106 Z2186 106),(R u106 Z2186 106)⟩,⟨(R u109 (R u93 Z3141 93) 109),(R Z7376 u64 64),(R u109 (R u93 Z3141 93) 109),(R u109 (R u93 Z3141 93) 109)⟩⟩,⟨⟨(R Z694 u16 16),Z4468,(R Z694 u16 16),(R Z694 u16 16)⟩,⟨(R u29 Z1476 29),Z5351,(R u29 Z1476 29),(R u29 Z1476 29)⟩,⟨(R u109 (R u106 Z2360 106) 109),Z6436,(R u109 (R u106 Z2360 106) 109),(R u109 (R u106 Z2360 106) 109)⟩,⟨Z3439,Z7743,Z3439,Z3439⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3765,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R u24 Z1000 24),(R Z4754 u72 72),(R u24 Z1000 24),(R u24 Z1000 24)⟩,⟨Z1819,Z5553,Z1819,Z1819⟩,⟨(R u113 Z2605 113),Z6753,(R u113 Z2605 113),(R u113 Z2605 113)⟩⟩,⟨⟨(R u65 Z232 65),(R (R (R Z4035 u56 56) u72 72) u120 120),(R u65 Z232 65),(R u65 Z232 65)⟩,⟨(R Z1195 u88 88),(R (R Z4863 u72 72) u112 112),(R Z1195 u88 88),(R Z1195 u88 88)⟩,⟨Z1976,(R (R (R Z5743 u56 56) u112 112) u120 120),Z1976,Z1976⟩,⟨Z2964,Z7061,Z2964,Z2964⟩⟩,⟨⟨(R u106 Z505 106),Z4314,(R u106 Z505 106),(R u106 Z505 106)⟩,⟨Z1389,(R Z5203 u112 112),Z1389,Z1389⟩,⟨Z2234,Z6148,Z2234,Z2234⟩,⟨Z3211,(R Z7531 u99 99),Z3211,Z3211⟩⟩,⟨⟨(R u80 Z759 80),Z4517,(R u80 Z759 80),(R u80 Z759 80)⟩,⟨(R u29 Z1503 29),(R (R Z5386 u56 56) u120 120),(R u29 Z1503 29),(R u29 Z1503 29)⟩,⟨(R u109 (R u103 Z2422 103) 109),(R Z6534 u99 99),(R u109 (R u103 Z2422 103) 109),(R u109 (R u103 Z2422 103) 109)⟩,⟨Z3498,Z7798,Z3498,Z3498⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3854,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨Z1029,(R Z4782 u72 72),Z1029,Z1029⟩,⟨Z1837,(R (R Z5594 u56 56) u120 120),Z1837,Z1837⟩,⟨(R u49 Z2682 49),(R Z6817 u64 64),(R u49 Z2682 49),(R u49 Z2682 49)⟩⟩,⟨⟨Z292,Z4152,Z292,Z292⟩,⟨(R (R u24 Z1224 24) u56 56),(R Z5083 u112 112),(R (R u24 Z1224 24) u56 56),(R (R u24 Z1224 24) u56 56)⟩,⟨Z2043,(R (R Z5812 u56 56) u120 120),Z2043,Z2043⟩,⟨Z3015,Z7180,Z3015,Z3015⟩⟩,⟨⟨Z558,Z4370,Z558,Z558⟩,⟨Z1410,Z5252,Z1410,Z1410⟩,⟨(R u60 (R u12 Z2262 12) 60),Z6216,(R u60 (R u12 Z2262 12) 60),(R u60 (R u12 Z2262 12) 60)⟩,⟨(R (R Z3314 u112 112) u120 120),Z7606,(R (R Z3314 u112 112) u120 120),(R (R Z3314 u112 112) u120 120)⟩⟩,⟨⟨Z883,Z4567,Z883,Z883⟩,⟨(R u29 Z1567 29),Z5430,(R u29 Z1567 29),(R u29 Z1567 29)⟩,⟨(R u113 Z2506 113),(R Z6578 u99 99),(R u113 Z2506 113),(R u113 Z2506 113)⟩,⟨Z3591,Z7835,Z3591,Z3591⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3878,(R u1 Z101 1),(R u1 Z101 1)⟩,⟨(R u93 Z1083 93),(R (R (R Z4809 u56 56) u72 72) u120 120),(R u93 Z1083 93),(R u93 Z1083 93)⟩,⟨(R Z1867 u99 99),(R Z5645 u112 112),(R Z1867 u99 99),(R Z1867 u99 99)⟩,⟨Z2777,Z6856,Z2777,Z2777⟩⟩,⟨⟨(R u103 Z342 103),Z4212,(R u103 Z342 103),(R u103 Z342 103)⟩,⟨Z1327,Z5113,Z1327,Z1327⟩,⟨(R u106 Z2170 106),Z5988,(R u106 Z2170 106),(R u106 Z2170 106)⟩,⟨(R u60 Z3054 60),(R Z7319 u64 64),(R u60 Z3054 60),(R u60 Z3054 60)⟩⟩,⟨⟨(R u12 Z585 12),Z4427,(R u12 Z585 12),(R u12 Z585 12)⟩,⟨(R u60 (R u12 Z1432 12) 60),(R (R Z5309 u56 56) u120 120),(R u60 (R u12 Z1432 12) 60),(R u60 (R u12 Z1432 12) 60)⟩,⟨(R u109 Z2319 109),Z6360,(R u109 Z2319 109),(R u109 Z2319 109)⟩,⟨Z3352,Z7716,Z3352,Z3352⟩⟩,⟨⟨Z934,Z4616,Z934,Z934⟩,⟨Z1639,Z5463,Z1639,Z1639⟩,⟨(R u49 Z2523 49),Z6644,(R u49 Z2523 49),(R u49 Z2523 49)⟩,Z3644⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3733,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z988,(R Z4707 u112 112),Z988,Z988⟩,⟨(R u106 Z1752 106),Z5521,(R u106 Z1752 106),(R u106 Z1752 106)⟩,⟨Z2575,(R Z6712 u64 64),Z2575,Z2575⟩⟩,⟨⟨(R (R Z188 u72 72) u76 76),(R Z4003 u72 72),(R (R Z188 u72 72) u76 76),(R (R Z188 u72 72) u76 76)⟩,⟨(R u24 Z1155 24),(R Z4839 u72 72),(R u24 Z1155 24),(R u24 Z1155 24)⟩,⟨Z1957,(R Z5701 u112 112),Z1957,Z1957⟩,⟨(R Z2835 u120 120),Z6990,(R Z2835 u120 120),(R Z2835 u120 120)⟩⟩,⟨⟨(R u65 Z446 65),Z4262,(R u65 Z446 65),(R u65 Z446 65)⟩,⟨(R Z1359 u94 94),Z5163,(R Z1359 u94 94),(R Z1359 u94 94)⟩,⟨Z2197,Z6080,Z2197,Z2197⟩,⟨Z3158,Z7390,Z3158,Z3158⟩⟩,⟨⟨Z715,Z4492,Z715,Z715⟩,⟨(R u29 Z1483 29),(R Z5358 u112 112),(R u29 Z1483 29),(R u29 Z1483 29)⟩,⟨(R u109 Z2364 109),Z6496,(R u109 Z2364 109),(R u109 Z2364 109)⟩,⟨Z3455,Z7748,Z3455,Z3455⟩⟩⟩,⟨⟨⟨Z35,Z3794,Z35,Z35⟩,⟨Z1004,(R Z4759 u72 72),Z1004,Z1004⟩,⟨Z1823,(R (R Z5573 u56 56) u120 120),Z1823,Z1823⟩,⟨(R Z2626 u99 99),(R Z6770 u99 99),(R Z2626 u99 99),(R Z2626 u99 99)⟩⟩,⟨⟨Z249,(R Z4046 u72 72),Z249,Z249⟩,⟨(R Z1199 u88 88),(R (R (R Z4872 u56 56) u72 72) u120 120),(R Z1199 u88 88),(R Z1199 u88 88)⟩,⟨(R u103 Z2012 103),(R (R Z5757 u56 56) u120 120),(R u103 Z2012 103),(R u103 Z2012 103)⟩,⟨(R u106 Z2989 106),(R Z7106 u64 64),(R u106 Z2989 106),(R u106 Z2989 106)⟩⟩,⟨⟨(R u12 Z518 12),Z4322,(R u12 Z518 12),(R u12 Z518 12)⟩,⟨Z1394,(R Z5217 u112 112),Z1394,Z1394⟩,⟨(R Z2239 u99 99),Z6164,(R Z2239 u99 99),(R Z2239 u99 99)⟩,⟨(R Z3235 u64 64),Z7542,(R Z3235 u64 64),(R Z3235 u64 64)⟩⟩,⟨⟨(R (R u80 (R (R Z825 u72 72) u76 76) 80) u112 112),(R Z4535 u112 112),(R (R u80 (R (R Z825 u72 72) u76 76) 80) u112 112),(R (R u80 (R (R Z825 u72 72) u76 76) 80) u112 112)⟩,⟨(R u29 Z1507 29),Z5407,(R u29 Z1507 29),(R u29 Z1507 29)⟩,⟨(R Z2457 u16 16),Z6546,(R Z2457 u16 16),(R Z2457 u16 16)⟩,⟨Z3506,(R Z7807 u64 64),Z3506,Z3506⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3859,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R Z1036 u88 88),(R Z4788 u72 72),(R Z1036 u88 88),(R Z1036 u88 88)⟩,⟨Z1855,(R (R Z5604 u56 56) u120 120),Z1855,Z1855⟩,⟨(R u113 Z2719 113),Z6832,(R u113 Z2719 113),(R u113 Z2719 113)⟩⟩,⟨⟨(R Z296 u72 72),(R (R Z4176 u56 56) u120 120),(R Z296 u72 72),(R Z296 u72 72)⟩,⟨(R u29 Z1267 29),Z5089,(R u29 Z1267 29),(R u29 Z1267 29)⟩,⟨(R u103 Z2057 103),(R Z5855 u112 112),(R u103 Z2057 103),(R u103 Z2057 103)⟩,⟨Z3038,Z7238,Z3038,Z3038⟩⟩,⟨⟨(R Z562 u76 76),Z4400,(R Z562 u76 76),(R Z562 u76 76)⟩,⟨Z1414,Z5262,Z1414,Z1414⟩,⟨(R u45 Z2298 45),(R Z6232 u64 64),(R u45 Z2298 45),(R u45 Z2298 45)⟩,⟨Z3318,(R Z7622 u64 64),Z3318,Z3318⟩⟩,⟨⟨Z907,Z4583,Z907,Z907⟩,⟨(R u93 Z1581 93),(R Z5438 u112 112),(R u93 Z1581 93),(R u93 Z1581 93)⟩,⟨(R u113 Z2510 113),(R Z6592 u99 99),(R u113 Z2510 113),(R u113 Z2510 113)⟩,⟨Z3614,Z7844,Z3614,Z3614⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3882,(R u65 Z115 65),(R u65 Z115 65)⟩,⟨(R u24 Z1107 24),(R Z4814 u72 72),(R u24 Z1107 24),(R u24 Z1107 24)⟩,⟨(R u109 (R u103 Z1899 103) 109),Z5653,(R u109 (R u103 Z1899 103) 109),(R u109 (R u103 Z1899 103) 109)⟩,⟨(R Z2781 u120 120),Z6863,(R Z2781 u120 120),(R Z2781 u120 120)⟩⟩,⟨⟨(R u103 Z346 103),Z4220,(R u103 Z346 103),(R u103 Z346 103)⟩,⟨Z1332,(R (R Z5123 u56 56) u120 120),Z1332,Z1332⟩,⟨(R u106 Z2174 106),(R Z5996 u99 99),(R u106 Z2174 106),(R u106 Z2174 106)⟩,⟨(R u60 Z3061 60),(R Z7331 u64 64),(R u60 Z3061 60),(R u60 Z3061 60)⟩⟩,⟨⟨(R (R u12 Z590 12) u16 16),Z4446,(R (R u12 Z590 12) u16 16),(R (R u12 Z590 12) u16 16)⟩,⟨Z1444,Z5318,Z1444,Z1444⟩,⟨(R u109 Z2323 109),Z6372,(R u109 Z2323 109),(R u109 Z2323 109)⟩,⟨Z3372,Z7725,Z3372,Z3372⟩⟩,⟨⟨Z959,(R Z4676 u112 112),Z959,Z959⟩,⟨Z1659,Z5479,Z1659,Z1659⟩,⟨(R u49 Z2527 49),Z6656,(R u49 Z2527 49),(R u49 Z2527 49)⟩,Z3651⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3756,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z992,(R (R Z4716 u56 56) u120 120),Z992,Z992⟩,⟨(R u106 Z1756 106),(R (R Z5528 u56 56) u120 120),(R u106 Z1756 106),(R u106 Z1756 106)⟩,⟨(R u49 Z2586 49),Z6724,(R u49 Z2586 49),(R u49 Z2586 49)⟩⟩,⟨⟨(R (R Z192 u72 72) u76 76),(R Z4012 u72 72),(R (R Z192 u72 72) u76 76),(R (R Z192 u72 72) u76 76)⟩,⟨Z1167,(R Z4848 u72 72),Z1167,Z1167⟩,⟨Z1966,Z5708,Z1966,Z1966⟩,⟨(R u113 Z2928 113),Z7011,(R u113 Z2928 113),(R u113 Z2928 113)⟩⟩,⟨⟨(R u12 Z471 12),Z4292,(R u12 Z471 12),(R u12 Z471 12)⟩,⟨Z1370,(R (R (R Z5183 u56 56) u112 112) u120 120),Z1370,Z1370⟩,⟨Z2211,Z6096,Z2211,Z2211⟩,⟨Z3183,Z7493,Z3183,Z3183⟩⟩,⟨⟨(R Z746 u16 16),(R (R Z4498 u56 56) u120 120),(R Z746 u16 16),(R Z746 u16 16)⟩,⟨(R u93 Z1493 93),(R Z5368 u112 112),(R u93 Z1493 93),(R u93 Z1493 93)⟩,⟨(R u45 Z2385 45),Z6510,(R u45 Z2385 45),(R u45 Z2385 45)⟩,⟨Z3462,(R Z7762 u64 64),Z3462,Z3462⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3800,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R u24 Z1008 24),(R Z4770 u72 72),(R u24 Z1008 24),(R u24 Z1008 24)⟩,⟨Z1827,(R Z5580 u112 112),Z1827,Z1827⟩,⟨Z2664,Z6798,Z2664,Z2664⟩⟩,⟨⟨Z264,Z4126,Z264,Z264⟩,⟨(R u24 Z1204 24),(R (R (R (R Z4894 u56 56) u72 72) u112 112) u120 120),(R u24 Z1204 24),(R u24 Z1204 24)⟩,⟨(R u103 (R Z2024 u99 99) 103),(R (R (R Z5779 u56 56) u112 112) u120 120),(R u103 (R Z2024 u99 99) 103),(R u103 (R Z2024 u99 99) 103)⟩,⟨(R Z2994 u124 124),Z7126,(R Z2994 u124 124),(R Z2994 u124 124)⟩⟩,⟨⟨Z531,(R Z4350 u112 112),Z531,Z531⟩,⟨Z1401,(R Z5230 u112 112),Z1401,Z1401⟩,⟨Z2247,Z6180,Z2247,Z2247⟩,⟨Z3259,(R Z7556 u64 64),Z3259,Z3259⟩⟩,⟨⟨(R u49 (R u1 Z840 1) 49),(R (R Z4540 u56 56) u120 120),(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨Z1553,(R (R Z5413 u56 56) u120 120),Z1553,Z1553⟩,⟨(R (R Z2461 u16 16) u64 64),Z6560,(R (R Z2461 u16 16) u64 64),(R (R Z2461 u16 16) u64 64)⟩,⟨Z3563,(R Z7811 u64 64),Z3563,Z3563⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3864,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R Z1041 u88 88),(R (R (R Z4795 u56 56) u72 72) u120 120),(R Z1041 u88 88),(R Z1041 u88 88)⟩,⟨Z1859,(R (R Z5613 u56 56) u120 120),Z1859,Z1859⟩,⟨Z2742,(R Z6839 u99 99),Z2742,Z2742⟩⟩,⟨⟨Z300,Z4190,Z300,Z300⟩,⟨(R u93 Z1292 93),(R (R Z5098 u56 56) u120 120),(R u93 Z1292 93),(R u93 Z1292 93)⟩,⟨(R u109 (R u106 Z2110 106) 109),(R (R (R Z5864 u56 56) u112 112) u120 120),(R u109 (R u106 Z2110 106) 109),(R u109 (R u106 Z2110 106) 109)⟩,⟨Z3044,(R Z7248 u99 99),Z3044,Z3044⟩⟩,⟨⟨(R u12 Z568 12),(R (R Z4406 u56 56) u120 120),(R u12 Z568 12),(R u12 Z568 12)⟩,⟨(R u60 Z1420 60),Z5279,(R u60 Z1420 60),(R u60 Z1420 60)⟩,⟨(R u45 Z2305 45),(R Z6260 u99 99),(R u45 Z2305 45),(R u45 Z2305 45)⟩,⟨Z3327,Z7690,Z3327,Z3327⟩⟩,⟨⟨Z923,Z4588,Z923,Z923⟩,⟨(R u93 Z1591 93),Z5443,(R u93 Z1591 93),(R u93 Z1591 93)⟩,⟨(R u113 Z2514 113),Z6608,(R u113 Z2514 113),(R u113 Z2514 113)⟩,Z3619⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3938,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨Z1127,(R Z4820 u72 72),Z1127,Z1127⟩,⟨(R u109 (R u103 Z1912 103) 109),Z5661,(R u109 (R u103 Z1912 103) 109),(R u109 (R u103 Z1912 103) 109)⟩,⟨Z2787,Z6890,Z2787,Z2787⟩⟩,⟨⟨(R u24 Z359 24),(R Z4235 u112 112),(R u24 Z359 24),(R u24 Z359 24)⟩,⟨Z1337,Z5132,Z1337,Z1337⟩,⟨(R u106 Z2178 106),Z6008,(R u106 Z2178 106),(R u106 Z2178 106)⟩,⟨(R u60 Z3068 60),Z7349,(R u60 Z3068 60),(R u60 Z3068 60)⟩⟩,⟨⟨(R u45 (R u29 Z638 29) 45),(R Z4451 u112 112),(R u45 (R u29 Z638 29) 45),(R u45 (R u29 Z638 29) 45)⟩,⟨(R (R Z1464 u76 76) u124 124),Z5329,(R (R Z1464 u76 76) u124 124),(R (R Z1464 u76 76) u124 124)⟩,⟨(R u109 Z2328 109),(R Z6400 u64 64),(R u109 Z2328 109),(R u109 Z2328 109)⟩,⟨Z3385,(R Z7731 u64 64),Z3385,Z3385⟩⟩,⟨⟨Z968,Z4687,Z968,Z968⟩,⟨(R u49 (R u1 Z1679 1) 49),(R (R (R Z5499 u56 56) u112 112) u120 120),(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u49 Z2531 49),(R Z6672 u64 64),(R u49 Z2531 49),(R u49 Z2531 49)⟩,Z3671⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3761,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R u24 Z996 24),Z4730,(R u24 Z996 24),(R u24 Z996 24)⟩,⟨(R Z1788 u39 39),(R (R Z5538 u56 56) u120 120),(R Z1788 u39 39),(R Z1788 u39 39)⟩,⟨(R u49 Z2590 49),Z6740,(R u49 Z2590 49),(R u49 Z2590 49)⟩⟩,⟨⟨Z218,(R Z4028 u72 72),Z218,Z218⟩,⟨Z1191,(R (R (R Z4855 u56 56) u72 72) u120 120),Z1191,Z1191⟩,⟨Z1971,Z5723,Z1971,Z1971⟩,⟨Z2942,Z7029,Z2942,Z2942⟩⟩,⟨⟨(R u106 Z495 106),(R (R Z4300 u56 56) u120 120),(R u106 Z495 106),(R u106 Z495 106)⟩,⟨Z1383,(R (R Z5189 u56 56) u120 120),Z1383,Z1383⟩,⟨Z2221,Z6128,Z2221,Z2221⟩,⟨(R Z3206 u94 94),Z7516,(R Z3206 u94 94),(R Z3206 u94 94)⟩⟩,⟨⟨(R u80 Z755 80),Z4508,(R u80 Z755 80),(R u80 Z755 80)⟩,⟨(R u93 Z1497 93),(R (R Z5378 u56 56) u120 120),(R u93 Z1497 93),(R u93 Z1497 93)⟩,⟨(R u45 Z2398 45),Z6524,(R u45 Z2398 45),(R u45 Z2398 45)⟩,⟨Z3488,(R (R Z7775 u64 64) u99 99),Z3488,Z3488⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3820,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨Z1019,(R Z4774 u72 72),Z1019,Z1019⟩,⟨Z1832,Z5587,Z1832,Z1832⟩,⟨(R Z2677 u120 120),(R Z6809 u99 99),(R Z2677 u120 120),(R Z2677 u120 120)⟩⟩,⟨⟨Z282,Z4140,Z282,Z282⟩,⟨(R u24 Z1212 24),Z5064,(R u24 Z1212 24),(R u24 Z1212 24)⟩,⟨(R u103 (R Z2028 u99 99) 103),(R Z5802 u112 112),(R u103 (R Z2028 u99 99) 103),(R u103 (R Z2028 u99 99) 103)⟩,⟨(R u60 Z3005 60),(R Z7151 u64 64),(R u60 Z3005 60),(R u60 Z3005 60)⟩⟩,⟨⟨Z554,(R (R Z4356 u56 56) u120 120),Z554,Z554⟩,⟨Z1406,(R (R Z5243 u56 56) u120 120),Z1406,Z1406⟩,⟨(R u60 (R u12 Z2252 12) 60),(R Z6200 u99 99),(R u60 (R u12 Z2252 12) 60),(R u60 (R u12 Z2252 12) 60)⟩,⟨Z3294,Z7582,Z3294,Z3294⟩⟩,⟨⟨(R u113 (R u65 Z866 65) 113),Z4551,(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨(R u29 Z1557 29),Z5420,(R u29 Z1557 29),(R u29 Z1557 29)⟩,⟨(R u49 Z2493 49),(R Z6568 u64 64),(R u49 Z2493 49),(R u49 Z2493 49)⟩,⟨Z3572,Z7820,Z3572,Z3572⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3874,(R u1 Z91 1),(R u1 Z91 1)⟩,⟨(R u93 Z1070 93),(R Z4802 u72 72),(R u93 Z1070 93),(R u93 Z1070 93)⟩,⟨Z1863,(R Z5638 u112 112),Z1863,Z1863⟩,⟨(R Z2757 u56 56),(R Z6847 u64 64),(R Z2757 u56 56),(R Z2757 u56 56)⟩⟩,⟨⟨(R Z323 u39 39),Z4200,(R Z323 u39 39),(R Z323 u39 39)⟩,⟨Z1307,Z5103,Z1307,Z1307⟩,⟨(R u109 Z2122 109),Z5968,(R u109 Z2122 109),(R u109 Z2122 109)⟩,⟨(R Z3048 u124 124),Z7285,(R Z3048 u124 124),(R Z3048 u124 124)⟩⟩,⟨⟨(R u12 Z575 12),Z4416,(R u12 Z575 12),(R u12 Z575 12)⟩,⟨(R u12 Z1425 12),(R (R Z5299 u56 56) u120 120),(R u12 Z1425 12),(R u12 Z1425 12)⟩,⟨(R u109 Z2314 109),Z6284,(R u109 Z2314 109),(R u109 Z2314 109)⟩,⟨Z3337,Z7707,Z3337,Z3337⟩⟩,⟨⟨Z927,(R Z4604 u112 112),Z927,Z927⟩,⟨(R u93 Z1595 93),(R (R Z5450 u56 56) u120 120),(R u93 Z1595 93),(R u93 Z1595 93)⟩,⟨(R u113 Z2518 113),(R Z6626 u64 64),(R u113 Z2518 113),(R u113 Z2518 113)⟩,Z3635⟩⟩,⟨⟨⟨(R u12 Z146 12),(R Z3984 u72 72),(R u12 Z146 12),(R u12 Z146 12)⟩,⟨(R (R Z1142 u88 88) u94 94),(R Z4826 u72 72),(R (R Z1142 u88 88) u94 94),(R (R Z1142 u88 88) u94 94)⟩,⟨Z1937,(R Z5675 u112 112),Z1937,Z1937⟩,⟨(R (R Z2810 u39 39) u56 56),Z6906,(R (R Z2810 u39 39) u56 56),(R (R Z2810 u39 39) u56 56)⟩⟩,⟨⟨Z366,(R (R Z4240 u56 56) u120 120),Z366,Z366⟩,⟨Z1347,Z5137,Z1347,Z1347⟩,⟨(R u106 Z2182 106),Z6024,(R u106 Z2182 106),(R u106 Z2182 106)⟩,⟨(R (R u60 Z3077 60) u64 64),(R Z7361 u64 64),(R (R u60 Z3077 60) u64 64),(R (R u60 Z3077 60) u64 64)⟩⟩,⟨⟨(R u109 (R u93 Z664 93) 109),Z4463,(R u109 (R u93 Z664 93) 109),(R u109 (R u93 Z664 93) 109)⟩,⟨(R u29 Z1471 29),(R (R Z5336 u56 56) u120 120),(R u29 Z1471 29),(R u29 Z1471 29)⟩,⟨(R u45 Z2333 45),Z6420,(R u45 Z2333 45),(R u45 Z2333 45)⟩,⟨Z3432,(R Z7735 u99 99),Z3432,Z3432⟩⟩,⟨⟨Z979,(R (R (R Z4693 u56 56) u112 112) u120 120),Z979,Z979⟩,⟨Z1712,(R (R Z5505 u56 56) u120 120),Z1712,Z1712⟩,⟨(R u113 Z2551 113),Z6684,(R u113 Z2551 113),(R u113 Z2551 113)⟩,Z3690⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3721,(R u1 Z4 1),(R u1 Z4 1)⟩,⟨Z984,(R Z4703 u112 112),Z984,Z984⟩,⟨(R Z1737 u42 42),(R (R Z5517 u56 56) u120 120),(R Z1737 u42 42),(R Z1737 u42 42)⟩,⟨(R u113 Z2556 113),Z6704,(R u113 Z2556 113),(R u113 Z2556 113)⟩⟩,⟨⟨Z164,(R Z3999 u72 72),Z164,Z164⟩,⟨Z1148,(R Z4836 u72 72),Z1148,Z1148⟩,⟨Z1947,Z5697,Z1947,Z1947⟩,⟨Z2831,Z6984,Z2831,Z2831⟩⟩,⟨⟨(R u65 Z434 65),Z4252,(R u65 Z434 65),(R u65 Z434 65)⟩,⟨(R Z1355 u94 94),Z5159,(R Z1355 u94 94),(R Z1355 u94 94)⟩,⟨(R u106 Z2187 106),Z6060,(R u106 Z2187 106),(R u106 Z2187 106)⟩,⟨(R u109 (R u93 Z3147 93) 109),Z7379,(R u109 (R u93 Z3147 93) 109),(R u109 (R u93 Z3147 93) 109)⟩⟩,⟨⟨(R Z695 u16 16),Z4471,(R Z695 u16 16),(R Z695 u16 16)⟩,⟨(R u29 Z1477 29),Z5353,(R u29 Z1477 29),(R u29 Z1477 29)⟩,⟨(R u109 (R u106 Z2361 106) 109),Z6440,(R u109 (R u106 Z2361 106) 109),(R u109 (R u106 Z2361 106) 109)⟩,⟨Z3451,Z7744,Z3451,Z3451⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3767,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R u24 Z1001 24),(R Z4755 u72 72),(R u24 Z1001 24),(R u24 Z1001 24)⟩,⟨Z1820,(R (R Z5555 u56 56) u120 120),Z1820,Z1820⟩,⟨(R u113 Z2612 113),Z6756,(R u113 Z2612 113),(R u113 Z2612 113)⟩⟩,⟨⟨(R u65 Z233 65),(R (R (R Z4036 u56 56) u72 72) u120 120),(R u65 Z233 65),(R u65 Z233 65)⟩,⟨(R Z1196 u88 88),(R (R (R Z4864 u56 56) u72 72) u120 120),(R Z1196 u88 88),(R Z1196 u88 88)⟩,⟨(R u103 Z2006 103),(R (R Z5748 u56 56) u120 120),(R u103 Z2006 103),(R u103 Z2006 103)⟩,⟨(R u106 Z2978 106),(R Z7067 u64 64),(R u106 Z2978 106),(R u106 Z2978 106)⟩⟩,⟨⟨(R Z506 u76 76),Z4318,(R Z506 u76 76),(R Z506 u76 76)⟩,⟨Z1390,(R (R Z5204 u56 56) u120 120),Z1390,Z1390⟩,⟨(R Z2236 u99 99),Z6154,(R Z2236 u99 99),(R Z2236 u99 99)⟩,⟨(R Z3232 u64 64),Z7539,(R Z3232 u64 64),(R Z3232 u64 64)⟩⟩,⟨⟨Z776,Z4519,Z776,Z776⟩,⟨(R u29 Z1504 29),Z5388,(R u29 Z1504 29),(R u29 Z1504 29)⟩,⟨(R u109 (R u103 Z2423 103) 109),(R Z6536 u99 99),(R u109 (R u103 Z2423 103) 109),(R u109 (R u103 Z2423 103) 109)⟩,⟨Z3500,Z7799,Z3500,Z3500⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3855,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨Z1030,(R Z4783 u72 72),Z1030,Z1030⟩,⟨Z1838,Z5597,Z1838,Z1838⟩,⟨(R u113 Z2708 113),Z6829,(R u113 Z2708 113),(R u113 Z2708 113)⟩⟩,⟨⟨Z293,Z4156,Z293,Z293⟩,⟨(R (R u24 Z1226 24) u56 56),(R (R Z5084 u56 56) u120 120),(R (R u24 Z1226 24) u56 56),(R (R u24 Z1226 24) u56 56)⟩,⟨Z2045,(R (R Z5813 u56 56) u120 120),Z2045,Z2045⟩,⟨Z3018,(R Z7187 u64 64),Z3018,Z3018⟩⟩,⟨⟨(R Z559 u76 76),Z4374,(R Z559 u76 76),(R Z559 u76 76)⟩,⟨Z1411,(R (R Z5254 u56 56) u120 120),Z1411,Z1411⟩,⟨(R u106 Z2270 106),Z6220,(R u106 Z2270 106),(R u106 Z2270 106)⟩,⟨(R (R (R Z3315 u112 112) u120 120) u124 124),Z7607,(R (R (R Z3315 u112 112) u120 120) u124 124),(R (R (R Z3315 u112 112) u120 120) u124 124)⟩⟩,⟨⟨Z894,Z4568,Z894,Z894⟩,⟨(R u29 Z1568 29),Z5432,(R u29 Z1568 29),(R u29 Z1568 29)⟩,⟨(R u113 Z2507 113),(R Z6580 u99 99),(R u113 Z2507 113),(R u113 Z2507 113)⟩,⟨Z3595,Z7840,Z3595,Z3595⟩⟩⟩,⟨⟨⟨(R u1 Z102 1),Z3879,(R u1 Z102 1),(R u1 Z102 1)⟩,⟨Z1091,(R Z4811 u72 72),Z1091,Z1091⟩,⟨(R Z1868 u99 99),(R (R Z5648 u56 56) u120 120),(R Z1868 u99 99),(R Z1868 u99 99)⟩,⟨Z2778,Z6857,Z2778,Z2778⟩⟩,⟨⟨Z343,Z4215,Z343,Z343⟩,⟨Z1328,Z5114,Z1328,Z1328⟩,⟨(R u106 Z2171 106),Z5990,(R u106 Z2171 106),(R u106 Z2171 106)⟩,⟨(R u60 Z3055 60),(R Z7323 u99 99),(R u60 Z3055 60),(R u60 Z3055 60)⟩⟩,⟨⟨(R (R u12 Z586 12) u16 16),Z4432,(R (R u12 Z586 12) u16 16),(R (R u12 Z586 12) u16 16)⟩,⟨(R u60 (R u12 Z1433 12) 60),Z5312,(R u60 (R u12 Z1433 12) 60),(R u60 (R u12 Z1433 12) 60)⟩,⟨(R u109 Z2320 109),Z6364,(R u109 Z2320 109),(R u109 Z2320 109)⟩,⟨Z3357,(R Z7717 u64 64),Z3357,Z3357⟩⟩,⟨⟨Z936,Z4619,Z936,Z936⟩,⟨(R u80 Z1642 80),Z5472,(R u80 Z1642 80),(R u80 Z1642 80)⟩,⟨(R u49 Z2524 49),Z6648,(R u49 Z2524 49),(R u49 Z2524 49)⟩,Z3645⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3735,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z989,(R Z4708 u112 112),Z989,Z989⟩,⟨(R u106 Z1753 106),Z5523,(R u106 Z1753 106),(R u106 Z1753 106)⟩,⟨(R u49 Z2576 49),Z6713,(R u49 Z2576 49),(R u49 Z2576 49)⟩⟩,⟨⟨(R (R Z189 u72 72) u76 76),(R Z4004 u72 72),(R (R Z189 u72 72) u76 76),(R (R Z189 u72 72) u76 76)⟩,⟨(R u24 Z1158 24),(R Z4840 u72 72),(R u24 Z1158 24),(R u24 Z1158 24)⟩,⟨Z1962,(R (R Z5703 u56 56) u120 120),Z1962,Z1962⟩,⟨(R u49 Z2895 49),(R Z7001 u99 99),(R u49 Z2895 49),(R u49 Z2895 49)⟩⟩,⟨⟨Z455,Z4266,Z455,Z455⟩,⟨Z1360,(R Z5178 u112 112),Z1360,Z1360⟩,⟨Z2198,Z6084,Z2198,Z2198⟩,⟨(R Z3180 u64 64),(R Z7394 u64 64),(R Z3180 u64 64),(R Z3180 u64 64)⟩⟩,⟨⟨(R Z722 u94 94),(R Z4494 u112 112),(R Z722 u94 94),(R Z722 u94 94)⟩,⟨(R u93 Z1489 93),(R (R Z5359 u56 56) u120 120),(R u93 Z1489 93),(R u93 Z1489 93)⟩,⟨(R u109 Z2365 109),(R Z6500 u99 99),(R u109 Z2365 109),(R u109 Z2365 109)⟩,⟨Z3456,(R Z7753 u64 64),Z3456,Z3456⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3795,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z1005,(R (R (R Z4764 u56 56) u72 72) u120 120),Z1005,Z1005⟩,⟨Z1824,Z5576,Z1824,Z1824⟩,⟨Z2628,Z6771,Z2628,Z2628⟩⟩,⟨⟨Z261,(R Z4047 u72 72),Z261,Z261⟩,⟨Z1200,(R Z4874 u72 72),Z1200,Z1200⟩,⟨(R u103 Z2013 103),Z5759,(R u103 Z2013 103),(R u103 Z2013 103)⟩,⟨Z2990,Z7120,Z2990,Z2990⟩⟩,⟨⟨(R u12 Z519 12),Z4327,(R u12 Z519 12),(R u12 Z519 12)⟩,⟨Z1395,(R (R Z5218 u56 56) u120 120),Z1395,Z1395⟩,⟨(R Z2240 u99 99),(R Z6166 u64 64),(R Z2240 u99 99),(R Z2240 u99 99)⟩,⟨Z3237,Z7543,Z3237,Z3237⟩⟩,⟨⟨(R (R u80 (R Z826 u76 76) 80) u112 112),(R Z4536 u112 112),(R (R u80 (R Z826 u76 76) 80) u112 112),(R (R u80 (R Z826 u76 76) 80) u112 112)⟩,⟨(R u29 Z1508 29),(R (R (R Z5408 u56 56) u112 112) u120 120),(R u29 Z1508 29),(R u29 Z1508 29)⟩,⟨(R (R Z2458 u16 16) u64 64),Z6548,(R (R Z2458 u16 16) u64 64),(R (R Z2458 u16 16) u64 64)⟩,⟨Z3545,Z7808,Z3545,Z3545⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3860,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R Z1037 u88 88),(R Z4789 u72 72),(R Z1037 u88 88),(R Z1037 u88 88)⟩,⟨Z1856,Z5606,Z1856,Z1856⟩,⟨(R u113 Z2720 113),Z6833,(R u113 Z2720 113),(R u113 Z2720 113)⟩⟩,⟨⟨(R Z297 u72 72),Z4184,(R Z297 u72 72),(R Z297 u72 72)⟩,⟨(R u93 Z1281 93),Z5090,(R u93 Z1281 93),(R u93 Z1281 93)⟩,⟨(R (R (R Z2082 u72 72) u112 112) u120 120),(R Z5856 u112 112),(R (R (R Z2082 u72 72) u112 112) u120 120),(R (R (R Z2082 u72 72) u112 112) u120 120)⟩,⟨Z3041,Z7240,Z3041,Z3041⟩⟩,⟨⟨(R Z563 u76 76),(R Z4402 u112 112),(R Z563 u76 76),(R Z563 u76 76)⟩,⟨(R u12 Z1416 12),(R (R Z5264 u56 56) u120 120),(R u12 Z1416 12),(R u12 Z1416 12)⟩,⟨(R u45 Z2299 45),Z6244,(R u45 Z2299 45),(R u45 Z2299 45)⟩,⟨Z3319,Z7625,Z3319,Z3319⟩⟩,⟨⟨Z920,Z4584,Z920,Z920⟩,⟨(R u93 Z1582 93),(R (R Z5439 u56 56) u120 120),(R u93 Z1582 93),(R u93 Z1582 93)⟩,⟨(R u113 Z2511 113),(R Z6596 u99 99),(R u113 Z2511 113),(R u113 Z2511 113)⟩,⟨Z3615,Z7846,Z3615,Z3615⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3883,(R u65 Z116 65),(R u65 Z116 65)⟩,⟨(R u24 Z1108 24),(R Z4815 u72 72),(R u24 Z1108 24),(R u24 Z1108 24)⟩,⟨(R u109 Z1905 109),Z5654,(R u109 Z1905 109),(R u109 Z1905 109)⟩,⟨(R Z2782 u120 120),(R Z6868 u64 64),(R Z2782 u120 120),(R Z2782 u120 120)⟩⟩,⟨⟨(R Z347 u72 72),Z4231,(R Z347 u72 72),(R Z347 u72 72)⟩,⟨Z1333,Z5125,Z1333,Z1333⟩,⟨(R u106 Z2175 106),Z6000,(R u106 Z2175 106),(R u106 Z2175 106)⟩,⟨(R u60 Z3062 60),Z7345,(R u60 Z3062 60),(R u60 Z3062 60)⟩⟩,⟨⟨(R (R u12 Z591 12) u16 16),Z4447,(R (R u12 Z591 12) u16 16),(R (R u12 Z591 12) u16 16)⟩,⟨Z1450,(R Z5322 u112 112),Z1450,Z1450⟩,⟨(R u109 Z2324 109),Z6380,(R u109 Z2324 109),(R u109 Z2324 109)⟩,⟨Z3375,Z7728,Z3375,Z3375⟩⟩,⟨⟨Z960,(R (R Z4679 u56 56) u120 120),Z960,Z960⟩,⟨(R u49 (R u1 Z1669 1) 49),Z5480,(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u49 Z2528 49),Z6660,(R u49 Z2528 49),(R u49 Z2528 49)⟩,Z3652⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3758,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z993,(R (R Z4718 u56 56) u120 120),Z993,Z993⟩,⟨Z1761,Z5530,Z1761,Z1761⟩,⟨(R u49 Z2587 49),(R Z6730 u64 64),(R u49 Z2587 49),(R u49 Z2587 49)⟩⟩,⟨⟨(R (R Z193 u72 72) u76 76),(R Z4015 u72 72),(R (R Z193 u72 72) u76 76),(R (R Z193 u72 72) u76 76)⟩,⟨Z1186,(R Z4850 u72 72),Z1186,Z1186⟩,⟨Z1968,(R Z5712 u112 112),Z1968,Z1968⟩,⟨(R u113 Z2933 113),Z7012,(R u113 Z2933 113),(R u113 Z2933 113)⟩⟩,⟨⟨(R Z484 u42 42),(R Z4294 u112 112),(R Z484 u42 42),(R Z484 u42 42)⟩,⟨Z1380,(R Z5185 u112 112),Z1380,Z1380⟩,⟨Z2212,(R Z6100 u64 64),Z2212,Z2212⟩,⟨Z3195,Z7495,Z3195,Z3195⟩⟩,⟨⟨(R Z747 u16 16),(R (R Z4500 u56 56) u120 120),(R Z747 u16 16),(R Z747 u16 16)⟩,⟨(R u93 Z1494 93),(R (R Z5369 u56 56) u120 120),(R u93 Z1494 93),(R u93 Z1494 93)⟩,⟨(R u45 Z2386 45),Z6512,(R u45 Z2386 45),(R u45 Z2386 45)⟩,⟨Z3463,(R Z7767 u64 64),Z3463,Z3463⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3810,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨Z1009,(R Z4771 u72 72),Z1009,Z1009⟩,⟨Z1828,(R (R Z5582 u56 56) u120 120),Z1828,Z1828⟩,⟨Z2670,Z6800,Z2670,Z2670⟩⟩,⟨⟨Z267,Z4130,Z267,Z267⟩,⟨(R u24 Z1206 24),(R (R (R Z4899 u56 56) u72 72) u120 120),(R u24 Z1206 24),(R u24 Z1206 24)⟩,⟨(R u103 (R Z2025 u99 99) 103),(R (R Z5784 u56 56) u120 120),(R u103 (R Z2025 u99 99) 103),(R u103 (R Z2025 u99 99) 103)⟩,⟨Z2999,(R Z7127 u64 64),Z2999,Z2999⟩⟩,⟨⟨Z538,(R Z4352 u112 112),Z538,Z538⟩,⟨Z1402,(R (R Z5231 u56 56) u120 120),Z1402,Z1402⟩,⟨(R u60 Z2248 60),Z6184,(R u60 Z2248 60),(R u60 Z2248 60)⟩,⟨Z3260,Z7559,Z3260,Z3260⟩⟩,⟨⟨(R u49 (R u1 Z846 1) 49),Z4546,(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨(R u29 Z1554 29),(R (R Z5414 u56 56) u120 120),(R u29 Z1554 29),(R u29 Z1554 29)⟩,⟨(R u49 Z2490 49),Z6564,(R u49 Z2490 49),(R u49 Z2490 49)⟩,⟨Z3564,(R Z7814 u64 64),Z3564,Z3564⟩⟩⟩,⟨⟨⟨Z88,Z3866,Z88,Z88⟩,⟨Z1042,(R Z4799 u72 72),Z1042,Z1042⟩,⟨Z1860,Z5619,Z1860,Z1860⟩,⟨Z2743,Z6840,Z2743,Z2743⟩⟩,⟨⟨Z303,Z4194,Z303,Z303⟩,⟨(R u93 Z1293 93),Z5100,(R u93 Z1293 93),(R u93 Z1293 93)⟩,⟨(R u109 (R u106 Z2115 106) 109),(R (R (R Z5865 u56 56) u112 112) u120 120),(R u109 (R u106 Z2115 106) 109),(R u109 (R u106 Z2115 106) 109)⟩,⟨Z3045,Z7254,Z3045,Z3045⟩⟩,⟨⟨(R u12 Z569 12),(R (R Z4407 u56 56) u120 120),(R u12 Z569 12),(R u12 Z569 12)⟩,⟨(R u12 Z1421 12),(R (R Z5281 u56 56) u120 120),(R u12 Z1421 12),(R u12 Z1421 12)⟩,⟨(R u45 Z2306 45),Z6264,(R u45 Z2306 45),(R u45 Z2306 45)⟩,⟨Z3328,Z7691,Z3328,Z3328⟩⟩,⟨⟨Z924,Z4599,Z924,Z924⟩,⟨(R u93 Z1592 93),Z5445,(R u93 Z1592 93),(R u93 Z1592 93)⟩,⟨(R u113 Z2515 113),Z6616,(R u113 Z2515 113),(R u113 Z2515 113)⟩,Z3620⟩⟩,⟨⟨⟨(R u65 Z128 65),(R Z3978 u72 72),(R u65 Z128 65),(R u65 Z128 65)⟩,⟨Z1128,(R (R (R Z4822 u56 56) u72 72) u120 120),Z1128,Z1128⟩,⟨(R u109 Z1917 109),Z5670,(R u109 Z1917 109),(R u109 Z1917 109)⟩,⟨Z2802,Z6893,Z2802,Z2802⟩⟩,⟨⟨Z360,(R Z4236 u112 112),Z360,Z360⟩,⟨Z1341,(R Z5133 u112 112),Z1341,Z1341⟩,⟨(R u106 Z2179 106),Z6012,(R u106 Z2179 106),(R u106 Z2179 106)⟩,⟨(R u60 Z3072 60),Z7351,(R u60 Z3072 60),(R u60 Z3072 60)⟩⟩,⟨⟨(R u109 (R u93 Z654 93) 109),(R Z4452 u112 112),(R u109 (R u93 Z654 93) 109),(R u109 (R u93 Z654 93) 109)⟩,⟨(R (R Z1465 u76 76) u124 124),Z5330,(R (R Z1465 u76 76) u124 124),(R (R Z1465 u76 76) u124 124)⟩,⟨Z2329,Z6408,Z2329,Z2329⟩,⟨Z3395,(R Z7732 u64 64),Z3395,Z3395⟩⟩,⟨⟨Z969,Z4688,Z969,Z969⟩,⟨(R u113 (R u65 Z1695 65) 113),(R Z5501 u112 112),(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u49 Z2532 49),Z6676,(R u49 Z2532 49),(R u49 Z2532 49)⟩,Z3672⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3762,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z997,Z4731,Z997,Z997⟩,⟨Z1789,Z5540,Z1789,Z1789⟩,⟨(R u49 Z2591 49),Z6741,(R u49 Z2591 49),(R u49 Z2591 49)⟩⟩,⟨⟨(R u65 Z221 65),(R (R Z4031 u72 72) u112 112),(R u65 Z221 65),(R u65 Z221 65)⟩,⟨Z1192,(R Z4857 u72 72),Z1192,Z1192⟩,⟨Z1972,Z5724,Z1972,Z1972⟩,⟨Z2946,(R Z7030 u64 64),Z2946,Z2946⟩⟩,⟨⟨Z502,Z4306,Z502,Z502⟩,⟨Z1384,Z5192,Z1384,Z1384⟩,⟨Z2222,Z6132,Z2222,Z2222⟩,⟨(R Z3207 u94 94),Z7520,(R Z3207 u94 94),(R Z3207 u94 94)⟩⟩,⟨⟨(R u80 Z756 80),Z4511,(R u80 Z756 80),(R u80 Z756 80)⟩,⟨(R (R u93 Z1499 93) u94 94),Z5381,(R (R u93 Z1499 93) u94 94),(R (R u93 Z1499 93) u94 94)⟩,⟨(R u109 (R u103 Z2419 103) 109),Z6525,(R u109 (R u103 Z2419 103) 109),(R u109 (R u103 Z2419 103) 109)⟩,⟨Z3489,(R Z7776 u99 99),Z3489,Z3489⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3823,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z1023,(R Z4775 u72 72),Z1023,Z1023⟩,⟨Z1833,Z5589,Z1833,Z1833⟩,⟨(R Z2678 u124 124),Z6810,(R Z2678 u124 124),(R Z2678 u124 124)⟩⟩,⟨⟨Z283,Z4142,Z283,Z283⟩,⟨(R u24 Z1213 24),(R (R Z5069 u56 56) u120 120),(R u24 Z1213 24),(R u24 Z1213 24)⟩,⟨(R u103 (R Z2029 u99 99) 103),(R (R Z5803 u56 56) u120 120),(R u103 (R Z2029 u99 99) 103),(R u103 (R Z2029 u99 99) 103)⟩,⟨(R u60 Z3006 60),(R Z7157 u64 64),(R u60 Z3006 60),(R u60 Z3006 60)⟩⟩,⟨⟨Z555,Z4362,Z555,Z555⟩,⟨Z1407,Z5246,Z1407,Z1407⟩,⟨(R u60 Z2259 60),Z6204,(R u60 Z2259 60),(R u60 Z2259 60)⟩,⟨(R (R (R Z3311 u112 112) u120 120) u124 124),Z7586,(R (R (R Z3311 u112 112) u120 120) u124 124),(R (R (R Z3311 u112 112) u120 120) u124 124)⟩⟩,⟨⟨(R u113 (R u65 Z872 65) 113),Z4555,(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨(R u29 Z1564 29),Z5425,(R u29 Z1564 29),(R u29 Z1564 29)⟩,⟨(R u49 Z2497 49),(R Z6572 u99 99),(R u49 Z2497 49),(R u49 Z2497 49)⟩,⟨Z3574,(R Z7822 u64 64),Z3574,Z3574⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3875,(R u1 Z92 1),(R u1 Z92 1)⟩,⟨(R u93 Z1076 93),(R Z4803 u72 72),(R u93 Z1076 93),(R u93 Z1076 93)⟩,⟨Z1864,(R (R Z5639 u56 56) u120 120),Z1864,Z1864⟩,⟨Z2768,(R Z6848 u99 99),Z2768,Z2768⟩⟩,⟨⟨(R Z325 u39 39),Z4202,(R Z325 u39 39),(R Z325 u39 39)⟩,⟨Z1321,Z5106,Z1321,Z1321⟩,⟨(R u106 Z2164 106),Z5976,(R u106 Z2164 106),(R u106 Z2164 106)⟩,⟨(R Z3049 u124 124),(R Z7289 u64 64),(R Z3049 u124 124),(R Z3049 u124 124)⟩⟩,⟨⟨(R u12 Z579 12),Z4419,(R u12 Z579 12),(R u12 Z579 12)⟩,⟨(R u60 Z1426 60),Z5302,(R u60 Z1426 60),(R u60 Z1426 60)⟩,⟨(R u109 Z2315 109),Z6288,(R u109 Z2315 109),(R u109 Z2315 109)⟩,⟨Z3339,Z7709,Z3339,Z3339⟩⟩,⟨⟨Z930,(R (R Z4607 u56 56) u120 120),Z930,Z930⟩,⟨Z1606,Z5452,Z1606,Z1606⟩,⟨(R u113 Z2519 113),(R Z6628 u64 64),(R u113 Z2519 113),(R u113 Z2519 113)⟩,Z3639⟩⟩,⟨⟨⟨(R u12 Z152 12),(R Z3990 u72 72),(R u12 Z152 12),(R u12 Z152 12)⟩,⟨(R (R Z1143 u88 88) u94 94),(R Z4827 u72 72),(R (R Z1143 u88 88) u94 94),(R (R Z1143 u88 88) u94 94)⟩,⟨Z1940,(R (R Z5676 u56 56) u120 120),Z1940,Z1940⟩,⟨(R u103 Z2827 103),Z6925,(R u103 Z2827 103),(R u103 Z2827 103)⟩⟩,⟨⟨(R u24 Z369 24),Z4246,(R u24 Z369 24),(R u24 Z369 24)⟩,⟨Z1348,Z5139,Z1348,Z1348⟩,⟨(R u106 Z2183 106),(R Z6028 u64 64),(R u106 Z2183 106),(R u106 Z2183 106)⟩,⟨(R (R u60 Z3078 60) u64 64),(R Z7363 u99 99),(R (R u60 Z3078 60) u64 64),(R (R u60 Z3078 60) u64 64)⟩⟩,⟨⟨Z671,Z4464,Z671,Z671⟩,⟨(R u29 Z1472 29),Z5339,(R u29 Z1472 29),(R u29 Z1472 29)⟩,⟨(R u45 Z2337 45),Z6424,(R u45 Z2337 45),(R u45 Z2337 45)⟩,⟨Z3433,(R (R Z7740 u64 64) u99 99),Z3433,Z3433⟩⟩,⟨⟨Z980,(R (R (R Z4694 u56 56) u112 112) u120 120),Z980,Z980⟩,⟨(R Z1733 u42 42),Z5508,(R Z1733 u42 42),(R Z1733 u42 42)⟩,⟨(R u113 Z2552 113),(R Z6688 u64 64),(R u113 Z2552 113),(R u113 Z2552 113)⟩,Z3691⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3722,(R u1 Z6 1),(R u1 Z6 1)⟩,⟨Z985,(R Z4704 u112 112),Z985,Z985⟩,⟨(R u106 Z1749 106),Z5519,(R u106 Z1749 106),(R u106 Z1749 106)⟩,⟨(R u113 Z2557 113),(R Z6706 u64 64),(R u113 Z2557 113),(R u113 Z2557 113)⟩⟩,⟨⟨Z177,(R Z4000 u72 72),Z177,Z177⟩,⟨(R u24 Z1149 24),(R Z4837 u72 72),(R u24 Z1149 24),(R u24 Z1149 24)⟩,⟨Z1948,(R (R (R Z5698 u56 56) u112 112) u120 120),Z1948,Z1948⟩,⟨(R u103 Z2832 103),Z6985,(R u103 Z2832 103),(R u103 Z2832 103)⟩⟩,⟨⟨(R u65 Z440 65),Z4254,(R u65 Z440 65),(R u65 Z440 65)⟩,⟨(R Z1356 u94 94),(R Z5160 u112 112),(R Z1356 u94 94),(R Z1356 u94 94)⟩,⟨(R u106 Z2188 106),Z6064,(R u106 Z2188 106),(R u106 Z2188 106)⟩,⟨(R u109 (R u93 Z3150 93) 109),Z7381,(R u109 (R u93 Z3150 93) 109),(R u109 (R u93 Z3150 93) 109)⟩⟩,⟨⟨(R u80 Z708 80),Z4476,(R u80 Z708 80),(R u80 Z708 80)⟩,⟨(R u29 Z1478 29),Z5354,(R u29 Z1478 29),(R u29 Z1478 29)⟩,⟨(R u109 (R u106 Z2362 106) 109),Z6444,(R u109 (R u106 Z2362 106) 109),(R u109 (R u106 Z2362 106) 109)⟩,⟨Z3452,Z7746,Z3452,Z3452⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3774,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R u24 Z1002 24),(R Z4756 u72 72),(R u24 Z1002 24),(R u24 Z1002 24)⟩,⟨Z1821,Z5557,Z1821,Z1821⟩,⟨(R u113 Z2614 113),Z6766,(R u113 Z2614 113),(R u113 Z2614 113)⟩⟩,⟨⟨Z244,(R Z4043 u72 72),Z244,Z244⟩,⟨(R Z1197 u88 88),(R Z4867 u72 72),(R Z1197 u88 88),(R Z1197 u88 88)⟩,⟨(R u103 Z2007 103),(R (R Z5749 u56 56) u120 120),(R u103 Z2007 103),(R u103 Z2007 103)⟩,⟨Z2979,Z7087,Z2979,Z2979⟩⟩,⟨⟨Z512,Z4319,Z512,Z512⟩,⟨Z1391,Z5207,Z1391,Z1391⟩,⟨(R Z2237 u99 99),Z6156,(R Z2237 u99 99),(R Z2237 u99 99)⟩,⟨(R Z3233 u64 64),Z7540,(R Z3233 u64 64),(R Z3233 u64 64)⟩⟩,⟨⟨(R u80 Z806 80),Z4531,(R u80 Z806 80),(R u80 Z806 80)⟩,⟨(R u29 Z1505 29),Z5389,(R u29 Z1505 29),(R u29 Z1505 29)⟩,⟨(R u109 Z2424 109),Z6540,(R u109 Z2424 109),(R u109 Z2424 109)⟩,⟨Z3501,(R Z7802 u64 64),Z3501,Z3501⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3856,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z1031,(R Z4784 u72 72),Z1031,Z1031⟩,⟨Z1840,Z5599,Z1840,Z1840⟩,⟨(R u113 Z2713 113),(R Z6830 u99 99),(R u113 Z2713 113),(R u113 Z2713 113)⟩⟩,⟨⟨(R Z294 u72 72),(R (R Z4174 u56 56) u120 120),(R Z294 u72 72),(R Z294 u72 72)⟩,⟨Z1254,Z5087,Z1254,Z1254⟩,⟨Z2048,Z5816,Z2048,Z2048⟩,⟨Z3025,Z7204,Z3025,Z3025⟩⟩,⟨⟨(R Z560 u76 76),Z4379,(R Z560 u76 76),(R Z560 u76 76)⟩,⟨Z1412,Z5257,Z1412,Z1412⟩,⟨(R (R (R Z2293 u76 76) u112 112) u124 124),Z6224,(R (R (R Z2293 u76 76) u112 112) u124 124),(R (R (R Z2293 u76 76) u112 112) u124 124)⟩,⟨(R (R (R Z3316 u112 112) u120 120) u124 124),(R Z7611 u64 64),(R (R (R Z3316 u112 112) u120 120) u124 124),(R (R (R Z3316 u112 112) u120 120) u124 124)⟩⟩,⟨⟨Z904,(R Z4571 u112 112),Z904,Z904⟩,⟨(R u29 Z1569 29),Z5433,(R u29 Z1569 29),(R u29 Z1569 29)⟩,⟨(R u113 Z2508 113),(R Z6584 u99 99),(R u113 Z2508 113),(R u113 Z2508 113)⟩,⟨Z3596,(R Z7841 u64 64),Z3596,Z3596⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3880,(R u1 Z103 1),(R u1 Z103 1)⟩,⟨Z1095,(R Z4812 u72 72),Z1095,Z1095⟩,⟨(R Z1869 u99 99),(R (R Z5649 u56 56) u120 120),(R Z1869 u99 99),(R Z1869 u99 99)⟩,⟨Z2779,Z6858,Z2779,Z2779⟩⟩,⟨⟨(R u103 Z344 103),Z4216,(R u103 Z344 103),(R u103 Z344 103)⟩,⟨Z1329,Z5118,Z1329,Z1329⟩,⟨(R u106 Z2172 106),Z5992,(R u106 Z2172 106),(R u106 Z2172 106)⟩,⟨(R u60 Z3056 60),Z7325,(R u60 Z3056 60),(R u60 Z3056 60)⟩⟩,⟨⟨(R (R u12 Z587 12) u16 16),Z4435,(R (R u12 Z587 12) u16 16),(R (R u12 Z587 12) u16 16)⟩,⟨Z1440,Z5313,Z1440,Z1440⟩,⟨(R u109 Z2321 109),(R Z6368 u99 99),(R u109 Z2321 109),(R u109 Z2321 109)⟩,⟨Z3359,Z7720,Z3359,Z3359⟩⟩,⟨⟨Z941,Z4620,Z941,Z941⟩,⟨(R u80 Z1651 80),(R Z5476 u112 112),(R u80 Z1651 80),(R u80 Z1651 80)⟩,⟨(R u49 Z2525 49),(R Z6651 u64 64),(R u49 Z2525 49),(R u49 Z2525 49)⟩,Z3647⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3739,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R u24 Z990 24),(R (R Z4714 u56 56) u120 120),(R u24 Z990 24),(R u24 Z990 24)⟩,⟨Z1754,Z5526,Z1754,Z1754⟩,⟨(R u49 Z2578 49),Z6720,(R u49 Z2578 49),(R u49 Z2578 49)⟩⟩,⟨⟨(R Z190 u72 72),(R Z4006 u72 72),(R Z190 u72 72),(R Z190 u72 72)⟩,⟨Z1160,(R (R (R Z4845 u56 56) u72 72) u120 120),Z1160,Z1160⟩,⟨Z1963,(R (R Z5704 u56 56) u120 120),Z1963,Z1963⟩,⟨(R u113 Z2921 113),Z7009,(R u113 Z2921 113),(R u113 Z2921 113)⟩⟩,⟨⟨Z459,Z4274,Z459,Z459⟩,⟨Z1368,(R (R Z5179 u56 56) u120 120),Z1368,Z1368⟩,⟨Z2209,Z6088,Z2209,Z2209⟩,⟨(R Z3181 u64 64),(R Z7397 u64 64),(R Z3181 u64 64),(R Z3181 u64 64)⟩⟩,⟨⟨Z724,(R Z4495 u112 112),Z724,Z724⟩,⟨(R u93 Z1490 93),Z5362,(R u93 Z1490 93),(R u93 Z1490 93)⟩,⟨Z2382,Z6504,Z2382,Z2382⟩,⟨Z3458,(R Z7758 u64 64),Z3458,Z3458⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3797,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R u24 Z1006 24),(R Z4766 u72 72),(R u24 Z1006 24),(R u24 Z1006 24)⟩,⟨Z1825,(R (R (R Z5577 u56 56) u112 112) u120 120),Z1825,Z1825⟩,⟨(R u60 Z2648 60),Z6793,(R u60 Z2648 60),(R u60 Z2648 60)⟩⟩,⟨⟨Z262,Z4122,Z262,Z262⟩,⟨(R u24 Z1202 24),(R Z4875 u72 72),(R u24 Z1202 24),(R u24 Z1202 24)⟩,⟨(R u103 Z2019 103),Z5760,(R u103 Z2019 103),(R u103 Z2019 103)⟩,⟨(R u106 Z2991 106),Z7121,(R u106 Z2991 106),(R u106 Z2991 106)⟩⟩,⟨⟨(R u12 Z521 12),Z4336,(R u12 Z521 12),(R u12 Z521 12)⟩,⟨Z1396,Z5221,Z1396,Z1396⟩,⟨(R Z2241 u99 99),(R Z6168 u64 64),(R Z2241 u99 99),(R Z2241 u99 99)⟩,⟨Z3242,Z7544,Z3242,Z3242⟩⟩,⟨⟨(R (R u80 (R (R Z828 u72 72) u76 76) 80) u112 112),(R (R Z4538 u56 56) u120 120),(R (R u80 (R (R Z828 u72 72) u76 76) 80) u112 112),(R (R u80 (R (R Z828 u72 72) u76 76) 80) u112 112)⟩,⟨(R u29 Z1509 29),(R Z5410 u112 112),(R u29 Z1509 29),(R u29 Z1509 29)⟩,⟨(R (R Z2459 u16 16) u64 64),Z6552,(R (R Z2459 u16 16) u64 64),(R (R Z2459 u16 16) u64 64)⟩,⟨Z3547,Z7809,Z3547,Z3547⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3861,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R Z1038 u88 88),(R Z4790 u72 72),(R Z1038 u88 88),(R Z1038 u88 88)⟩,⟨Z1857,Z5607,Z1857,Z1857⟩,⟨Z2731,Z6836,Z2731,Z2731⟩⟩,⟨⟨Z298,Z4186,Z298,Z298⟩,⟨(R u93 Z1286 93),Z5091,(R u93 Z1286 93),(R u93 Z1286 93)⟩,⟨Z2083,(R (R Z5858 u56 56) u120 120),Z2083,Z2083⟩,⟨Z3042,Z7243,Z3042,Z3042⟩⟩,⟨⟨Z564,(R Z4403 u112 112),Z564,Z564⟩,⟨(R u60 Z1417 60),Z5266,(R u60 Z1417 60),(R u60 Z1417 60)⟩,⟨(R u45 Z2301 45),Z6252,(R u45 Z2301 45),(R u45 Z2301 45)⟩,⟨Z3321,(R Z7629 u64 64),Z3321,Z3321⟩⟩,⟨⟨Z921,Z4586,Z921,Z921⟩,⟨(R u93 Z1583 93),Z5441,(R u93 Z1583 93),(R u93 Z1583 93)⟩,⟨(R u113 Z2512 113),(R (R Z6600 u64 64) u99 99),(R u113 Z2512 113),(R u113 Z2512 113)⟩,⟨Z3616,(R Z7848 u64 64),Z3616,Z3616⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3885,(R u65 Z117 65),(R u65 Z117 65)⟩,⟨(R u24 Z1111 24),(R Z4816 u72 72),(R u24 Z1111 24),(R u24 Z1111 24)⟩,⟨(R u109 Z1906 109),Z5657,(R u109 Z1906 109),(R u109 Z1906 109)⟩,⟨(R Z2783 u120 120),(R Z6873 u64 64),(R Z2783 u120 120),(R Z2783 u120 120)⟩⟩,⟨⟨Z354,Z4232,Z354,Z354⟩,⟨Z1335,Z5126,Z1335,Z1335⟩,⟨(R u106 Z2176 106),Z6004,(R u106 Z2176 106),(R u106 Z2176 106)⟩,⟨(R u60 Z3066 60),Z7346,(R u60 Z3066 60),(R u60 Z3066 60)⟩⟩,⟨⟨(R u45 (R u29 Z628 29) 45),Z4448,(R u45 (R u29 Z628 29) 45),(R u45 (R u29 Z628 29) 45)⟩,⟨(R (R Z1462 u76 76) u124 124),(R (R Z5323 u56 56) u120 120),(R (R Z1462 u76 76) u124 124),(R (R Z1462 u76 76) u124 124)⟩,⟨(R u109 Z2325 109),Z6384,(R u109 Z2325 109),(R u109 Z2325 109)⟩,⟨Z3382,(R Z7729 u64 64),Z3382,Z3382⟩⟩,⟨⟨Z962,(R (R Z4680 u56 56) u120 120),Z962,Z962⟩,⟨(R u49 (R u1 Z1675 1) 49),(R Z5494 u112 112),(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u49 Z2529 49),Z6664,(R u49 Z2529 49),(R u49 Z2529 49)⟩,Z3654⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3759,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R u24 Z994 24),(R (R Z4719 u56 56) u120 120),(R u24 Z994 24),(R u24 Z994 24)⟩,⟨(R Z1786 u39 39),Z5531,(R Z1786 u39 39),(R Z1786 u39 39)⟩,⟨(R u49 Z2588 49),Z6735,(R u49 Z2588 49),(R u49 Z2588 49)⟩⟩,⟨⟨Z194,(R Z4016 u72 72),Z194,Z194⟩,⟨Z1187,(R Z4853 u72 72),Z1187,Z1187⟩,⟨Z1969,Z5719,Z1969,Z1969⟩,⟨(R u113 Z2934 113),(R Z7015 u64 64),(R u113 Z2934 113),(R u113 Z2934 113)⟩⟩,⟨⟨Z491,(R Z4295 u112 112),Z491,Z491⟩,⟨Z1381,(R Z5186 u112 112),Z1381,Z1381⟩,⟨Z2214,Z6104,Z2214,Z2214⟩,⟨Z3196,(R Z7500 u64 64),Z3196,Z3196⟩⟩,⟨⟨(R Z748 u16 16),Z4506,(R Z748 u16 16),(R Z748 u16 16)⟩,⟨(R u93 Z1495 93),Z5373,(R u93 Z1495 93),(R u93 Z1495 93)⟩,⟨(R u45 Z2394 45),Z6516,(R u45 Z2394 45),(R u45 Z2394 45)⟩,⟨Z3465,(R Z7770 u99 99),Z3465,Z3465⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3813,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z1017,(R Z4772 u72 72),Z1017,Z1017⟩,⟨Z1830,(R (R Z5583 u56 56) u120 120),Z1830,Z1830⟩,⟨(R (R Z2675 u120 120) u124 124),(R Z6805 u64 64),(R (R Z2675 u120 120) u124 124),(R (R Z2675 u120 120) u124 124)⟩⟩,⟨⟨Z270,Z4132,Z270,Z270⟩,⟨(R u24 Z1207 24),(R (R (R Z4900 u56 56) u72 72) u120 120),(R u24 Z1207 24),(R u24 Z1207 24)⟩,⟨(R u103 (R Z2026 u99 99) 103),(R (R Z5785 u56 56) u120 120),(R u103 (R Z2026 u99 99) 103),(R u103 (R Z2026 u99 99) 103)⟩,⟨(R u60 Z3002 60),Z7145,(R u60 Z3002 60),(R u60 Z3002 60)⟩⟩,⟨⟨Z550,(R (R Z4354 u56 56) u120 120),Z550,Z550⟩,⟨Z1403,Z5234,Z1403,Z1403⟩,⟨(R u12 Z2249 12),Z6192,(R u12 Z2249 12),(R u12 Z2249 12)⟩,⟨Z3261,(R Z7566 u64 64),Z3261,Z3261⟩⟩,⟨⟨(R u49 (R u1 Z849 1) 49),Z4547,(R u49 (R u1 Z849 1) 49),(R u49 (R u1 Z849 1) 49)⟩,⟨(R u29 Z1555 29),Z5417,(R u29 Z1555 29),(R u29 Z1555 29)⟩,⟨(R u49 Z2491 49),(R Z6565 u64 64),(R u49 Z2491 49),(R u49 Z2491 49)⟩,⟨Z3566,(R Z7816 u64 64),Z3566,Z3566⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3868,(R u1 Z89 1),(R u1 Z89 1)⟩,⟨(R u29 Z1044 29),(R Z4800 u72 72),(R u29 Z1044 29),(R u29 Z1044 29)⟩,⟨Z1861,(R (R Z5621 u56 56) u120 120),Z1861,Z1861⟩,⟨Z2752,Z6841,Z2752,Z2752⟩⟩,⟨⟨Z308,Z4196,Z308,Z308⟩,⟨(R u93 Z1299 93),Z5101,(R u93 Z1299 93),(R u93 Z1299 93)⟩,⟨(R u109 (R u106 Z2116 106) 109),(R (R Z5871 u56 56) u120 120),(R u109 (R u106 Z2116 106) 109),(R u109 (R u106 Z2116 106) 109)⟩,⟨(R Z3046 u124 124),(R Z7271 u64 64),(R Z3046 u124 124),(R Z3046 u124 124)⟩⟩,⟨⟨(R u12 Z573 12),(R (R Z4408 u56 56) u120 120),(R u12 Z573 12),(R u12 Z573 12)⟩,⟨(R u60 Z1422 60),Z5283,(R u60 Z1422 60),(R u60 Z1422 60)⟩,⟨(R u45 Z2312 45),Z6272,(R u45 Z2312 45),(R u45 Z2312 45)⟩,⟨Z3331,(R Z7699 u99 99),Z3331,Z3331⟩⟩,⟨⟨Z925,Z4600,Z925,Z925⟩,⟨(R u93 Z1593 93),Z5448,(R u93 Z1593 93),(R u93 Z1593 93)⟩,⟨(R u113 Z2516 113),Z6620,(R u113 Z2516 113),(R u113 Z2516 113)⟩,Z3632⟩⟩,⟨⟨⟨(R Z139 u99 99),(R Z3982 u72 72),(R Z139 u99 99),(R Z139 u99 99)⟩,⟨Z1131,(R Z4824 u72 72),Z1131,Z1131⟩,⟨Z1924,Z5671,Z1924,Z1924⟩,⟨Z2805,Z6894,Z2805,Z2805⟩⟩,⟨⟨(R u24 Z363 24),(R (R Z4237 u56 56) u120 120),(R u24 Z363 24),(R u24 Z363 24)⟩,⟨Z1342,(R (R Z5134 u56 56) u120 120),Z1342,Z1342⟩,⟨(R u106 Z2180 106),Z6016,(R u106 Z2180 106),(R u106 Z2180 106)⟩,⟨(R (R u60 Z3073 60) u64 64),(R Z7352 u64 64),(R (R u60 Z3073 60) u64 64),(R (R u60 Z3073 60) u64 64)⟩⟩,⟨⟨(R u109 (R u93 Z660 93) 109),(R (R Z4454 u56 56) u120 120),(R u109 (R u93 Z660 93) 109),(R u109 (R u93 Z660 93) 109)⟩,⟨(R u29 Z1468 29),Z5331,(R u29 Z1468 29),(R u29 Z1468 29)⟩,⟨(R u45 Z2331 45),Z6412,(R u45 Z2331 45),(R u45 Z2331 45)⟩,⟨Z3412,(R Z7733 u99 99),Z3412,Z3412⟩⟩,⟨⟨Z970,Z4691,Z970,Z970⟩,⟨(R u113 (R u65 Z1704 65) 113),(R Z5502 u112 112),(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u113 Z2549 113),Z6680,(R u113 Z2549 113),(R u113 Z2549 113)⟩,Z3675⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3763,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z998,Z4732,Z998,Z998⟩,⟨(R Z1791 u39 39),(R Z5546 u112 112),(R Z1791 u39 39),(R Z1791 u39 39)⟩,⟨(R u113 Z2602 113),Z6742,(R u113 Z2602 113),(R u113 Z2602 113)⟩⟩,⟨⟨(R u65 Z226 65),(R (R Z4032 u72 72) u112 112),(R u65 Z226 65),(R u65 Z226 65)⟩,⟨Z1193,(R Z4858 u72 72),Z1193,Z1193⟩,⟨Z1974,(R (R Z5739 u56 56) u120 120),Z1974,Z1974⟩,⟨(R u60 Z2947 60),Z7042,(R u60 Z2947 60),(R u60 Z2947 60)⟩⟩,⟨⟨(R u106 Z503 106),Z4310,(R u106 Z503 106),(R u106 Z503 106)⟩,⟨Z1385,Z5198,Z1385,Z1385⟩,⟨Z2225,(R Z6136 u99 99),Z2225,Z2225⟩,⟨(R Z3208 u94 94),(R Z7521 u64 64),(R Z3208 u94 94),(R Z3208 u94 94)⟩⟩,⟨⟨(R u80 Z757 80),Z4512,(R u80 Z757 80),(R u80 Z757 80)⟩,⟨(R u29 Z1501 29),Z5384,(R u29 Z1501 29),(R u29 Z1501 29)⟩,⟨(R u109 Z2420 109),Z6528,(R u109 Z2420 109),(R u109 Z2420 109)⟩,⟨Z3495,(R (R Z7781 u64 64) u99 99),Z3495,Z3495⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3825,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z1024,(R Z4778 u72 72),Z1024,Z1024⟩,⟨Z1834,Z5592,Z1834,Z1834⟩,⟨(R (R Z2679 u120 120) u124 124),Z6811,(R (R Z2679 u120 120) u124 124),(R (R Z2679 u120 120) u124 124)⟩⟩,⟨⟨Z290,Z4144,Z290,Z290⟩,⟨(R u24 Z1215 24),Z5074,(R u24 Z1215 24),(R u24 Z1215 24)⟩,⟨Z2030,(R (R (R Z5807 u56 56) u112 112) u120 120),Z2030,Z2030⟩,⟨(R u60 Z3009 60),Z7165,(R u60 Z3009 60),(R u60 Z3009 60)⟩⟩,⟨⟨Z556,Z4366,Z556,Z556⟩,⟨Z1408,Z5248,Z1408,Z1408⟩,⟨(R u12 Z2260 12),Z6208,(R u12 Z2260 12),(R u12 Z2260 12)⟩,⟨(R (R Z3312 u120 120) u124 124),(R Z7587 u64 64),(R (R Z3312 u120 120) u124 124),(R (R Z3312 u120 120) u124 124)⟩⟩,⟨⟨(R u113 (R u65 Z875 65) 113),Z4556,(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨(R u29 Z1565 29),(R (R Z5427 u56 56) u120 120),(R u29 Z1565 29),(R u29 Z1565 29)⟩,⟨(R u49 Z2502 49),(R Z6575 u99 99),(R u49 Z2502 49),(R u49 Z2502 49)⟩,⟨Z3575,Z7825,Z3575,Z3575⟩⟩⟩,⟨⟨⟨(R u1 Z99 1),Z3876,(R u1 Z99 1),(R u1 Z99 1)⟩,⟨(R u93 Z1077 93),(R Z4804 u72 72),(R u93 Z1077 93),(R u93 Z1077 93)⟩,⟨(R Z1865 u99 99),Z5642,(R Z1865 u99 99),(R Z1865 u99 99)⟩,⟨Z2769,(R Z6849 u99 99),Z2769,Z2769⟩⟩,⟨⟨Z340,Z4203,Z340,Z340⟩,⟨Z1322,(R Z5110 u112 112),Z1322,Z1322⟩,⟨(R u106 Z2165 106),Z5980,(R u106 Z2165 106),(R u106 Z2165 106)⟩,⟨(R Z3050 u124 124),Z7312,(R Z3050 u124 124),(R Z3050 u124 124)⟩⟩,⟨⟨(R u12 Z580 12),Z4420,(R u12 Z580 12),(R u12 Z580 12)⟩,⟨(R u12 Z1427 12),(R (R (R Z5303 u56 56) u112 112) u120 120),(R u12 Z1427 12),(R u12 Z1427 12)⟩,⟨(R u109 Z2316 109),(R Z6292 u64 64),(R u109 Z2316 109),(R u109 Z2316 109)⟩,⟨Z3341,(R Z7711 u64 64),Z3341,Z3341⟩⟩,⟨⟨Z932,(R (R Z4608 u56 56) u120 120),Z932,Z932⟩,⟨(R (R Z1629 u16 16) u64 64),Z5453,(R (R Z1629 u16 16) u64 64),(R (R Z1629 u16 16) u64 64)⟩,⟨(R u113 Z2521 113),Z6632,(R u113 Z2521 113),(R u113 Z2521 113)⟩,Z3641⟩⟩,⟨⟨⟨(R u12 Z158 12),(R Z3992 u72 72),(R u12 Z158 12),(R u12 Z158 12)⟩,⟨(R (R Z1145 u88 88) u94 94),(R Z4828 u72 72),(R (R Z1145 u88 88) u94 94),(R (R Z1145 u88 88) u94 94)⟩,⟨Z1943,Z5678,Z1943,Z1943⟩,⟨Z2828,Z6948,Z2828,Z2828⟩⟩,⟨⟨(R u24 Z372 24),Z4247,(R u24 Z372 24),(R u24 Z372 24)⟩,⟨Z1349,Z5146,Z1349,Z1349⟩,⟨(R u106 Z2184 106),Z6036,(R u106 Z2184 106),(R u106 Z2184 106)⟩,⟨(R u45 (R u29 Z3115 29) 45),Z7372,(R u45 (R u29 Z3115 29) 45),(R u45 (R u29 Z3115 29) 45)⟩⟩,⟨⟨(R Z692 u16 16),Z4466,(R Z692 u16 16),(R Z692 u16 16)⟩,⟨(R u29 Z1473 29),(R Z5347 u112 112),(R u29 Z1473 29),(R u29 Z1473 29)⟩,⟨(R u45 Z2338 45),Z6428,(R u45 Z2338 45),(R u45 Z2338 45)⟩,⟨Z3434,Z7741,Z3434,Z3434⟩⟩,⟨⟨Z981,(R (R (R Z4695 u56 56) u112 112) u120 120),Z981,Z981⟩,⟨(R Z1734 u42 42),Z5510,(R Z1734 u42 42),(R Z1734 u42 42)⟩,⟨(R u113 Z2553 113),Z6692,(R u113 Z2553 113),(R u113 Z2553 113)⟩,Z3716⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3724,(R u1 Z7 1),(R u1 Z7 1)⟩,⟨Z986,(R Z4706 u112 112),Z986,Z986⟩,⟨Z1751,Z5520,Z1751,Z1751⟩,⟨(R u113 Z2558 113),(R Z6708 u64 64),(R u113 Z2558 113),(R u113 Z2558 113)⟩⟩,⟨⟨Z183,(R Z4002 u72 72),Z183,Z183⟩,⟨(R u24 Z1154 24),(R Z4838 u72 72),(R u24 Z1154 24),(R u24 Z1154 24)⟩,⟨Z1950,(R Z5700 u112 112),Z1950,Z1950⟩,⟨(R u103 Z2833 103),Z6989,(R u103 Z2833 103),(R u103 Z2833 103)⟩⟩,⟨⟨(R u65 Z441 65),Z4258,(R u65 Z441 65),(R u65 Z441 65)⟩,⟨(R Z1358 u94 94),(R (R Z5161 u56 56) u120 120),(R Z1358 u94 94),(R Z1358 u94 94)⟩,⟨Z2189,(R Z6068 u99 99),Z2189,Z2189⟩,⟨(R u109 (R u93 Z3151 93) 109),(R Z7382 u64 64),(R u109 (R u93 Z3151 93) 109),(R u109 (R u93 Z3151 93) 109)⟩⟩,⟨⟨(R u80 Z712 80),Z4479,(R u80 Z712 80),(R u80 Z712 80)⟩,⟨(R u29 Z1479 29),Z5357,(R u29 Z1479 29),(R u29 Z1479 29)⟩,⟨(R u109 Z2363 109),(R Z6448 u64 64),(R u109 Z2363 109),(R u109 Z2363 109)⟩,⟨Z3454,(R Z7747 u64 64),Z3454,Z3454⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3793,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨Z1003,(R Z4757 u72 72),Z1003,Z1003⟩,⟨Z1822,(R Z5572 u112 112),Z1822,Z1822⟩,⟨(R u113 Z2616 113),Z6768,(R u113 Z2616 113),(R u113 Z2616 113)⟩⟩,⟨⟨Z247,(R Z4044 u72 72),Z247,Z247⟩,⟨(R Z1198 u88 88),(R Z4870 u72 72),(R Z1198 u88 88),(R Z1198 u88 88)⟩,⟨(R u103 Z2011 103),Z5752,(R u103 Z2011 103),(R u103 Z2011 103)⟩,⟨(R u106 Z2982 106),Z7101,(R u106 Z2982 106),(R u106 Z2982 106)⟩⟩,⟨⟨(R u12 Z513 12),Z4320,(R u12 Z513 12),(R u12 Z513 12)⟩,⟨Z1393,Z5211,Z1393,Z1393⟩,⟨Z2238,Z6160,Z2238,Z2238⟩,⟨(R Z3234 u64 64),Z7541,(R Z3234 u64 64),(R Z3234 u64 64)⟩⟩,⟨⟨(R u80 (R (R Z824 u72 72) u76 76) 80),(R Z4534 u112 112),(R u80 (R (R Z824 u72 72) u76 76) 80),(R u80 (R (R Z824 u72 72) u76 76) 80)⟩,⟨(R u29 Z1506 29),(R (R Z5404 u56 56) u120 120),(R u29 Z1506 29),(R u29 Z1506 29)⟩,⟨(R Z2456 u64 64),Z6544,(R Z2456 u64 64),(R Z2456 u64 64)⟩,⟨Z3505,Z7803,Z3505,Z3505⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3858,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z1035,(R Z4785 u72 72),Z1035,Z1035⟩,⟨Z1842,(R Z5603 u112 112),Z1842,Z1842⟩,⟨(R u113 Z2714 113),Z6831,(R u113 Z2714 113),(R u113 Z2714 113)⟩⟩,⟨⟨(R Z295 u72 72),(R (R Z4175 u56 56) u120 120),(R Z295 u72 72),(R Z295 u72 72)⟩,⟨(R u29 Z1255 29),Z5088,(R u29 Z1255 29),(R u29 Z1255 29)⟩,⟨(R (R Z2053 u39 39) u56 56),(R (R (R Z5853 u56 56) u112 112) u120 120),(R (R Z2053 u39 39) u56 56),(R (R Z2053 u39 39) u56 56)⟩,⟨Z3037,Z7207,Z3037,Z3037⟩⟩,⟨⟨(R Z561 u76 76),Z4384,(R Z561 u76 76),(R Z561 u76 76)⟩,⟨Z1413,Z5259,Z1413,Z1413⟩,⟨(R u45 Z2297 45),Z6228,(R u45 Z2297 45),(R u45 Z2297 45)⟩,⟨Z3317,(R Z7617 u64 64),Z3317,Z3317⟩⟩,⟨⟨Z906,(R (R Z4576 u56 56) u120 120),Z906,Z906⟩,⟨(R u93 Z1580 93),Z5437,(R u93 Z1580 93),(R u93 Z1580 93)⟩,⟨(R u113 Z2509 113),(R Z6588 u99 99),(R u113 Z2509 113),(R u113 Z2509 113)⟩,⟨Z3613,(R Z7842 u64 64),Z3613,Z3613⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3881,(R u1 Z104 1),(R u1 Z104 1)⟩,⟨(R u24 Z1096 24),(R Z4813 u72 72),(R u24 Z1096 24),(R u24 Z1096 24)⟩,⟨Z1871,Z5652,Z1871,Z1871⟩,⟨Z2780,(R Z6862 u64 64),Z2780,Z2780⟩⟩,⟨⟨(R u103 Z345 103),Z4219,(R u103 Z345 103),(R u103 Z345 103)⟩,⟨Z1330,(R Z5122 u112 112),Z1330,Z1330⟩,⟨(R u106 Z2173 106),(R Z5994 u99 99),(R u106 Z2173 106),(R u106 Z2173 106)⟩,⟨(R u60 Z3060 60),Z7330,(R u60 Z3060 60),(R u60 Z3060 60)⟩⟩,⟨⟨(R (R u12 Z588 12) u16 16),Z4436,(R (R u12 Z588 12) u16 16),(R (R u12 Z588 12) u16 16)⟩,⟨Z1441,Z5316,Z1441,Z1441⟩,⟨(R u109 Z2322 109),Z6370,(R u109 Z2322 109),(R u109 Z2322 109)⟩,⟨Z3370,(R Z7722 u64 64),Z3370,Z3370⟩⟩,⟨⟨Z958,(R Z4675 u112 112),Z958,Z958⟩,⟨(R (R Z1654 u88 88) u94 94),(R (R Z5477 u56 56) u120 120),(R (R Z1654 u88 88) u94 94),(R (R Z1654 u88 88) u94 94)⟩,⟨(R u49 Z2526 49),(R Z6652 u64 64),(R u49 Z2526 49),(R u49 Z2526 49)⟩,Z3649⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3741,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z991,(R (R Z4715 u56 56) u120 120),Z991,Z991⟩,⟨(R u106 Z1755 106),(R Z5527 u112 112),(R u106 Z1755 106),(R u106 Z1755 106)⟩,⟨(R u49 Z2579 49),Z6723,(R u49 Z2579 49),(R u49 Z2579 49)⟩⟩,⟨⟨(R Z191 u76 76),(R Z4007 u72 72),(R Z191 u76 76),(R Z191 u76 76)⟩,⟨Z1161,(R Z4847 u72 72),Z1161,Z1161⟩,⟨Z1964,Z5707,Z1964,Z1964⟩,⟨(R u113 Z2927 113),Z7010,(R u113 Z2927 113),(R u113 Z2927 113)⟩⟩,⟨⟨(R u12 Z460 12),Z4280,(R u12 Z460 12),(R u12 Z460 12)⟩,⟨Z1369,Z5182,Z1369,Z1369⟩,⟨Z2210,Z6092,Z2210,Z2210⟩,⟨(R Z3182 u64 64),Z7490,(R Z3182 u64 64),(R Z3182 u64 64)⟩⟩,⟨⟨(R Z745 u16 16),(R Z4496 u112 112),(R Z745 u16 16),(R Z745 u16 16)⟩,⟨(R u93 Z1492 93),Z5364,(R u93 Z1492 93),(R u93 Z1492 93)⟩,⟨(R u45 Z2383 45),Z6508,(R u45 Z2383 45),(R u45 Z2383 45)⟩,⟨Z3460,Z7761,Z3460,Z3460⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3799,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R u24 Z1007 24),(R Z4767 u72 72),(R u24 Z1007 24),(R u24 Z1007 24)⟩,⟨Z1826,(R Z5579 u112 112),Z1826,Z1826⟩,⟨(R Z2651 u56 56),Z6795,(R Z2651 u56 56),(R Z2651 u56 56)⟩⟩,⟨⟨Z263,Z4124,Z263,Z263⟩,⟨(R u24 Z1203 24),(R (R (R Z4890 u56 56) u72 72) u120 120),(R u24 Z1203 24),(R u24 Z1203 24)⟩,⟨(R u103 Z2023 103),(R (R Z5775 u56 56) u120 120),(R u103 Z2023 103),(R u103 Z2023 103)⟩,⟨(R u106 Z2992 106),Z7125,(R u106 Z2992 106),(R u106 Z2992 106)⟩⟩,⟨⟨(R u12 Z522 12),Z4348,(R u12 Z522 12),(R u12 Z522 12)⟩,⟨Z1400,Z5223,Z1400,Z1400⟩,⟨Z2242,Z6172,Z2242,Z2242⟩,⟨Z3243,(R Z7545 u64 64),Z3243,Z3243⟩⟩,⟨⟨(R (R u80 (R (R Z829 u72 72) u76 76) 80) u112 112),(R (R Z4539 u56 56) u120 120),(R (R u80 (R (R Z829 u72 72) u76 76) 80) u112 112),(R (R u80 (R (R Z829 u72 72) u76 76) 80) u112 112)⟩,⟨(R u29 Z1510 29),(R Z5411 u112 112),(R u29 Z1510 29),(R u29 Z1510 29)⟩,⟨(R (R Z2460 u16 16) u64 64),Z6556,(R (R Z2460 u16 16) u64 64),(R (R Z2460 u16 16) u64 64)⟩,⟨Z3550,Z7810,Z3550,Z3550⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3863,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R Z1040 u88 88),(R Z4793 u72 72),(R Z1040 u88 88),(R Z1040 u88 88)⟩,⟨Z1858,Z5608,Z1858,Z1858⟩,⟨Z2734,(R Z6838 u64 64),Z2734,Z2734⟩⟩,⟨⟨(R Z299 u72 72),Z4188,(R Z299 u72 72),(R Z299 u72 72)⟩,⟨(R u93 Z1287 93),(R Z5097 u112 112),(R u93 Z1287 93),(R u93 Z1287 93)⟩,⟨(R u45 Z2096 45),(R (R Z5859 u56 56) u120 120),(R u45 Z2096 45),(R u45 Z2096 45)⟩,⟨Z3043,Z7245,Z3043,Z3043⟩⟩,⟨⟨(R u12 Z567 12),(R (R Z4405 u56 56) u120 120),(R u12 Z567 12),(R u12 Z567 12)⟩,⟨(R u12 Z1419 12),(R (R Z5273 u56 56) u120 120),(R u12 Z1419 12),(R u12 Z1419 12)⟩,⟨(R u45 Z2303 45),Z6256,(R u45 Z2303 45),(R u45 Z2303 45)⟩,⟨Z3325,(R Z7688 u99 99),Z3325,Z3325⟩⟩,⟨⟨Z922,Z4587,Z922,Z922⟩,⟨(R u93 Z1590 93),Z5442,(R u93 Z1590 93),(R u93 Z1590 93)⟩,⟨(R u113 Z2513 113),Z6604,(R u113 Z2513 113),(R u113 Z2513 113)⟩,⟨Z3618,(R Z7852 u64 64),Z3618,Z3618⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3886,(R u65 Z125 65),(R u65 Z125 65)⟩,⟨Z1114,(R Z4817 u72 72),Z1114,Z1114⟩,⟨(R u109 (R u103 Z1911 103) 109),(R (R Z5659 u56 56) u120 120),(R u109 (R u103 Z1911 103) 109),(R u109 (R u103 Z1911 103) 109)⟩,⟨Z2785,Z6876,Z2785,Z2785⟩⟩,⟨⟨(R u24 Z356 24),(R Z4234 u112 112),(R u24 Z356 24),(R u24 Z356 24)⟩,⟨Z1336,Z5129,Z1336,Z1336⟩,⟨(R u106 Z2177 106),Z6006,(R u106 Z2177 106),(R u106 Z2177 106)⟩,⟨(R u60 Z3067 60),Z7348,(R u60 Z3067 60),(R u60 Z3067 60)⟩⟩,⟨⟨(R u45 (R u29 Z634 29) 45),(R Z4450 u112 112),(R u45 (R u29 Z634 29) 45),(R u45 (R u29 Z634 29) 45)⟩,⟨(R (R Z1463 u76 76) u124 124),Z5328,(R (R Z1463 u76 76) u124 124),(R (R Z1463 u76 76) u124 124)⟩,⟨(R u109 Z2326 109),Z6392,(R u109 Z2326 109),(R u109 Z2326 109)⟩,⟨Z3384,Z7730,Z3384,Z3384⟩⟩,⟨⟨Z967,Z4686,Z967,Z967⟩,⟨(R u49 (R u1 Z1678 1) 49),(R (R Z5495 u56 56) u120 120),(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u49 Z2530 49),Z6668,(R u49 Z2530 49),(R u49 Z2530 49)⟩,Z3656⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3760,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R u24 Z995 24),(R (R Z4720 u56 56) u120 120),(R u24 Z995 24),(R u24 Z995 24)⟩,⟨(R Z1787 u39 39),(R Z5537 u112 112),(R Z1787 u39 39),(R Z1787 u39 39)⟩,⟨(R u49 Z2589 49),Z6737,(R u49 Z2589 49),(R u49 Z2589 49)⟩⟩,⟨⟨(R u1 Z195 1),(R Z4027 u72 72),(R u1 Z195 1),(R u1 Z195 1)⟩,⟨Z1190,(R (R Z4854 u72 72) u112 112),Z1190,Z1190⟩,⟨Z1970,(R (R Z5721 u56 56) u120 120),Z1970,Z1970⟩,⟨(R u113 Z2939 113),(R Z7021 u64 64),(R u113 Z2939 113),(R u113 Z2939 113)⟩⟩,⟨⟨(R u106 Z492 106),(R Z4296 u112 112),(R u106 Z492 106),(R u106 Z492 106)⟩,⟨Z1382,(R (R Z5188 u56 56) u120 120),Z1382,Z1382⟩,⟨Z2219,Z6120,Z2219,Z2219⟩,⟨Z3198,Z7514,Z3198,Z3198⟩⟩,⟨⟨Z750,Z4507,Z750,Z750⟩,⟨(R u93 Z1496 93),Z5376,(R u93 Z1496 93),(R u93 Z1496 93)⟩,⟨(R u45 Z2395 45),Z6520,(R u45 Z2395 45),(R u45 Z2395 45)⟩,⟨Z3467,(R Z7771 u99 99),Z3467,Z3467⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3816,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z1018,(R Z4773 u72 72),Z1018,Z1018⟩,⟨Z1831,Z5586,Z1831,Z1831⟩,⟨(R (R Z2676 u120 120) u124 124),Z6807,(R (R Z2676 u120 120) u124 124),(R (R Z2676 u120 120) u124 124)⟩⟩,⟨⟨Z281,Z4136,Z281,Z281⟩,⟨(R u24 Z1209 24),(R Z4903 u72 72),(R u24 Z1209 24),(R u24 Z1209 24)⟩,⟨(R u103 Z2027 103),Z5788,(R u103 Z2027 103),(R u103 Z2027 103)⟩,⟨(R u60 Z3003 60),Z7146,(R u60 Z3003 60),(R u60 Z3003 60)⟩⟩,⟨⟨Z551,(R (R Z4355 u56 56) u120 120),Z551,Z551⟩,⟨Z1404,Z5238,Z1404,Z1404⟩,⟨(R u12 Z2251 12),Z6196,(R u12 Z2251 12),(R u12 Z2251 12)⟩,⟨Z3263,Z7580,Z3263,Z3263⟩⟩,⟨⟨(R u49 (R u1 Z850 1) 49),Z4548,(R u49 (R u1 Z850 1) 49),(R u49 (R u1 Z850 1) 49)⟩,⟨(R u29 Z1556 29),Z5419,(R u29 Z1556 29),(R u29 Z1556 29)⟩,⟨(R u49 Z2492 49),(R Z6567 u64 64),(R u49 Z2492 49),(R u49 Z2492 49)⟩,⟨Z3569,(R Z7817 u64 64),Z3569,Z3569⟩⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3873,(R u1 Z90 1),(R u1 Z90 1)⟩,⟨(R u29 Z1056 29),(R Z4801 u72 72),(R u29 Z1056 29),(R u29 Z1056 29)⟩,⟨Z1862,Z5623,Z1862,Z1862⟩,⟨Z2754,Z6842,Z2754,Z2754⟩⟩,⟨⟨Z321,Z4198,Z321,Z321⟩,⟨Z1304,Z5102,Z1304,Z1304⟩,⟨(R u109 Z2121 109),Z5964,(R u109 Z2121 109),(R u109 Z2121 109)⟩,⟨(R Z3047 u124 124),(R Z7277 u64 64),(R Z3047 u124 124),(R Z3047 u124 124)⟩⟩,⟨⟨(R u12 Z574 12),Z4415,(R u12 Z574 12),(R u12 Z574 12)⟩,⟨(R u60 (R u12 Z1423 12) 60),(R Z5298 u112 112),(R u60 (R u12 Z1423 12) 60),(R u60 (R u12 Z1423 12) 60)⟩,⟨(R u109 Z2313 109),Z6280,(R u109 Z2313 109),(R u109 Z2313 109)⟩,⟨Z3333,Z7706,Z3333,Z3333⟩⟩,⟨⟨Z926,(R Z4603 u112 112),Z926,Z926⟩,⟨(R u93 Z1594 93),(R Z5449 u112 112),(R u93 Z1594 93),(R u93 Z1594 93)⟩,⟨(R u113 Z2517 113),Z6624,(R u113 Z2517 113),(R u113 Z2517 113)⟩,Z3633⟩⟩,⟨⟨⟨Z141,(R Z3983 u72 72),Z141,Z141⟩,⟨Z1140,(R Z4825 u72 72),Z1140,Z1140⟩,⟨Z1936,Z5674,Z1936,Z1936⟩,⟨(R Z2809 u56 56),(R Z6900 u64 64),(R Z2809 u56 56),(R Z2809 u56 56)⟩⟩,⟨⟨(R u24 Z365 24),(R (R Z4239 u56 56) u120 120),(R u24 Z365 24),(R u24 Z365 24)⟩,⟨Z1343,Z5136,Z1343,Z1343⟩,⟨(R u106 Z2181 106),Z6020,(R u106 Z2181 106),(R u106 Z2181 106)⟩,⟨(R (R u60 Z3075 60) u64 64),Z7354,(R (R u60 Z3075 60) u64 64),(R (R u60 Z3075 60) u64 64)⟩⟩,⟨⟨(R u109 (R u93 Z663 93) 109),(R (R Z4456 u56 56) u120 120),(R u109 (R u93 Z663 93) 109),(R u109 (R u93 Z663 93) 109)⟩,⟨(R u29 Z1469 29),(R Z5335 u112 112),(R u29 Z1469 29),(R u29 Z1469 29)⟩,⟨(R u45 Z2332 45),(R Z6416 u99 99),(R u45 Z2332 45),(R u45 Z2332 45)⟩,⟨Z3427,(R Z7734 u99 99),Z3427,Z3427⟩⟩,⟨⟨Z971,Z4692,Z971,Z971⟩,⟨(R u113 (R u65 Z1705 65) 113),(R (R Z5504 u56 56) u120 120),(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u113 Z2550 113),Z6682,(R u113 Z2550 113),(R u113 Z2550 113)⟩,Z3689⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z3764,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨Z999,(R Z4751 u72 72),Z999,Z999⟩,⟨Z1818,(R (R Z5547 u56 56) u120 120),Z1818,Z1818⟩,⟨(R u113 Z2603 113),(R Z6747 u64 64),(R u113 Z2603 113),(R u113 Z2603 113)⟩⟩,⟨⟨(R u65 Z227 65),(R (R (R Z4034 u56 56) u72 72) u120 120),(R u65 Z227 65),(R u65 Z227 65)⟩,⟨Z1194,(R Z4862 u72 72),Z1194,Z1194⟩,⟨Z1975,Z5742,Z1975,Z1975⟩,⟨(R u60 Z2959 60),Z7057,(R u60 Z2959 60),(R u60 Z2959 60)⟩⟩,⟨⟨(R u106 Z504 106),Z4312,(R u106 Z504 106),(R u106 Z504 106)⟩,⟨Z1388,Z5199,Z1388,Z1388⟩,⟨Z2231,Z6144,Z2231,Z2231⟩,⟨(R Z3209 u94 94),Z7523,(R Z3209 u94 94),(R Z3209 u94 94)⟩⟩,⟨⟨(R u80 Z758 80),Z4515,(R u80 Z758 80),(R u80 Z758 80)⟩,⟨(R u29 Z1502 29),(R Z5385 u112 112),(R u29 Z1502 29),(R u29 Z1502 29)⟩,⟨(R u109 Z2421 109),(R Z6532 u64 64),(R u109 Z2421 109),(R u109 Z2421 109)⟩,⟨Z3496,(R Z7789 u99 99),Z3496,Z3496⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3830,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z1025,(R (R (R Z4780 u56 56) u72 72) u120 120),Z1025,Z1025⟩,⟨Z1836,(R Z5593 u112 112),Z1836,Z1836⟩,⟨(R (R Z2680 u120 120) u124 124),Z6812,(R (R Z2680 u120 120) u124 124),(R (R Z2680 u120 120) u124 124)⟩⟩,⟨⟨Z291,Z4146,Z291,Z291⟩,⟨(R u24 Z1218 24),Z5079,(R u24 Z1218 24),(R u24 Z1218 24)⟩,⟨Z2041,(R Z5809 u112 112),Z2041,Z2041⟩,⟨Z3011,(R Z7169 u64 64),Z3011,Z3011⟩⟩,⟨⟨Z557,Z4368,Z557,Z557⟩,⟨Z1409,Z5249,Z1409,Z1409⟩,⟨(R u60 (R u12 Z2261 12) 60),Z6212,(R u60 (R u12 Z2261 12) 60),(R u60 (R u12 Z2261 12) 60)⟩,⟨(R (R Z3313 u112 112) u124 124),(R Z7597 u99 99),(R (R Z3313 u112 112) u124 124),(R (R Z3313 u112 112) u124 124)⟩⟩,⟨⟨(R u113 (R u65 Z876 65) 113),Z4566,(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨(R u29 Z1566 29),Z5429,(R u29 Z1566 29),(R u29 Z1566 29)⟩,⟨(R u49 Z2505 49),(R Z6576 u99 99),(R u49 Z2505 49),(R u49 Z2505 49)⟩,⟨Z3589,Z7830,Z3589,Z3589⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3877,(R u1 Z100 1),(R u1 Z100 1)⟩,⟨(R u93 Z1082 93),(R Z4807 u72 72),(R u93 Z1082 93),(R u93 Z1082 93)⟩,⟨(R Z1866 u99 99),(R (R (R Z5643 u56 56) u112 112) u120 120),(R Z1866 u99 99),(R Z1866 u99 99)⟩,⟨Z2770,(R Z6850 u99 99),Z2770,Z2770⟩⟩,⟨⟨(R u103 Z341 103),Z4208,(R u103 Z341 103),(R u103 Z341 103)⟩,⟨Z1323,(R (R Z5111 u56 56) u120 120),Z1323,Z1323⟩,⟨(R u106 Z2166 106),Z5986,(R u106 Z2166 106),(R u106 Z2166 106)⟩,⟨Z3051,Z7318,Z3051,Z3051⟩⟩,⟨⟨(R u12 Z581 12),Z4423,(R u12 Z581 12),(R u12 Z581 12)⟩,⟨(R u60 (R u12 Z1429 12) 60),(R (R Z5308 u56 56) u120 120),(R u60 (R u12 Z1429 12) 60),(R u60 (R u12 Z1429 12) 60)⟩,⟨(R u109 Z2318 109),Z6352,(R u109 Z2318 109),(R u109 Z2318 109)⟩,⟨Z3351,Z7715,Z3351,Z3351⟩⟩,⟨⟨Z933,Z4615,Z933,Z933⟩,⟨(R u80 Z1638 80),(R (R Z5460 u56 56) u120 120),(R u80 Z1638 80),(R u80 Z1638 80)⟩,⟨Z2522,Z6640,Z2522,Z2522⟩,Z3642⟩⟩,⟨⟨⟨(R u12 Z159 12),(R Z3994 u72 72),(R u12 Z159 12),(R u12 Z159 12)⟩,⟨(R Z1146 u94 94),(R Z4829 u72 72),(R Z1146 u94 94),(R Z1146 u94 94)⟩,⟨Z1945,(R Z5693 u112 112),Z1945,Z1945⟩,⟨(R u103 Z2829 103),Z6951,(R u103 Z2829 103),(R u103 Z2829 103)⟩⟩,⟨⟨(R Z375 u16 16),Z4248,(R Z375 u16 16),(R Z375 u16 16)⟩,⟨Z1353,(R (R Z5153 u56 56) u120 120),Z1353,Z1353⟩,⟨(R u106 Z2185 106),Z6048,(R u106 Z2185 106),(R u106 Z2185 106)⟩,⟨(R u45 (R u29 Z3121 29) 45),Z7375,(R u45 (R u29 Z3121 29) 45),(R u45 (R u29 Z3121 29) 45)⟩⟩,⟨⟨(R Z693 u16 16),Z4467,(R Z693 u16 16),(R Z693 u16 16)⟩,⟨(R u29 Z1475 29),(R (R Z5348 u56 56) u120 120),(R u29 Z1475 29),(R u29 Z1475 29)⟩,⟨(R u45 Z2339 45),Z6432,(R u45 Z2339 45),(R u45 Z2339 45)⟩,⟨Z3437,Z7742,Z3437,Z3437⟩⟩,⟨⟨Z982,(R (R (R Z4696 u56 56) u112 112) u120 120),Z982,Z982⟩,⟨Z1735,Z5512,Z1735,Z1735⟩,⟨(R u113 Z2554 113),Z6696,(R u113 Z2554 113),(R u113 Z2554 113)⟩,Z3718⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p38279 ok38279)
