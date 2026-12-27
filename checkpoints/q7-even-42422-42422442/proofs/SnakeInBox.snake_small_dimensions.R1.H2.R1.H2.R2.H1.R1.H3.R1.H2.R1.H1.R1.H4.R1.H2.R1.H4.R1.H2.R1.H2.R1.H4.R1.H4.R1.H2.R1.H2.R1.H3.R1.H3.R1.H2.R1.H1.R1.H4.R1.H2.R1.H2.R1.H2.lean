import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H2_R1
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
private def s26747 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 3490145) (lf 90117) (lf 90117)) (node (lf 16040583343) (lf 9297969747952281223198) (lf 16040583343) (lf 16040583343)) (node (lf 43435743043599) (lf 137999850471462) (lf 43435743043599) (lf 43435743043599)) (node (lf 1957999) (lf 7305739393590442262542) (lf 1957999) (lf 1957999))) (node (node (lf 909820592747806859) (lf 1116979577060089886) (lf 909820592747806859) (lf 909820592747806859)) (node (lf 135801968320663) (lf 8265060173910305767468) (lf 135801968320663) (lf 135801968320663)) (node (lf 65426780905495) (lf 1130517868027969592) (lf 65426780905495) (lf 65426780905495)) (node (lf 136905775440087) (lf 747687704002871332) (lf 136905775440087) (lf 136905775440087))) (node (node (lf 3691175943) (lf 1135019269370642508) (lf 3691175943) (lf 3691175943)) (node (lf 4362592303) (lf 9150449850652492824628) (lf 4362592303) (lf 4362592303)) (node (lf 16980353237) (lf 936830095480979476) (lf 16980353237) (lf 16980353237)) (node (lf 8120967233) (lf 1044936275599753272) (lf 8120967233) (lf 8120967233))) (node (node (lf 1026919682631049378) (lf 1116991671687872528) (lf 1026919682631049378) (lf 1026919682631049378)) (node (lf 48933166964805) (lf 1116998268757852224) (lf 48933166964805) (lf 48933166964805)) (node (lf 16443547845) (lf 1062977064535949416) (lf 16443547845) (lf 16443547845)) (lf 3424567))) (node (node (node (lf 1335443) (lf 3178869) (lf 1335443) (lf 1335443)) (node (lf 16308936883) (lf 9150485867354883948574) (lf 16308936883) (lf 16308936883)) (node (lf 53331750395921) (lf 1130512367516958732) (lf 53331750395921) (lf 53331750395921)) (node (lf 130857723298000) (lf 6051207677487115059220) (lf 130857723298000) (lf 130857723298000))) (node (node (lf 43431850270731) (lf 918833285130903604) (lf 43431850270731) (lf 43431850270731)) (node (lf 4362543157) (lf 7527082325669036064814) (lf 4362543157) (lf 4362543157)) (node (lf 1108003719927611542) (lf 138001997561926) (lf 1108003719927611542) (lf 1108003719927611542)) (node (lf 8121147449) (lf 882795692824231972) (lf 8121147449) (lf 8121147449))) (node (node (lf 5972877333) (lf 1008923970718318659) (lf 5972877333) (lf 5972877333)) (node (lf 1581247) (lf 9150593965840568942644) (lf 1581247) (lf 1581247)) (node (lf 15101321431) (lf 747687707224096804) (lf 15101321431) (lf 15101321431)) (node (lf 3375377) (lf 9076734941847163109446) (lf 3375377) (lf 3375377))) (node (node (lf 3825524773) (lf 1008911876090232848) (lf 3825524773) (lf 3825524773)) (node (lf 128107132035269) (lf 954873077803106376) (lf 128107132035269) (lf 128107132035269)) (node (lf 16577847527) (lf 6789140486433576091660) (lf 16577847527) (lf 16577847527)) (lf 3178821))) (node (node (node (lf 13221798021) (lf 3383707) (lf 13221798021) (lf 13221798021)) (node (lf 101716973625493) (lf 9150548917749667250206) (lf 101716973625493) (lf 101716973625493)) (node (lf 16309199059) (lf 1130537656418992142) (lf 16309199059) (lf 16309199059)) (node (lf 112434676557187077582258228) (lf 6789140491931134230550) (lf 112434676557187077582258228) (lf 112434676557187077582258228))) (node (node (lf 44531361898509) (lf 963875884313002048) (lf 44531361898509) (lf 44531361898509)) (node (lf 499755) (lf 9150449847353957941294) (lf 499755) (lf 499755)) (node (lf 778333) (lf 138005219033176) (lf 778333) (lf 778333)) (node (lf 136905708437736) (lf 1071946878650351652) (lf 136905708437736) (lf 136905708437736))) (node (node (lf 10551816850382935736334) (lf 819741997224149008) (lf 10551816850382935736334) (lf 10551816850382935736334)) (node (lf 97926681115943860034904130) (lf 9298059833138968330294) (lf 97926681115943860034904130) (lf 97926681115943860034904130)) (node (lf 942147) (lf 936849886690279480) (lf 942147) (lf 942147)) (node (lf 3440927) (lf 9076861061328427384936) (lf 3440927) (lf 3440927))) (node (node (lf 1417261) (lf 963886874261880848) (lf 1417261) (lf 1417261)) (node (lf 1679437) (lf 7896161338824648720460) (lf 1679437) (lf 1679437)) (node (lf 136904835899593) (lf 936825694213242892) (lf 136904835899593) (lf 136904835899593)) (lf 3539277))) (node (node (node (lf 11208417415) (lf 138546787147792) (lf 11208417415) (lf 11208417415)) (node (lf 93696104730989123407855638) (lf 9297969755648862617644) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 117112149942421) (lf 1130531059885998102) (lf 117112149942421) (lf 117112149942421)) (node (lf 139104664330421) (lf 8560117995003019984918) (lf 139104664330421) (lf 139104664330421))) (node (node (lf 3556941829) (lf 1008916274136809539) (lf 3556941829) (lf 3556941829)) (node (lf 4362575917) (lf 8265105211006091182126) (lf 4362575917) (lf 4362575917)) (node (lf 1728715) (lf 76974941470732) (lf 1728715) (lf 1728715)) (node (lf 1139548160517701820) (lf 1044926379995103270) (lf 1139548160517701820) (lf 1139548160517701820))) (node (node (lf 303139) (lf 864786790262095888) (lf 303139) (lf 303139)) (node (lf 47834058006599) (lf 7527172407557188288576) (lf 47834058006599) (lf 47834058006599)) (node (lf 1876069) (lf 108860778676294) (lf 1876069) (lf 1876069)) (lf 3506477)) (node (node (lf 15906218125) (lf 8264916051025648255006) (lf 15906218125) (lf 15906218125)) (node (lf 130305886871693) (lf 1117015860944044110) (lf 130305886871693) (lf 130305886871693)) (node (lf 13429788191944845590604) (lf 6789140487533087719438) (lf 13429788191944845590604) (lf 13429788191944845590604)) (lf 3359063)))) (node (node (node (node (lf 1106053) (lf 3228003) (lf 1106053) (lf 1106053)) (node (lf 8781505959233624260750) (lf 8264961087021922041886) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 100949364644900102929465358) (lf 138002669043792) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 16040943791) (lf 8781478919489890746382) (lf 16040943791) (lf 16040943791))) (node (node (lf 42334217707533) (lf 1008900880973979692) (lf 42334217707533) (lf 42334217707533)) (node (lf 9076626847213796245654) (lf 1008900880974069804) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 103367511405016791359471638) (lf 1130538758749208632) (lf 103367511405016791359471638) (lf 103367511405016791359471638)) (node (lf 1117028513516142806) (lf 9002758795676143108132) (lf 1117028513516142806) (lf 1117028513516142806))) (node (node (lf 100615985488019) (lf 123151745400899) (lf 100615985488019) (lf 100615985488019)) (node (lf 4228309023) (lf 9298059832039456702516) (lf 4228309023) (lf 4228309023)) (node (lf 2072797) (lf 1098959682066612244) (lf 2072797) (lf 2072797)) (node (lf 3219847) (lf 891820484265033796) (lf 3219847) (lf 3219847))) (node (node (lf 1368103) (lf 918834384642424848) (lf 1368103) (lf 1368103)) (node (lf 57730333745223) (lf 9150539929242110165056) (lf 57730333745223) (lf 57730333745223)) (node (lf 1892455) (lf 1108016359344619630) (lf 1892455) (lf 1892455)) (lf 3391803))) (node (node (node (lf 1409392645) (lf 3162487) (lf 1409392645) (lf 1409392645)) (node (lf 8929043885775664726162) (lf 8265060166213724373022) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 12396576851988690042896) (lf 1130533258238197772) (lf 12396576851988690042896) (lf 12396576851988690042896)) (node (lf 16443662515) (lf 7305649324896429572116) (lf 16443662515) (lf 16443662515))) (node (node (lf 43433863553039) (lf 864791194952532022) (lf 43433863553039) (lf 43433863553039)) (node (lf 532537) (lf 7084369475098456277038) (lf 532537) (lf 532537)) (node (lf 66526963769431) (lf 1130537660177088582) (lf 66526963769431) (lf 66526963769431)) (node (lf 8121131113) (lf 7674737337554715590692) (lf 8121131113) (lf 8121131113))) (node (node (lf 153937533648916) (lf 1135024762163740739) (lf 153937533648916) (lf 153937533648916)) (node (lf 565315) (lf 7527136373262611120182) (lf 565315) (lf 565315)) (node (lf 6510321745) (lf 1044925282631090212) (lf 6510321745) (lf 6510321745)) (node (lf 3490065) (lf 1098987168514900038) (lf 3490065) (lf 3490065))) (node (node (lf 162731479318564) (lf 1008916274136809488) (lf 162731479318564) (lf 162731479318564)) (node (lf 1044949476249747652) (lf 8265096218100487585864) (lf 1044949476249747652) (lf 1044949476249747652)) (node (lf 16577781927) (lf 8560027917512914272268) (lf 16577781927) (lf 16577781927)) (lf 3162439))) (node (node (node (lf 2617368583) (lf 105564055535632) (lf 2617368583) (lf 2617368583)) (node (lf 6936804533563976614036) (lf 9298275992726942973982) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 8929188018558074372242) (lf 1130512368053829652) (lf 8929188018558074372242) (lf 8929188018558074372242)) (node (lf 136905641320661) (lf 738672808166719510) (lf 136905641320661) (lf 136905641320661))) (node (node (lf 149538950225932) (lf 1116998271643877440) (lf 149538950225932) (lf 149538950225932)) (node (lf 1564861) (lf 9298059828740921819182) (lf 1564861) (lf 1564861)) (node (lf 778323) (lf 1130538761970434152) (lf 778323) (lf 778323)) (node (lf 136905708339384) (lf 9076861023945032040484) (lf 136905708339384) (lf 136905708339384))) (node (node (lf 10671546511) (lf 86866653331472) (lf 10671546511) (lf 10671546511)) (node (lf 117111747322053) (lf 9298077847537477845046) (lf 117111747322053) (lf 117111747322053)) (node (lf 1990885) (lf 1071957875511640120) (lf 1990885) (lf 1990885)) (lf 3195173)) (node (node (lf 11068532857727317475340) (lf 1008923970718318608) (lf 11068532857727317475340) (lf 11068532857727317475340)) (node (lf 59928820162573) (lf 8265105227498765598796) (lf 59928820162573) (lf 59928820162573)) (node (lf 13355938164705535279146) (lf 9076861010750892507148) (lf 13355938164705535279146) (lf 13355938164705535279146)) (lf 3457359))) (node (node (node (lf 109960357789828) (lf 810734798842003486) (lf 109960357789828) (lf 109960357789828)) (node (lf 101717107957911) (lf 7379562415175108132908) (lf 101717107957911) (lf 101717107957911)) (node (lf 134704470204565) (lf 137999715860516) (lf 134704470204565) (lf 134704470204565)) (node (lf 9150688575524852891828) (lf 9076689879462610255894) (lf 9150688575524852891828) (lf 9150688575524852891828))) (node (node (lf 117110136283283) (lf 1135017068199903304) (lf 117110136283283) (lf 117110136283283)) (node (lf 8389107757) (lf 9298167915131978907694) (lf 8389107757) (lf 8389107757)) (node (lf 1810525) (lf 1107962483274858508) (lf 1810525) (lf 1810525)) (node (lf 974911) (lf 882806687940509752) (lf 974911) (lf 974911))) (node (node (lf 1400995) (lf 963865983540641808) (lf 1400995) (lf 1400995)) (node (lf 98531217821732469624815622) (lf 8265042170506912530496) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 7047258149) (lf 1098987169857306694) (lf 7047258149) (lf 7047258149)) (lf 3440943)) (node (node (lf 61026049777679) (lf 7379481342685233922078) (lf 61026049777679) (lf 61026049777679)) (node (lf 121509793800333) (lf 9150593983432754987092) (lf 121509793800333) (lf 121509793800333)) (node (lf 16980484331) (lf 738668410120208398) (lf 16980484331) (lf 16980484331)) (lf 3539287)))) (node (node (node (node (lf 1597573) (lf 3228009) (lf 1597573) (lf 1597573)) (node (lf 1581229) (lf 7527136360068471586846) (lf 1581229) (lf 1581229)) (node (lf 44535523156041) (lf 138004548092012) (lf 44535523156041) (lf 44535523156041)) (node (lf 1958125) (lf 9076689875064563744782) (lf 1958125) (lf 1958125))) (node (node (lf 11610988683) (lf 864786796906020910) (lf 11610988683) (lf 11610988683)) (node (lf 35737953558581) (lf 9298113870836938735660) (lf 35737953558581) (lf 35737953558581)) (node (lf 118211661586583) (lf 138001863344196) (lf 118211661586583) (lf 118211661586583)) (node (lf 1117028512710705334) (lf 828752497295687716) (lf 1117028512710705334) (lf 1117028512710705334))) (node (node (lf 118209782210711) (lf 138546787237955) (lf 118209782210711) (lf 118209782210711)) (node (lf 516127) (lf 9150503893848021368884) (lf 516127) (lf 516127)) (node (lf 794719) (lf 828744803935518742) (lf 794719) (lf 794719)) (node (lf 3514795) (lf 1062957271447437380) (lf 3514795) (lf 3514795))) (node (node (lf 127005875364007) (lf 1008906378532012048) (lf 127005875364007) (lf 127005875364007)) (node (lf 57730333810761) (lf 9298122889031309770816) (lf 57730333810761) (lf 57730333810761)) (node (lf 7047274535) (lf 639588118806249484) (lf 7047274535) (lf 7047274535)) (lf 3350935))) (node (node (node (lf 9463472261) (lf 3187075) (lf 9463472261) (lf 9463472261)) (node (lf 93091568025198314593337364) (lf 1008893184392675358) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 14027432137) (lf 1130504671069667342) (lf 14027432137) (lf 14027432137)) (node (lf 2007157) (lf 8707601874500905631764) (lf 2007157) (lf 2007157))) (node (node (lf 81605370723237347941498886) (lf 900825483422752832) (lf 81605370723237347941498886) (lf 81605370723237347941498886)) (node (lf 136901614297269) (lf 8264961095818015064110) (lf 136901614297269) (lf 136901614297269)) (node (lf 6510288981) (lf 1130533262801600592) (lf 6510288981) (lf 6510288981)) (node (lf 8121032793) (lf 8781541981979301953572) (lf 8121032793) (lf 8121032793))) (node (node (lf 253979) (lf 1135030262339436640) (lf 253979) (lf 253979)) (node (lf 1614019) (lf 9150449851752004452406) (lf 1614019) (lf 1614019)) (node (lf 15101305041) (lf 828753600028540966) (lf 15101305041) (lf 15101305041)) (node (lf 3375385) (lf 1062963868517204048) (lf 3375385) (lf 3375385))) (node (node (lf 3154485291) (lf 963882476215304208) (lf 3154485291) (lf 3154485291)) (node (lf 1044949476249747592) (lf 9298122893429356281928) (lf 1044949476249747592) (lf 1044949476249747592)) (node (lf 7047258185) (lf 7305658327697637818380) (lf 7047258185) (lf 7047258185)) (lf 3293511))) (node (node (node (lf 4765048839) (lf 112155286855696) (lf 4765048839) (lf 4765048839)) (node (lf 9002857884217955877012) (lf 9150368781461153497132) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 64327135043605) (lf 1130533258775068692) (lf 64327135043605) (lf 64327135043605)) (node (lf 139104933028069) (lf 6789149499130388987926) (lf 139104933028069) (lf 139104933028069))) (node (node (lf 10134659219) (lf 1135012667535679552) (lf 10134659219) (lf 10134659219)) (node (lf 1564851) (lf 9150503890549486485550) (lf 1564851) (lf 1564851)) (node (lf 12765570287955020955674) (lf 1130538762775740532) (lf 12765570287955020955674) (lf 12765570287955020955674)) (node (lf 2056427) (lf 9076626837863919976486) (lf 2056427) (lf 2056427))) (node (node (lf 14966579343) (lf 1116979577059786768) (lf 14966579343) (lf 14966579343)) (node (lf 125908377247941) (lf 1116992771199713334) (lf 125908377247941) (lf 125908377247941)) (node (lf 1990887) (lf 936856483760046148) (lf 1990887) (lf 1990887)) (lf 3326247)) (node (node (lf 11611234445) (lf 1135030259721961488) (lf 11611234445) (lf 11611234445)) (node (lf 100344827885064449117683724) (lf 9298167931624653324364) (lf 100344827885064449117683724) (lf 100344827885064449117683724)) (node (lf 16040943819) (lf 6124994650483552600078) (lf 16040943819) (lf 16040943819)) (lf 3244369))) (node (node (node (lf 13422895236) (lf 900806791725080606) (lf 13422895236) (lf 13422895236)) (node (lf 135802505339063) (lf 7896071249239915102252) (lf 135802505339063) (lf 135802505339063)) (node (lf 9003002017000365523092) (lf 1130512369261789222) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 8121147479) (lf 1044917583902081046) (lf 8121147479) (lf 8121147479))) (node (node (lf 954862087049461892) (lf 954875276826345507) (lf 954862087049461892) (lf 954862087049461892)) (node (lf 12685058221) (lf 819754093462863924) (lf 12685058221) (lf 12685058221)) (node (lf 6241820749) (lf 828740405889007630) (lf 6241820749) (lf 6241820749)) (node (lf 1024097) (lf 891813887195267128) (lf 1024097) (lf 1024097))) (node (node (lf 3557072901) (lf 819754091852234768) (lf 3557072901) (lf 3557072901)) (node (lf 127008023044231) (lf 7822338327135587500096) (lf 127008023044231) (lf 127008023044231)) (node (lf 6778560549) (lf 1062963870396416080) (lf 6778560549) (lf 6778560549)) (lf 3375413)) (node (node (lf 11142328850567594819598) (lf 9150368773764572102686) (lf 11142328850567594819598) (lf 11142328850567594819598)) (node (lf 8707800064226900869260) (lf 9298167937122211463254) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 16980484325) (lf 9002749776382260445198) (lf 16980484325) (lf 16980484325)) (lf 3391835)))) (node (node (node (node (lf 1597575) (lf 3260781) (lf 1597575) (lf 1597575)) (node (lf 3557187603) (lf 9150449838557864919070) (lf 3557187603) (lf 3557187603)) (node (lf 44535523123217) (lf 1130481581190922252) (lf 44535523123217) (lf 44535523123217)) (node (lf 15906709713) (lf 1071934784022446094) (lf 15906709713) (lf 15906709713))) (node (node (lf 13758734477) (lf 1008901980485607470) (lf 13758734477) (lf 13758734477)) (node (lf 4362543159) (lf 9150593961442522431532) (lf 4362543159) (lf 4362543159)) (node (lf 135804116066455) (lf 1130537660042870852) (lf 135804116066455) (lf 135804116066455)) (node (lf 66528440393833) (lf 9002839860469435924516) (lf 66528440393833) (lf 66528440393833))) (node (node (lf 963870386419851410) (lf 1008922877850550356) (lf 963870386419851410) (lf 963870386419851410)) (node (lf 12819292319) (lf 1116991671688085556) (lf 12819292319) (lf 12819292319)) (node (lf 6376054815) (lf 1044917586049695766) (lf 6376054815) (lf 6376054815)) (node (lf 3244301) (lf 9076843027138708570180) (lf 3244301) (lf 3244301))) (node (node (lf 1035927981531652258) (lf 918839882200645648) (lf 1035927981531652258) (lf 1035927981531652258)) (node (lf 110514274869385) (lf 918844280381472840) (lf 110514274869385) (lf 110514274869385)) (node (lf 16040927463) (lf 6124994649384040972300) (lf 16040927463) (lf 16040927463)) (lf 3473729))) (node (node (node (lf 11074117765) (lf 3416479) (lf 11074117765) (lf 11074117765)) (node (lf 134702591025331) (lf 8265096195010743402526) (lf 134702591025331) (lf 134702591025331)) (node (lf 1728595) (lf 137998239465486) (lf 1728595) (lf 1728595)) (node (lf 66528305913909) (lf 882786896731209748) (lf 66528305913909) (lf 66528305913909))) (node (node (lf 86871016292486) (lf 105564055650368) (lf 86871016292486) (lf 86871016292486)) (node (lf 1116998273120780468) (lf 864786791201767470) (lf 1116998273120780468) (lf 1116998273120780468)) (node (lf 6510288969) (lf 138004279394392) (lf 6510288969) (lf 6510288969)) (node (lf 136905775554793) (lf 9002947946860493013028) (lf 136905775554793) (lf 136905775554793))) (node (node (lf 1810581) (lf 1135043453861691459) (lf 1810581) (lf 1810581)) (node (lf 1613893) (lf 7822320307239519846454) (lf 1613893) (lf 1613893)) (node (lf 942181) (lf 1062940780652232742) (lf 942181) (lf 942181)) (node (lf 3490073) (lf 1099005860212703320) (lf 3490073) (lf 3490073))) (node (node (lf 11745452171) (lf 117653516173328) (lf 11745452171) (lf 11745452171)) (node (lf 15772262603) (lf 963882476215320652) (lf 15772262603) (lf 15772262603)) (node (lf 15638257865) (lf 8707691942095406694412) (lf 15638257865) (lf 15638257865)) (lf 3391821))) (node (node (node (lf 13355786375) (lf 123151745310736) (lf 13355786375) (lf 13355786375)) (node (lf 65424767508503) (lf 7527082324569524437036) (lf 65424767508503) (lf 65424767508503)) (node (lf 102762974708232082422267924) (lf 1130504671606538262) (lf 102762974708232082422267924) (lf 102762974708232082422267924)) (node (lf 136905641205941) (lf 9076545764274534137878) (lf 136905641205941) (lf 136905641205941))) (node (node (lf 14161207443) (lf 109956397858883) (lf 14161207443) (lf 14161207443)) (node (lf 2056371) (lf 1135002771931119662) (lf 2056371) (lf 2056371)) (node (lf 2056413) (lf 747674513084563468) (lf 2056413) (lf 2056413)) (node (lf 14020088509751603462204) (lf 8781541983078813581350) (lf 14020088509751603462204) (lf 14020088509751603462204))) (node (node (lf 1843359) (lf 954857684640038928) (lf 1843359) (lf 1843359)) (node (lf 8412634141899923931268) (lf 8265105215404137693238) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 1925283) (lf 1071964472581406788) (lf 1925283) (lf 1925283)) (lf 3375405)) (node (node (lf 11611185293) (lf 7379472335485979164702) (lf 11611185293) (lf 11611185293)) (node (lf 114912724082885) (lf 1135023662652096590) (lf 114912724082885) (lf 114912724082885)) (node (lf 1941613) (lf 675618015336906766) (lf 1941613) (lf 1941613)) (lf 3424597))) (node (node (node (lf 13624254603) (lf 86866653634590) (lf 13624254603) (lf 13624254603)) (node (lf 135801968418983) (lf 8265042159511796252716) (lf 135801968418983) (lf 135801968418983)) (node (lf 48934106488855) (lf 1130533259983028262) (lf 48934106488855) (lf 48934106488855)) (node (lf 7986667575) (lf 6789149506826970382372) (lf 7986667575) (lf 7986667575))) (node (node (lf 5838659603) (lf 1008918473160097859) (lf 5838659603) (lf 5838659603)) (node (lf 16980091053) (lf 864790089736650804) (lf 16980091053) (lf 16980091053)) (node (lf 15101305037) (lf 1071934785767456782) (lf 15101305037) (lf 15101305037)) (node (lf 794689) (lf 936849883469054008) (lf 794689) (lf 794689))) (node (node (lf 125906229502117) (lf 98961281417232) (lf 125906229502117) (lf 125906229502117)) (node (lf 8486466154191170060422) (lf 9298077853035035983936) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 15638241445) (lf 129751499767896) (lf 15638241445) (lf 15638241445)) (lf 3506485)) (node (node (lf 12819226791) (lf 7822230222052832739358) (lf 12819226791) (lf 12819226791)) (node (lf 44535523139655) (lf 137998239858702) (lf 44535523139655) (lf 44535523139655)) (node (lf 16980484269) (lf 7674593210272011567118) (lf 16980484269) (lf 16980484269)) (lf 3375457))))) (node (node (node (node (node (lf 155653) (lf 3514795) (lf 155653) (lf 155653)) (node (lf 16040452239) (lf 7379517371482252951582) (lf 16040452239) (lf 16040452239)) (node (lf 61028197523471) (lf 138001058431032) (lf 61028197523471) (lf 61028197523471)) (node (lf 7449960495) (lf 7674674275065304383502) (lf 7449960495) (lf 7449960495))) (node (node (lf 1155085) (lf 1134996726899245086) (lf 1155085) (lf 1155085)) (node (lf 7010591510958326464662) (lf 9150503889449974857772) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 103367511432038939215151174) (lf 138001058037816) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 136905775440055) (lf 8560036937906308562980) (lf 136905775440055) (lf 136905775440055))) (node (node (lf 5838921751) (lf 116553870327875) (lf 5838921751) (lf 5838921751)) (node (lf 4362592287) (lf 9298023803242437673012) (lf 4362592287) (lf 4362592287)) (node (lf 1810645) (lf 81372987981844) (lf 1810645) (lf 1810645)) (node (lf 3162371) (lf 1107986671322464312) (lf 3162371) (lf 3162371))) (node (node (lf 1026915284114751620) (lf 1135006070465789968) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 57729259987013) (lf 1135012667535769664) (lf 57729259987013) (lf 57729259987013)) (node (lf 16443547813) (lf 1099005861554978920) (lf 16443547813) (lf 16443547813)) (lf 3506487))) (node (node (node (lf 1597587) (lf 3195253) (lf 1597587) (lf 1597587)) (node (lf 12282388627) (lf 9298059819944828796958) (lf 12282388627) (lf 12282388627)) (node (lf 53331750363153) (lf 1130517865075179532) (lf 53331750363153) (lf 53331750363153)) (node (lf 7986913395) (lf 6125057704176870785044) (lf 7986913395) (lf 7986913395))) (node (node (lf 43431850270727) (lf 1008905279020490804) (lf 43431850270727) (lf 43431850270727)) (node (lf 466997) (lf 8264952088618760306734) (lf 466997) (lf 466997)) (node (lf 1108007568553853078) (lf 1130531063107223622) (lf 1108007568553853078) (lf 1108007568553853078)) (node (lf 66528440295513) (lf 8560172045895129923620) (lf 66528440295513) (lf 66528440295513))) (node (node (lf 5973155863) (lf 1117010363385823267) (lf 5973155863) (lf 5973155863)) (node (lf 12953559225) (lf 9298167918430513791028) (lf 12953559225) (lf 12953559225)) (node (lf 15101321375) (lf 828752500516913188) (lf 15101321375) (lf 15101321375)) (node (lf 3408145) (lf 1044943972181147718) (lf 3408145) (lf 3408145))) (node (node (lf 7046750245) (lf 1116998268757737488) (lf 7046750245) (lf 7046750245)) (node (lf 114912455598217) (lf 1008916274136858696) (lf 114912455598217) (lf 114912455598217)) (node (lf 16040911047) (lf 7231862344203410636812) (lf 16040911047) (lf 16040911047)) (lf 3195205))) (node (node (node (lf 7231862348606289805445) (lf 3473791) (lf 7231862348606289805445) (lf 7231862348606289805445)) (node (lf 134702591025317) (lf 9298122870339612098590) (lf 134702591025317) (lf 134702591025317)) (node (lf 14295916691) (lf 1130485979774369812) (lf 14295916691) (lf 14295916691)) (node (lf 112434528969722038816768052) (lf 7231862349700968775702) (lf 112434528969722038816768052) (lf 112434528969722038816768052))) (node (node (lf 149534722342924) (lf 1008911880586788928) (lf 149534722342924) (lf 149534722342924)) (node (lf 516147) (lf 9298023799943902789678) (lf 516147) (lf 516147)) (node (lf 761939) (lf 1130533264412213352) (lf 761939) (lf 761939)) (node (lf 1121531563521933496) (lf 1098968476817227812) (lf 1121531563521933496) (lf 1121531563521933496))) (node (node (lf 10551960982613777399830) (lf 864777994168942608) (lf 10551960982613777399830) (lf 10551960982613777399830)) (node (lf 97926090784102505085681668) (lf 7822338321638029361206) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 106994141370981130044981282) (lf 101164197281848) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 3473695) (lf 9076897090125446414440) (lf 3473695) (lf 3473695))) (node (node (lf 59926403915789) (lf 1008922871206674448) (lf 59926403915789) (lf 59926403915789)) (node (lf 59928820162635) (lf 8265096220299510841420) (lf 59928820162635) (lf 59928820162635)) (node (lf 16712016073) (lf 1044912086343942156) (lf 16712016073) (lf 16712016073)) (lf 3359055))) (node (node (node (lf 13355901063) (lf 138551552344080) (lf 13355901063) (lf 13355901063)) (node (lf 93696104703966975552176150) (lf 7379517379178834346028) (lf 93696104703966975552176150) (lf 93696104703966975552176150)) (node (lf 134704470319253) (lf 1130537656955863062) (lf 134704470319253) (lf 134704470319253)) (node (lf 9298276040563618513108) (lf 9076626829067826954262) (lf 9298276040563618513108) (lf 9298276040563618513108))) (node (node (lf 5704687637) (lf 1008916280780783688) (lf 5704687637) (lf 5704687637)) (node (lf 8389140541) (lf 9150548926545760272430) (lf 8389140541) (lf 8389140541)) (node (lf 2056403) (lf 1044912088491556876) (lf 2056403) (lf 2056403)) (node (lf 9335178535360133824700) (lf 1107976775717814310) (lf 9335178535360133824700) (lf 9335178535360133824700))) (node (node (lf 319523) (lf 900815587817930768) (lf 319523) (lf 319523)) (node (lf 98531217821735768226848834) (lf 900825483825446976) (lf 98531217821735768226848834) (lf 98531217821735768226848834)) (node (lf 7315726437) (lf 1044943974328762438) (lf 7315726437) (lf 7315726437)) (lf 3522861)) (node (node (lf 130303739076749) (lf 9150359766565317345310) (lf 130303739076749) (lf 130303739076749)) (node (lf 130306155323589) (lf 1135030259721961550) (lf 130306155323589) (lf 130306155323589)) (node (lf 13429720636300764741676) (lf 7231862345302922264590) (lf 13429720636300764741676) (lf 13429720636300764741676)) (lf 3408215)))) (node (node (node (node (lf 1138821) (lf 3309923) (lf 1138821) (lf 1138821)) (node (lf 12953444525) (lf 9150404802561591132190) (lf 12953444525) (lf 12953444525)) (node (lf 100949364644900102929432590) (lf 9127526427) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (node (lf 16040911023) (lf 9076626824669780443150) (lf 16040911023) (lf 16040911023))) (node (node (lf 9887652990688889487364) (lf 1008913530458210348) (lf 9887652990688889487364) (lf 9887652990688889487364)) (node (lf 9076653869361651826838) (lf 1116987273641574444) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 103367511432038939215052822) (lf 1130512371275055172) (lf 103367511432038939215052822) (lf 103367511432038939215052822)) (node (lf 1117028513516142774) (lf 9076545771971115532324) (lf 1117028513516142774) (lf 1117028513516142774))) (node (node (lf 118208171532435) (lf 136347495546947) (lf 118208171532435) (lf 118208171532435)) (node (lf 516151) (lf 7822338320538517733428) (lf 516151) (lf 516151)) (node (lf 1826911) (lf 1107966881321369620) (lf 1826911) (lf 1826911)) (node (lf 3293443) (lf 9076689904751377694788) (lf 3293443) (lf 3293443))) (node (node (lf 3691372583) (lf 100060793061392) (lf 3691372583) (lf 3691372583)) (node (lf 48933703852101) (lf 9298113881832055013440) (lf 48933703852101) (lf 48933703852101)) (node (lf 7449944167) (lf 6051171644292049518604) (lf 7449944167) (lf 7449944167)) (lf 3440955))) (node (node (node (lf 2483134469) (lf 3252619) (lf 2483134469) (lf 2483134469)) (node (lf 1482805) (lf 9150503881753393463326) (lf 1482805) (lf 1482805)) (node (lf 12396644407632502259728) (lf 1130534357749841932) (lf 12396644407632502259728) (lf 12396644407632502259728)) (node (lf 16577880275) (lf 7674584206371291693076) (lf 16577880275) (lf 16577880275))) (node (node (lf 25840603750411) (lf 1008906378532118582) (lf 25840603750411) (lf 25840603750411)) (node (lf 8120705081) (lf 7379517380278345973806) (lf 8120705081) (lf 8120705081)) (node (lf 6510288983) (lf 1130538759688732742) (lf 6510288983) (lf 6510288983)) (node (lf 8121131097) (lf 891802892078989348) (lf 8121131097) (lf 8121131097))) (node (node (lf 1261056277933637652) (lf 1117015860944044099) (lf 1261056277933637652) (lf 1261056277933637652)) (node (lf 581699) (lf 864791189248278582) (lf 581699) (lf 581699)) (node (lf 6510288977) (lf 1062939681140604964) (lf 6510288977) (lf 6510288977)) (node (lf 3522833) (lf 9076843028238220197958) (lf 3522833) (lf 3522833))) (node (node (lf 162734700691494) (lf 1117002666804314128) (lf 162734700691494) (lf 162734700691494)) (node (lf 936859236700815496) (lf 9150539933640156676168) (lf 936859236700815496) (lf 936859236700815496)) (node (lf 15503777959) (lf 8707601870102859120652) (lf 15503777959) (lf 15503777959)) (lf 3211591))) (node (node (node (lf 4764852231) (lf 105557613084688) (lf 4764852231) (lf 4764852231)) (node (lf 9002857885867424759972) (lf 7084333445201925619756) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 1744981) (lf 1130517865612050452) (lf 1744981) (lf 1744981)) (node (lf 136905641320629) (lf 8560027923010472411158) (lf 136905641320629) (lf 136905641320629))) (node (node (lf 1204243) (lf 1116998268757762112) (lf 1204243) (lf 1204243)) (node (lf 1548467) (lf 918829986730311726) (lf 1548467) (lf 1548467)) (node (lf 778315) (lf 1130534364192292972) (lf 778315) (lf 778315)) (node (lf 136905574121656) (lf 7305739406784581795878) (lf 136905574121656) (lf 136905574121656))) (node (node (lf 12819095703) (lf 954849988058529808) (lf 12819095703) (lf 12819095703)) (node (lf 125907840344261) (lf 954863182198456374) (lf 125907840344261) (lf 125907840344261)) (node (lf 1876163) (lf 1098979473275912248) (lf 1876163) (lf 1876163)) (lf 3211559)) (node (node (lf 11068532865973856059404) (lf 1117010363385823248) (lf 11068532865973856059404) (lf 11068532865973856059404)) (node (lf 59928551661581) (lf 9150548943038434689100) (lf 59928551661581) (lf 59928551661581)) (node (lf 16040960235) (lf 6051198666989325418510) (lf 16040960235) (lf 16040960235)) (lf 3539279))) (node (node (node (lf 109960357789828) (lf 819741998096760862) (lf 109960357789828) (lf 109960357789828)) (node (lf 135802102669491) (lf 7527136367765052981292) (lf 135802102669491) (lf 135802102669491)) (node (lf 1098999269653364932) (lf 828753594659684379) (lf 1098999269653364932) (lf 1098999269653364932)) (node (lf 9298262528114529304756) (lf 936831191771381782) (lf 9298262528114529304756) (lf 9298262528114529304756))) (node (node (lf 12147925125) (lf 1135017070347386952) (lf 12147925125) (lf 12147925125)) (node (lf 12953559221) (lf 9298276001523035996206) (lf 12953559221) (lf 12953559221)) (node (lf 6510321749) (lf 675618018558132238) (lf 6510321749) (lf 6510321749)) (node (lf 909375) (lf 8560172056890246201400) (lf 909375) (lf 909375))) (node (node (lf 1466531) (lf 1008901980485435408) (lf 1466531) (lf 1466531)) (node (lf 127008023060679) (lf 9150485886046581620800) (lf 127008023060679) (lf 127008023060679)) (node (lf 7852630117) (lf 1107994369112064070) (lf 7852630117) (lf 7852630117)) (lf 3457327)) (node (node (lf 11142112669538808283150) (lf 7527055295275178770462) (lf 11142112669538808283150) (lf 11142112669538808283150)) (node (lf 130305886822541) (lf 9298167936022699835476) (lf 130305886822541) (lf 130305886822541)) (node (lf 15906726093) (lf 8560027918612425900046) (lf 15906726093) (lf 15906726093)) (lf 3178841)))) (node (node (node (node (lf 1138823) (lf 3309929) (lf 1138823) (lf 1138823)) (node (lf 12886327468) (lf 864777995108745246) (lf 12886327468) (lf 12886327468)) (node (lf 53331750412365) (lf 138004682309742) (lf 53331750412365) (lf 53331750412365)) (node (lf 16040927441) (lf 936826793724870670) (lf 16040927441) (lf 16040927441))) (node (node (lf 13758472331) (lf 900827139535339566) (lf 13758472331) (lf 13758472331)) (node (lf 3825655861) (lf 8265105209906579554348) (lf 3825655861) (lf 3825655861)) (node (lf 135804116164759) (lf 1130531062973005892) (lf 135804116164759) (lf 135804116164759)) (node (lf 1112522164304265398) (lf 8560118002699601379364) (lf 1112522164304265398) (lf 1112522164304265398))) (node (node (lf 118209782145159) (lf 138551552344142) (lf 118209782145159) (lf 118209782145159)) (node (lf 12953575607) (lf 9298077846437966217268) (lf 12953575607) (lf 12953575607)) (node (lf 6510338079) (lf 882787999464062998) (lf 6510338079) (lf 6510338079)) (node (lf 3547567) (lf 1071964470836396100) (lf 3547567) (lf 3547567))) (node (node (lf 127005338427527) (lf 1116992771199516688) (lf 127005338427527) (lf 127005338427527)) (node (lf 12101460473106039095364) (lf 9150593972437638709312) (lf 12101460473106039095364) (lf 12101460473106039095364)) (node (lf 7449927751) (lf 8559928838321111941132) (lf 7449927751) (lf 7449927751)) (lf 3375425))) (node (node (node (lf 10000343173) (lf 3219847) (lf 10000343173) (lf 10000343173)) (node (lf 93091568025198314593222676) (lf 1116979577060179998) (lf 93091568025198314593222676) (lf 93091568025198314593222676)) (node (lf 15101206733) (lf 1130511268139532302) (lf 15101206733) (lf 15101206733)) (node (lf 68727597867123) (lf 8781388850795878055956) (lf 68727597867123) (lf 68727597867123))) (node (node (lf 96217938911371) (lf 900827140743299136) (lf 96217938911371) (lf 96217938911371)) (node (lf 136902151184567) (lf 9297978763947629002798) (lf 136902151184567) (lf 136902151184567)) (node (lf 66526426865737) (lf 1130534362313244752) (lf 66526426865737) (lf 66526426865737)) (node (lf 8121032761) (lf 936838888352776228) (lf 8121032761) (lf 8121032761))) (node (node (lf 221203) (lf 1135030259721961539) (lf 221203) (lf 221203)) (node (lf 1630403) (lf 9298023804341949300790) (lf 1630403) (lf 1630403)) (node (lf 123709958095056) (lf 936839991085629478) (lf 123709958095056) (lf 123709958095056)) (node (lf 3408153) (lf 1107999865461997648) (lf 3408153) (lf 3408153))) (node (node (lf 11745468587) (lf 1117004865827602448) (lf 11745468587) (lf 11745468587)) (node (lf 1044949476249731208) (lf 9150593976835685220424) (lf 1044949476249731208) (lf 1044949476249731208)) (node (lf 8121032777) (lf 747674509863337996) (lf 8121032777) (lf 8121032777)) (lf 3342663))) (node (node (node (lf 9597689991) (lf 116553870237712) (lf 9597689991) (lf 9597689991)) (node (lf 9002857885867424645268) (lf 9297942734051098345516) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 102762974726248130400632900) (lf 1130534358286712852) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (node (lf 139104933028053) (lf 7305658333195195957270) (lf 139104933028053) (lf 139104933028053))) (node (node (lf 12013707411) (lf 1135014321366990912) (lf 12013707411) (lf 12013707411)) (node (lf 1564843) (lf 9298077843139431333934) (lf 1564843) (lf 1564843)) (node (lf 1827037) (lf 639588122027474956) (lf 1827037) (lf 1827037)) (node (lf 2072701) (lf 7674737338654227218470) (lf 2072701) (lf 2072701))) (node (node (lf 14966841503) (lf 1134993975837704208) (lf 14966841503) (lf 14966841503)) (node (lf 125908377182341) (lf 1135007169977630774) (lf 125908377182341) (lf 125908377182341)) (node (lf 1892547) (lf 107761267048516) (lf 1892547) (lf 1892547)) (lf 3375401)) (node (node (lf 15906218155) (lf 1135043453861691408) (lf 15906218155) (lf 15906218155)) (node (lf 100344827939109294114947084) (lf 9298276018015710412876) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 16040943787) (lf 6789077437138304417806) (lf 16040943787) (lf 16040943787)) (lf 3293521))) (node (node (node (lf 1006739467) (lf 900827138461597726) (lf 1006739467) (lf 1006739467)) (node (lf 101717107859607) (lf 8265006130714777223212) (lf 101717107859607) (lf 101717107859607)) (node (lf 1761367) (lf 1130517866820010022) (lf 1761367) (lf 1761367)) (node (lf 8121147447) (lf 1071939182068957206) (lf 8121147447) (lf 8121147447))) (node (node (lf 1237015) (lf 954875276826345539) (lf 1237015) (lf 1237015)) (node (lf 1548469) (lf 8264961099116549947444) (lf 1548469) (lf 1548469)) (node (lf 8389369941) (lf 882783601417551886) (lf 8389369941) (lf 8389369941)) (node (lf 1024065) (lf 8560181064089500958776) (lf 1024065) (lf 1024065))) (node (node (lf 6778429477) (lf 864790088797028368) (lf 6778429477) (lf 6778429477)) (node (lf 1035945575462789314) (lf 7896125303430559924288) (lf 1035945575462789314) (lf 1035945575462789314)) (node (lf 15906709733) (lf 1071971069651173456) (lf 15906709733) (lf 15906709733)) (lf 3391797)) (node (node (lf 11745452199) (lf 9297942726354516951070) (lf 11745452199) (lf 11745452199)) (node (lf 8707854109071898132620) (lf 9298276023513268551766) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 15906676941) (lf 9076536752677232869390) (lf 15906676941) (lf 15906676941)) (lf 3440987)))) (node (node (node (node (lf 1204363) (lf 3244399) (lf 1204363) (lf 1204363)) (node (lf 7717953587) (lf 9298023791147809767454) (lf 7717953587) (lf 7717953587)) (node (lf 53331750412305) (lf 1130484879725854732) (lf 53331750412305) (lf 53331750412305)) (node (lf 1941737) (lf 1098956382189322254) (lf 1941737) (lf 1941737))) (node (node (lf 918828891447050372) (lf 1008913530592428078) (lf 918828891447050372) (lf 918828891447050372)) (node (lf 466999) (lf 9298167914032467279916) (lf 466999) (lf 466999)) (node (lf 1108007568553951430) (lf 1130538759554515012) (lf 1108007568553951430) (lf 1108007568553951430)) (node (lf 66528440393817) (lf 9076626836764408348708) (lf 66528440393817) (lf 66528440393817))) (node (node (lf 963870385950048390) (lf 1135023665269669972) (lf 963870385950048390) (lf 963870385950048390)) (node (lf 12819226783) (lf 1135006070466002996) (lf 12819226783) (lf 12819226783)) (node (lf 778319) (lf 1062931984559210518) (lf 778319) (lf 778319)) (node (lf 3162383) (lf 9076861041537218084932) (lf 3162383) (lf 3162383))) (node (node (lf 1035923583015338118) (lf 105558351282192) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 128107132035271) (lf 7822338331533634011208) (lf 128107132035271) (lf 128107132035271)) (node (lf 16577798375) (lf 6789077436038792790028) (lf 16577798375) (lf 16577798375)) (lf 3506497))) (node (node (node (lf 13221601413) (lf 3441021) (lf 13221601413) (lf 13221601413)) (node (lf 134702322573461) (lf 9150539910550412492830) (lf 134702322573461) (lf 134702322573461)) (node (lf 5839167571) (lf 1130531059349127182) (lf 5839167571) (lf 5839167571)) (node (lf 68727329169461) (lf 1044916484390453268) (lf 68727329169461) (lf 68727329169461))) (node (node (lf 95667109314694) (lf 105558351306816) (lf 95667109314694) (lf 95667109314694)) (node (lf 136352328261814) (lf 7822284274044454305838) (lf 136352328261814) (lf 136352328261814)) (node (lf 8120967257) (lf 138004547862616) (lf 8120967257) (lf 8120967257)) (node (lf 136905775554745) (lf 9076734923155465437220) (lf 136905775554745) (lf 136905775554745))) (node (node (lf 1548429) (lf 1135043458626453624) (lf 1548429) (lf 1548429)) (node (lf 46734412161093) (lf 7896107283534492270646) (lf 46734412161093) (lf 46734412161093)) (node (lf 827459) (lf 1098969577671262246) (lf 827459) (lf 827459)) (node (lf 3522841) (lf 1108013059601662040) (lf 3522841) (lf 3522841))) (node (node (lf 15772016811) (lf 123151745400848) (lf 15772016811) (lf 15772016811)) (node (lf 13758980235) (lf 1008918473160114252) (lf 13758980235) (lf 13758980235)) (node (lf 136904835915977) (lf 882782498684698636) (lf 136904835915977) (lf 136904835915977)) (lf 3440973))) (node (node (node (lf 10134610055) (lf 123158389325840) (lf 10134610055) (lf 10134610055)) (node (lf 65424633159703) (lf 7822230229749414133804) (lf 65424633159703) (lf 65424633159703)) (node (lf 102762974726246480931749908) (lf 1130511268676403222) (lf 102762974726246480931749908) (lf 102762974726246480931749908)) (node (lf 136905641074869) (lf 7305739397988488773654) (lf 136905641074869) (lf 136905641074869))) (node (node (lf 945853788350218387) (lf 109964249645128) (lf 945853788350218387) (lf 945853788350218387)) (node (lf 2056363) (lf 8265096203806836424750) (lf 2056363) (lf 2056363)) (node (lf 1827027) (lf 828739306377379852) (lf 1827027) (lf 1827027)) (node (lf 1139548161054703836) (lf 9076689888258703278118) (lf 1139548161054703836) (lf 1139548161054703836))) (node (node (lf 15101075615) (lf 963864884028997648) (lf 15101075615) (lf 15101075615)) (node (lf 8412670170696942895236) (lf 9150593966940080570422) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 1990851) (lf 1098986070345678916) (lf 1990851) (lf 1990851)) (lf 3391789)) (node (node (lf 15906218149) (lf 7527046288075924013086) (lf 15906218149) (lf 15906218149)) (node (lf 114912724082829) (lf 1008923970718318670) (lf 114912724082829) (lf 114912724082829)) (node (lf 68726792478797) (lf 8559964868217642598414) (lf 68726792478797) (lf 68726792478797)) (lf 3473749))) (node (node (node (lf 11476787339) (lf 954849988058832926) (lf 11476787339) (lf 11476787339)) (node (lf 135801968418967) (lf 9150485875051465343020) (lf 135801968418967) (lf 135801968418967)) (node (lf 65426915254295) (lf 1130537658029604902) (lf 65426915254295) (lf 65426915254295)) (node (lf 113038991888536552793096246) (lf 7231871364596804927524) (lf 113038991888536552793096246) (lf 113038991888536552793096246))) (node (node (lf 2080563207) (lf 1008918479804039244) (lf 2080563207) (lf 2080563207)) (node (lf 2072765) (lf 7822284277342989189172) (lf 2072765) (lf 2072765)) (node (lf 16980386013) (lf 1107963582786486286) (lf 16980386013) (lf 16980386013)) (node (lf 8389599329) (lf 8560226100085774745656) (lf 8389599329) (lf 8389599329))) (node (node (lf 125905692565637) (lf 954862082686615568) (lf 125905692565637) (lf 125905692565637)) (node (lf 1035945575395639430) (lf 954868679756595264) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 16443613413) (lf 130851011412056) (lf 16443613413) (lf 16443613413)) (lf 3522869)) (node (node (lf 11745419407) (lf 7896017198347805163550) (lf 11745419407) (lf 11745419407)) (node (lf 61028331806791) (lf 137998642511892) (lf 61028331806791) (lf 61028331806791)) (node (lf 15906480301) (lf 747675609374965774) (lf 15906480301) (lf 15906480301)) (lf 3408225))))) (node (node (node (node (node (lf 155659) (lf 3539297) (lf 155659) (lf 155659)) (node (lf 131403384971431) (lf 7527091324072197799966) (lf 131403384971431) (lf 131403384971431)) (node (lf 100949364644900102929465414) (lf 138001863737412) (lf 100949364644900102929465414) (lf 100949364644900102929465414)) (node (lf 7449731119) (lf 828740402667782158) (lf 7449731119) (lf 7449731119))) (node (node (lf 24740152582155) (lf 1134993975838007326) (lf 24740152582155) (lf 24740152582155)) (node (lf 9076653869361651925158) (lf 9298077842039919706156) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 103366625961301253300994070) (lf 1130531062167699512) (lf 103366625961301253300994070) (lf 103366625961301253300994070)) (node (lf 136905775308983) (lf 8707610890496253411364) (lf 136905775308983) (lf 136905775308983))) (node (node (lf 47832447049751) (lf 117653516173379) (lf 47832447049751) (lf 47832447049751)) (node (lf 532543) (lf 8265042163909842763828) (lf 532543) (lf 532543)) (node (lf 16980353229) (lf 1062930885047582740) (lf 16980353229) (lf 16980353229)) (node (lf 3187075) (lf 9076843020541638803512) (lf 3187075) (lf 3187075))) (node (node (lf 1026919682161262724) (lf 864791188308672528) (lf 1026919682161262724) (lf 1026919682161262724)) (node (lf 48933703852103) (lf 7896161332227578953792) (lf 48933703852103) (lf 48933703852103)) (node (lf 15369543845) (lf 1108013060809736296) (lf 15369543845) (lf 15369543845)) (lf 3522871))) (node (node (node (lf 7158066364012550996100) (lf 3228021) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 16308953267) (lf 7822338308443889827870) (lf 16308953267) (lf 16308953267)) (node (lf 12396644407632502292552) (lf 137998105247756) (lf 12396644407632502292552) (lf 12396644407632502292552)) (node (lf 16577896691) (lf 6789140490831622602772) (lf 16577896691) (lf 16577896691))) (node (node (lf 25840603766799) (lf 1008913530995081268) (lf 25840603766799) (lf 25840603766799)) (node (lf 8120639541) (lf 9150395804158429397038) (lf 8120639541) (lf 8120639541)) (node (lf 9076798001593970114710) (lf 1130533262130511942) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 66528440295481) (lf 8707745998485074772004) (lf 66528440295481) (lf 66528440295481))) (node (node (lf 5973155861) (lf 1117010363385823299) (lf 5973155861) (lf 5973155861)) (node (lf 1581245) (lf 9298276004821570879540) (lf 1581245) (lf 1581245)) (node (lf 14967038111) (lf 936838891574001700) (lf 14967038111) (lf 14967038111)) (node (lf 3440913) (lf 1062958370959065158) (lf 3440913) (lf 3440913))) (node (node (lf 7046897703) (lf 1135012667535654928) (lf 7046897703) (lf 7046897703)) (node (lf 128106595131529) (lf 1117002666804363336) (lf 128106595131529) (lf 128106595131529)) (node (lf 16040911015) (lf 7305649320498383061004) (lf 16040911015) (lf 16040911015)) (lf 3227973))) (node (node (node (lf 1105927) (lf 3506559) (lf 1105927) (lf 1105927)) (node (lf 134702591025301) (lf 9150593953745941037086) (lf 134702591025301) (lf 134702591025301)) (node (lf 16309215443) (lf 1130494775867523092) (lf 16309215443) (lf 16309215443)) (node (lf 112434676557187076642734132) (lf 7305649325995941199894) (lf 112434676557187076642734132) (lf 112434676557187076642734132))) (node (node (lf 1225023080250851340) (lf 1008911876090257472) (lf 1225023080250851340) (lf 1225023080250851340)) (node (lf 417835) (lf 900815588220796974) (lf 417835) (lf 417835)) (node (lf 761931) (lf 1130534363923857512) (lf 761931) (lf 761931)) (node (lf 136905708437688) (lf 1107975676206186532) (lf 136905708437688) (lf 136905708437688))) (node (node (lf 10551960982613777399822) (lf 900806791724777488) (lf 10551960982613777399822) (lf 10551960982613777399822)) (node (lf 97926681079912863791333380) (lf 7896125297933001785398) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 1892581) (lf 1044936277747367992) (lf 1892581) (lf 1892581)) (node (lf 3490079) (lf 9076870070726705397868) (lf 3490079) (lf 3490079))) (node (node (lf 11068316684945203691532) (lf 1117009263874179088) (lf 11068316684945203691532) (lf 11068316684945203691532)) (node (lf 59928820162629) (lf 9150539935839179931724) (lf 59928820162629) (lf 59928820162629)) (node (lf 1117020816129425608) (lf 1062926485121859596) (lf 1117020816129425608) (lf 1117020816129425608)) (lf 3408207))) (node (node (node (lf 13356032135) (lf 774706001822973982) (lf 13356032135) (lf 13356032135)) (node (lf 93696104730989123407757334) (lf 7527091331768779194412) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 134705007206597) (lf 828752495148040219) (lf 134705007206597) (lf 134705007206597)) (node (lf 9298276040563618513076) (lf 7674737329858134196246) (lf 9298276040563618513076) (lf 9298276040563618513076))) (node (node (lf 12147925139) (lf 1117002666804314179) (lf 12147925139) (lf 12147925139)) (node (lf 4094074925) (lf 9298122879135705120814) (lf 4094074925) (lf 4094074925)) (node (lf 2056395) (lf 1062926487001071628) (lf 2056395) (lf 2056395)) (node (lf 974959) (lf 9076861025044543668262) (lf 974959) (lf 974959))) (node (node (lf 1351843) (lf 95662746484752) (lf 1351843) (lf 1351843)) (node (lf 98530627489893313900199942) (lf 7822320312737077985344) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 7852597349) (lf 1062958372838277190) (lf 7852597349) (lf 7852597349)) (lf 3359023)) (node (node (lf 8707709974640019669132) (lf 9297933719155262193694) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 114912724033677) (lf 1135043453861691470) (lf 114912724033677) (lf 114912724033677)) (node (lf 13429788191944845393964) (lf 7305649321597894688782) (lf 13429788191944845393964) (lf 13429788191944845393964)) (lf 3424599)))) (node (node (node (node (lf 1204357) (lf 3178857) (lf 1204357) (lf 1204357)) (node (lf 1433773) (lf 9297978755151535980574) (lf 1433773) (lf 1433773)) (node (lf 100949364644899552838074382) (lf 16845439064) (lf 100949364644899552838074382) (lf 100949364644899552838074382)) (node (lf 131407344877742) (lf 891790797451083790) (lf 131407344877742) (lf 131407344877742))) (node (node (lf 9887797105876965343236) (lf 1135001675037114412) (lf 9887797105876965343236) (lf 9887797105876965343236)) (node (lf 9076653868811560468630) (lf 1135001672419491884) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 103367511432038389123694614) (lf 1130517868833275972) (lf 103367511432038389123694614) (lf 103367511432038389123694614)) (node (lf 1117028513516011702) (lf 7305739405685070168100) (lf 1117028513516011702) (lf 1117028513516011702))) (node (node (lf 100615985488007) (lf 136352529055822) (lf 100615985488007) (lf 100615985488007)) (node (lf 4228243487) (lf 7896125296833490157620) (lf 4228243487) (lf 4228243487)) (node (lf 6510338135) (lf 738672811387944982) (lf 6510338135) (lf 6510338135)) (node (lf 3449251) (lf 936856480538820676) (lf 3449251) (lf 3449251))) (node (node (lf 88859811120685952352403462) (lf 954863182198259728) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 57729796874309) (lf 8265105220901695832128) (lf 57729796874309) (lf 57729796874309)) (node (lf 7986815079) (lf 6789041407241773760524) (lf 7986815079) (lf 7986815079)) (lf 3473723))) (node (node (node (lf 4630618117) (lf 3309943) (lf 4630618117) (lf 4630618117)) (node (lf 93089501971846011145191444) (lf 9298077834343338311710) (lf 93089501971846011145191444) (lf 93089501971846011145191444)) (node (lf 12396644407632368042000) (lf 1130493675953225742) (lf 12396644407632368042000) (lf 12396644407632368042000)) (node (lf 16577880243) (lf 738671708655091732) (lf 16577880243) (lf 16577880243))) (node (node (lf 43433863667727) (lf 1135007172595253302) (lf 43433863667727) (lf 43433863667727)) (node (lf 991289) (lf 7527091332868290822190) (lf 991289) (lf 991289)) (node (lf 5973401673) (lf 138002668650576) (lf 5973401673) (lf 5973401673)) (node (lf 66528306077785) (lf 8560181053094384680996) (lf 66528306077785) (lf 66528306077785))) (node (node (lf 153937533927446) (lf 1117015865977405536) (lf 153937533927446) (lf 153937533927446)) (node (lf 614467) (lf 7896071254737473241142) (lf 614467) (lf 614467)) (node (lf 12986944728738600517712) (lf 1098968478159634468) (lf 12986944728738600517712) (lf 12986944728738600517712)) (node (lf 3522835) (lf 9076861042636729712710) (lf 3522835) (lf 3522835))) (node (node (lf 162734700691492) (lf 1135017065582231568) (lf 162734700691492) (lf 162734700691492)) (node (lf 8560226109437932765320) (lf 9298113886230101524552) (lf 8560226109437932765320) (lf 8560226109437932765320)) (node (lf 9076870068535266164902) (lf 8781388846397831544844) (lf 9076870068535266164902) (lf 9076870068535266164902)) (lf 3227975))) (node (node (node (lf 2617434119) (lf 109955995164688) (lf 2617434119) (lf 2617434119)) (node (lf 9002857885867424759956) (lf 783720898397323308) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 64327403610181) (lf 137998642118676) (lf 64327403610181) (lf 64327403610181)) (node (lf 139104664576213) (lf 8707601875600417259542) (lf 139104664576213) (lf 139104664576213))) (node (node (lf 1543675923) (lf 1116999922857476160) (lf 1543675923) (lf 1543675923)) (node (lf 1548459) (lf 7822338317239982850094) (lf 1548459) (lf 1548459)) (node (lf 680011) (lf 1130537662727225452) (lf 680011) (lf 680011)) (node (lf 2072827) (lf 7674674288259443916838) (lf 2072827) (lf 2072827))) (node (node (lf 14966579351) (lf 963857187447488528) (lf 14966579351) (lf 14966579351)) (node (lf 112713432342661) (lf 963870381587415094) (lf 112713432342661) (lf 112713432342661)) (node (lf 1876131) (lf 1107986672530669624) (lf 1876131) (lf 1876131)) (lf 3227943)) (node (node (lf 11068532865973856010252) (lf 1135024762163740688) (lf 11068532865973856010252) (lf 11068532865973856010252)) (node (lf 100344827939109294114947140) (lf 9298122895628379537484) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (node (lf 15906726091) (lf 666610816082149390) (lf 15906726091) (lf 15906726091)) (lf 3178833))) (node (node (node (lf 109960357789828) (lf 864780749256523806) (lf 109960357789828) (lf 109960357789828)) (node (lf 105015777091751) (lf 864785691690139692) (lf 105015777091751) (lf 105015777091751)) (node (lf 990909030104334484) (lf 1130504672680280102) (lf 990909030104334484) (lf 990909030104334484)) (node (lf 9298276040562678857908) (lf 8560226081394077073430) (lf 9298276040562678857908) (lf 9298276040562678857908))) (node (node (lf 14295408773) (lf 112155421147203) (lf 14295408773) (lf 14295408773)) (node (lf 1581245) (lf 7379517383576880857140) (lf 1581245) (lf 1581245)) (node (lf 6510321741) (lf 738668413341433870) (lf 6510321741) (lf 6510321741)) (node (lf 1720439936224313406) (lf 8707746009480191049784) (lf 1720439936224313406) (lf 1720439936224313406))) (node (node (lf 1351717) (lf 1116988373152940048) (lf 1351717) (lf 1351717)) (node (lf 118210990497927) (lf 9298059838636526469184) (lf 118210990497927) (lf 118210990497927)) (node (lf 7315693637) (lf 114358336815184) (lf 7315693637) (lf 7315693637)) (lf 3506479)) (node (node (lf 11142328850567594852390) (lf 7822203200455068467230) (lf 11142328850567594852390) (lf 11142328850567594852390)) (node (lf 8707854109071898132676) (lf 9298276022413756923988) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 15906726061) (lf 8707601871202370748430) (lf 15906726061) (lf 15906726061)) (lf 3277145)))) (node (node (node (node (lf 1204359) (lf 3391851) (lf 1204359) (lf 1204359)) (node (lf 1466419) (lf 7822284265248361283614) (lf 1466419) (lf 1466419)) (node (lf 44535523155985) (lf 138005084962932) (lf 44535523155985) (lf 44535523155985)) (node (lf 1958121) (lf 9076734911060837531662) (lf 1958121) (lf 1958121))) (node (node (lf 11610988677) (lf 95668451000366) (lf 11610988677) (lf 11610988677)) (node (lf 3825655861) (lf 9150548925446248644652) (lf 3825655861) (lf 3825655861)) (node (lf 135804653068487) (lf 1130533261996294212) (lf 135804653068487) (lf 135804653068487)) (node (lf 2039929) (lf 8707691955289546227748) (lf 2039929) (lf 2039929))) (node (node (lf 819742003734659206) (lf 963886874261880899) (lf 819742003734659206) (lf 819742003734659206)) (node (lf 12953575599) (lf 963869282075787316) (lf 12953575599) (lf 12953575599)) (node (lf 6376054863) (lf 936831194992607254) (lf 6376054863) (lf 6376054863)) (node (lf 3178765) (lf 1107993268392230980) (lf 3178765) (lf 3178765))) (node (node (lf 127005875298439) (lf 1135007169977434128) (lf 127005875298439) (lf 127005875298439)) (node (lf 114912455614661) (lf 9298167925027583557696) (lf 114912455614661) (lf 114912455614661)) (node (lf 7986798663) (lf 6051198665889813790732) (lf 7986798663) (lf 7986798663)) (lf 3408193))) (node (node (node (lf 11074084997) (lf 3375485) (lf 11074084997) (lf 11074084997)) (node (lf 101716973740197) (lf 1134993975838097438) (lf 101716973740197) (lf 101716973740197)) (node (lf 15101206729) (lf 1130512367651176462) (lf 15101206729) (lf 15101206729)) (node (lf 68727597867093) (lf 9002749779680795328532) (lf 68727597867093) (lf 68727597867093))) (node (node (lf 96217938911367) (lf 918839882200670272) (lf 96217938911367) (lf 96217938911367)) (node (lf 136902151184565) (lf 7379562416274619760686) (lf 136902151184565) (lf 136902151184565)) (node (lf 5973385289) (lf 1130537660848177232) (lf 5973385289) (lf 5973385289)) (node (lf 8120901689) (lf 8560226089090658467876) (lf 8120901689) (lf 8120901689))) (node (node (lf 1220749) (lf 1135030264486920288) (lf 1220749) (lf 1220749)) (node (lf 1663171) (lf 7527172402059630149686) (lf 1663171) (lf 1663171)) (node (lf 843877) (lf 91268592631846) (lf 843877) (lf 843877)) (node (lf 3424537) (lf 9076843033735778336848) (lf 3424537) (lf 3424537))) (node (node (lf 11611234443) (lf 1135019264605519888) (lf 11611234443) (lf 11611234443)) (node (lf 1663051) (lf 9298167929425630068808) (lf 1663051) (lf 1663051)) (node (lf 13282196222757368004680) (lf 8707610877302113878028) (lf 13282196222757368004680) (lf 13282196222757368004680)) (lf 3375433))) (node (node (node (lf 10134560903) (lf 117653516083216) (lf 10134560903) (lf 10134560903)) (node (lf 1499191) (lf 7084360466799689891884) (lf 1499191) (lf 1499191)) (node (lf 102762089264516544363790356) (lf 1130537656821645332) (lf 102762089264516544363790356) (lf 102762089264516544363790356)) (node (lf 139104933028021) (lf 747680007421476886) (lf 139104933028021) (lf 139104933028021))) (node (node (lf 14161191059) (lf 918844280247222339) (lf 14161191059) (lf 14161191059)) (node (lf 2056383) (lf 1008901980485697582) (lf 2056383) (lf 2056383)) (node (lf 1810643) (lf 675616919046504460) (lf 1810643) (lf 1810643)) (node (lf 8389566573) (lf 891803991590617126) (lf 8389566573) (lf 8389566573))) (node (node (lf 999903581552427150) (lf 864785690750451728) (lf 999903581552427150) (lf 999903581552427150)) (node (lf 8412670172896167502018) (lf 8265096208204882935862) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 1892515) (lf 1044942874817134660) (lf 1892515) (lf 1892515)) (lf 3457321)) (node (node (lf 95119232770189) (lf 6641602572536254922782) (lf 95119232770189) (lf 95119232770189)) (node (lf 100344827939107644646129676) (lf 963886874261880910) (lf 100344827939107644646129676) (lf 100344827939107644646129676)) (node (lf 15772246187) (lf 7305586271203111387150) (lf 15772246187) (lf 15772246187)) (lf 3375445))) (node (node (node (lf 9597722763) (lf 918821190502998046) (lf 9597722763) (lf 9597722763)) (node (lf 135802102669479) (lf 9150449846254446313516) (lf 135802102669479) (lf 135802102669479)) (node (lf 65426915254355) (lf 137999850078246) (lf 65426915254355) (lf 65426915254355)) (node (lf 7986896983) (lf 9076843001849941131286) (lf 7986896983) (lf 7986896983))) (node (node (lf 2080563219) (lf 963882476215304259) (lf 2080563219) (lf 2080563219)) (node (lf 16980091061) (lf 7379562419573154644020) (lf 16980091061) (lf 16980091061)) (node (lf 8389369933) (lf 936826796946096142) (lf 8389369933) (lf 8389369933)) (node (lf 991329) (lf 8781541992974418231352) (lf 991329) (lf 991329))) (node (node (lf 88255274414894044026257412) (lf 900818886352863248) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (node (lf 963880284776317062) (lf 8265060184905422045248) (lf 963880284776317062) (lf 963880284776317062)) (node (lf 16443580645) (lf 1107999866670202960) (lf 16443580645) (lf 16443580645)) (lf 3424565)) (node (node (lf 11745452175) (lf 7084360459103108497438) (lf 11745452175) (lf 11745452175)) (node (lf 8707854107422429315212) (lf 9298276029010826690656) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 15906676909) (lf 6789149494732342476814) (lf 15906676909) (lf 15906676909)) (lf 3539291)))) (node (node (node (node (lf 1335435) (lf 3285391) (lf 1335435) (lf 1335435)) (node (lf 12282405043) (lf 7822320294045380313118) (lf 12282405043) (lf 12282405043)) (node (lf 53331750395977) (lf 1130493675819008012) (lf 53331750395977) (lf 53331750395977)) (node (lf 1941713) (lf 1107963581578280974) (lf 1941713) (lf 1941713))) (node (node (lf 1171471) (lf 1135002774548742190) (lf 1171471) (lf 1171471)) (node (lf 8120639543) (lf 9298276000423524368428) (lf 8120639543) (lf 8120639543)) (node (lf 999917328870719638) (lf 1130517868967493702) (lf 999917328870719638) (lf 999917328870719638)) (node (lf 8121147497) (lf 7305793448880598712356) (lf 8121147497) (lf 8121147497))) (node (node (lf 963870386419851398) (lf 1135023662652096579) (lf 963870386419851398) (lf 963870386419851398)) (node (lf 1581121) (lf 8265096207105371308084) (lf 1581121) (lf 1581121)) (node (lf 6375989279) (lf 1071939183813967894) (lf 6375989279) (lf 6375989279)) (node (lf 3211535) (lf 936857580050448454) (lf 3211535) (lf 3211535))) (node (node (lf 1035927981061849222) (lf 954868679756480528) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 114912455614601) (lf 8265060189303468556360) (lf 114912455614601) (lf 114912455614601)) (node (lf 15638257863) (lf 8559964867118130970636) (lf 15638257863) (lf 15638257863)) (lf 3522881))) (node (node (node (lf 11074183301) (lf 3473789) (lf 11074183301) (lf 11074183301)) (node (lf 103916265447573) (lf 9298113863140357341214) (lf 103916265447573) (lf 103916265447573)) (node (lf 5839151123) (lf 1130533258372415502) (lf 5839151123) (lf 5839151123)) (node (lf 112434676557187077582389332) (lf 9076861015148939018260) (lf 112434676557187077582389332) (lf 112434676557187077582389332))) (node (node (lf 95668115988618) (lf 954868685058244672) (lf 95668115988618) (lf 95668115988618)) (node (lf 136352328261812) (lf 7896071250339426730030) (lf 136352328261812) (lf 136352328261812)) (node (lf 8120901705) (lf 138004682096728) (lf 8120901705) (lf 8120901705)) (node (lf 136905775456441) (lf 1044925280483475492) (lf 136905775456441) (lf 136905775456441))) (node (node (lf 120958896734348) (lf 774706000279355408) (lf 120958896734348) (lf 120958896734348)) (node (lf 55531042086981) (lf 8265042165009354391606) (lf 55531042086981) (lf 55531042086981)) (node (lf 843843) (lf 1107976776926019622) (lf 843843) (lf 843843)) (node (lf 3359007) (lf 1108015258624950360) (lf 3359007) (lf 3359007))) (node (node (lf 15771984011) (lf 136347495546896) (lf 15771984011) (lf 15771984011)) (node (lf 15772246155) (lf 1117004865827618892) (lf 15772246155) (lf 15772246155)) (node (lf 16712016101) (lf 891789697939456012) (lf 16712016101) (lf 16712016101)) (lf 3457357))) (node (node (node (lf 11208351879) (lf 136347495456784) (lf 11208351879) (lf 11208351879)) (node (lf 93694038668630720082395158) (lf 7896017206044386557996) (lf 93694038668630720082395158) (lf 93694038668630720082395158)) (node (lf 102762974726248130400518164) (lf 1130517865746268182) (lf 102762974726248130400518164) (lf 102762974726248130400518164)) (node (lf 139104664461525) (lf 7674674279463350894614) (lf 139104664461525) (lf 139104664461525))) (node (node (lf 1220629) (lf 954873077803057219) (lf 1220629) (lf 1220629)) (node (lf 1126004373065187498) (lf 9150539919346505515054) (lf 1126004373065187498) (lf 1126004373065187498)) (node (lf 1827019) (lf 882782501905924108) (lf 1827019) (lf 1827019)) (node (lf 1139548161054703804) (lf 8560226090190170095654) (lf 1139548161054703804) (lf 1139548161054703804))) (node (node (lf 1843393) (lf 1008900880973791248) (lf 1843393) (lf 1843393)) (node (lf 8412670172895966150788) (lf 9298167919530025418806) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 1990819) (lf 1107993269600436292) (lf 1990819) (lf 1990819)) (lf 3440941)) (node (node (lf 12684992653) (lf 7822194193255813709854) (lf 12684992653) (lf 12684992653)) (node (lf 130305886871749) (lf 1117010363385823310) (lf 130305886871749) (lf 130305886871749)) (node (lf 68726792478765) (lf 9076473702282449567758) (lf 68726792478765) (lf 68726792478765)) (lf 3490133))) (node (node (node (lf 13624270987) (lf 963857187447791646) (lf 13624270987) (lf 13624270987)) (node (lf 135802505322663) (lf 9298059827641410191404) (lf 135802505322663) (lf 135802505322663)) (node (lf 65426781003847) (lf 1130511270958104632) (lf 65426781003847) (lf 65426781003847)) (node (lf 136905775538391) (lf 7305658340891777351716) (lf 136905775538391) (lf 136905775538391))) (node (node (lf 3691241495) (lf 1117004865827602499) (lf 3691241495) (lf 3691241495)) (node (lf 1564735) (lf 7896071253637961613364) (lf 1564735) (lf 1564735)) (node (lf 1843421) (lf 675621317093015572) (lf 1843421) (lf 1843421)) (node (lf 8389599297) (lf 8781587028970692018232) (lf 8389599297) (lf 8389599297))) (node (node (lf 125906229436549) (lf 963869282075574288) (lf 125906229436549) (lf 125906229436549)) (node (lf 1646665) (lf 963875879145553984) (lf 1646665) (lf 1646665)) (node (lf 15906676933) (lf 134149546344536) (lf 15906676933) (lf 15906676933)) (lf 3359031)) (node (node (lf 16040452263) (lf 8264952079822667284510) (lf 16040452263) (lf 16040452263)) (node (lf 44535523106831) (lf 137998776729622) (lf 44535523106831) (lf 44535523106831)) (node (lf 139104127393965) (lf 8560036925811680657422) (lf 139104127393965) (lf 139104127393965)) (lf 3440993))))) (node (node (node (node (node (lf 77978150488493595035746308) (lf 3162467) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 131404458746023) (lf 819741998834958366) (lf 131404458746023) (lf 131404458746023)) (node (lf 100948774286038799349235726) (lf 138001997955142) (lf 100948774286038799349235726) (lf 100948774286038799349235726)) (node (lf 13503516619794991923246) (lf 8560117990604973473806) (lf 13503516619794991923246) (lf 13503516619794991923246))) (node (node (lf 24740152582149) (lf 900827139401121836) (lf 24740152582149) (lf 24740152582149)) (node (lf 9076653869361651925142) (lf 963864884029276204) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 103367511432038939215151126) (lf 1130537659237564472) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 135805189939383) (lf 8781397866791225835556) (lf 135805189939383) (lf 135805189939383))) (node (node (lf 84023517546408279781031942) (lf 123151745400867) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (node (lf 4228309039) (lf 9150485879449511854132) (lf 4228309039) (lf 4228309039)) (node (lf 1810637) (lf 1071938084302340116) (lf 1810637) (lf 1810637)) (node (lf 3195139) (lf 9076861034940148318264) (lf 3195139) (lf 3195139))) (node (node (lf 8412526040113556504708) (lf 900819985864507408) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 57729796874311) (lf 8265096213702441074752) (lf 57729796874311) (lf 57729796874311)) (node (lf 9003074085041038983332) (lf 1108015259832991852) (lf 9003074085041038983332) (lf 9003074085041038983332)) (lf 3359035))) (node (node (node (lf 1089541) (lf 3277173) (lf 1089541) (lf 1089541)) (node (lf 16308920467) (lf 7896125284738862252062) (lf 16308920467) (lf 16308920467)) (node (lf 101553310987325458780586000) (lf 1130531059214909452) (lf 101553310987325458780586000) (lf 101553310987325458780586000)) (node (lf 16443662547) (lf 7231862348601457147924) (lf 16443662547) (lf 16443662547))) (node (node (lf 43432789811215) (lf 1135006073083625524) (lf 43432789811215) (lf 43432789811215)) (node (lf 8120639541) (lf 9297969756748374245422) (lf 8120639541) (lf 8120639541)) (node (lf 5973401685) (lf 1130534361642156102) (lf 5973401685) (lf 5973401685)) (node (lf 66528440164409) (lf 8781532974780047196196) (lf 66528440164409) (lf 66528440164409))) (node (node (lf 153935386165268) (lf 1135024764781297750) (lf 153935386165268) (lf 153935386165268)) (node (lf 1581241) (lf 7379562420672666271798) (lf 1581241) (lf 1581241)) (node (lf 1843297) (lf 90169081004068) (lf 1843297) (lf 1843297)) (node (lf 3457297) (lf 1071965570348023878) (lf 3457297) (lf 3457297))) (node (node (lf 7046897701) (lf 109956397858832) (lf 7046897701) (lf 7046897701)) (node (lf 128107132035209) (lf 1135017065582280776) (lf 128107132035209) (lf 128107132035209)) (node (lf 16577781959) (lf 738667310608580620) (lf 16577781959) (lf 16577781959)) (lf 3293509))) (node (node (node (lf 1543626759) (lf 86865915133968) (lf 1543626759) (lf 1543626759)) (node (lf 134702322458773) (lf 9298167906335885885470) (lf 134702322458773) (lf 134702322458773)) (node (lf 14430134419) (lf 1130504671472320532) (lf 14430134419) (lf 14430134419)) (node (lf 139104933028083) (lf 7674584207470803320854) (lf 139104933028083) (lf 139104933028083))) (node (node (lf 149538950225934) (lf 1008913531800387648) (lf 149538950225934) (lf 149538950225934)) (node (lf 11584834534455200006170) (lf 7822320302841473335342) (lf 11584834534455200006170) (lf 11584834534455200006170)) (node (lf 761883) (lf 1130537662458789992) (lf 761883) (lf 761883)) (node (lf 1121531563521933496) (lf 8781695104366632828964) (lf 1121531563521933496) (lf 1121531563521933496))) (node (node (lf 86441664369572064459407374) (lf 918821190502694928) (lf 86441664369572064459407374) (lf 86441664369572064459407374)) (node (lf 97926681115941660810297348) (lf 8265060179407863906358) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 1925349) (lf 1062950676256882744) (lf 1925349) (lf 1925349)) (node (lf 3522847) (lf 9076897092324469669996) (lf 3522847) (lf 3522847))) (node (node (lf 11068532865973856059428) (lf 1135023662652096528) (lf 11068532865973856059428) (lf 11068532865973856059428)) (node (lf 44535388872717) (lf 9298113888429124780108) (lf 44535388872717) (lf 44535388872717)) (node (lf 7449976939) (lf 8707908114877520871436) (lf 7449976939) (lf 7449976939)) (lf 3440975))) (node (node (node (lf 9195012228) (lf 783715955963707422) (lf 9195012228) (lf 9195012228)) (node (lf 101717107957927) (lf 8264961094718503436332) (lf 101717107957927) (lf 101717107957927)) (node (lf 121510330671253) (lf 1130504672546062372) (lf 121510330671253) (lf 121510330671253)) (node (lf 9298276040563618382004) (lf 8560181045397803286550) (lf 9298276040563618382004) (lf 9298276040563618382004))) (node (node (lf 14295408787) (lf 1117002671837872200) (lf 14295408787) (lf 14295408787)) (node (lf 8389107765) (lf 9150593962542034059310) (lf 8389107765) (lf 8389107765)) (node (lf 1126021967398977738) (lf 1098955284020101132) (lf 1126021967398977738) (lf 1126021967398977738)) (node (lf 974943) (lf 7674728341350577111096) (lf 974943) (lf 974943))) (node (node (lf 1368227) (lf 954858784151683088) (lf 1368227) (lf 1368227)) (node (lf 98531217785703672605851654) (lf 7896107289032050409536) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 7047258181) (lf 1071965572093034566) (lf 7047258181) (lf 7047258181)) (lf 3408175)) (node (node (lf 1433647) (lf 7084333437505344225310) (lf 1433647) (lf 1433647)) (node (lf 130306960629957) (lf 8265105231896812109908) (lf 130306960629957) (lf 130306960629957)) (node (lf 13429788191944442740780) (lf 7674584203072756809742) (lf 13429788191944442740780) (lf 13429788191944442740780)) (lf 3490135)))) (node (node (node (node (lf 1335429) (lf 3211625) (lf 1335429) (lf 1335429)) (node (lf 1581231) (lf 7379562407478526738462) (lf 1581231) (lf 1581231)) (node (lf 1712209) (lf 138004279656552) (lf 1712209) (lf 1712209)) (node (lf 16040960233) (lf 8560181040999756775438) (lf 16040960233) (lf 16040960233))) (node (node (lf 9887797121270128132100) (lf 1135001672419401772) (lf 9887797121270128132100) (lf 9887797121270128132100)) (node (lf 1515577) (lf 8265096202707324796972) (lf 1515577) (lf 1515577)) (node (lf 135804116164807) (lf 107758045659163) (lf 135804116164807) (lf 135804116164807)) (node (lf 9150697582724241866934) (lf 7674674287159932289060) (lf 9150697582724241866934) (lf 9150697582724241866934))) (node (node (lf 118208171532423) (lf 138549404860494) (lf 118208171532423) (lf 118208171532423)) (node (lf 516143) (lf 8265060178308352278580) (lf 516143) (lf 516143)) (node (lf 6510338127) (lf 747680010642702358) (lf 6510338127) (lf 6510338127)) (node (lf 3482023) (lf 1044942872669519940) (lf 3482023) (lf 3482023))) (node (node (lf 100617059360903) (lf 963870381587218448) (lf 100617059360903) (lf 100617059360903)) (node (lf 57730333745221) (lf 9150548936441364922432) (lf 57730333745221) (lf 57730333745221)) (node (lf 7047274567) (lf 7231763265011608305676) (lf 7047274567) (lf 7047274567)) (lf 3522875))) (node (node (node (lf 4630683653) (lf 3449251) (lf 4630683653) (lf 4630683653)) (node (lf 93091568025198314593337380) (lf 963857187447881758) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 123709085556937) (lf 1130494775464869902) (lf 123709085556937) (lf 123709085556937)) (node (lf 9224480056519836713138) (lf 8560027921910960783380) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 81605370651179753903570950) (lf 900825489529700416) (lf 81605370651179753903570950) (lf 81605370651179753903570950)) (node (lf 106115288719541) (lf 7822239238048180518958) (lf 106115288719541) (lf 106115288719541)) (node (lf 8120901719) (lf 1130531063778312272) (lf 8120901719) (lf 8120901719)) (node (lf 66528306077753) (lf 8707755005684329529380) (lf 66528306077753) (lf 66528306077753))) (node (node (lf 153937533927444) (lf 1135030259721961507) (lf 153937533927444) (lf 153937533927444)) (node (lf 680003) (lf 8265006136212335362102) (lf 680003) (lf 680003)) (node (lf 15101321425) (lf 1107975677414391844) (lf 15101321425) (lf 15101321425)) (node (lf 3277079) (lf 1044949469739286608) (lf 3277079) (lf 3277079))) (node (node (lf 1400875) (lf 954875276826345488) (lf 1400875) (lf 1400875)) (node (lf 1044945627757707400) (lf 9150548940839411433544) (lf 1044945627757707400) (lf 1044945627757707400)) (node (lf 1908841) (lf 9002749775282748817420) (lf 1908841) (lf 1908841)) (lf 3260743))) (node (node (node (lf 4764917767) (lf 109964249595920) (lf 4764917767) (lf 4764917767)) (node (lf 9002839869819446395028) (lf 8264925065921484406828) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 48933972254741) (lf 1130531059751780372) (lf 48933972254741) (lf 48933972254741)) (node (lf 139104664576181) (lf 8781388851895389683734) (lf 139104664576181) (lf 139104664576181))) (node (node (lf 82814444134824463330082835) (lf 1135012670153392192) (lf 82814444134824463330082835) (lf 82814444134824463330082835)) (node (lf 2056381) (lf 8265060175009817395246) (lf 2056381) (lf 2056381)) (node (lf 679963) (lf 1130537662861443182) (lf 679963) (lf 679963)) (node (lf 2056435) (lf 828753596807315494) (lf 2056435) (lf 2056435))) (node (node (lf 12819095695) (lf 1008893184392282128) (lf 12819095695) (lf 12819095695)) (node (lf 125908377215173) (lf 1008906378532208694) (lf 125908377215173) (lf 125908377215173)) (node (lf 1925351) (lf 891820487486259268) (lf 1925351) (lf 1925351)) (lf 3309863)) (node (node (lf 11611234469) (lf 1117015860944044048) (lf 11611234469) (lf 11611234469)) (node (lf 100344237589254090412032012) (lf 9150593979034708475980) (lf 100344237589254090412032012) (lf 100344237589254090412032012)) (node (lf 15906726059) (lf 6051207674188580175886) (lf 15906726059) (lf 15906726059)) (lf 3211601))) (node (node (node (lf 13422895238) (lf 864777994370547742) (lf 13422895238) (lf 13422895238)) (node (lf 105015777091735) (lf 7822284272944942678060) (lf 105015777091735) (lf 105015777091735)) (node (lf 1098999269653364884) (lf 1130511269750145062) (lf 1098999269653364884) (lf 1098999269653364884)) (node (lf 2023543) (lf 9076734915458884042774) (lf 2023543) (lf 2023543))) (node (node (lf 14295670933) (lf 112163272900684) (lf 14295670933) (lf 14295670933)) (node (lf 16980123837) (lf 7527091336166825705524) (lf 16980123837) (lf 16980123837)) (node (lf 8389402717) (lf 747675612596191246) (lf 8389402717) (lf 8389402717)) (node (lf 1024121) (lf 7674737348549831868472) (lf 1024121) (lf 1024121))) (node (node (lf 3557138469) (lf 1135002771930857488) (lf 3557138469) (lf 3557138469)) (node (lf 127007083520135) (lf 918839882334961728) (lf 127007083520135) (lf 127007083520135)) (node (lf 7852564549) (lf 1044949471886901328) (lf 7852564549) (lf 7852564549)) (lf 3522863)) (node (node (lf 11142328850567594852366) (lf 8264925058224903012382) (lf 11142328850567594852366) (lf 11142328850567594852366)) (node (lf 8117504253868195217548) (lf 9150593984532266614870) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 130307900154029) (lf 8781388847497343172622) (lf 130307900154029) (lf 130307900154029)) (lf 3359067)))) (node (node (node (node (lf 1335431) (lf 3244397) (lf 1335431) (lf 1335431)) (node (lf 3691421747) (lf 7896071241543333707806) (lf 3691421747) (lf 3691421747)) (node (lf 53331750412361) (lf 138005219180662) (lf 53331750412361) (lf 53331750412361)) (node (lf 1958097) (lf 1044913185855569934) (lf 1958097) (lf 1958097))) (node (node (lf 13758472325) (lf 1008901984982138926) (lf 13758472325) (lf 13758472325)) (node (lf 4362543159) (lf 9298122878036193493036) (lf 4362543159) (lf 4362543159)) (node (lf 122609976533143) (lf 1130534361507938372) (lf 122609976533143) (lf 122609976533143)) (node (lf 8121147509) (lf 8781478931584518651940) (lf 8121147509) (lf 8121147509))) (node (node (lf 963857191810515078) (lf 1008922871206674499) (lf 963857191810515078) (lf 963857191810515078)) (node (lf 12819292335) (lf 1008905279020580916) (lf 12819292335) (lf 12819292335)) (node (lf 778327) (lf 82472499609622) (lf 778327) (lf 778327)) (node (lf 3195149) (lf 8707908145663846449220) (lf 3195149) (lf 3195149))) (node (node (lf 819750800901554310) (lf 900825483422728208) (lf 819750800901554310) (lf 819750800901554310)) (node (lf 128106595147973) (lf 9298276011418640646208) (lf 128106595147973) (lf 128106595147973)) (node (lf 6912794663) (lf 6051207673089068548108) (lf 6912794663) (lf 6912794663)) (lf 3440961))) (node (node (node (lf 13221568645) (lf 3391869) (lf 13221568645) (lf 13221568645)) (node (lf 101716973740181) (lf 7896161313535881281566) (lf 101716973740181) (lf 101716973740181)) (node (lf 123159329734856) (lf 1130517865209397262) (lf 123159329734856) (lf 123159329734856)) (node (lf 68727597867061) (lf 747678907909849108) (lf 68727597867061) (lf 68727597867061))) (node (node (lf 783713206178758790) (lf 105558351282211) (lf 783713206178758790) (lf 783713206178758790)) (node (lf 105565532897460) (lf 7527136368864564609070) (lf 105565532897460) (lf 105565532897460)) (node (lf 8120901717) (lf 1130538760359821392) (lf 8120901717) (lf 8120901717)) (node (lf 66527500640313) (lf 8781587017975575740452) (lf 66527500640313) (lf 66527500640313))) (node (node (lf 1548437) (lf 1135043456478969976) (lf 1548437) (lf 1548437)) (node (lf 1728707) (lf 900819986267308086) (lf 1728707) (lf 1728707)) (node (lf 876645) (lf 1044926382142717990) (lf 876645) (lf 876645)) (node (lf 3473689) (lf 9076861048134287851600) (lf 3473689) (lf 3473689))) (node (node (lf 15772000427) (lf 116553870327824) (lf 15772000427) (lf 15772000427)) (node (lf 5302231115) (lf 9298276015816687157320) (lf 5302231115) (lf 5302231115)) (node (lf 16712016103) (lf 7674674273965792755724) (lf 16712016103) (lf 16712016103)) (lf 3375437))) (node (node (node (lf 11208302727) (lf 123156241842192) (lf 11208302727) (lf 11208302727)) (node (lf 65424767508519) (lf 7379508371979579588652) (lf 65424767508519) (lf 65424767508519)) (node (lf 102762974726248130400632852) (lf 1130494776001740822) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 136905641205973) (lf 8560036930209727168534) (lf 136905641205973) (lf 136905641205973))) (node (node (lf 12013723795) (lf 918844288233209928) (lf 12013723795) (lf 12013723795)) (node (lf 1466539) (lf 1116988373153202222) (lf 1466539) (lf 1466539)) (node (lf 1810635) (lf 738667313829806092) (lf 1810635) (lf 1810635)) (node (lf 8389566557) (lf 8560181054193896308774) (lf 8389566557) (lf 8389566557))) (node (node (lf 1581215) (lf 900814488306286608) (lf 1581215) (lf 1581215)) (node (lf 7822338331541218279556) (lf 9298113876334496874550) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 1990891) (lf 1062957273326649412) (lf 1990891) (lf 1990891)) (lf 3506473)) (node (node (lf 130303739125901) (lf 7084324430306089467934) (lf 130303739125901) (lf 130303739125901)) (node (lf 100344827939109294114897932) (lf 1008922871206674510) (lf 100344827939109294114897932) (lf 100344827939109294114897932)) (node (lf 9224444023324234301610) (lf 7674521152677973508110) (lf 9224444023324234301610) (lf 9224444023324234301610)) (lf 3391829))) (node (node (node (lf 11476770955) (lf 89620801503262) (lf 11476770955) (lf 11476770955)) (node (lf 135802102669463) (lf 9298023798844391161900) (lf 135802102669463) (lf 135802102669463)) (node (lf 65426915254343) (lf 1130531060959739942) (lf 65426915254343) (lf 65426915254343)) (node (lf 7986798647) (lf 9076861016248450646038) (lf 7986798647) (lf 7986798647))) (node (node (lf 3691175955) (lf 1008918477656555596) (lf 3691175955) (lf 3691175955)) (node (lf 1548461) (lf 7527136372163099492404) (lf 1548461) (lf 1548461)) (node (lf 15101305045) (lf 1044913188003184654) (lf 15101305045) (lf 15101305045)) (node (lf 991297) (lf 9076689898154307928120) (lf 991297) (lf 991297))) (node (node (lf 99517413499013) (lf 918833285130780688) (lf 99517413499013) (lf 99517413499013)) (node (lf 1035937878814244998) (lf 9150503900445091135552) (lf 1035937878814244998) (lf 1035937878814244998)) (node (lf 15638241477) (lf 127552476479576) (lf 15638241477) (lf 15638241477)) (lf 3473717)) (node (node (lf 16040452267) (lf 7527082316872943042590) (lf 16040452267) (lf 16040452267)) (node (lf 8707854109071898083468) (lf 137998105640972) (lf 8707854109071898083468) (lf 8707854109071898083468)) (node (lf 16980484301) (lf 7305658328797149446158) (lf 16980484301) (lf 16980484301)) (lf 3318163)))) (node (node (node (node (lf 1597579) (lf 3482023) (lf 1597579) (lf 1597579)) (node (lf 12148170899) (lf 8265042151815214858270) (lf 12148170899) (lf 12148170899)) (node (lf 44535388905489) (lf 1130511268005314572) (lf 44535388905489) (lf 44535388905489)) (node (lf 1908945) (lf 9076861011850404134926) (lf 1908945) (lf 1908945))) (node (node (lf 25839664226315) (lf 864790095440904244) (lf 25839664226315) (lf 25839664226315)) (node (lf 4362543157) (lf 7084360467899201519662) (lf 4362543157) (lf 4362543157)) (node (lf 1108007568553951382) (lf 108857557303323) (lf 1108007568553951382) (lf 1108007568553951382)) (node (lf 8121147481) (lf 7674728330355460833316) (lf 8121147481) (lf 8121147481))) (node (node (lf 3825393685) (lf 1135023667417153620) (lf 3825393685) (lf 3825393685)) (node (lf 1441187619047702584) (lf 8265105214304626065460) (lf 1441187619047702584) (lf 1441187619047702584)) (node (lf 778271) (lf 1107967980832997398) (lf 778271) (lf 778271)) (node (lf 3244303) (lf 8560226107782356140102) (lf 3244303) (lf 3244303))) (node (node (lf 8486322024707295297670) (lf 963875879145439248) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 128106595147913) (lf 9150503904843137646664) (lf 128106595147913) (lf 128106595147913)) (node (lf 15638257831) (lf 6125057699778824273932) (lf 15638257831) (lf 15638257831)) (lf 3547567))) (node (node (node (lf 13221666949) (lf 3359103) (lf 13221666949) (lf 13221666949)) (node (lf 134702859493557) (lf 8265105202209998159902) (lf 134702859493557) (lf 134702859493557)) (node (lf 14430150867) (lf 1130534357884059662) (lf 14430150867) (lf 14430150867)) (node (lf 112434676557187077582389300) (lf 6125057705276382412822) (lf 112434676557187077582389300) (lf 112434676557187077582389300))) (node (node (lf 95668115988614) (lf 954868679756505152) (lf 95668115988614) (lf 95668115988614)) (node (lf 499763) (lf 8265006131814288850990) (lf 499763) (lf 499763)) (node (lf 103972048137830297584173128) (lf 138005084799064) (lf 103972048137830297584173128) (lf 103972048137830297584173128)) (node (lf 136905641238713) (lf 1062939679261392932) (lf 136905641238713) (lf 136905641238713))) (node (node (lf 1302559) (lf 810734797835190288) (lf 1302559) (lf 1302559)) (node (lf 46734412128261) (lf 9150485880549023481910) (lf 46734412128261) (lf 46734412128261)) (node (lf 876611) (lf 891813890416492600) (lf 876611) (lf 876611)) (node (lf 3408159) (lf 1108019656671527000) (lf 3408159) (lf 3408159))) (node (node (lf 8633859947400709554314) (lf 138546787237904) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 1053954476615417994) (lf 1135019264605536332) (lf 1053954476615417994) (lf 1053954476615417994)) (node (lf 15638241481) (lf 8560181039900245147660) (lf 15638241481) (lf 15638241481)) (lf 3490125))) (node (node (node (lf 13355835527) (lf 138549404860432) (lf 13355835527) (lf 13355835527)) (node (lf 93696104730989123407855654) (lf 8264952087519248678956) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 134704470319301) (lf 137998776336406) (lf 134704470319301) (lf 134704470319301)) (node (lf 139104664461493) (lf 828744800714293270) (lf 139104664461493) (lf 139104664461493))) (node (node (lf 3556941843) (lf 963880277192015939) (lf 3556941843) (lf 3556941843)) (node (lf 4362575925) (lf 9298113871936450363438) (lf 4362575925) (lf 4362575925)) (node (lf 2056415) (lf 936825697434468364) (lf 2056415) (lf 2056415)) (node (lf 1139548161054572732) (lf 8781587019075087368230) (lf 1139548161054572732) (lf 1139548161054572732))) (node (node (lf 15033958558) (lf 1135001672419213328) (lf 15033958558) (lf 15033958558)) (node (lf 1630279) (lf 9298276005921082507318) (lf 1630279) (lf 1630279)) (node (lf 8929278100447367282850) (lf 936857583271673926) (lf 8929278100447367282850) (lf 8929278100447367282850)) (lf 3457325)) (node (node (lf 15906349229) (lf 7895981169550786134046) (lf 15906349229) (lf 15906349229)) (node (lf 112713566560397) (lf 1135024762163740750) (lf 112713566560397) (lf 112713566560397)) (node (lf 68726792233005) (lf 6125057700878335901710) (lf 68726792233005) (lf 68726792233005)) (lf 3539285))) (node (node (node (lf 13624500363) (lf 1008893184392585246) (lf 13624500363) (lf 13624500363)) (node (lf 135802505322647) (lf 7822338316140471222316) (lf 135802505322647) (lf 135802505322647)) (node (lf 65426781003799) (lf 1130512370469748792) (lf 65426781003799) (lf 65426781003799)) (node (lf 136905775538359) (lf 7674593222366639472676) (lf 136905775538359) (lf 136905775538359))) (node (node (lf 5838725143) (lf 1117004870861127756) (lf 5838725143) (lf 5838725143)) (node (lf 4362592311) (lf 8265006135112823734324) (lf 4362592311) (lf 4362592311)) (node (lf 14832804045) (lf 828743704423890964) (lf 14832804045) (lf 14832804045)) (node (lf 8389402689) (lf 9076734934150581715000) (lf 8389402689) (lf 8389402689))) (node (node (lf 810742502000967812) (lf 1008905279020367888) (lf 810742502000967812) (lf 810742502000967812)) (node (lf 44535120453701) (lf 1008911876090347584) (lf 44535120453701) (lf 44535120453701)) (node (lf 15906676901) (lf 135249057988696) (lf 15906676901) (lf 15906676901)) (lf 3408183)) (node (node (lf 12819226767) (lf 9150395795362336374814) (lf 12819226767) (lf 12819226767)) (node (lf 61028331806735) (lf 137999716253732) (lf 61028331806735) (lf 61028331806735)) (node (lf 9298226494919463764140) (lf 8781397854696597929998) (lf 9298226494919463764140) (lf 9298226494919463764140)) (lf 3473761))))))
set_option maxRecDepth 524288 in
private def p26747 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x18c24c83789d6b13fc237406d9a4a01b4416c37d00dd208e09f8116903701bc692471b90621c6a3d4c82b10351e1e0a481168e9f002c813425b90821e1c163406d80da096c02c8d2484b701b40228eb51d520cac3d48d2500aa015c0298e471cfe379c2cb825b1d6611e41b487b10fee1d3c0b18327057609540c681e91d6d096e2cb86950d7a1afc7598ebb1d7211e480a862304b640920eec16304aa0774157818d03ce084a3f5c6250d111ea66928e8f00aa410472347a38b26100c1b3406d9a4a3ad40368377866616741cf83768c7b059c7b642798d0a0a22036cd251d6a3aa413c8695207a1af435f8eb31d763ae423b8623105a391c2328e7f00a240543d587a9106620c43d188230fd6405c03683a51d3e15bc226863d0de212fa80bc027006e128c74f482d8b2a0cac027828b0f621fdc416867b04aa096c80b5043806601a2820c1231d65400e34284a084f33aa41958d251d6a40f48208e4708ca39fc028859700de0e947598e9f00ce00340138033200638ac1b4844f0f561ec441987f70f4620b41a3853904f20c9c15d427984aa09dc13c8ebaa0833acc81fc1212069400e23984772006046a1adc33106b540f67478eb3024a40d281dc0b120731c7c3d6503789c2137424d50359c5640ce0198066a06300c403343e9866200ec1f450258f62409433d502f848a0af2816c277057540ae11e823705b940a62e385e29e97171c7a54eb78c2a3ada0eec26b04e20772813c14901710fa61f5835884fb0fa41ef84e683a7123c273407b83ea074c03d81be84f31a7c33d426f84f209f416e426984d209bc16e50258fee20b2414c8311051408e2ce83970aee1712810c469048a19a280fc27503394076312868aa03706ec16e44658b3e119280bd0171cfd406641c87fb0a59405e2cf816703394056195859508ee0da2809c1fd1f5507760ee81d105b9404612280f0a01f402c3d8500d89ba0fb2805c7f7102616d2804c1e107d6026a803c5a10d2640162ab860ca00709dc75d44a3865215bc226834682eb0ccc1cc81748943128426d84a2a00301947bf4fff887e127a7fec6250b02157a7fdc44f068d02fe19880be85171654240836885130a24168828a8ccf198c11086668e3f20ac38f4ff9801a002408a481d8012045a347c6250d761a3a1b9c33306e51cbe40e872e84a7017c1bb424f84a60b2c1274f6d80ca3db27fbcff516060ba452a4ff585c60b7c1708a60823b00c403380130135046608e801502313fce0b2803902fd19b615682a91601199e33685490ccd1d7e40f875e9fe318dc31c8b8a8ec71e7c3b14fef836207ba7f6c585030d118623084e69fd718942c086649fd309c413582dc9fcf0c5c1414fe581a2045a7f1c0d101e13f86077824c80eb01d405b469180ea026a346c68d0aa21a427efc33109ee13e41ae478f858e1e7c3c74781905e1e027eec4410c5d3f6e3d58fd99066208a7ebc075017106d60b481b500493f5600b855e9fa7165c1b3c32b06cd3f46195805106d1209e40e88269f9f087416e4fcd8b4a015c0cd4fcb9f96260c31a897a9f9718dc31c89c68fa71fdc3e94fc99f8e1f327d4c0151f511f6641787d882eb00dc1ad41618abe1b3c31584e680570584015856902e90d16194834486c70cac1b14fc790621ea27e2c05500d1189e36786269f870ca42b3838d0689189e31384e69f83198436f4fbf876e13b41e74fbd884203127ddc4ff06920fba7dcc131061203f40a1465d82620c34056814487af1974326855e87a30f4426283d6890f121c7dbc70d0e811b8628286e09f6b1b3436f86e10c4a15ec2af4005800a000c7d9c3c7011901c60b280350b06090c0c2406f80e200240374709807e0d5a383c0070e121c1a7d8c5d1077d0dee031837a9f5f1ff439ac82f0e690dee19984990b4e0dea7d6c57706a911960b382730339117e22f846509cd3eae0b3859f03353ea600d80b89f4f13f40af4fa5844a0b727d1c65b0d8d3e8610e82849f3f00fc0784f9d9f3a3be477d86a31dfd3e767ce8f2f0d4e3cd27cec6b70d4a3cca7cdc0d102353e6621f84e69f2f30fc27347498e92203a7cac58500820d627c9c7f70f4d1d26419874887370e6c7c8c59d1f093e3e06982dc83f307e40f982dc8fdb20743f64f8d80fa02e27c5c4e7059e04f21bac33306e93e1619983769eff0ccc7c2473d9efe1cf27c4c4071f0f1c3c3a14f858b560dda7c1c5a903393e0606881149eff21043fc4f7d81da039c0124f7b89fe11b27bcc5a71eef0ccc1bd4f75866616ac1bd419f82ce16ac0cf4f7389f210bc1f7471990561c623e1c8410f85205e41588168ef713e41f747138e261dea7b8c6cd0dc13dbe41987a29edb16ac0ce47e1902e20ac3d247c990821f82387c70f0f913dae3fd875b90721d6a3f3c8030fcd1c3638687e49e97150c7a587a09ed31e8c419880e9ecf0a347b2c2d704113d8e0b4816b05b93d8616682089ebf002c05c47298e1e1c9c06247118e221ca27aec2310f2a1dce41c87729eb70cd419b84e69eb3085c1184f578876121a403c21d03660bc416e40bf8b020d6a05ec0bd002602fa3cec7130f391dbe389876e8e0b1c1440385429eab07bc7a9c8430ed7207c3b5476590821d927a8c43f08dd20de41c88369e9f1e4c7a6c8410e791d164018744907f210441f4f4b9062201a7a4c3b907d9) (q (ReplayFast.packedGroup 6 0x367c060852b1cf6367c7ca8ffc800b01bc1cc805906fa01b40028deb1bc616442b390311b161e9c41c40078b463dda002c16300de0e6402c806d0092001475e8ea106521c548188da7018201cc41c802d01961e84724871b2042001a38ac3ff1eee168c760400580de01641be806d0e2a00148198059206201240b1874d1c9638bc8458da88e9b16443a64e33824236523a6c74d1047159c3d3474d8f3e4212002c0592066016481883290092058c3a683ff1d8e3ddc2d18e331b5a00bc3cf80c100e600123a6d0310092058c04685910ace208c060874c9047159c81880cb0e9b3a3c6ca408d811a36a2065c32900e620e401680cb0f411c56037839900b20df40368ea31046016483a80592062368c06080592062368c03985910092019c0068117023604fc12a80af0e361c7c406874d031a07a475386110b6a158c752408d878e00b403980c10652032c38a808ca1130ca40608073078e032c844508b805e01cc1e380cd86520334227800721131e841a14823a06641e472140cb8e36001c05780cb1045421e0918e4aa10b20e46ca508389ee11b2840c4f907d93a1e1ff8f770b463a1a83fc3c1078a026c0f08ebea0fb04fc0574ec787fe3ddc2d18ec6a0eb0ffc7bb85a31d4d3ec6039802d1f613ae60588eb90685389683a8e2502423a4283dce451c86365c1fe804b00e60f1c38ec71d016141e671381211d4141de07480da907300b441c456f8ade0d1a83ac11f024638b2839c2c9051941c601b906f8aee0d62836c56b0daa1912835c5910b2e3ab2834c59b0d7a1712831c03720c5417e10f80daa07f136c299503d8b361ae43f550358446036a7d8cfb11071402e02b880a9ffb00b441c84271fdb1f443d24fdd9b2e11e46d34eb187fe0ff47584fd388d202fa7e1c05906e93f061dd80809ecf0c5c7b34fbf80960ff46cf8e7b1f2a01cc057871d8e3a1c7c7b787ad0a6b0d1429a8366800b1e843d280070e3200127d8c0070f413eb675c80ae9f2b367c1e38e7a9f07163c1b347d38fa6204a420c5a306f120e61e38fc290671b2c31286c890633aac0928e28905f00a422783c7068520ae2be8358903f34946f9481587fa0fec6f7480b83fa16940cd48098b424102401c6d109cd200602980668fef0cc47fe428b86560a2a3fac6cd1f811fce2098fbe828304c40a04145826205121a0c32906810d0e1948342828f04c40a341438262050a0c6c16303190da6195836886cb0cac1b2479f871e417a067c79f019d1e163cf87848e8f1e7c3a3473b8f3e1cea395c79f0e551fc640188008fbb200c3ee47bf90061efa39cc8030e711c2e3fb870a8f631fdc3d847bd903e1ef23aac81f0ea91c9e40f87268eeb20bc3ba45c9907217223c4c8390f111c0e41c87028f7320e43dc478b90821e2a3bec8410ef91f4641587d08e2f20cc38b40079062001a2e4c8150b91150e40585428fdf20242a144d18fea13423c6c7f309a11e2e3f784d08f131fc426842c78f160b1a396c78d058d1c0e3c482c6819f1cb406740078e06001a385c70b000d3aee2cb805107fa0d9a75bc5a306e51e8e02587a29d67015481842538666094a754c1651fd93a7e3678fdc9cff01447e94e2b866a3ec2370c6cd0dc1197628e865c8e130cc43844de786623eb2317c6cf0c5d06fe0b481be8337059c0cd419982ce06621dfc335077d061e0b28186830b05940c2418182ca06020c1c1650305065e0b3819686af0cc41ab435d86620d722ebc6d10bad1b7e36686de8dbb1b3436e46db8d9a1b6a1bcc33306f108a60b5822888930cdc224417f82ca05fa371c6cd0dc50d66198835886ab0cc41aa4d2580c23e0a40dc5a71d6d1196030846480f705a403d419f80ca067a3c8c3311f291d3e02580511bbd01b60368ea90f223494715805500961d3a24cc43f093501b624c8d251c560154036827320791d3e6f3874f00cd01b67158e7f1a4a206c1cc8e9f1d660df402a806d20693ae638d87a080db01b42b385911d1f417c3d3d00b0f4d126624c8eb28c0f14dc30344999c5601b435b86a30d5a3a3c75d8eb90932169c13b868ea023112c8084e4780ae059c0fd819a9c573acc6928e2b00ae40fc7234e2b9c8e39fc75981211c5601343c88d250066419e02c80669edb0e3c7b650658b4e3e12831c05900d1418603980b0a0bf00bc7b64f7f8b463e12403c0591efd1e46403879100d9417609f815e900f349403685af100e391c02a806f20b7019c01b83a89f9b09fc0a58114900f01b47548eb30712163c1958d250b5e11e4090812306d238ac74787b100661fdc037806710260ea400a85b50aca3ae4234901087d315f41f4420780aa019a102c317100d067602b81671f9a1694102820703394166019905780ae019a3c8c6b11d651d463c88750a0ab0c6c0af505387760fca828c319057506760ce826784ce0b72827c03700cd41360298068a097014c824c067208f002c05d504580aa046c0068066a08318943494f8382ce0a047c14f5f9ebe019a810c0f5015d407e0b3901e8faf20e43eb4ffb8d7640827b6c3290ace3fea233c32b1ed911862338460868f0ca41a3407b8b9e01ea813c2f505b909ce0b382729edb11e41b447e5890613443f2882f0fe509ce1398f6ca04b017c7bb5019a0321f5a810c6250b02408280fc5a9203d405e0328f7483a712540e94eb78666) (ReplayFast.packedGroup 6 0x11c83041bb8376157a35acf751d610776002805700de077482d44a98cb619641ae442b80961e8c1b284791c9d109e234835c86d3015c40590311b59077600280571ee9032e03b81be811b3aac1cf8ebc8093208c41c400580de00140248ddf011a37943a780cb1bd103367d3813c819701bc0468de50b2e0df403686b51bc2032c1d28de31b3e373c23c83690f563dbc0908dcb006604d40338d8b002a37c2065c6b11bd502361cf80591bd237ac3518f791be50126037837d00da02341cf83a5009220ba057c4791c7d0126037808d074a0e7c002837d00da01247558ea11d761eac38b8b4d1b4e00c4818801320fe02bc09a8e2c815f3dbc710404980de0e941be806d015e0ff475d87ad0fa2032c06080cd0092186c25d8425078a04d46d540498b2e3aec3d98751018201243d687d107fa186c2958425078a38c40908e4c8093012402a8eb3040e003408d8255031a07a475740cd9b463acc72181350242389a065c0af00da0ff4037837d1d761eb43e8806f06fa01b4065842a815f01bc1cf806d03ba02bc06641dd81823a146d240cd895e26e2065c4a913710236002806f011a032c7408e8306be1a5435186ad084e0ea47458e89064e3fec8168e23024238fa065c06f01963af41be806d1d761ecc3a8859700960d7c34a80cd064e0aec15e8255031a079c0f4821303ba0ea2216c1e10c4107761788331006e019c6348ec1002e1844354869d1d863b14312858103ba16840f285d30abd03360d28e90819701bc03683fd06be0ea401b82070d6210b2046c06d00de0df40468e831cfa3a0402c83991d0e1d32046c06d00de001404680cb1d7a033475580590e2903367128e491d5601648188da701821f4a065ceb3019603046d3408d8092058c037837d00da1ac4756805907323b1c81880671d4636a40468027006601cc1e38e4b019a38ba213ce83084e3a02719cfed0851032e7408e2500aa01240b18ebd1b4e3aac38a80ca9c4b3aac1cc8ea0884f1adc73c400580de0df40368005073e0e942138ddf1bd237946f1874f0b2e367c6e7847906d21eac7b781211b9600cc0338015024637846f881351b1537c601683c709460d0c8088df09b3f3acc1038d8b004e00cc1e38dcb089e0d0c3d08fc71cfe185440a442780de00141d2839f06fa01b4213882f9cfa3a0473d83fd009620bc71f847906ca1eac38b8b4d1b3e048409a8e22905f015475982071b3e003401380c1022e04fc7df442780de00141be806d084e3aec3d58f6f0e2e3a4c4178b4d1b4e00c4818801320fe04d47168e21805e186c1a2856d1d7d2d360608b4c905f01b4037837d1d263aec3d787ed0f561c5c7b785971f2a38cc060882f0066019c00a81351b2e3f740918da10a5612fc225844d01e209146d7482f80da01bc1be8ebb0f563dbc38b87af0fda3a4c1fe85971f2a38cc060882f1c4211e40908e250a5612fc2268e350d7e2f72719c06d07fa2d3471981351d4b3f744dc4e3380de0df4036882f1d4a3886710802f089e0d0c1e083c5023a0784726482f9c6620ba7cac7b30ea21eac38b804900aa3acc103800d023609540c681e91f2a03047574f95969a3abe30a8dac905f365c4178e209d2701bc1be806d1d761eb438f8049074a3a4c0608da31d66390c09a90789d2701bc1d28ea100da0ff47498ea51c853a4e02a8eb3040e368c006807320fa045a213c06f000a0e7c75584271d0b3acc72281211ff937b62918532884f01bc002839f074a3a741948eab0092058c1be806d1b4a0304039802d078e37b40578e4500da26e429584270f9e03e43834ded805a01240b18055040e00cc714844f211202be30a8eb0800b02bc6f480af000a01bc0368ded07512d36039802d1f651f4e02487d301ea2d326f6c37d006e3a0475e8eab20d601241fe8ebb0f5a3f1c033871f101a004c7538ebf2012369c0608073016207a43088ec0969b0ca402481631f611f4e0398fad107102be002806f06fa01b41d48037015e377c6f58de520d61d3c1038dcf08f20da47e3880d034a3a9c6f08ded00ce00543e98de508f20da43d787ed00da04846e58bdd0a5612fc5ed844b1f3e05641588a2f01fa2d323e9c611102902be0378005075200dc1be806d015e3a0c73e83fd0096163c1b38fc7101a3a9c74282071c7e1f4c0608d9f03c20fac08e47d39d4a39f2057c06f000a0ea401b806d20d63a4c0578ead07fa019c02a842d9c9611e44dc80c11b52048409a8e2e815f00dc037806d00ce004c00a8055015e0ff47588e45085a03040909020885b0df409090210a5618447578ea7079210b238dc4fb0db502be1be806d015e03047ca871b0242408475d84790f5e3f1c3f6880d097e112c75387d31f3e04d41228e951b5d40866d28ffd826a38a238dce450e363aec2b1900e9f2b14ac03647d39c6240246ca40af86fa01b40578ebb0f5a1f44295842a8e37365c8048e4c815f0df40368e450a56048471480af026a3692057c06d00e626e402480ff015e1c6c3e6842a885b1f4c2164e958aca16d2749c00500de0ea401b8e951d26019c02a90869d2b00140368e9507fa06947464e9580de00141d4803700ce0154009906b06fa01b40d28e8d1c823aec23c8fc7101a26e40608da120123a54753c5630b693a9623c89b8800b01bc1be806d00b20e640028ddf1d063a1c740874da062))) (q (q (ReplayFast.packedGroup 6 0x9273dc4310bee141421f83491c8a11ac7a483d69c6310fc2364247848e38c273cc4ed1b5939de2f885e90abd393e327865f0abd39362a885450cd1392609e8561033939162dc836b0751390e2c0856106b6390604b813c839b138426e849e8393073416081c89c7f140c3298e3d85f61b7a71ac43b094e115a6e4c5091b9138ce1708e2e9c63160c0c34e2f8362072a714c60503dd389e27d8f709c4b18147aa86ec833316a40cc4e23888e036a710c2ef1ee1387e26a849e9be701740cb4df189ca0b726f7c57f03051dbe0f7876f081118ae31584489bd337a40f74deb8afe06026f4c7450ed9378e0c581ea845f0b141174dcf8302160c2bf86e28fbb085c14a84cf84621dc43bc825b0fba133c22b4dcb8bbe13d436c4dc985f63dc26d5c75b0ee636aa6d7c2c3046136b61db83d29b57072c16282309b53195436f45f5831e3f9a2f6c5f50bda157a6cac2f91b29369e10e824c9b4b13741f94da38afa0d6a6cfc4e107e5365e3c087409b2b13ec4bc4d878b4a0662634c2230886036a60ec43f09392d360c5825e9317037412749798bf23dc2421c0631f0120c67c384088e5b085c0c5872d0ed607b23e2c5a10d1111fe2d38372828f02b428e860508121f143e5870f0f121d1c421814708fe1bb2411c43f08d5207e3ec84528edf1dbc3e547e78fce211240ac5830301201e1df84e68fdb11bc23587d3807e20aa3e6c03d02fd1ece03183748f5f022405281451f7a1ea639387428ea319a4331821d204d1d3e06982288adf11442b740038006361a397c0390305181e2c286068c5318a4114471f8fc6120a38ec58500820d7238bc1bf05b91c56068824101e10dde01e824706ed1ad612181848c0f01041ad45719ed20d122b0c03f1fa512fe12081848947018c7c844678772175a232c21d050d10ae2d5819a839f073c16e43f18fb21e321bbc58303090d8e02b81dc868f087418b828683cf15e40c14107889e0d1a058c035040d022e0188800805300d403440278b0a0612001c82d01163b948058f4500ae009c70f81071e5a012c3d184030f561eb47b7871f06c6372403980031e6e030405881e71f563d0441c874f1e35000e79e808b1dca015c1bb8f1b000638f41b18dc90052009c70f900b1e8a041c79687a30f563dbc7b6861f1e810dde01b83a300d50d8e0458ee500ae40c21a1c5850305041e0458ee500ae0d8c083839d00dd041e0458ee520163d140018e3d004e387c79b83ff0182201c1cc839f1e363cf47a0879f078e38ca045cf3d105a000c71e80271c3e022c7a0810700aa0fc478d802f089e01bc1d3839f1e6e3cb475d87ab1ede0d1c1a185610ae20f1c7648dc9006a0da60ec8182820f041c73b432380b20dda083c0031c7a048479e408b9e7a000c71e81a31d9200d410381211ced011e01a817e80073cf40198003040e39da001c03320ae3b940018f2d00b201a41cf83231e81000e01990571dca165c1b4806f06fa02343d987510f5e1fb419380f306be128423c80271c3e011c001808b031a07a47a284350c2a3cdc7a083fd03461ac45ee8ec900e21b02045c52700de0df412a82bb056e1a5412284bf1e8e03f42268f1b026a05641d18dc908562532001c03320ae3b942cb836900de0df404687b110261ecc3a887af0e5e1eac38b832708f2009c70f815f027e04d46e4800304aa0aec15b86950b8609147a08e951e8d000e0398047020e063400181e703d2084c7a281c10c2e022c215c0c11e6d0da60918f06804f014c1b4805300ce10ac772806f06fa014c0058027006a00cc7648e3d0ae2068c7a0839f074e3cf47968f37089e0d1c3d08fc71cfe0fec05d82031e8910ae02981fb20910fde02981dc87e300dc1d2806a86d3413c78d4365803603c21b1d0311b910c8e0d18ec903bb00d4033419d87e2135c1fb400586320a1a000c00500ae00040ce8f751bc90676000800500ae01bc1be806d00ce009c01b80310066378c6c58dcb078e202c6f788150b2637a422783430f423f1c1b1808d08ee207c6e7408d809e119a000c00500ae01bc1be806d03ba0e7c2cf83a50336079c8188001018240cc0338da51b46369c1b48d95004e0ff42c987a3089e1eac3d68f6f0f52181c1a34001800a077402b90310b3e066c0f3806f074a0e7c1be806d011a0ff4025846508561ad40008da700e60f1c016871c8003015c2cf819b03ce40c41fe86b500961c547ee8d97183a0d943d587ad1ede1c7c0588121000236542518daf0246368435f8245033a0c8c15e471580960ff4039802d016241ec38f84790f5a0d9235ac04b10461c5481c836488571194046804b00da0ff400281dd00ae40c42cf819b03ce01bc1be86b507fa012c21587ad0e3e02c40398ea488cb00140ee8057202600140ee80570b3e3494232808d009601b41fe90310336079c037837d20b21f3435acec10d6a369a3e6c3fd137211dc3e98e9a8d6b1e8c039903a811b00140ee805700de01b404690130d6902361d2839f1d3a16bc046837d00ae40c46d2802d00da167c0cd81e71062391402387cd089e4164714483180ae11947469033106120be23c8e4090473a8423c8e4283af075c3e7c5cf01951f3603983c71d7114d601683c708521f3c3e68f6f1f8e14d23e9c29b05520a8c4c5899b12f20c9410e82488e9f00dc82b474d844a3a7a38ace431b46) (ReplayFast.packedGroup 6 0x43f622484e6a1cb1c443b6405d80ba057a7a9c6ef1725066e302851b21c23d4c376405d8e922afc46188c705e2440487e821d219605dc87282870b52066c02e8b7f0c1a33e630280a919f1439610e810d0212440a0bbc2f120ae05dc87250fd957e2cbc6c39075053643f46a451018e92230c46390cd05e2440410e828521961bbc5c981791ff9440e1789103036a009416e809109ca0524040510385e205dc0758248a2031d2455f8b2f21ee412c597829b031643046fa50fd8c0a2dfa87bc18b053634c2866c74904222e52399c7d70e651d2618e87488e631df43984749841a43dc3798ae905e20aa43a4821d1d5e0ac45f590cd0e621d4c87e818902be43fe18c828301e6044409684a717e143f6158821d035606a42d7816d0492037409784a70d921a145f850cd85e20ac410e8179060224d44988f4d211a291c18c90fd0312433414250fd860243fa7abc4a71ead1d2657483010552435c5ae9101063e0b0415f87488ed31d0c052876b03d51d260f68753035206ac3908695038208ac87e87690f02097c33b8be3005715a405490ef018616d43a4802a83db1d943be81ed0dca097a880d0d715d20c043c990ff8eca43f65f190e18c0a438287dc68502220a1a87cc0fd04c143de37990dea1eb12f425a8be8a0d7140c83550f38a3e3ee2878c43f1f0140860c59020832f06640cf819700c21282877c0a921db106406350e1815207c2102c21d02f2081436790e0a1d7040c33c8262a1d307ac162825ca1cf029c28e8f6ca1cb00cc124414195d2291c0a08b5c81a3087c0688248a1af435c5ae50e393c2423452745e785ea1b822f2c5f91e8d14de2f385370bc9438610e8205062e1b4480950df8dee2fd286ec6551c79436e0418089027a141c5e840c58112027406250d98bf237227dacf5b1f692d5656d818b16a940e616981e48dc317dc3704fd3953640e47e98f94a0732ba454d8be3036240e286bc18b15d143560b590a6a1a703cc14350d189a63692855d0ab02a9433e20780c6a19b3ff4865c6d1036e0b720bcc2f102f21964125508d8a3e4232850c099214143260c58df48e531ca43a150c78e221d82862d0c506c2133424650c588320d8420350c3861a0512860c0a916fd42ce05a90b29c8303ac720504f814a0c3482750bf886217ec310407580ea002434847e1869238c2062c4150189178e3f085e2a17b03940758024a1770d240ce4fe185e63f8282dc4f50bbe416a85cc34b20f142de16b82cd037542d616b82cd049542ce0598024a163088431750af84960934856c03d030542ae04e80c6a15341e484d835ca14f087c01250a58cb21b0a6f4c65d061a37a2851c7b90e454286283813ca13f020c09e509d83c6094284dd079001200dc7bb83b08f371c443cd509987720eec0df42359ec608d416e50978372082284ac03b076506ee7b181bb05b9161e0538f6c846b08e411a82210b0e157a849c03903cd424639380c6a11f088416e508d814a0512845c2dd1ec606dc2af508997c210545e75087a10e2b5405389eea10f02940548a30a10b081c146507f87620ea401b82068f4720347e387a29e9f3d3c18f41cf85e208d40e7507d80760d7283dc01b023541e61d983a900b23dda83ac057032d41c6053851d0289409e27f9026a0d703bc09e506181521054063505b811236b620a8dac9fdb177c7f65059836e119a827c5190289050605280fd028141263c9831e9bdf093412580eb1bdd40ee0db85d69eab1d1c7aa436980720da281cc0a903dd40b608285190285409e17880ef013204f2810c1a902da092c10a825f0cde1b1a2c3c34b0b0d404e2af8ffd03220a12808c735025940262e782dc9ffb19fc341855e9ff70a6418f4fed8112072a7eec2a91f293f563df87609fa71d943c94005843a00127dfc4151f7b02240644fb38c12182c2af4e498a0e39223d7c30d0f5d14d61bf85349d5f196c7574f878b023e1a7c0c5031f0139e62c58ea68f0f104c73c413380b61e1a083c02f020d033e09980ce9e8f0bd47a3456f805e15ba6e5c2e91b953ec62bc81848517013c1454f4584763d12213c581084d0d0e02083429c4f0bbc7134e3d8a1238f27d6c3a520e13aa60208ea8845f08bc0e240ed81da04f2757c21d01de3aba7d5c67f0d063a227cdc4f9086614ca7cac2e1063d3e1e1aa8e438a0e390a247c5a7091e0de27c0c0ef0cb611ba7bac4d90279309661284e6890f121c0a14f6d828a1ea40634f698a3203fc0a14f55876e13c42684f478caa1b722fec4771bb10f9e2fe86e08587149c0af426587ba0f9c273426384ca0b0c1314f4581a618a2213c03f084d3d0602a8f9a941703fc0818a0a9e7b0c3c0f74f3780123e12796c0191fa93a861ca8ea087c70e541f1879083c700e40f14f1b807a3b22783c0411d91078e2bf81e303053b9601a8ec983b637ba35ac5830d693b1e10180bc9d8b147c0a24ec39d82268437b89ce9d831be475fc6f5134510ae032842a9d771bcc4df4eb9874601ba74ec57d006e0e8c74e4eb1979e1bdc5ba4eaf85620932123c03d048d3a962ab85fe9d470cc419983ae9d4315f474ec3e306b13a5632986de9d27153c2ff47f58a020bd43fa4e8b81de0ada744c5eb0be6157a743c57d0af611aa742c5250d0a044424f4e8385f6142471e8f710c8e39da2e8c6d10ba2139a73fc10b021e)) (q (ReplayFast.packedGroup 6 0x1cfc3a187410e4e1dac3c081ef0c0220d410e824b215e15e486948358eb602940d8813105e600ac0a082e91fda1c0c72c8215049609341a18135219e0672143c23b03e22ba428f82f302ae00ac41a82870e7e1d0c3a0875b0e4e1d5439a883b043a092c126816d068604d441e8acf033a103c84380c6907b02242ef81c890772ac40e780fd0536049c06e824f0d9605b42d781ac850f0c4428f90f302863da455880f315c208741438685039d20d61688313049a2ac406e80fd1f720a6c3b4c7410e6a049a3abc8450dd907c6015823b149e0bcc0ab89e1061a029487187430e821dac3c081f1061a225c533821d04963c6c12641f182ae08ec0158a4f13c20c3487187410f021d0c3b5851f014a0bcc41d8083112e3db4533840f043a092c85783430af206743108a810c020f241e381f11dda069478b423b8eae176411d81571c8606c43b48a4705d220f441a87651ba228c241ec6310db213cc3778a390cb629123b4c2f302ae18c411d87570bb2390c3b4808320d6022405281b1061e15ec41e821d062642343a187410ed61c340f58189050a37cc337862501e6198c342868316aa141c2f5813d1e5a3f925aacbc31792147c7ab483d814a06c4187908d02821cfc3a182e9106e1dac36c81eb09e62d523b4c0a503620c3c3b482e903961d643af8f4d107a051426086d89c8708ec1798157061e1d5c2ec802b0c622a6c4f080a521c6147c39f87430e8220dc3b5870d1c86020c8358a8f09e61b6416086ef153207ac0f781890dca42640c58a66a133087418982851be61a140798f571525392625a833b08a613341e64e438476055c015883a9a4310c4721489ba1320b723abc2f30eae020c11d8157061e226c0d880891a42291c51490871462146c6e88e250eda19bc3778711148a392479ec5c30d9134863ab889b011208ec0d882f3061e020c83580a51e7a439410e8313211a1d0c393876b03d607bc0c48601050a189433190cf1a41439605281b1061e42343a187410ed61e0444b8dd1169d3cf605282f3061e3cf410e8313211a1d0c393876b03d607bc0c48601050a1ae4869d0cf0c413cf6052908d0e861d04393876b0f0207bc3008e591c92170c21886209cb3225c5a34e49a19e392244dc23b061e1d5c0158a9b1cb200ac179815721c61d043c087430ed61c9c39f8837010641ac54784f313c2029431880c7081e0c8444b8a67043a226c0f58f3d0312180414286b90c41226e2078083035e0b0416e86d909b213941e483f31501225e07e818b053643a23abc23b02ae00ac187883b03621d5c8438a31018643946e84769861e1d5c5234141948e050486b876890770c3c4f080a50f52438a3abc0a50f52423211dc63105e6055c0158ae9149e27bc17491150bb24444041808920d62b3c56d850709e604f419086d901ba08ec41a883b1e9a1cd43ec8e3515c2225c57382ad0ead225e44d88970c963a24340851f062243cc0a190d31561444657491150bb2055c0e7802b149e0ba4318865b15b613cc36c883d0e4e444288ac02b149e0bcc0ab9115010602248358acf0a0e04f411d8adb09e6293c0448acf01060ba44f7863115aa02f4843911703861b6441a8f4d22330c4483851178a0e04f41238c2d06420b7484c83f507e633b41d18e42a22b055c4f78311222727bc56a908720e21ea63d480c2a223421c061510d83120a12885ccf120ea37d2830c05b022941562928154a0230a6c0934f758b861b2a72cca9b0dde2a62714c6150d9537f637b8a989bbf1bdc5734dd1861e02a471445d38ba60b726c3c5250222055269bc5a90d1534862bd85750c41343e6988d21034e34da408c4e309b211b22b8c3cb0ae11d5e56d8ae7096e04ba3a4c3d3099a115a33bc43b090f14642434259902e20420cdc193041106567278025032a04346f9417785520ab45c9405d99e2336c0608d408057436402e802b062a41520a7d0110e8100ae02e8749221600ac0a7826d0ced053e01587492216017421582d102be05dc18c814f165e361c14d8d4919e234fc2018b7e8057442c3a4805d0336057c18c8b2f0296053c55f818b057600ac5b4806f1a1e3dd412c402b80ba0c6415d86950e922cbc0c581c10456170c3ab8b7f0152377c0158dfc8f070a3c33c810321d639643c186bb0e72094406e81268eaf062c14782f102da09040d490a10eae2dd4388906116fd066e3a4910b157e017417e910d0632053c0a58b2f0316066c5bf425982062e320cdc0a9033637d412c8dd0a21f02f4040510da216057a858c4450cfa192c858510b86420172884c6790206347a5adc43b090d0176106805c96b32d6c3388b58a19b0e0c6af4df3843a0a0a67ccf4d21e5073e3778ae680bb43343a4805d039e0c9c33b82b11ea519de6f990751b0e2afc67c8b7e839f01740e782af0e920ac45c986ef2199073e02e832705761d2402e8327157e2cbc0c581c102be073c33b8d2122122e340818d0f0292430467751098d2a08ac7ba8b690b8634dc0158b7e9eeb34d487884b5170d00ae18390e10056066a33bc05d064e073c3a48695157e2cbc0c58307038208ac03785c320962dfc05490e1033637f46ef802b8eda19dc388802a839f0bc40e781d904823dd202ec21100b9441e6768cf1034e33da39bc7270e6d441616e84e50101440e0298067001602da880cff9040d) (ReplayFast.packedGroup 6 0x38f432f87f52042057c18d864f0caa05dc3a881b905ea08746fe802b1ec614240f68a45027a03ac07281950dee24b20bbc02b018a408471e86550576291417a86e102ee3724635861d0dee2a648448bcf011236da635c0c505ea408471e8dc90056195415d8a450dc205dc08e86f70c3a42246a04a45818a0bd43709021005637242ec87f514e62e1c5ba808909e22dfc20a8dcb1b5907b609a81ec91ef004c004809a8aa7147c1888142896f0bd433085010dc508d61888ec4839f13fc1fa84e108e105f687a8ba9096e2eca0b6c2a905362cba062c17d018a05b41588bf5204231aa0b6d02102fa2e54182807b018a087411a8f53204205f45ca82f300562a6c1708935126239641548beb063e1e5c39a90ff03f205b46019033039d08ee2a985a1212e00920bed021046a031411d8f171dda0bcc03d821d05623d4c18b802b1bfa3894857817d049a039409a8f988f07305436a8c10846b40840af416d843a0c5c6fe819103e6371c2af40c5a04205b40af8b9500562a6c1708b5d05320bfc18f87970e6a1e643938793107e24d449882f300f61e0c2838b5b20362f8c3a9823517e239fc06242358a36040c33c81270dda037486d82348f0700ac54d8bd10112032420a8be282db40840b6823a846b03241ff80c283e30dac1d8416da0422914015902111ee05b47f08f170de6404403d815f06360bcc4638b7516b607c40a482070ea639fc5c68679046a2da43d984ad06c2358211ac5c3086236246ba8c17046a1e0a6c4c37b07611e0e6c483ff19f51d4e0dc80931f8107c68088b7516b601ec0af88c706360bcc0f88e230206421c3c181f502a220043a98bfd05b91e0e18d815509be1e0a843c06f16d24424256836108fe35823c1c1030b8610c411a878319d634741ff8d148f07040c033905700b21e0c84342358c2207dc304860b04691e0e31082091dca0b5c00081a30f05421e7368e6707fa376a808c08920b610546e5c7c10e56032269fc2ff063d262e2568b8c8e4b026c09e416da0422914015902111ee3c5c0af807b053605b40a480b50de600ac0f881031a221c945ad806682db408414d8fe1005623dc0af807b131603cc0b68d3e9b37020c7e94d3f9fc23c5c0af86f316ea2d6c1038cf11b36336c0608d410c2e352437284031a9a0dec69f4d9b96b6231c18d82f3026a024c7218e7f05ae088410f8b8d023619e40308d4d0412182c349416d811210540b680c893173f8401588f71e2e1bcc01581f1020634446e9806f0e4a2d6c21880671cba01641fe8e5a8e4b2dd408e80891b3505b639187250eb620dc39a883d1b9640440b6863113154086107807a8af715ec2ff501b85e6027485980c301ca427a062c02b153624d4498807b063614947118155018a2f420f8cb7f00f60c6c4638b8d0a4a055404e8e2316ea416c85181f09c470c6c2928155016a02cc5ad8753004a03947114fe18de62dfa7e9c0dd02793dee1a48f7a9f33009485981b922093d4e08685f48ea7087c16c816b07822d6c3a990b282fb03ac0be824e9e3716f43654f178de6230a776c6f3118d3966179906b01de07b2721c249039e060a720c6790dd9389610e86590c96404a6fec6d1203537ce21f84ff069211aa6efc10d021200926e3c6cf211d36e617a8da89b6b13fc7cc4b5584762d52635c6f717292d6e28382f31c812d5686f8b94948b1bcc59748fba06640c409e407b805601ec0ab821291ef1bcc539407b80f60c9c0af489781ba04a241dc7410e6a04aa3e7c31921f51dfe47b88fb00491d4e7ad850711f51c4632d8fe08283140c0a041ed839e1cbc12441cf8492160c126407b85e6073c37081ed060a01ec71e86551b92176401587111bbe37f40d88f950f261e543b2875b1ba238cc0448bba8e2319540bb41ed80f600ac55f8a7303620bcc3708b75050e2dfa0e7c07b039e2e540f6830f00562f8c30282a91fa50a1e18780a90c0a146c20a83b70edd073e03d81cf04771bcc7a941cf805601ec0f681cf03621bcc18790c116fe146c6e88e250eda19bc38890ef1e7a2da20f6cae900f61bcc55f41cf94e604e63798a9a80f70bcc0ab81cf061e04e471e864f0caa14246e487f50d9a00ac37085e903da06c4190807b1472291451484b701120ab484380c30e421c943b2873503d604b40c4818b01e637cc504407b8c36055c0f6830f0af6029411d87510f9e01ec0df813d0026091c81991068477029484687430e821c9c3b587811cb207c604480c283db0c3c2bd89e1151e2a6487184b70e861d043b5873503da0c4c3a881af1ba22a220f6ca6701fa0a7409641cf82720bcc0ab802b149e27bc18886e1159e022488941998a32129c5ad414181de3d4209cc1f10476055c09c814113de291c0d8830f05d20bcc0ab89ef005637bc10a821d1412186c0c5829b0dde07b452287530d8640840cc877f18d61c0a0a0c2f302ae08ec0f88139026200ac6f78215043a186c0e781b1061e42340a0873f05d21c0a0e7cae90d96073a09cc1f10476055c14389ef148e0c3c09c48358a36389209cc2f302ae27bc0d8802b106a0874125824d215e00f41a18135027215e441d8a29033a0fd48438a31081e0ed4302851b0edd20ee04485df1b8e36e467281a520ae36d241ac9ef1412062c14d80bd210e442a143c287014a0bcc0ab830f03e206c411d802b211a)))) (q (q (ReplayFast.packedGroup 6 0x20b636786cd06ee20443314827879630923f7c6190fde0e9c03747ef8af20f8c36886cf09b21b340b2861318261b9460b859b0abe1fbc1bb903d0d7238c433147ef8d9a30543c188eb0b8624ec3558c0c87c70df41f1882d0fde1e448bb47ef86fa20b41f187ef0c0e45da40cc4e509b20fbc0f183ec8fdf1fbc40c9093204e291240cc4e509b220641a183ef0c320fd240cc4e509b217ec30f83f28fdf1fbc4168c0e8fdf0f8c416881906fa1fbc3c84819980e0e0c60247ef87c620b41be8c07070630141a18027204e181a1f1c37d1a8a0f8a2d9c4e509b23c1c7e883f28b63187464a43e39b2e303c2d88d97181e0f8c8c18c0887c70f8c2a0917f180a05942c2914318020df4303844b004e08ac6cb8c0f2302206441385b3034a190c601824318290f8e0b2917f180a16148a18c0102c615ac2d18c1309be0ccc26c86d109ca058460b858906fa01046cb8c0f230630241f191811822205c2e387ef0c4630541bb86b518062fec0928c0ca3070e4460651818ad6168c609879107820d0c0e083e3205230428bfd17f06fa0e3c6a28c0ca2ff365c607837d1a89365e0b285791b2d450e36886cf0666450a8bec3830add433e36786cd0486433a099cfa90265365e36886cf0666365a8bdc03903b21a428bcc3cb068945de6068c050702301a644c6b30d3a32228bacc7300a23272352c6a50d46320a2b5c6d10d9e059419885850abd0d062b5844d078a0d028b9c58f0b2231c28b8c5670aca3262014c057005145be2c0915ca2db09047f947578a3e0c3c32e86050e8a1d5a6d4c2f509f636a28b5c0fd1f720a5441d4495892a11fa8b4c68502293f460ec83428b2f165c7e8516789ee40fc235516589fe11aa8b1cd790daa35f2411c4f71045458627c900d0a654066275850d203238d28afc4fd0279457627b8f50a2b717dc6c3515985de1b828abc59d06e545562dd83a8a2a702b44184eaf85e63aba396c3070e5908be172822e9b570b946d541478622051a8a8c2f3217a4354128514f8d0a126a8a6cd6d1aa60e346bb514b8b4e1a4a8a4c58106b9451e1818f68a28b01847f250c3814a430a8a1c5ab0abd41f61f5907c837b06f42eb47a38f4639e289fcd53227e35da1bcc54506f1450600d800d0135087e006821f01d2390a835c2f320d541de2219076a27f0e0c6b0513d89da13ac5b8513b89da13ac566491f89de13ac48f51398afe17fa89bc4b1133915d627684eb135d092e2ba8579049544d62bb835aa26713bc2758b8aa26312c42558b8499bf337c6b883cb1aa13a962a48ea4a25f17c42fb835ca25b0bcc86a824d0496059485e512b8a0e0fb283bc21f20ed3a4e2a28e92a2530d0c238512789de13b44da4baf897612ac25c8bae816f002c00480b6a11710845b042f185e2422a892c57d06a941f62be907ca2470b4416482509a8b01640144d298e7a050a687cd291a8a348c0d18d0e9a8b34a40d28d0e9a5334a46a281a11a1d34d66bb8d27034634d2890c4bb096212e45d5511f89de13b4516511d85e6429e7b190a705b9446e2a885450cc5445e0c58ecc93b312ec2588a3a896727644ee84b313c52d361838b4ca22b13bc27684eb178d444e2868482a22312ac25d8b8ea0f7004c83d41778c9205da6c3c5011b0d3a5e74b86e51d3544361a18deb1fe60672885c4af221303fc41d8f688e07085c38150ff82de2bfa808c3092021433e2c186649e2f433c78b8b22a19f18dc86750e99f3243a42af50fb9d52061c2bf83eca1f3006c0068724a1eb140c23650e384f6438a7afc0531ebd31ae0058c6aa1df002c00480b8a1d33cb400f80b69c0f37d46f081a31c0d43960b58021002e045c14650e381ae18b4114410586120412711c51b0152388a850c50108d503b617b90a0812b140c17b809501d934ce699806d034635ba720c30b1c81437e0528f6ca11b0c3c84650db81c6427a869c5251ffd073e40a8deb1fe63aa43e681cea19f18d458e50c1902a37ac36e50bba06600cc851c01501e1427e185851f01fa1da63b4814299b73fcc0bf803519b542661778e94a12f0b7c1708a5ea11f0b6c27350418cfa4102844c67d0d0217b2843c0e3046141063408e88a05b111c06d82d909cd05862d38160a043038c71a501ba1e619cc808c7410f024042381c1b105ca1c0a808c217052a43e2711c6051c45401617386d89fc31544802436580160d927d8c0950279085639f87430e061dac10a910d03d519a62c086689f33007400b80b680fb01f41df40bb8036005405d4261852a098278bc63917d53bb636490410d95089e367822705b9390628b8e4087cf0be41f34ec59e2e24c274ac5011d29388e1db841508111de67a687789b971bdc5904db785de1b7a6cbc59d0abd3626150831e9b0f194c36d4c6b801202ea5acc3191b0d1a2e3128e4d0d151de63c98f948e7304bc39c8778948b00e47d84751844a192474f465f886242ea327cf7b09c23eea322c6570d951906184902c8a73151433240278082009a082c1050a3209846cb8142852f15d4332429385262bcc14f8b2e85270a4c14b8afe832b003400a806682ef195c2af40eb96b219cc33c8bee818b191429c864080f70b840e3402b818a1fd46e485d91c7a195417a86e10a1200ac122813d010601ec37b8a4480f72fa48448bcf17c2032427890a31b5900ae03d80c50d9a) (q (ReplayFast.packedGroup 6 0xf8c36884e50d9e137c26c816502c200f42af8cb71896168c311856f1e9632ca025c02d193a365c65786cf0d9a05942c1837722860a2c63981a51901012640c80491846079c658804b00a232d2025cc8d07961b540254241834a30248058c7283cf1b443669138809718c464684d90d9a138c656846b089a2f1a024c819009100e62ed8704805f1ab4656402d805e206401c802d184601260588c08805b00bc40c859500720124657804b196a076c0168cb10ace163c19583e30da202347b7880f03ce1f341208c81034a1abc6398e790f8a32ca0f3c567011a3dbc4078f93079632d426c86cd09c6312c238845114fe23c45e385dd0a8618cc2da402d807200bc016808f83b2308a016c039005e32c40e08595009232bc2b383e3005a0f2c04687a50e3230241fb8c3700e6023a025c56707c61b442c181db06d232c461183cb011a1e9440b8051038240a465987c518e6069402540518b06060c01a8c08809730240388c80809300bc40c81db0af200e42ca802f07c61b4436781651962185465985930b8e01242af859b0b3e32dc639804b18460764849404b82c615b4195808d0f423f1c38286750b2d012601c802f1962185465985c70b2a15b42bc83e30022079c0e0836918460f2c2f1808c80731b1c30a859500720f141e3802f10320f8c0ed8cc318520da48bd8583187a33346128570807300bc40c81db00921654017881907c600e4025805122f60fdc5fb4051983202c45fc404b8ace163c1fe85710f5a1ec43e88813084a1bd42da40398d9a330c613803903b20da434885831876331c1fe86d5177d0126363859507c61b4402587ab0f8a01246618c3b18ee15b4046820300a21e847e3860d0b42332480a8cb880931b4436387c50b2a012c1f1883900921e847b78fc7101e14d23e2c1fd0b4a183229ac69507c61b3c29a859708e61fbc3e28c888fdf1a542ca85670b1e0f8c86787ef07ee1c5460a47ef8d5231023d5c02f0f4720640ed40498b1e012229ac69518ee1aa43598c7b219e31b2025c04b07fa030429a46c7805e206436387a303b6332a3d3c8d71202170c37788fe8f471b1c6098595078a15b4363802f10320f8c27284df09b2138c3d18cc507ee3e5c2b887ab1ede02340588c2a8f470f8c36886cf02ca15e422783fd07ee30fa363c02f1032076c017862107f60f8c36886cf0d9a05942bc87a307f60f8c36685b90b6e2e9c3778ba48b2b00bc1f186d10d9e1b340b28c8d0b2a324c2bc87a7192a183c64b83fb0d8e157c2cd86e519351e9e0178c8d0fde325c1fd87a68fdf165464985790d9e1b442cc8f2d03ba30123d3c595192615e40178c8d10320f8c36886cf02ca113c1e48369183d1e8e2af86c79226236c2e186ef1219113e5cc88ef089d16560178c8d10320f8c2c786c70b2a30cc2b887ad0f621f4440981db192a3a9c2148c1f06d2160c64c86af18fa1e8c60244298792030421441db8da21b342bf81db0bfd1e8e1f18ee500e2325464c86a91d4d1b1e0178c8d07fa30cc2cac3f7180915c602583fd1f05113e2dc855e8163076408e408d805a45e2017c7ef011a303c046802f01621a543568c15020f160c41640b1811a3014058808d0d9e1b34601810706c7160c1bb828b848620443354107811a163c0588c030ace0f8c083857f007a30545fd87a70add041e046802f09c6136423587ef06be0ebc1f186cd182a11343c18bac81631fbc017835f011a0ebc1f184e509b2069435b8c05180216c430e80b10b060ddc1b4881117f60fd45fb844f07962e6a058cc05051e0d7c1d784d909c611ac60a844d02462eac5fe8d250d8d023601787ef07c600d4046858306ee20b403881830d2a02c41458567020e311c0d28c450c3a402c0ec8c5118a6306c73c802d0ae10a2e3f7802f006a023403880b118fa069482b8c6e820f0f8c3f7802f006a02342c1882d00e202c42c786950ace3a3a058cc85040e048c630408d805e1fbc26c84e308d60234083828b01623182145c1231909041e3528c4f01620484630408d805e138c26c846b006a0f8c2c7917105163264083808d040e318a083c3e30f561ec47b78813020e31543528c87034a1adc63d861d2016333473c8cce851745c42c7802f07c61ab4145900f01190a2e1b1802f0d5a45c427184d908d600d4145820718ae069462c428b8b1e00d401783e3051602c43528e8f18850a2e1038c5a805f0f8c1458827005e16546418cc10d5e06946068c750b5218748058e47197632f43d18c388b2b1fbc65c44bf8a5a1fe41a2c7c31c4500be3f78cb9097e317c4078f6f07c6324465f858306ee3134017834509ca137c26c84e30c3a165262fc58f07c632fc2c1882d0d2a16d2612d1710b1e1ec44098714904f1fbc1af8cb90b1e32e46128c0d19220f8c26c84e3006a01c42358cbf104e313482182412145209e2b38826984b324465c856707c6136427183af00e211ac65f86a5189a209e2b78f6f101e1c5635485b48d4b00d4120819501e10a2e3f78cb905161c54606459599760da4413428b8b2a1fbc1af83e3192232e464186a50ace06942da8c75101a3f1c1458c5f184a00a46064c2581620eba38ac0351922159c2ca83e309b2138c038846b197e1a642da880f101a3dbc7e3917d0516313438a8c5e8b63187460844bf8ace158c2d8403d807a12fa522d0910ffd) (ReplayFast.packedGroup 6 0x14ca046c0b106fa0232058c0c50162076c0bd86191b91076e058861f06660cc40b0c16102c70e041c48d54820f194c0b140c5818a041c0ed892d126a0cc405881e903ce0e041c48d550c32184c6ab8d590daa1b946ad86b91ab907a6062810703b624b449a80b102f6186430991631af61ae43728d7e83cf0ccc1988d4f071e358c30c86131aca359c36a86e51ad21ae46b541db818a041c377893483b31bc449d4107816212e430f817a816302c4083417b86660cc489f416386620cdc85041619a9e0e3c6b140c582c202c4198833322ee03120b0c331066645dc08380c5866a0cdc062410786660cc46a98d6106fe35b2062c5310a5e139a058c3330662023c6a783851aa1023e1c583811abd023600c801100d101c6199801900220cc421a8067075501ae42d802b114901460189094807b09b41334039a0fa109c09e403589f636da014c029007200d4225806a806b00e401a803d190232b4014856b09be0b5416c84e300a232bc6cb859b0b3e126c1428123024a31746258f411811014601c8035007a3204656805106ee04946254051807200d40388cad005215ac013822b07c632d42b280511966023473c8f071961023601a8039005215ac013822b00e232d42b2803d1902203c7ec86430c4632dc2d481a518e500f601c8029004e161426c84e3048600f4237806a80a3168c2d285a1193a45d40288cb680e300d401c8cad005215ac013808d1902090c65a86ad0d3601c2046c6a70d6e01c665b859b195d00e604780b100e200e41bb808c816300a401380390486300c047ceb9005102360928bfa80e302342198070811b00e40148027011a196c1218c830ad60f8c0478071805201c43c8408f8d9a0d2404786a10d6633042cd8cb8811f2ecc3788bb6811b00a430380718746303201cc029068600e42c2803d09b2138c23780ed0e3900e601480390e3a10c43034039805201c41d18c03005201c41d083a30ad600e42d48c0f034a300201cc02900e20e841d18c0f0052009c03883a11f460d241ca83a30896322426f84e3093600a42b58589004e08ac36685b1182a305c6068c070ac6188c19584770c862f2c4918bf300722082038c06f011a303c014806f0f220f04038408d805201bc2b583e31b2e300c16c82d50b36167c14284df09c6126c6008c17180e303412b8477167501c6014856b0b120d0c0e083e30b62305436a85630e2a096429b406b8b661c72028c623202a3f6c3214049874a01ba01ac029004e3f4420785b320d61c72017c9b308362ef2016c6f7133100a6014840f103200b41f186d10d9e059401785791b2e322c6038035194a0f140288ca7089e0fdc02440518da21b3c2cc855f0d9a1e9a01ac02d1b2e322c2bc8029081e20641f186d10d9e1b340b281e30c1e308465383c70f4e157c2cd86e5195500be016802f180e328c01a80711842019c016808f194a015c6389173005200b464583e310723dbc0d2880f18fe3a9c0bd86a9195101261ff8c34805f00a42078819005e012402881db1821014602c808f00a201aa038c029081e2064058405180e202340478ccb00a2159c01488391ede203c1f185b50b22402c63c408f8052103c3d1408d86661b443678165192a325c2bf85a30abd01c6014840f103201c40ed8c9480e30f8c2c580290ace01442da880f1ede20e402c840f1032076c035d031185101461998029081e206436781650d2a041c02886ad0d46333466881e70b4e17b2028c3330da2139426f84d902ca32ec65f857f0d3205846604049805e00a4207881903b6330a017c04b005e0ccc01483e30da21b3c0b28c0f182630142d1855f0b06305402480511d4e203c7b783411819014660785911802019440540498d5a3032017c02907c6171c0258c0f180a158c2c583c5005e2fdc41c87a10f4a3dbc40b87d1101e1784753804917f2014460081fb08550146602832902c606943828c030c6605ec60a402f805230141f183690b0630540178c0c809700d4833404987fe10a2017c06b068100a6016802f009200a40288ca28053365c60383a70c2600a46534049809600bc01680490c2e329a024c0490c2e304a025c02f011e162c038804b0ac60f8c601808d101e16d435b8c0c811b301402585630bb20f8c7b78fd9011a2fdc0ec83691fe6160c606822b182a1adc22687830189023e038858b0096158c1f1808f101e3dbc0bd8c05182a02342b78bf717f607648b6417b8d9e1b341b1408f8096158c1f185b50d2a433c3548c1480e3012c2b1802d07c601246458ca100e231fc35b8e79101e3dbc7ec808d0f3e308462481d906ee3fcc654822b089a41b2038c04b005a0f8c038808f195201ae7b786ad101e39e2014c0350c020f8c16d84df05aa00a4826806b18e230d4104805503d22b144b18155014e27a2047c02d19160f8c26c84e300e232a42b78c4908d61a92025c02d0096187465240518092303a025c5b100930e746a2402f903200bc0ed8cb0805f0124646802d193a365c657856707c6012c65a802f00a232cc73c880f1ede0234047405180a232040168c9d1b2e09046574051805a32746cb8caf009632d40178c8d0ace0f8c0288c730c7a09cc12a827518ba32dc311858d0b6a2034414867b08f632b2028c02d193a012c65a8049191a01440bd9067181101466cb8caf0b22058c2b383290666))) (q (q (ReplayFast.packedGroup 6 0x18be112862e885710ac1444811902202a40538866902322540528876866b0c8419a47af8a261eba405c449100d1fbe18b828c8fb336a401047d18d5e029439447c59c3e14ca3ddc60d0c411ec637b86f3126d1eb637888ce8f570bcc8af41ef8dca07ba226c41b089909b6284826c8eff1cfc2a946e18c6238f2356c7931e9a41c448741058cf20412010c15d02b21eb435686e100421bcc48d40218efe14847d380210f5614ca3d6c77f0a421ab445e84f70a66056401087ab8aaa005c21a8f848043148400b8021183a45a424c479f9ef604d47dd477f82b21b843bf879f02b2008400b811702ce003c3d5884910da230407f83110aa61d0c3a087450e1e1e04386884504c222a43d6866f21ca0c5c0338f991122029467547ad90da0c4446085191092155400b801d0dda1eb405c88b91eee029c6ea83fb1bad1eb628c8435117222bc05390c484c319e413047ab82b21b84379877f914e1dfc4678883124e0b7c29ac3030a691e7e379889e8d5b1eac0078021089603c42a6855d0dc219ac00b81590f3e1ab4467863b0f591ab63d888830542155400b851f213e22b43dd86ad01e603fc4938685200619a47c247bb896a129c47489270d0a19a23d8c63b001e005c3d6c0671a111e7e370879e8f571b84071879f8f3e227a3d3c4f70a651b8671f82fb09f6003c01080f1027a003c00e8d950dc2026a3d2c42f0a651de63bc90708f4713ec7cd84330bee36923d0c6531ea11e7e37988a68f071b3417d8f628eff229c15088ce8e7b0b241414261842e0982392c9cf0ce6264238ccd151a02047c6a047159292104c4a34163805626a2047d14d011e058c6a7470589e61e2228ac51508320d8420546e389e23922363c4f301c618ec35142418262090235cc4470216127a35bc01b002a0042357c51321851a8e71a86a31ed11ab618186a79076050a352d1530cb9066607f81988d471f643a046a18b3618b42a54425870e10947e48f828d37153c158821d0aa215142bf469980be0dd22d1c5cb0b46152a33dc62708be19aa33ac19d1d5201b2334c5c30d8119961a6809707dd126629084988c87144c694852c8c6700ec83e835d0b021b8a311c5cd00f20efa008c011225917b6008915085e3004417845e3802243522eec011214d176e008911c8b8f004485e4177802205da2d9c0111bbd16c600890408b4b0044844459f802238922cbc011216506ee00881ba8b2b004485b4205802208122c9c0111f55161e00885ec8aff0044809457180223eca2b7c0111ff915b60088e7e8ad700447414567802239da2b2c0111cf5158e0088e888abf0044727455b80223df20dac01103690f5e00883d68a9700442af4025802200920f0c1e10d2114de7c2854f077d136626c8e1907fa3c9a26cc3fb07fe3832232c2b11f41114601b8356889f1b3c2cd8688874715143444337827a11b4237803b0b020f7c1ac43358d9a0b72199c2d7059a09220e4c16f03910cc683e86690dc501ae898806a83d3003440e417b8dea1be45bb407180e205ec6e083c51b7505ee1e483cb1e1901c67988dc5078e3c42035cb87094e2e3200fc7d90f750046038806b002205ec26c82fb0dc2007a0ecc5d91b9100661898018811b0abc7d04019855e1192008c1e900320764207854b00e201ac48f80110a0e0cdc21885370a16114425c852d0ffe1c9c30e833506620fd404180c8803302340f4801180e201ac22781d900e2006400883a3086d09361888f6883d301c4126408d82ae152c2818f5b0a160764038806b049a14dc218840f011a236c43983110b0d0766038824d03b201c4035808d08a10766199833103d20eb42e1807103b201aa2a5c08d0d9a01c403584510a96006400880671d45152e366807100d6152c2e1844e8a970234366807108a201aa011c1a31801007e0118011003e0bec28490dd21b23a5407887248a6f1bc443141d98dea149c26c824d03b114d67a7914689b31be437a88cc8747019c1d144518de223aa0bdc6f902f5113e37a81d8889b143c29644298f0e0fde29687bd0ffd0f8e071916a86831cf429643378a0e3d6a139c30d21bd0936199801900220cc48ac8dc90bf2055c107861d0c36019c1d6824d0a1601ac046884f110e235c43987af1125061e2fb8dc880d701ac11583410a9600446e485f91116061c1398337118d09ce035834105f6004411580230a121b8400f8dc90bf2026c09e80f11d2a24b4153885b00321dfc44580891c7a18c42ec8273060a3e546d5879485f30be44bc43a786020c7a1a0c341118e01ac14f822b126a152c00c80110ab6019c1d3892d0cca0af431b8d4a874f00640088067011a238c1d1c5c31d450e868a380ff10750e761fa861d07dd0dde3ca8f9486c706c40568de88683152c008806b045608444458187066f0064008806702de0a8c1938d2285b317e4710427381ba01ac071827312310a2e28e813108763d548a3427386620cdc87a426d85f604f2083c2eb020d099e2828db884b3029488342578a0211b2126c6cd0a123d6a083c21d055e0932038c071020d090e121840307f637e2121cedf07fa37fa120c3b7082a051a0f4c0190022019a083c08d020e057445941e78a42126a083c08d0046004400f86f30dee23ac47384fb1b2a36a408382fb01e21b8439241db8cd61b2a0bdc6f111a5031627d80b18a42) (ReplayFast.packedGroup 6 0xe4c3da878b191e327c8318c0a90db13c4194832f065a04c428f88730f161edc3ea845509fa13c41e083d1065621b443b88830f220d5c1aa9125001215147c28f251b7a070c7554883865236ec379808910c121de06e84fd09e221b409e82f70de6223a436c329065a020c1e7840f0de614cc290886c90e704c4194832f065a38f4318845310ce1f5238fc7830e3d0e4e194832b072521b649484e91109219e28f878a90cb0fc422a44e98a3220b47db914687a310d443384e9065221cc44184fb030e21dc4238875060a21e420a8d9510ca372417080890bb20f4437b87c110da1e746dc831f054221a243bc4e910e621dc441c159110921de27d8dec8e271e743898daf063d1f3e10e87ce90e71bcc433486d82b22202433c15d09d2216e0ac886e828b0cac196851d1f120512274c85b0a3e0cac19684e9081e10bc476887310a113a627484fb10b614cc290886d10ee219c47a4877830e13a2433c51f0622219a436c87709d213ec299852109ba136c42d851f0622220c83887410e1a061c47a88f310da20b484c84af11f9220e476879f1205219e7b484a710cd21b628f832f065623d445a88f301fe21b424688fd0cde003a43bc4e910b6061c428485b89d2216c21a885f89f614cc290851f06220cbc195885501fe3da443b874109e21c34429848d090a38fc34f885c90b713a427d84350a66148442d80a7120a147c18880ff1ed221dc3a084f10e1a217a42dc51f026208d439f87430e821e0c387870d09e2216c482885f920620b471f84af1215216e195832d082a101a274c43509d11f8e28c8131065e0cb425387050fc513a6441885b02620cbc196851f09d203fc42f89150e0a1cfc11a8855014e241242fc88309d203fc28f831110b604c419784f70a66241426d84dd110e213c42f885490af016481844e98a3e216c188887709ea13a429984db09ba215c0ae879f0de622d2443c79f11e9215e42d851f062221dc279815d10ad220e290816690ef04c4197832d09a21d1c0a1485b90b624a4290816706560cb4207891110c21474439c0a7080e1f2c3a3823490b703fc28c832f06560cb41888f690e861d04387870d091a1b94488885b081921b628c9147095e219e3a0870d10591f8e3f1882c90bf1d1c83847a589f21e9242dc0a710c1215e37988be909320b43f487470499207e40f878c905b0cbc19580ff0909209e2928c1c903b0a8c097445988b2130c22e47ad96aa1be45aa86f10f5919862b88154896f12dc0ac86610de200aa0ead06b01de0bcc72c81d50491198633084b702ae056475789a10df6268a330c4b70dfa12dc0ac8eaf0cc21bfc4e746618dfe00aa25bd06b01de08741798159096e1fdc37c8660902326d420989be8fef00ac4e847b1825a1cdc064466182ae0bcc10e80ef20d612dc0ac8b951d5e1eb225bc4b70cc242723d6c6f5172d1cbe10e872f04a11e0e196832f0f111ab62e1843107651a6e78b8b2117d218ec5fa428783620a1a2f6c1b120b63f5440e45c788f611dc72d416382c62c12168c2d11ec916ce72d8e6308ee397a007c00f10b5168e00785a28b63003c34d45a5801e17b22cfc00f0b8d05de00781768b2f003c2d94593801e16c22c3c00f0b4908ee007823a8aff003c2cf4571801e165a102c00f040915be00788268adb003c2c9456b801e161a2b3c00f0afd159600785708ac7003c2b7455f801e15b22aec00f0ad5156e00785668ab3003c2b24555801e158a2a6c00f0abd152e007855a87af003c3fb4363801e0f5a19ac00f0a9500960078024845f05bc11741698c0a0d8a0b3c4fd0a6505962908f76804334ac6c081a31a71007630d8dc8802f14847cd400f801e1bcc19a400f866a0084107816902ce003c00b8165003a212445c851b0a9a230c4338159017221b403380a7062233b47b68cef0832068c45785c319ed1536010820f02d21eb219ac021041a05a410788cf111a217c18287ad066a220c15486ad1f2900863c1821102d2008442b885e804320443d687b1119e219c01088910ab215542a68167001e005c2ae816502b2019c874886d014a33bc676818b034222a41588cf08f6315642aa854d02ce003c00b855d0de61ec419a889d1106008487480a500ce0aa46778cf103160ac445648118f5a3b123c1c5590aaa15340b3855d0f06084c1938321064a055c7b190e9102230bc41681a11861219e3d886ef11911e0e0b4885f0f06215e37988488f0705a442f86f102ba215a19ac159126105a617d816909f61e0c0b3800f002e05947b8861b02d7019c687416985f605a40b5833505f61b347b1815f06361f6686c82128f070c9c3c187d910ce365415d83170425219e3ec8783064e41440af47d98f061f64193815f0632437415b47ad8df21eb2431c68521e20ada42dc5010ca6361c2f885e90dbe1b0416585b71d3e152a322c5bd0c89213e27a83b709a11b7617d86dc90770034004811a8b3f0ac42cf46658a0e199241cc38d21991e8627b80b08d4305ac35046b98a021e8235bc5250d71188e00686b6811b0c4c046459585a616521f0c3e10c4517be2f79058906b00a45ff482d805230b2414c02918cd209e3668fb4847716a411d457f862e15fa0f6c2f303d9167e18b859e828f04c40a348218612406a40ec2e91fd9206618790e0840b0ac41024813861e20d22cac2db0b29)) (q (ReplayFast.packedGroup 6 0x12c428886f907a2055c43d81310f061cfc88c890287e312c448e43e582ea041c258885287a312c445f43cf85f60f447c3854104d90de60498097004905d61bc86f11c7e05d444281570f9105d6188813f02e90de6378810706f212ec49c4379820e0de437a84b911ca1444194832f065a156447e84ed0df214ac6e488cb0bb2055c1e6888109d21eda1bcc4bb09562492083c1070de20de21cfc5031ea10de6083839f07ca055c1bc83cf0a7621ea1e7c31d0a220ca419784eb1c7a18c422987d70ff614b422c8421079d0de68ac83f1026214441bc86f511f90de684c90dd11e62284071837887e304c42888329065e0cb4276878b0dea1f543fc8e3d0a5a18c4210845310a6426442e43e5873e041c0ab8885062205d21cfc1070f92041c37c839e87a300fc2b08da30db90e7e0838329065e0cb40c388b509da1bd471e8dc9119618c42ec8e3f117e114c3ed87bd079a1084425417587a22182083c107072624841cf839310b20a8c0ba439f87260e7c462853f07ca0e4c1cf88c505f618fa1f2c393073e231429e887f0a3e04c4194832f065a245c37989331c7a18c40c38483103d0e7e1c9853d10fe0f9448b839f07e10f961c983f70a7a21fc2818e310726140c42c82ed027a0c4422a839310b21f841f288e10bc2222a319c6ef1265178620c890887ef0e4c42c839301ba14f443f851f07e2245c07788a322d622ac18883f708ab23e40a2c14512110fde188839306520fdc1598ee906922424470841910d90fde1c9915912661bbc49543f18a3e04c41c9832907e224cc1fb87df0e7604ba1f8c32f065a13cc1f884548a7b0e4c3f1853d07261784319885907260ca46e48e3d0bf217dc213888911f202246dd463f87261bdc74a892a8c670e4c29f45e1826a14f222ac329065e13cc22a453d87260ca429e891702ae231428c88a301c61bcc499826d1b9241f471c4541a0fa1b7229ec3930fc60e4c29e86b90a7f1bcc499453d87261bdc49540e5888e042c072905e83b307641ea44e982621e2a241c3930906245c27888f8890713ac27688f287a3244420d887686f30ca4197832d09d62192083c10706f20f4427486f909061bc44684483890622fa274c0ff0a790f461bc810707a213a429ec15710f614ec37888848a77426437a888089d3041c1bc832b065e1434242870d0ffa20b437c88bf09062344277852d083622ea241c2fb1d2a1bd4465445990ea456443743d186560cbc28684850fd21d1c2a94379820e0e4c48b83930a2e0de4424887e86f30e4c22c839306f238fc49543798a2e0e4c197832b0ce21bdc24188c50fd2055c3a3824d10fd041e1c984e9020e21fc1bc83d108b324cc1c981570de623121e8c44b074a0e4c19481570a32231445183050542038c1e887950fae0fde370845887a30e4c7ca83e711110e9617d85090c6609b401f842706ba15f436e43798726041c1bc83a509e213cc47c818712650e961c98329065e1f943ea8455073f038c3c643798652323a0bac02b1145041e194810706f2323c0838379089611cc195839f193e05d4605439f820e0de41958c9f0732302a1bcc4eb0a2e112c239854106520cbc29e853b0a7e0cac3f2871f07a21f5422a845301c61bc4372863f104a3f6440b880f0bc20e7c1bc837d0b6a0e941cc83971aed0e966b083a51e450de619583791e4a358401b8da286f305d46bd8d79108200246d1417580b20de40ba439f86520cac1cf8f131e12354c02c8840873f0ca429e853b06560df42da8f091aa60e7c787410789d6145c194832d020e211c1fb83cc908f108427483cf105b1be442543cf82ae211a083c107084217643788dc910c1041e275851706520cb4083808307ee0f3a083c10709d6145c194832f0a5a1fec3eb845501ba09b437887c98df22342083c15709d6145c2748329065e0cac29687f90ff61f243eb911308aa114c33c80dd01c618c408347e382ae23123c6c8a30a330e4c015885884c7062c13144e987260cbc196813109d2146441687e30e1a1e3427584f1118a24cc8ac88f8820f21ac08388688fcb0cbc19685170f151c7e197832b0e3d0f46197832b065a145c33887e4872705741c983d1116221344258419117521361c988bb0726216c1c9884b062221b2246c5211ffd0e4e0ac839307a212344268851108e3e6c290888310a912361c983d1065e0cac196887311aa21c446c8f9b0606147c83880a70a421d0c3a088df0e1e1c3407f840d0dca1232439c39307a221e420c887310ea10cc7cd888b0a4212b443e4879872623b443c8f9b0a42220c482488b86520cac6b68f1d20c63c32443c37306ea1514004835890bf0d6441147b580c63e121c9c887111a1ed41c983c107a21bdc3e988e51102242c42f841111151f4e27b853309b6194c6c391670fa611ba446c39309ee37b2443c159081e1ed41c98887111638fc37b885c91170c144368e3f0dee242a443ce3f0dee2202441c4ad09d11ed63da815907a2220c43888d9060a051605384150289220e20f83050de621de442886d122121ce181886c84a7169c129439382b20c141c98873065a0cbc43b813109e2147c3c4873f07a212d4426911911b121de1e884b510e10e4e182839310e721ec1e888dd10a6107c481886d814e05123dac6f310c10e4e27883d106520cbc195832d10da21c443c851b0822) (ReplayFast.packedGroup 6 0x1b6e37886f514910b6686c82598df21bc44d242478e6e04ba0dfc53f041e06fc2a1853f0a12388416c915902ba1f6c229824700ea078c08e83270c361b6c51f825915c11b6e8ac86da848f06fc2a1853f1c7a142416c815d08a609b41239159064e20b436d8b1f15262f24151816f01123682416c6db005506fe3ed853f0a86456428482d9037e450447b8117026a388408e83270c3a1c620dfc53f041e150c0df826c8f17005400480f0837f14fc2a191591c7a109c2848e2105b205743ed8453064e187430d81bf0f1628fc570851f04e51e2e3c58f9d0c4a1a242d383a9175e3be43598f2e837f150c366853f05de142471085e905b20c8438b861b064e38f42f8909921ba03c400581bf05ba3d142b186c88f531abc05287a88e2f006c0698716903f3ebc40e47db82ae14fe2a181870a7d1d2639a881c8a7f150c3a48d9508a6207c29f81590fb620b442086f7104a2f2a420c6f717b91fbe0c887ee905b1bdc54a47db8dee290229fc81f0e92150c71f81591b5238f43188dc90bb2365422983050a7e1f6c41682a106563e545dc8bd50f2a02240718daa905b2c3458a882581121ca23edc3050fb6205c52e453f944e28bc4ef89fb146e02241db8415054213c429f83d2903f150c3a48d9508a62dcc538808916fa05643948a1683773d9c0c881ba902f3d3416f82a120911f963938fbc8f3b063c7b347498a86061c3a48b8d0a86114c5e48bdb0fca00ac58f90d91526022418282df1c7e37245f385d909e236b43e0879d1b111f9637b8bee8e93150c0c386f916e6114c2a1850905f229c404484211c7a18c46e485d90a221bd45c78e3f21ba2bf45c284ed2262038c29687fb0f721f5c3a447bd89d613b45e0422984524504136444381c6115a1f8c44307e104ae071812a8e170a8c096463f8c7e2a1a00fc70b003d1e2e5718a9514821ebc5e5454388a6150c3de87e517220c143c58a4317be41c47a68793041a3f7454b47bd8a862b9422987bd06021e2c52180a5211a1bdc3a18f4d17e61c9c3b5879317be1d5c6e890ed0cde0b045d8831f0b860a3c36447bd8a862b945c887bd14862f7c0b48211152d1ca620a80a70e511f960ae856e8fc701bc68747db8fb6277a3f0c6cf1f49150e37982e8803f007c2a1470b803e1c2a383c01f0e0d1f6e88c8a868fab022471747bd82b615ba174c56f02ba0ba2394c72904690ba63c5856f08a6285c3de84330faa083453883110a3e0ba45be80a720e21cfc3a187450ee620dc39388450fb61bbc5c785c31f36136c26e879f170a1f84300860b0dda41e4337834b0cd21b242b28631051e192c57e80e302de08ca3f0c4331f36136c26e879f170a13cc2e1820d14e20ba431085d90be617ac36c86310c76030c33486cb15fa020c2b1828f0f562cb406e909e8fb7114c18880a70a3e2d9c20c8f6c8fab15bc3de84330f16285c55e8b7d1f361f240b48a708f9317ec04c90d08f7b114c3c58a1716e61ef41888b7d20e21cfc3dc905b041a29c23decb7308a61e2c50b8abd16fa1ede28e841504e51e361d485a720f11e2e0ac856e8dbb0d24356456f8dba2fc42b786f317191e0e2fd80990cbd1de611185708dbb1bc436e471f854608b2311cb5b05e608741588da71ea6188c2cf85710ea51b86041906a8dbb15bc37c8b908db7106c2108bb88d73371c344467d8536445a328c6f5179518fe0b78b148adf055c2b7815e8c67195c32485648bc3106c13945cd831609722b7c2110ade083c5498a3f15c205a45ed456f841e1bc45218a9715ca05a45ef45418dea1bc45f9453d8c3a372228cc7530049006600c91450119115628482d888a7114c28c89cd1b2a14644e68455133e1bdc4e58e3d1c7e18c429e89c08a7f0b843e0879d063d14f628c89cd08a61bdc4e58da912fa0c144ad82e1053e14ee0b7831f0f2a1dcc07182328a331bcc4cf845582ba114e4e486f9133e114c22a89cd13921bd44e5855d0a7625a430585188a77272422a89cd0df2267c8ac89b109d226e228cc9c908aa273437a89cb21b2256c86e897d1b9217a471e86510df2267c84c89c10a2212c4071916b131e0acc2b18815054605bc74b44e98a22120e209845b876e116632e80ad0c0a20c222ac6f113910fde8088fb881af035c1fb4289857a0a22229c15712990fde030811a87e3039c7bd43938b020d52197c68500310cb632d8df2865314041b186da82eb361c00785f10bd20516340867d0669041e2b784e70b9a3dc200fc1070726007c495814510fe055c0ba4145820e0e4c00f892b028a05d637b88c4828b0e4c083801f125618cc1c9810722b223e442c8393020e0c440a2401f820e0e4c1f88933003e21fc0ba89170f1a13cc194832f01c618ec22d832d0fa90fc60c381750906041c1c988f9003e21fc48b83f1065b04c4197832d10cd0fc66e485d91c7a18c4194832f065a1edc3ea83d508b6020c06e826c803f0e4c0838175122e055c28c88c510b2228c07186f31266007c6e485f90bee222404488f8803f0e4c083891706520cbc1968e3d1b9218c42ec85f711f2120c1ea801f08b50f9626d80da86570a84181877882eb041c1c98175118a21640ab887f12120cac10788988657029c28e832b065a19743a1870f0c0a10321e8c5250abe05520bac107072638fc29f4107820e1bc40ba83e507e20f440c3848287a3))))) (q (q (q (ReplayFast.packedGroup 6 0x1f9444a48a3974e116c51148a1951a116c4f24875883a10844ab48478caa42c47a382b50ab6186c423486192b209cc4ee48478d021b0a274c4b9096228742748ba09023108440848058de221842588a91050e2f623d7c41d08262e9a131c29b04c5120e00f81570dea1bc4241801e8e070c3c38144838906115440287af13c60a1c51947af8f5e13a4545480590ea2542241c51117ca120c524478f8d0a1e3a3eec8412132447a3c7c2b31e7910ae34282b30856400a2e4c5c9077d19ee4f486e313d9180e25c84b1158d17564f690f3155d17262ea82dc866f138419b42e98da60ba20eac2d703a9098618582608b63160c0df454d8732418a22ec3170b610ef62c0867a866f135c19b433d89564062130c10304c1007e37c801e8437104c403401f803e03d642383bc81030bd42a686de803f1be400f8081156e279c3b3851309da1bd41888ac102ea2aec25886430a5a03cc07e87fb15521ee43eb8e3d1b92157431885d90dc62ad41b59002803f1be4040801f105a03d440340fb8de22db207ac4e9036902ae14a8f58803f0cf428987dd003e05d489e8b71096214b43fc8f4d0cba2dba00fc33d0fba142417d8e3d1b9236e474a86310bb213a4276830d0a2604c445b8af916f6157486c80e30962162453686430a5a06c417280fb01ea1fe43fd88050f1e3d343eb821b046a117422b80ab003e133430185c88fbb1bd40bd84e917010cfe2588642867b020450884ed0a221bd450c8175142a12c429687fb0ffa1f5c39a90dd067a27d450780e30aba0dac34084a101e604a219ec175142a0cec86e89f501c638f4318845c803f0cfc19e801e8f37038c17287dc88531e6c7ca40818df210a404088078de22e0a040c429036a020421482590de22b0c1438a768ecf1bc456144bb8de22e2a214c50905f602042148a6b156e2dbc288830f0c0a06c40bd8999015237443b78e3d1d2a36e43b384c5099a18c45b88af70fae110e25884428853020428486cd0a4a13b425d81750aba43746e48e3d0a9e1764318880708522ae44cd8a6d16f62be44508511036212c417281cb1ed614b2214c4ed0a1e22a44b08abb114612c421448a9915212c489b828714dd22a628784ed0a121b3429687f90ff61f0c3dc87d70f0e020c13680dd01e2002c1df84e70872115c711899c8977227c25d88a78dea2b0225dc50f09da020475f88a70a5a12ec1438a74914f1fe43e18e231d7d132e27687230e4e1ee43ff83d3099614b2452d0dd1b9238f452b8a5b0bb218c437148a39496022455b48a196de0224536489f8dea2e021dec9990826266a0ded0b10cb20cd2019c3bd037900c60188032901f1c1c407489d8de226b244cd0f10e6d2256378896f12a602b44df48618de22182449c96d015a26f22ddc03706b916b61b585bb0b5915d62ba9099224d16b634085ac91231bd4442488f869a0eb2446c6f115d5222637a8888848f091c56b80a713e121ee43d8d6e91170c4432148898de22f4a442c6f117c9220e27784ed0dea2f4a31cc63914792206260913b04e6210243fc4ed09d62f1212bc43f04ad218e269900c90b3106c21186f1174d174605285d090a7006c00680bb07a1209e3e786ca900744047fc88588f9f0ea43e783b0828b1b240a286ca8f9f00dc8a446fb80da1bec0d381a11db91bee77d81a31d99195e251849a8ba3029c56c45838422020225fc6f1154d0e5637889f28683144c1a086ae83b720cc0ed41458b060512040c2d921b20202123c0a9014a28ca040c0810a4e1eb2085cac30df62b02040d0d90216020481386f10df22e2c04086f90de22e0c20d810b0a4e03b4106815f01ba2b0c3e780a916660a6c2588247018d0206085852701021be43788b8b09d62e0c20d88628103057c040868110a5042e08582c2836b1bc45bc410b8df2211c08590f1041a4454378851117062e2c5bc8ac3096212fa085c2f70a4a21fc21f8503012a195c04085870216051441381b70ba2200c0da8135066e11b42e183950c4121fe37c8847222a218a43ec6f11605218e37c86f10a222e2c40f8b028caf16f432b86c110c61b2a39dc7df0e76207243dc38f1aa1101e1af8406903f038c258881f0a5921b643d886d142521ee05380a913cd21e61d48037076121de32c8f1a90eb13a44de48738b4e166c1d84871887e126c0318ffe880f143c1db8413080d21be21f8e8490db029455c486ba1a62146340885090b73f2c42d89c490d3258432e899a90cf0ec41d5857706b919f64d789b712ce2634209867c8fb71f6c51d486590ca2c045cb863b171121967f88b030c6a2bea3e7c2b10f9d06ce17b82dd219606cc30648618962271a42ec4131379216e4e9863b130121661ae83ae90ab087414648538a4a141c21f808110a6214241cc20d01790eee1dd854a8493094435d82488d8b1b0412286c88cc335bc41c8d508c8b16ec2e0833483cb0c6c33041b5812a0bdc0f288630c8a0612085c2f70216043c0a581490abe438c0da80912209020621f8e85012a149417b8fff0d6e043c0a581490abe06d43628091010218a46f846c5856e1b12429c5d10bdd214621f8177028a0d448b2484d8846106c2108b989097108c8454033806609b2424c78b208e03c2403c01b088e201a423c41b08422dba420c4eb09da2892416c6f114351f6e31d863513fd1cde37886f513a5) (q (ReplayFast.packedGroup 6 0x115c4ce441d92aa2954537842108390f8e00f821b07a6055c0df84ab0a2213b4221872304b10f4e10d84cb0586007c0df851107c643741e9864287c7150400f90990caa06fc71e86310a2213b41f184210e2a0c44126873f0e821f5c3c086030cf209840cc897a8c072634810897087c738f431884ab09da14b43fc87fb0ffe3d343eb8727049a0f8c7de86028cab15742db82b30d061b22111c2850446045a2a0c01f037e12ac28884ed0de2195433e87f90a5a10844a989830a82265232ac6f109560acc32184210f5e260c4af85c302de0a8c74888150d95190e37884ab09da14b43fc87ff1e9a1c9c12689e51f7a201217ac2f50caa3d1c158821d1bdd04ae398812a8a8319e41fb44cb8436007c2a084cb02ae144437191111b92176427685271d861084044852d0ff61ee43c3889e8997086c00f85411b9217640df84ab0dea007c288854109da190c210852d0ff23d3412684cb0f35190e25586f509da1f7407f831110ba190a2a0c67b0a82144425584ed0e6e1c8e21084128437436410d42d98c76408210dc01f0436055c2b785110de212ac27682d9084214b43fc87c3041a2b0c71188068adf1bc45c844c182ae1eb210dd0d9003e13b4293856f0956084426080ff0622086c321467d9e9a1df41268a0d04c228022eac745108a39022e6c6f5164916b608180ff128110e618384388aeb25cc15389a2899f06e4274407b85be05bc03d82c5045912960448dad15f1115e53780891b5a2dea21cc29b0b991076071833c87c7437471f893f2042252a114c6111b9105d63388a0a81571f842b2400f9b0e003c2f885e90ac5007e37c801f015619f40bd81b502ea38f486e86cd05f6083489e8b710c62191c57b8a6b09620b94071841d16520c2c14a83e3042e2844267831b035e08a416e441d8cfa02ac00f817b036a437457b855d0c1605d45b8913d0a2206444cc85ad1096207a203c29b025902ae33e80ab0df203d21e9c6f1102102ae25280ab0cfa1d3c00f86f907a6101c0ba90dd1b92176421c84b1083a2bea21cc0890ae9101e252801f0e9e19f405583d301121bd437c8b811b9217643c387c10e563ef21e9c5110df20c6c2768ec1133605d489b899d0a5a1fe43fd87c30fae43746e48e3d0aba25cc2ec86310d02038c1e98457022210e420344a5815619f42c186e302ea13b437c90dd0ba902ae33e82590b06110c04485270f5a1d3c27686f90a221bc45c18fbd0e461c9c3b987b90ffe1fcc2968339096212ec21f85031f023a14718846b10fa2ccc06e863105ca02aa221c6f90de229da209c52d0fca1ffa095c2950255101e2928155094a027420343d389da1dcc3dc87d7082602243c383d3099a2be42218b7a882726144ce841312e517562c18a6f0baa2952301c4ed127a108430148058de2254a265c08908423ef420e84cb13fe1fd44ec47dd8dea25423cdc6f513c51d3e293867d02bd1b8e37c86f514e919f6107801e8cf71bc437a8a9c84531d3c114466d8de2260a330c6f11329180e4ea89dd0bab144440f44e9862e3f3a209c2950825130637c882c868f0ac41a3442b854619b2209c21705ca421a1f1c51310c107ae3f8876c803f07ac00f84c108261bc42888ad32132211c5668aa10962055c2ae89eb0b6e1a041f188751559104e2608661003e42640ab8dc90aba17c42db868109d238f43188dc90bb2007c0ab81eb0826144484c84ed0c0614b43fc87fb1e9a1ee43eb867b0622050c87980f3085617543718aaa8827104c21089648cc3007c0f586f112de160c529808902ae0e543948ad8898307ac26086f515a113060f582150dea160c4b68a51084202246e485d909822a943fa8add096215d62658fbc8983108420ec0891f7a431c0e442158dea22320f5c1eb0a52007c10a841d2132055c4408574883b07ac2768583083a007c0ab86f509da1982241c6f510fd107637a8a82842b07ac29484c1003e220c0ab87dd04e6449a0f5c41d061e007c10a84832132211c40281eb0cfa06c40ab8e3d144a27dc502863109621e6a33ec58302ae276a0f5c583061e144444a81b10cfa12c42ae88a1211a02941a087430ed607ac7f781890c0216b442648a192ee0f8c4c4489594ca29fc52c886189620f8a402c2150906007c15986851b92200e30d86c88907160c20e86f5003e2a0c40186f50905200e0ab8a2a842b1074378801f042a1bc420e8583150a05a45df421582ae28b2046c31303620c3c098908d014a1d0c10a876b05ca07ac5898189011919f60988a7f16862c2c87987030e7d1986515848382d22ef220ec483100a157434085b71b9217c400f909902ae1074274c78f06d6200c250441d803e120c40281571b92157471e82ed0a12426401c841d0b06218444a85b70c62176428884e90a5a1fe43fd87ff1e9a1ee43eb8727064e3ef4330898721e62512330c41d0a4e10dc03786610dc6400433e48958d0216dc43ac2b30d91218620e851110ea12c4430441d883a104c21089a690eb144443a852d10c21fec3fe87b90fae1cd445280e31039201600f85830906055c37885111022228444a81b1017a228c2e1878f032e22a415a90f1100a37ec70b81a51c0922a64548815064e1b2a454c3270d92381c33782a310262c6a44ac6f1112a02941438a34914702f437888110a22149c21b88a300de12e42968cf50ffe) (ReplayFast.packedGroup 6 0x1c7415a419b8dc62652008c2f30d86004400c8183215e42d4110856503361a4a196cd7f1a2e12046b0431389aa367a175c21d06360bcc3118dfd0afd0b0e16b82cd0497092c85742b5807e094210fc02f0a4e179c260417981262d6c1068ec90aaa18440bc421b9cd6120478e40d786360bcc5ad8e5903aa087c2b881e501ae08220c5c5550e7905e609a81ed0666066c2f14109882e26fa072c3b110f2200200fc31b01ca2d6c2b8875307a100662a485450d250016161801f000a086c08482eb043a0c4c017847302f2126c0bc8b5b0a0e3abc175821d056a07b472180190ada0fcc1fa84310c3e3e1c36541098586086c002810b003e02f408480ff0a0a11cc08c84ab031619840528dd883170c347b487410f020a6c0c590ea821311cc25582110682141419686f102110abe894824e8437007c25582c305d6042c0028423061a03fc7b487410e6a086c10e82af005e08445ad833e8437007c08580050586108c1868f690e821cd407f84ab089a101c10d444d8ade0b0a211c723005d042651a810912a505e610e82b502f20c4c17580ed2196158c00c43418cb60ad483580ef0e22093c11083692126151434986c2803f06fc00f872c84371bd43788b5e803f0b0c085801f22b2086c44c801f0b0611341a085290845113629584238dc21f4210dc01f0b06086c8ac86f10b0626fc0b4895e882f105c4d6421b803e4564211834109de13ac10d810d1521108e295851304e50d0628990c31e9a1fe43a1876b014a45641868423089a0d0420786f5110a0ad43789159151a2e9c7f785c31e7a18042c986208e9f16dc30a861b0e7b119c19a472d8216001439686f10b06007c133895313ca43c451e84b1146a0436187860502191cb639682c28e6315547a4472d800a007c391d1590db51c060d88de28847108c1a044bf815a02944df432f8b7a1b02196c4ef09d628f210dc4ef09d62f62085c10b097e086c8ac872284371c8c18e810b04362a82085c6f10586001408587010a0a0cb457280ff049a1d0439a802f0a0a12ac15a82eb16b60cbc559821d04220cfe44b8e42865f12ac203432d865e0c444b7872d21e22b7c196833e865f03cc07e832f15651cb620d8ad88e0314141ca42c3800a0b0a10ac6f90ecd042e085802f22b20852196c4ef09d62b7a085c02f0bce042c380832c8e5721b44b0400582ae0014391c6f9153e00bc45382670ecd14e62a885388b9b1bc42e646ff87ce00ba2b7d159005d001637c800502ae15ba2dfc6f114c115be017818710f907ae2df90b8821b06c428780a908363fbc3b7876d098a1fc4226400582ae0012084c41b015229142264005805e179c37c802f04b207ac2a18005100d03a60a49076800b1bc418785270f5a18140548005204e12dc2218b33036203a2002c41b0956144428382f322662e2c296856f0ff21fec599883f0f861f5c15886ed0a2a19bc5b680050b86043408486ff06f23f4a0f5c6f104b2149c3d6858321e2110c8998b8b0362201c2588dd103d6113238ac6710cf2264a37fc56f1c6a2ccc31882b10d85043e292810f0da20ee46da449b89ca226a074c6791025036683b80e901b23ad2196c6ff15d5043e292865b10d610fc19688510d82043c7c8849a8dc7106c5a946df8cfe1d42282cdb90a0a00ba351c187005d19d60368deb0ce919ee33d8d2c8cab19548a6467d859641ca33dcd83034634ea32ac87b07160e446aa46519ade35b41c48d5e8c8700fc1ac464182de2782301d09b2291179603181168bab27840b789fc877b0ef4360456f883a1f9c720454193162da220ec5170839132e18886710331120e165873c8257098408184a70255116e28f845a88b3062c56a445785423d74252443985f64302210c51b08b10b1e10b872d058e1b943c08b4c882713dc23743778baa190219ec747109d098e0e4829f0eb60dda0dac217020905ee15e84e9057503d604a854b18d20092046c10301fe2812017c08d005e03d40bd8e3f02ae1be489e417b88ae05ec07ac08d005e13ac2618457003e03d471f87bd108212ac07f8311090e19e45a186f90caa44f207ac08d005e115c00f865109561bd424184cb0fea1504588402f8dea115c00f808d01ea43740df817b095600ba07ac08d05f6142436f86310df2115c00f81b5037e05ec71f815715ee2dc407180f5067905ee0ab817a836b023428482fb0dbe18c437c8457036a12ac1318e3f0826195457b8a1116e20c4421c4413882627dc5128a05204209843c287de882703fc126831108422c2c2098aee88431d043c0873f0fae40841308b4284c706d425586f508ae00be265802f084106d600f81be811b1bc437c8457003e06d44448bcd095615bc0ab820f056a28b41318ad3136a03fc18882111d5e2a145e3808d0cde19da2b7c15708ae2c4c00f8bcd095628b42a0c0ff049a13b63a087350e150bd62f282f484c703fc12686f10e822b4c5a487810cf2098a265c6f51455129615082df063d115e37c821a8873038c351442181fe222a209c6790ced0f8e10b843887a7167c09e421b803e086c26583d302ae14441f190dd0ade437412c8443084213b42558412883b040c33c8f5687c7007c10d84cb07a6055c28884ed037e12ac1f18dc91c7a38fc2ec8631083a03d429684570ff625cc3dc84a488af18c425584ed0a5a1fec3dc87d72042))) (q (q (ReplayFast.packedGroup 6 0x145ba4659800a2da2327c005172519260028a5e8c7300145874637800a25fa31ac005163918be0028afe8c47001459045e3800a2c8a2f0c00512b917760028a668bb7001454d45d7800a27822eac005151117360028a808b7f001453945b1800a2a3a2c9c0051531160e0028be28aff0014483456f800a2f5a2b3c005169d14b60028b7e8a5700144dd4529800a273a293c00513a114760028ace8a33001456a4515800a2afa289c00515cd14460028a308a1f001458b450d800a2f82282c005148d13fe0028bb489e700145d144ef800a2e72276c005176513ae00289a8898b001453c44bf9c7638dc0d18e2c897312e425d84bf0346398423c8ef2898341e41b683a8897f3b2c23c8e5089773c040d18ece89733a444178e8c896f12bc3548f2889631bdc3798bb689571bbc5b5449b9e3a1ecc7354471893a419424f445d8d9e1b4419a444d800a1bcc4e84139800a04e2221c44313f218d450044438c6e18e2211c45f00f2026a210c00521fe29ca20dc0050ba908be00287730eb625fc117895c882f001484b4407800a2da41f8c0050dee2eca1f6c00512d6253c3ab89ba87c340ec19a43bb8fb629221d3c67f0c5d0e563548f3a86c7416c7ea883c85b3142471e8dc91c9a0f8416c4333800a1fda183c0051b9500ae002802a860300144d0802b15fd0b66313855a8443001411040eb800a03aa152c3011e9e413a12cc4f11b5908860b78a66842b0b943ea417986c61d32085c31b0b2e06447b38779051900be0b78d228023254c00889f2804b17441d340118152029451a40058d460094008800505b100962b78005004a055c10a40258022009410885be804b0044012820f02150096289802f02f21abc05287430ed60bb42838273054a00942a18179083600442e688590f1e2bc2012c0ff09561abc3a0873500490856008830682f3004433641298aaa10c41f940b385421c4a012c7a91b3604a2008c6a3042a05e401282150022096420d850f0441009610a85270f5a00bc16380b3097200941068443045601bc0b781cf1a4d08561078024821b288c084d119174d0096084810d004a436410a4025821a1bfc08685b10a1a04240128333002205e420d822086670434084802f0b6212ac01280ed0f0603740bc80b301521814148c5150e921f1a0cdc29106650436084810d0d460852086c109021a1a8c221410d8d4600940cd8109072a0044258810c872b00bc16380b3097204360868178858f170c21886dd06920fc41d4805906f23eec1dd864e8337042429386a30f590426017915904220424163815703350b1e3788a52833708440849159072a08ac1768507025a00940b782a3064e348c88186f10ba23782084c15704560bb4283812d22b20094084854307da066c378851113ca09cc20d8a8c833706c4172816f05460c9c18786f122b2319469182c700de10c43c7819b00d90fb68ac86db0a261784448410984560bb4283812d22b2009437883ed021227921f6c4ab064e05bc1518e90825b3fcc3e6813c821312ac07f84ed209d0096017818704b2055c203880507da1d047a687350ff200bc186873704b2141c2118421081e042401285430f1e198414a80fd0259009639b85c30a0e108c12c82ed0a2211cc07f844d01ba038c09e8417012e024c1f88349004a41e41b79154889b0a8c35344218a22108429644238e6e12e425884ab113a105c2a184311be60d2472286490e6205da210c4c509de10844df44178de2271a084c6f10211101e378896e87db20143788235074f12fc4b7439d8152380a1a0c055022d0cfe05490c8853f0b7c14f83a686670b7c69f423385ca05bc1518232860f1bc450042eb869e41e216cc6f910f90b5e2de874e8587147435242afa2b61f4a152c3070e01099e27982d882fb44840be424b82162a8a110c4eb103d087e152822e80f70a7c03d41f38b4e40920f6ce6f1e6611e479041eb8a8a07aa0eac5950bad064e01d90d0810314246e485e90101062e77784811dfd060e11d81b90d71046e7498620821f23dc13640fb8aca0874158845d0ace15542ca846680231be425d40058022149c0af822b041e0012074c317031e215206bc311033103460fd818f0a3100461158005041a0042059c6f901f5004601780110fea087c11580050636083c12c8179021e106c2a1906b096e2d6c074808301ae0a3c06880f302aa007e26d8f80802300bc1158005002202d4059831b16b6167c2b885e30292036c27181f50bb50046017821f0456001413382f30a0e0bac00f81bf0a1a055c12c81790836004414784ab0236020c09e80dd025e1cd43fe852d0df244ca08dc4ab0a1a0324068872702061ffc29684ef09d62d5a068c4ab0f6100463a98b5b003e0bac179831b01a2004412585bd0b6e186c30a82c304421cf2068c75316b6007c175850705e60c6c32c864b03061594068815509ba137c08d820905ae16540f685b7073a348437d41798df2201a08dc565063607cc2ee8193031503462b2904501a2046c03082091a1e16dc2ca40d988ba1964325857f0b2a15542b2846681af13fc32d831b01ae055407784db055d035e18d865b16b641ec06b8343216a036401280611c52082206bc31b09fe0bcc83580ef03aa371c0a6847102f2035c270861707d905860b0913e81d303a42b8424ba15e092c00c90a4856b) (ReplayFast.packedGroup 6 0x3e7a12ace3d1e8a00ac15c83010872007417d85090d9a0954337825b1a861adc01880f084b7149421f887109ce127c2a5814b00ff01fc16e425584aa19347818e911a6e12ea12ac68b1e05092e29680a90a2908c60718456821f0bec74a81870f16043a0c6c0cb0cc2149c0c6820d009a176a043c0870e5906362c186610a4e0ccc2f182df0de20a6417f8737063e1e4c3b287531031032e0c680cb02ae1412065c18d019600ac0ab866c819711540c6822f0196055c352422f82ae175a065c18d045a08bc8ac8215019508b60ab86a2842b02240ab86a6819706340ab822f22b20bbc3668dc91c7a17a410a91410c5208b4065832105b908b66e485d922b21a9c172821705de1b3418a82dd035e0c2c11687590ec2096c3df84c71b5a1442116cdc90bb2072210ace3d0c6237242ec82e5052a085c13680dd04621ddc3af81c8831b41740c6851f22b204c4107822d049608547dc873f08aa09542f0874d0e0618da12ac45522b2095431c879b0c91095628f825521320a4435c42558a3e3ee43a0878101fa0f8a10ac74f0df61c0437f908d0e7e1d6c86c8dc90bba176410a424b845a147c125874f0c6e1c941fb424b841e08b428f9159026209547dc873f0496144c311870308aa164a125c8210ce6092c3ab850e84ab1bec380908d0e861c3c7118566845b083c28f813f0fea00ac370874f1f721d04386841d08a6211c39283ec84331ee404484f11b5a143a0d6c0a5014e14620c6c20f0de203f418485270056178c10b829521e61d043c0875304b90626183862e81f3194438f83871ac1038631f80df81fe040c503408d888e02345a240cf8a920e8a050c2a30141028e15186a281430ab4311408781461e6439387a9018d021607184a7103901ce2948154809b160c05187990e4e3efc39680730b06106401585e302de0a8416f831d01461e543cc87970eb61dcc39387550e6a06b40d480850186071405082c5045a038402687ac810b00ac2f1816f0542028c3cc8755035206b43cb87350f2a1dcc3ad8419010a021c02686f70e6101362c884ff02de0a8416f87510d2a0b1c35780e3045a049c03d8219009a203c75340a38056037c2f140738056178c195850502de0704150831d0192031c0418073010e027405480a30cea033c3aa879901bf0c1425240cf8e6e0c6c28385e3035a06a42d785910312033c15b8617086208243f182cd0259033e3a8825516b20634218853f0e9613fc28b870706c212b410c80df01f210f424280cf0fd11ea620a85828f37143c143824a8f1f10d42e183a90d9220cc8a547878f9e19a23c1c78310bd1e163778b788f07208c01f915c895712c42558b6c8b1f349c69181231a19162e2c5858f0b223b623bcc49921c63072187c305061e14523b8c2f71f611da63b486588edf13b433986f88edb04e42df438d871a3b9c77483911dd50e363b68ef9071a3c023b6c38f07163bea3b4c6f309fd1d2615485348e7733dc67781a319d90e1e38f83871aed1c7e3288391070a358a36ac8550511193e128821d0575191676a8ee3090239522e3c5c71ded14ae23b84791ce914a6164903885370aa4156829b1661111e04680fd144d05e60bc8334822719141b59003075e044c47d43a185fe3fea192c43f088e03c20ddc31703750ba601d906e829f129c17441438a3e0c440a7814285d30a8407183a084f3164c0b78622838f083c10887490382071c1938321064a1d34015824b02de055c39e827901121474283812d0a3202f405382a305d109e613c87591e9a1d340ab852b0e7909e63a6802b04960b940b781c10bb207140d78dc90e6e0a8c2ef88290a3a0b74283812d1a46368436a86ef00de06540458eb311f63a64289843100ae18a413c8000838f055c10887490e9a00ac12582e502de0c9439e85290a3a193c39f875b0ee607240e38083058a141c09e80dd0e3d193e3a6852ba2321462294c0890e521462221cd111a2e049467e43bb88860eea1f3c1690a550ba61938de0852303f4184829501c61da2117c1570cda1d3c31b822f0a4e0a5414885292132436c370429182ae2084336422f85da055c336874f0c6e0a443708503052a03f436982170aa6041439f87410a861e0417480dd027a3d4404186310c6e0a541f1874d041a08ba174c295213d0a4614a82e7042e038c31d823119f21dc2035c16f1a19001604c8211005618bc1f38661000a1b3c07180ed041a057c14882e900d61cec133429186322d644298848800b08442fd852d0cbe083428a80a907ce1984076815f01ba1814437802b0c5e1964174800505210c0632782ab054e0c02327c64f0542188c015852905561c8a32ec6f30e5915067a6865d0ba90016002854088b3001422c4641800a190234dc0050d35058e0028162884b00142124725800a1c923b3c0051d610a4e002829282db00140b64753800a435a3a8c005125d1d3e00289908e9b00144b54749800a293a39ec00513dd1cde0028ae88e6300145fa472d800a2f42391c00513411c4e0028bba8e2300145e74701800a2ac237fc00515e51bee0028b468df3001459e46f5800a2cba378c00516b91b8e0028ba88dc300144e146dd800a2f0a36dc00514711b3e0028b868d73001456d46af800a2faa354c005143d1a9e0028a288d4b001450446a3800a27f2336c005129d19860028b948cb7)) (q (ReplayFast.packedGroup 6 0x265c5b1810d0e8a211428d810f0dda041c0df811308ee11f41af8671020a1d0c3b5873f014e04c432c80e1081e0fe43c4818716da1c1436b8b651f361f2453481331fde136470d86331569044e0588107037e283c188899716c604343a288450a36043c3768671020a1d0438687430e1e196407f80a701c2141c205840d081e0ed42668485094e3e6c05c8b650f923e045348af500d61ecc0f4813321f605bc6f2406b81622bd4534910d00de01aa087c0b1141e19644cb8107037e03fc5b180a701c21b94219810f07f6044c6ee86991cd1044e3d981331c21043e70a81331cdd041e08380e0821b02c488c8a0e820f02c400b865881c30434058810f16c2041c5b183b70162265c20a8ab50c0a0b0c0704107821e02c4083820d14d1041e058810f16c6265c0868b6109fa02240898a0f22321cfc3dc905b16da003c17d8f71020e176412c8b6482270564086410f82ba04360588659038e02c432c81570d5213bc2758163014a0844262816f01120b940d881c50eb23d3411a40e182b2283a058c6f30162044c53e89ad060a0aa47ca87931e9a064c08640b182261bcc0588193144502c63798113041a2b2428f81bb021e13f413980e1081e02c20ddc1130de626b20c9c159021d044e00786f70209043e18e8769001e0fc2084c1090d561a5c1ca410982123d0c34f8f3882131a743588f3e820f041c0ae8108820f042408381050dee12ac6ca8a688213041c08284c50226140417c41078a3e0414084873f020e13ac37b90c3038e1962083c1090e7e041c08741098212064c27587430e4e3efc279419382ba041437781930fea1bdc3b9875b15ea265c0448e3d0c62087a0c9c4ff021f05742554109820a043c37781091359044e37784fe821f041c275911909e5041e17d86cd0aa603cc281824d21e606fc09f8521087e12343438106820b043c0828b6a821f0574276410589da04140ac8a20820b12c40c382551355038618e86f301c2101c00784fe81c30aa418e83110a7e3da440b86f7063a1bcc087810504aa0384583410586223da47a687930de6003c5848113027e041415f83a082270c447b486f71e9a1e4c3798f9502261d0c3b580ff040a3abc5648bad014a0a942538677058207ba089ca7b001e29f2087c9ad12ea36a44d540e18bce12aa062c35506b6064c7cd40b989aa40fa059c5210f8900e61b985510a9e00e203dc873213500e61ba8013002a202a007c0390da6003c0658da902ba0ada01cc53d001e1b4c06580c5030e00e43c78d951b5210e42ae85b70d9216a43f140398da6003c0658da91b2a3aa406284fb0a66148c08c84db00f600e4213803f0e363dd43f6912e80f73eb42a6806f0d96194c41340398b1e1c64221808d01c210542d68452801f01ec01c8dc90be217a42b185f90bee0bd411486cd05f638f42ae86470b6e043c007826d22821b247eb80b90166095c1688117037502e60c881d70079003e01c800f05ea37242f885e90aba0d942fc810f1c7a191c17d807b0ac608a436680b90166064412b82d11fca06ea059cdc90bf200e40ae821280f7056401ccdc900720acc2f885e90ac6200a01cc15f1c7a18c471f8dc90bf20bd401c827d0bc218dc3708723060a0b9429d40399b9217dc17a82fb0bf2043c28488fb1c7a191c3188e3f007215742f885e90ac617640e4841704c601ec32485cd0b62038c27880b30fbe3574810833b0a7e044c262407b9b9217e417a85d90bee38fc71e86310392105c10c86390dba0c1403d4219860a08620e4c62f0b7e1b3c32d808905221d740e4429181c61dd411942638dca37242fc82f5082e17dc71e86311c7e176437386e90522086431c86dd00f7129407187950eb61dcc03d42198112098c31a82190f2a09f418f4291882e19242e685b101c613c414881bf204202cc3ef429196b2175404e8415076e102405987ca84fb0aa4151862e84b7180c83c42578a7a031212acb9f09da0c742558d9514f602243948ba4827f04fc593815d0df104fe12a813f140509560ac86f8827f095409f86f704ae2cfa12ac2550df210cc6ca8b35166e261c4128a6284af1be412b8aed1b52095212bca030df21bcc5a082af018a2ce40a78b3a84ab1bcc5a0423186b245bc1ab42218de6032a0f8c06700de01641d440bf817e16041eb845f07720d620c6c50f02de17520bec17d10ca06b40c6863b10ca0c0c40b907117c906b63798bec831b06340be8864831b1bcc592417d82ba1a6a0b6c2210dfd04ae2df86f70b2503ae0d6873d01521442065c0cb031a03ac761872321ba38f486c84170c621c8c3a782ff1d86437471f863702fa1b82075c18d21b20634065801d1c7a057c015853d01d615740c38e3f056e05b4095417d842e08c2095c3a50d921a042d3853f071a1f3c371816302561be2075c02b0872007418082b902fa03ac3468e9b1e0a3534018905703463b420bec02b05720c040f8826d0a4a14f471e801d05f614240be805104aa095c16c42558d9a09548a48331088a09f212ac6cd0ab2108a0bec2fb0d9a05f41e7833708bd05f612b838d0d1605f43b78f0283e300ac15c853d087238f400e82fb0a121b347a2825503e205f4326825b1a6e1f8a0f8cf450a4a0bec28486cd03e200c419282911c8a407412d8fe3093d0a4619284690a9a3f8c24e41f183e20ecc80e84690d6e) (ReplayFast.packedGroup 6 0x8bc10a80a319b6368408e8d22836300ac05480bd0f6e08bc051841b0bda3784860850482cf055c108815d0b9a1a9c0b3816902ba1c4a0b3c15d038d0436033820710021e7206bc0d7142a04343798a3c821b035c50a800f0dee28ea06bc15d0db5007e082850b0a4614844a1899b08a6035c0b381b1133a007c4b982c702c20acc07f824d0e861d0438787810e1a09840868485130a19bc26686df0dca1034056896105ea39cc3d98f2682cf035c0a3c187027d035e0ec8999020a1484229899b0a46250c06b81b1133a07bc00789a5003e25cc1738147081e0afc2e1824d0e7e20dc0b3863105de1b620b3c01f12e604142908453036226742918943049a1d043c08261130a170c26f84d309b611ac2098f750cd20d3c0b381370ac63fa42e78620828f035c00789a5003e25cc4cc81b1133a07bc082899b076e148422985231286051c4b080ff06060c043bf43038bbe08344aa401f8362007c4ce4301906e1ee426984db079a401419c863108d507be27a8e3f1349035e4d181050a46250c188852108a612bc06b899d20d607bc37789a504da037488441d9860207644ce43018602035a0ecc3011332041404184db03b20ce409a908283b3268c082899b076e14842298523128612bc07f867106220934243873f027e130c3dc81d88603020c082899b13320edc29084530a46250c26d81b1001e26744d284f5060210d42e18135049a420c39f83390f720f54177c5d905de1882180c1050a42114c291894301fe26644cd816105660afc297849a8363112c082852108a6267421d8523128604c44cd850b01fe129c18089a50a5e093439f87410e0a1c34242840107f206c47354301933a0414290845321ba25cc07184a70a46250c18882a32211035e082852108a6268c338852301ae250a177c1050a42114c300852312860c44285830105de19bc37688450e8a0932180c1050a46250c29084531336268c338875712c218243058329027d0bbe082852108a61804291894306ee26144cd800f0dbe269417a896105de1d5a17ac6090c1615940bb832e85df0414291894302621484229899b0a1618044b080bd10d202b43a187470e1e0bbc4cc916106923adc0b082b31c190bbe1db884f08fa10320b3c10502ce1484229860102b2250c1bb89850a160c441268745108a1bb433889a30dbe19bc3a1870f0e8e136c09884fd026a0bbc30785cb1d0e1b0419a85a308d24554178c06f01e90bbe082852108a619c44d1800f134a19bc4cd850b21a226641db884f08ea11f40388405084e19a415f416782ce041216fc5a107ad0b666ce8dbf08f2370a012c521004a307216bc37d0b690b161be8366805f0e3c01742c3883e00ba160c419005d0afe208802e857312f401742b3895a00ba157c389005d0ab61c2802e854b0e0c01742a1870200ba14ac37f005d087e1c8802e8433087c10c41eb886207aa148c5210ef10a2622e82f0850f1bbc5c042638dee1bcc5e942598dee1bcc5f242579f86455c0bc42558aee190a05fc53f2132150a012c4f70a42123421f915d0b4e11b47c28009017d00460128010848f0e2c017423b9ffe10fc32b4235896a00ba119c53f1c42150a10fc52b1ce2120479d42199cce3c8c23d8f2a838b172427341658922125c132416382c60712032c5ab00ca05920b1c1630885081637986f7177e003c5de41ef8aea0a84155898083af05d468841c9848e224c4a841c58886350c0908cfe837735b468081211a29064e6bd8d07024234720bcc655076600ba0b1c11f0246340a014c0290f22181c1ec8db482c30d8401740fb8b861e1a06cc0d9056202e443b83a701f5053625784a7171104fe09f89d30dee269209fc6ef0de6268a07cc1870f5903d61d880f9005d024603180068067061c36980cb074a04fc0b0814d0066024407a4033830e04fc0b0814d00761b4c0658319001e0c0401581050d22026c8a0905500ee06fc71e82fb0da6032c3f0800f0ece0e942c081630376064c0c885650ab600cc0bc41638da6032c00782fb0d9a1fac7f4823b02c612bc37b824b1c0906ee36980cb001e0a220c9c163095e19c437b824b1c39058e2c98513050e14320a6c03b074a1b4c06586cd0b2e01e471e814d08bd05860c38161074904fe0c383a5027e058613684691c7904fe86c88f6811f0eb4047802e82270584017402b80560412087c33b005d043624584c9091104160828723089a04140078ec2820f1ce41194105838e055c336821107ce1782070c06f1a4502c617983d280a7015c0298009042205fc703406b817a33c2017c06b01c20bb428380b109d6058c015806f0546084419384c5025a00ba058c15d00d702c432c8159020e06fc0588b630a3619644cb80e1141e043418887410e8a1e04422806b0cde1d5c3768199156a18045b28433030e12ac7cd84db09ba3e0457a8261027e15b433f8683225618841a8859505ad01ae058899716c604343a28845141e0c4432c8107037e03fc053851b01c2043c37683770ce204fc082811308ee064c0dd840f1f361f246ec806b017906ee0c980b1020e06fc5078311132e2d8c0868745108a146c08786ed0ce204141bb813f0cb203fc05380e10866375c05e883900d70d1c0354193816219644cb810702662d8c50780a7032607a407084331f8a33d20d8c1331c25064e0588a0f0622)))) (q (q (ReplayFast.packedGroup 6 0x165c39390aa809b00c40ac81050066055c8868187009a01b416080f6809b055c0ac8421060a0564082803102ae084c0c682c10842061c037803304fa0b8c6a08799056e1c9c063809d16b206fc0b0832b1abd00ce0ac8157020a00c409c806f030e09f4207861f0c2e1874019830f0426026407685ef01ba013417187990f2e1c9c39a80c7025e049c04e82b301e614fc5ac9055056e14a40a287ac809b145429686051a920af400282b6806705640ab80310272061c13e820d006618bc33085bf084201ac36781cf009a0af40704033806208340ac8157020a061c019406b81c618ec11a8106809b05640ab8031027201bc13e81cf01c20adc43781bf0566349a019c3070ed900c60b38159020a00c402681570cb6027c5ac809d0de6021c37b800f0e2100c604f804d16b202740ac8157020a09f4019904b100200c4043820d067607bc3cc8727018602243b6403382ae0564035813901520404081803302f1040e0ab80a9057a05640358139020a09f46a0841505ca0c2a080c15902ae00743d640a980d604e42e1804d013e3a142718685022207340ab831510de14940bc83a5077901ae04f804d02b2055c082827d00de0b0c21b8d41057a21bc342811116b2400c0dd86b700be3e447cf8178809b05640ab827d037e013415e80a900d601bc1598d42815305640ab804d0ecd01ae0ab804d057a0564082827d02721eb40c4850905f60be40958dcf02de02240358d2301163682026c15702b2013432d800f0cb901360ac810102ae0414007804d0cc214b419d820d060101360ab86f3010e160c02680a90bb6083439b4101801e04140ab841501ef0c0c29640cb8cc20214367409f82b2055c15b810504fa040c184816d045a0bb412582ef0616066c3c987990efa1d5404f80cb082a11640cb8d30819714740cb90f6813f032c082904b20ea027c389833f0a39027e17f8217082a1bf422c857f0a32097c12e81a9035637d42c6810101ee05c40b982d7013e203a125c27d056e041418480cb1a82412c70186f3049508b6116810485db05641a2416d8612032c08286fb0ace10546a0834705da08343e085dd02da1d8c41e43478ace0414380904b0739040e0ac810502ae0adc13e81bf06120d1411086f504960c2c0818e03029239721a2c0cb02ae0414110820d06750bb6065820d05d90cee2df84210a5a0d8c32d433787b200fc2309134854335446af82a11ad90cce0e9847e8663190c2308545065f0c740098f84865b193c15e428586f6405c14242eb8a8a1704175432ba00211fc75b87b31ecd0ca66c08d65055e35e2190cd791aae00bc6c0407f80fe139a18fcd651af20a846ab431d8a8e0d441df431589aa3a147d342e58a1a1bf42c141c183820b947fb430d87f60ff4704430b8cb610542964309827210da043c0870cc10bbe28784150c7104e6029813883df105c1844139886a10c417781ef041a14f409c4309860a0c7a09cc10502720c1e379804c83df10d4015843104fa0bbc29e830f06060b8c0f7865c85c7129418f82e30bc507be08287930f86388c0f743038de6160a177c105081e196c29682ef0603092c28a82f5818e0d1439042ef820a00ac296853d041a16fc21083630cc10bb62b386fb20b61772152c56b07c10a8e28d80a710624462133c521229d0216042873304cd09e60b08d60843705841608d5e83db07b410d847b08ee3992117c22f04f211ec2408e0c84f317f46ea422f9c22387423c8ddc824704d40b1411f8246047c09a8dcc845b01bc6a082c305821c4a087c235021d08ae670821f19c508566c2802f1ab908466bb8d53054a3582087c10f1aa506c66c78d91005e364a03cc0790361083e316868883e307c415782a11e3107c679d82a51e2907be379873683b335ac6bf82a11ab9071e01d808e83630f6c1df417f8f4202e429082652249059e0ac802a82bb14846da412d80120d6a08ec5b3023a3bc42408f02823b11e42e340eb85660cb205bc3c7079635c2052c3c519b9028e0f881788143058c213817880a7014c041c15d020901d61a1908103c61dea035c0011a45014e0ae804780ea071c023821102ae141c1768053027a020c0358641014a05bc06185410e4101ae108807502ae011c28382ed064e08ac096820f0546348c88180b680a7084417680750456011c283812d02ae071c1078053217601aa029c0dd04220bb403a822b008e141c0968157038e083c07380a308620b1c050832700a603ac1868d23023a06fc8858278823b0d241d580bd06da0de402e40eb8836348a029c0a3064e01d41158047058e028410882ed0a0e04b40ab820f2206014c20d80b781d63782029d03301460c9c03a822b008e0b1c05081c7014a014c30d81350cbd028e037821105da01d411580470a0e04b40ab81c7041e01ae19382a31a461904052806a80eb00ac0e382110c9208b40b4850e808f059c108815702ba071c01580470836029403a908d0e861c9c15180c30112192203ac15d005608440ab80470836083c0b382ed038e0c9c0d88075017a02946c6811d19e101d610880890ba9011e107821102ce055c176815d038e0c9c0d885d502ba071c108815700560c9c05180a502ce083c04480751fe605fc02380b719a501d60b3808902ba071c108815700560c9c05180a5041e01d405e8d8a80eb01d408e8cec8147) (q (ReplayFast.packedGroup 6 0xe01080031aca35c41568d78800703b4090802106520c7c2bb8d791aca379c83480f70006049c23b82328243351c6bc802106520c7c60881251a0a035419b82548043008419c8121064104b630a816d054a084a090c0d30c3e057c8ab4105802e455a014c88701f204140a4800b00123e1429b854506aa117c09e40218042355c6c085770b3a00a479b83588053032c2bb8c1122ae3e4407c800906b6056c1ec80dc8043355c6bc821f1ae230440108003092a00a42d3847f020a3e1400481488053032c1ec8332804335e410f8d710b5e04840659001025a03e40148020825b08cc3d9847b1a3504862d7879120020082082c3310e1101a61ba83730a8a04b202ac259050e2e0a023cd7f0566011c082812100d23cac15681f100aa3cd2034c2af005e087c7858f2100ab00dc74e806900aa12842a180d1046504866b582af1b09041602382b300de073410a81cf0a8614fc01a80f1020a15847508d0b03d2048468f41cf81f2011c03781cd2002361410a8d3d0052068c69741cd9aea05f610f8d84808f05f48ab80f9047605f4037804701963e442518009039a44d46ae8d1f048e04846ba8d0b0c3204d41fa417d80de011c6b582ad01da35d2023c17d0646011c6bf8d5d048e187c6ba4047808e05f60be82b300de07646f38127037d01360268b81053a2caa0e2c2bd10aa0aea0ddc19b20de03d20d5ca6d0de62a320d4d0d101b9067637b8a32808f011c7c8419b832e030c44341979bce0d5422883570a8a3cdc07a419185820afc016418d8566058478e418980de01fa0bfc0cb07de137406e407f854201fc0b9c2a11aa60a546b041718b36187c0b8817300de35d20b9c1710b3605cc0bec06f1afd05ce0b8859b055a01bc6b5417180de014c2cd861f017202ec29f859905661b946bd416d866a15940ea416789ae03720afc0f901b90576699873b0182338c66b81a319b100ce0bf803280eb01d4019415b82ba00ca0acc2670065036606c803280cb01940194025804a00ca00bc0170065055e3bd803282a7104c01941518f4a00ca05cc0b9006503160628032829308c40194145852200ca09ec783006502ce0598032825f1e9c019412b8f5600ca093c4990065044e3d18032822345840194035806a00ca085d15f0065041e7cd8032820b389c01941039fbe00ca080cf73006503e6290803281ef13dc01940f38a4600ca078c15b006503b6219803281c310bc01940dd8a6600ca06dc53100650356297803281a713f401940d189f600ca065c4f90065030e3d080328177079c01940b58da21b342bd40ab94321bbc50d40a980a60ada003c059000d027e29f81190d1a047204ec7150b5a398a04bc3af0225024e25c81a70342395a023c00920dd00ce08280470065022e02f8f8c810f098c3c28b76810719ec69a86ab00e501fe15682471a9d01ce42d817d077501b67c28112805b01b4041802c80db26cc036800f136901b63798083133101ae4b6845b1379013614c82ab16a1010e29e8d6c806700140af4031a02e03d2015c2b506b9009e03f81c4800b05640158031004e055c109831b030e010c0498097026a04ec01980050a0e013403685c300e6021c03581f50116080c05a8571044e023c7bb85a70a8a042c33582b70d8501ae043815702b200c40138187009a141c0198005008604d404b8093042601b42e18073037e01ac18d82210b2e055426d8863206a15b430880d11ecd021e0ac802702ae00c40c3804d0a0e00cc0028043026a025c049821300da170c03981bf00d60c6c09d834b07d6088431081f7015501ce18d852507a2157c0f2808b205a0f7c0bc406d82ae00c40ac80f88087055c0ac806d04da1eb4018850700da04f41648043004e055c10982cd02b200cc002826d0596027430882090be6186c7e082c701522d6480b8087111e01cc068859707c9021e0ab8159006201b41368027000a0b1c0218507006604f416482cb013a186c2f980a916b2084c16686110412064484d90568087055c018850702b200cc002802700da09b409e82cb059202748868149013e0d34021866520960ee430d81fb0be61eb4163808701530adc0ed409f829200c4283806d027a0b2c013803302ae027c1f784e101b615c4109409f80620564400814902ae141c0198005004e01b4136813d05960b2404e834b221a084c30d85eb03f61eb404382b71a1d027682990d1062606741a6821300e6052406d857080e704140aa8597040e0272036c03102b200140368349069a3f8c0788137004e00cc2838157030e01cc86883f309ca084c18d8f8f03ea0552039c349069a03c406a80d321763f8c1a581050bd61eb42e1807309be05440a9871703f2021c04ec293056e0172043c563051901ce13282d502aa084c0fd8023981e008c41a406d809a42ec0ab803102b2061c00286ad0f5901ae065862e809b055c0188159030e001416387ac804f00cc0188099004e17ec0ce4027806200cc00280ed0132009c1a683491fc63e7c10685fb0f9202ec039400582b2055c018804d04fa03b406e8099020a00cc2838005058214b4287820d0bf614641f9829f07721e5c39a812f024e0ae4159823501e6143429f886b0add00160ac81570062013413e806f0066350415e82b7063203b404c81050a0e055c0c3820d0bf61f24002830f20a60674171803f0f32) (ReplayFast.packedGroup 6 0x129c3798a0101c612fa072c5c3027203cc0aa81f301c903c606c8545018200142e181391f4e057c12d40d9818200dc2e1800f027203c47d380dd01b2154434186690d920ac433540f1827202e42e1800f01e60c6474280dd01e2426c43c85510d06405c33484650cd503c608180a281b303e485440c1806e170c0078139002e041c0f584dd01b1021606080370b86003c09c80d302be03742a184dd010a07ac06cc7c90cca036407886690cd615441128213062e052c07a90572109052e0328f7700c60a32098c31701a60fcc310813b03ee1f82078c67f0d06033410940d981a603743e480d90425021609c80d301ba142c0af8005006e170c007813101e20212098ca1b17162de45c18131223210ec7aa4085800a02145088b7115ee0c44363408589ea04e406980dd0a1600140428a1516f64464120873f15761ee4106905b14dd021621d808513ea2be4098833d223103c61588214818304e400f80370272030408387c9020e03cc00780170a8604e437989c712a626fc4af814f02d2260c06c896e8183003c09c80d3000a057c2a1802d001e1bcc4a989c7051626fa00fc0d300a6007c06e40bb9f4e037201bc053006e04e406980dd003e003c05c800502be150c3798305132a254c33c8299033206d47c089c6806f04e401b804181a6057a01bc041006e170c00786950272150c05d80190f1a03c41e0810706920d3410683430236052c1cc806720ae0004022815d02da4344308819f009e162c0d7404f839e0304707804f1bb506be2b482d7034620347e381af1bee030476941af84860b120cfc2d9034636cc6d884791b3105b6179813520fa0924310862d0ac9057600780a903b5052e09c85c3006e02ec3c680f1069a046c106834301ea21cc80b8eed0d1e1a4c054862d05e6094409a815c823707cc40080f481e303c42e18139006e02ec3c680190172003c10681011dda1a3c22e869321363a94081835d0c4211bc10081f720550406305811a81e3170c09c80370176003c10680a91eea3bb4404811a8177170c09c86690d9201ec2c080bb2136040c06e84dd01e212a405440f1817619a42c085c30d92033432580a8819b15540b640bb8b861b24334800f0272182c10680530c423a4c15b810707d608fc36280f3019901ee2e1800f027205e41d4907900b2001c310820d20623a4c028c10709ba0402020c0370b8604e4020883b023203cc083812f00a219a48a480a280a300640cf878c8083170c09c804106f641fa020c1390172170c364866901760dac028817900824402028c139017202ec1b586690b861b24061801722923fe4020c0f106360adc0de823f047237f201bc5c30272086c03d866903ba160401b80f500a601040cf815f06d63e9c0a582b7216208e41448212808304e40ee807b0cd2160402880b30081014605e8c6b00a1067e41d811900a3040c07980dc8083003c2a185c30272086c03d81dd006e03d40cf822100a2010410b81ae844304e403d866903ba086c029821300a6160408180dd0f9212a415b40378cd2160409c803702060374029822083bb086c2e1813902f20ea402c8053206240cc09582b680f7170c09c807b02be1a040298fa7044e05e41d484c120620dec0ee904b042641542c38528844f01ec34085c30272089c2a3857d0f75089e03d80170272030c38e815f0b86014c7d3821b0d7616ec1ae80f518d600fc1bd905522460ada03dc5c3027200643c6822701e6041c09785bb00f60d72113d0070272170c029878d0032086c35d80b91f4e037411088732136089c85f8212844f0d74745846e844302e410982b70f923e042dd421b8b8604e47ba86c901a6057c06e90070f1a014c0ef8212809f013c23c84d9084a385a0efc6210f9210b40ef84270215085e39d8d351a6611ec0608cd4840f02f4103873a842b3dd4364868304b506d637981b51305059e4c286f3132904b630d85bd0b6e04b426e816682fb05f410f847b1a3107be69981ef0e75081e379886c840b01fc17480f4840703e423841f1934a177c4aa41ef818208aa0b3c5b70c3e059c09641cb882a04fa0d7cce91aea030467d40a5879202920adc68d0b421a24316828281f70644026c40f01a6057c02981bf0a2e103c069804d16de266c1618143001e170c00280dd01722e0c50984df09ea093409880ff06221cfc3a087450e8e20dc39a87810e1a211407d8f8105d62be413082e71656056c37686010c42176436c86310d961b04237826b04e2158c09b900882b7003c5c182e709ea0b0c33786690c621b641e1870b08ea134207dc0ff16f610ec2538199090a19bc1af80fa8287050c0028a1282872e0425780ff09962dec02a87f515f20a9c0a1404d837e0c140ad81ef228e1cfc7a6875b0f261bdc4de8bbd0de62f9436690d905f6372454585d901120b847ca8e33039612940268ad7035e13a458c41ef8dee079e0028a3282b7003c002815b03cb1bcc51a415b801e06fc75d840f017207947c0824d1e9a1e4c0078305094a056a0f2c00f03ca1bcc5ec41e5881e09343a0870d01fe0c1428b843b094e0664242866f06be03ec161820483b30044379886d003d073e0e78f2e83ab11043128152839f3c7c23c8e6c839b1bcc4a9415b8de62c6a09ecd171a2600bc68c4125857235dc3598d42824301bc02a821b027d008616a844f0389))) (q (q (ReplayFast.packedGroup 6 0x185c01380130a7e1ecc021401381f2139c0e986c90d8a004c0544027981e30140178c0c8027124419290ef1ecd000e00680e3007e0064014813709ca137426b84e1001e038c00880ed0272400430f803b01161874168820d0006009c18b884300d600a4008813709ae139407684e109ba04e4800803b01160b44013831710860bf430e80e3041a003430f840f008604f4119820300260efc2a390ad0fc63a2c01c82351a6900e606b80fd21ce2d2a00cc011027200e480080190076022c168861d01c6187c27284dd09ae138401480ed081e04dc6e48027027e015416982fd02f6439c092804794921bcc50c403b81da04e47bf80131c5500e600680e3007d006600680e3007e006407180d30072035427340398c3e04e4800802280330064014800d01c603b409c84d509b6138c09a803b0f1600fc01c805f06e2187404080030c3e04fc0438055021e035c05381b1079633ca01dc00d01c600fc014813709c6038c008813920020e6c7c28545041a14f4856911b0fc6020c15d84cf0b3d00660148019008e10fc231853f01c604e471e803b00c6010a023c0d501ee00a400680e3002203b409c846b026a139c10686cd016a021c0018c0507962fda00cc00d01ee038c014801908d604e406a862709ce1b340778539052e01b200cc139087e14fc1ba80970c320062014c029001a038c00880ed0272011c02d861f041a025c80087b300c612447c280f90a9e034c030869100f2026c273807705aa0822030c0d302163e2c16482cd00fa082202dc1390c26182c3da8096808f03b407181630052003400881390c3e083404b9001008e1a44129810b025619f405440478272038c006861f012e4004008820d0c2e03b4023847f00b623dc08582c91ec1011e09c80e3008d00a6071813900520184023c617008e1b940c9406b801a038c0768139005a07c40b380df01fa04f2030d0ef0012002c00680e3002207a47fc831701b603e407681390c3e185c04b90010a6e12448478208805300340718139005201840b1881b007d0186004800d01c6016c13b8ff880b704e4101848f007f187c04b40298012003407181390a7e0dd40f482b30422058c30c86bd0033372401d400d803200fc006401981da04e401488870a7e038c8378359105616046e4803b0d961b0400c8277008704e415980111a2e03fc021403b856609e402a400d81da04e401488870a7e038c0088009007643bc0f4810b02c60b24166800d06a603ac0ea8565203e0822006c03b04da034c005800901621dc400680ed027200a406a835500c2151c31583bf1f1500a6076813900b6052401d80ed0272016c0a4800b01a61dc406a80e3021604ac13682cf005200941aa8547077e139c030849302c6028415e406181c604e40768de7224a000c1c98791081e011c3608109027e021c02a80731a5a0edc3728ce71afa0a8c0e184b2804b10fc1cf8025024e3fe40ac8fea80b70354069813901da1e4400881370ac209543848643028210fc073854500d6139c16a82db00b63ffc24e900104a6022202dc2db05aa038c008813900f6016c03080898c2e082203dcf85022a049c14082771a1d01ae2a284e5063a0cbc81b8013037230740a28fcd05b90046029807b01da01ac2078089002221b450882f513cd0046063801101931bdc0e44011801e1bcc00840c780d603b4044807b081e031c39087c301921bdc5158e2313e1032600787210f861bcc5168e2313e5022603d8a13033a01ec00781e480f7014c188806b081e147c03d8f6d21b221b437985d080f701ac072851f00a60c44076840f04e63db43958a4d15961bcc04485d10192003c393807b0f323e52072c40f0622439a035c06b01ca014c4a140e581be01ae076802d00a6039420786f700d6003c076802d081e1bcc4b7845b137d0396207896108b6266a071c13900dd036637b805310d9010e02180ed01be185c06c8d7a81bf073437b800f12a1010e02980ed142204e420780430c3a083450d80030bbe275a06cc40f0086083437982a9146a28b44f286eb08523efa061c0fb1ad903061598041808214fa05fc179033603d2051c0f90a85028634282b6812b007c0a3802c811b3a4c7528688810b3e9c0af407b83920aac436403d87fe380201bc3fb0806380a018cdd31c06023420a80de803f014c01b813901720214061812f05d61b7c26e84df003e3dd4334815304e209ac2b180c1026e174a00fc139025e03cc16380371d5e137c06180bf0dbe0bac2e1800f0062159405e821305ee025405184270216007c0c282df0d7606dc137803d01420e6400081d91c0e047c049403d89be09fc13d82dc803f0bdc2e181390146109c08584df006e003c36486b503a200f413480f3017a01ec39d80f300221bcc103801e80f703cc05e8399000208bc0f68219009a0ff40d18edb0c8a11ec7294031827204bc07982c709ba1b7c06182eb0b86003c31080c101b20834080807b0062426c21381fb0266078433e810a81b3084c04a81df014500c62e1800f02720c5c10681012136165408680310411030609c85c30c421a0c2b1909b054a173c08d8213062e082482b8030810b021401b85c3001e04e406080d90a8a151c0788f750cd20a3c158868504ea09dc138826b0a8603947d3907901ba15f438e84df0c4206cc3068ff503ee14d416e80d7026e) (ReplayFast.packedGroup 6 0x16c00f8001000a011c001820d11ee004400a906b00960af4215818f0daa17d40ad8037041e16e408d40158022011c106805b003e001400a80170096015c00088f7001214fc00186d5019e02341ae8027006a01c200bc057000a3d7c0008047041a23dc71e826d045240bc16885f5009d005600080090006219a008c001008e083447b8009002a016c002813306820042009c003005a009a008c01f0002000c07a88670c2a41ac15e803c8003034c001805509b6137407c8001003e005c008806f002604b4364803301e9004e00f8017000615242a885571066186c1f980c5026a01a2000c05501f214fc26e84db0026061c00780030032154400e879f00021854017861b10c6408c024803509b1007603783730039000602a805f030e011c00c8551000603e429f820d09ba01d426d879f20f200042a680351a69000602a80f9030e011c00c8551000641e426e866500be04fc29f820d00ea004c1e08005001e03d40ca83410002019c0268045057604c430883eb0086067a02fc0f90a7e13740c3800300ca03d4090866520ad013e00182bb053600da024ccf51abe100c6b94043809e162c0214013800a000c05d80050026000c8688fd700be03e4099853f008e083426e807510c6137c26d8ec703ea119c0fd81ff1ebe061c07a8577026a04ec16e86a10092031400e817100d305dc75a4049803e0d240e2866700920472009c0051ebe000c30d810701f203d402f801280a3034c0584047800a014c02380510426000c3e48150808f014400f8053001e011c3ec80618396021a023c05300a2000c042853f003e02f400780610426436467a81950682375c07f80ab0dee011a030c1c901b21bdc030894280a3014c05e800f000601bc0348051032233d46b986050e560aa46a0801701910146001805080d33f8400c8053001e000c0c880690a7e3adc0c6406980a603e400180ba80c302b4395403b85760a6c3468119007d00b666f80a519ca02dc6ab4023821604ac15e8482802f008c00b800305e1005e0018017005a00ec1b9402d804602fc7e1801780a601bc00180170182030a011c06f0d7e0184016802322ae0acc6b0406180a6016e07c80558006001405d403d885600da01dc551003100de007803b1dde00dc77e403b861a00f477a4035894e12bc0d6814c8027004c00c4023804606fa016c53f006a150a011c161001d0066029802d0032000c07a802300aa16dc00ec00301ea041c00e80f9024200ea02ac00301ea00a42bb812d0b89012e14d82bb013d008e083802d0032000c014805301ea16e42bb802307be0334025403b8a7e45642a1402d807600b4028c0cb01ba014c025c7c904250126127842a805b00ec065815f005900be01d802e805b001401640418902062c1fe8e0a8073396c0ba8ef6805b00ec016802f809200ba016c19506820104037803b00320ea443c9057005a082c025402d803201040ca8341007601bc1d4887920ae0d2c29f802d1dca0da401c404d841a012e0298343005a14fa021c04f035e068c25782431da90106106806f02a2137401d832701e6199403380451002415c05c879f0196057c0ca83410a7e00641e08075001e007c0f58187000203342b2911b0b1216e4020819f012a013c0d181af048612da01dc0e100dd00b625c802d034e069474080af1cf900b6016809303423b8423c8ed6805b3af475684791c950066021802d01c200641cb817e8033010c016804b0696008c1b585ab0031008e0658335077204a200cc02d003e014c025854d0076343c15e83490696010c0898663069a0384065802321a2414c00c836f0b49008e016801f00a6012c2a6803b1a1e0aec15e821d00460d241a580430226198c1a683dd0aaa169c1b7804d0036112413280f30bca07143f782d3221d013668785a50579012e01680510087215c016805300860264070821302f20d2c1f585650c41010e01683970b3a03840658043066a17ac7a44043872e03842b98110808304d409d832c807700b401d80e1019616741cb8579066a0ee47a481e302ad00ee025803b005900fe0eb8d4c807703840bc834b069a0da47648039a1a20542016c06f005a04140018178805f186c088402d820a000c065802f005a16141b481a8805b15340179001019600cc016815f0f6500ce0af847e805b34cc0658d35016600b2017c54d20023c1c69983e91a6a087c607802f00661a6423f81ef02fa114a019c54d043e303c019402f82ca1eca016c17d046500a61d5807e804f014c043801f000600b402082b300de35b4160800e8033032c22e8f77066a00541dc90fc802715447bb400f801e1a5400180d300a6057c29f86f70285004600f80030031003e008800f0006034c06e80a30022007c00184730026006612b81888027004400f82b30022000c00f80130186007c0374013800602e40098f8101a6037400f87c91d5201bc00180b900263e040028053001e06ac0e0801900a62be40b78d2680331bcc3a48a34802711cc00f82b3002601a400c8003003e0bc200cc01f08e60acc00980030b7a186c0624013803e000c12b806f02e500460088053170100460f386f317ca26f40688305030e2ef402680110de62f9486c8a8b0e423ef2008c0031e9a3da40af8bdc801b09540854003800a014c30f80e30272004400680290032000c04b900101a6)) (q (ReplayFast.packedGroup 4 0xbcc008804705760c5c10e8dfd041a0004004806306de0db447b80e920d6033c3f5835d1c7a17fc0094015803e001c15d82bd043a0bcc023820d0016000400280d300b63ddc7bc87ef003a1792008c0d30029001e005801f000a000c0038085008e0c5c80b80110266024416882848023405c02383170daa3f9c2d3820e800f002c31e801f053600140018017000e00447d49061010a14fc346803e800f0014069804700063d7c02c88fb059a08240af8006802f002c0698047059207fc008801580b223ea008c01f05360014001805b0a7e0464346809d02460172005c01f00b6005c00a8011000a011c001820d0032002c15e842b006e18540fe801b019e056c0c081e902d5006e11186d48017011c1068017002a000400280d300060bcc47d800b0036045c00ecfe521f1006e10e82f30002003c02380030daa1fbc0fc808100c23022005c2f3019e002c2cf80510e5e026c81e81c68017002c00d81828033007c02d8017002a00440008005008e000c7af81f503f604cc7eb86d50046033c00c82bd046e40ac11e906b048a00ac010808e8033007c02380031fce21cc10740178a7e0004002800f00060aec14d81190d1a027401c80171ebe00ea00bc04100620ff472e4015808e000c16482d305aa0c5c0bd829b03fe080401b40118012) (ReplayFast.packedGroup 2 0xa6002c0078001000e0644037800500060b3c17d82f3001202fc7c88189031a06ec0cb8255004a14fa004c001000e01bc069800880170004003806f01a6002c004c009000606ec014815f04ad002e003806f0002000c05f8f91031208140064007802a002c00f8007057a))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok26747 : (runProg 6 (evenMask 217) (s26747,get4 s26747 0) p26747).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H2_R1.H2 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z4 := (m.upC 0 0 [1, 4] (by decide))
  have Z5 := (m.upC 0 0 [1, 8] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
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
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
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
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z250 := (m.upC 5 0 [4, 7, 21] (by decide))
  have Z259 := (m.upC 5 0 [7, 1, 21] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z303 := (m.upC 6 0 [7, 4, 22] (by decide))
  have Z304 := (m.upC 6 0 [7, 4, 38] (by decide))
  have Z307 := (m.upC 6 0 [7, 2, 38] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z351 := (m.lowC 6 1 [7, 2, 14, 22, 38] (by decide))
  have Z357 := (m.upC 7 0 [6, 5, 39] (by decide))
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
  have Z462 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z473 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z503 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z515 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z516 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z517 := (m.upC 10 0 [11, 14, 2] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z520 := (m.upC 10 0 [11, 2, 26] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z538 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z561 := (m.lowC 10 1 [11, 8, 14, 26, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z563 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z568 := (m.upC 11 0 [10, 9, 27] (by decide))
  have Z569 := (m.upC 11 0 [10, 9, 43] (by decide))
  have Z575 := (m.upC 11 0 [10, 27, 43] (by decide))
  have Z581 := (m.upC 11 0 [9, 27, 43] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z637 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z708 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z709 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z710 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z711 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z745 := (m.lowC 14 0 [15, 12, 10, 6, 30] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z755 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z756 := (m.upC 14 1 [15, 10, 30] (by decide))
  have Z757 := (m.upC 14 1 [15, 10, 46] (by decide))
  have Z758 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z759 := (m.upC 14 1 [15, 6, 46] (by decide))
  have Z760 := (m.upC 14 1 [15, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z806 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z807 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z813 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z819 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z828 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z840 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z846 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z872 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z875 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z876 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z897 := (m.upC 17 0 [19, 25, 1] (by decide))
  have Z898 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z928 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z929 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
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
  have Z993 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z998 := (m.upC 19 0 [18, 27, 51] (by decide))
  have Z1004 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z1010 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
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
  have Z1118 := (m.lowC 21 0 [20, 23, 17, 5, 53] (by decide))
  have Z1119 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1121 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1122 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1124 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1125 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1127 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1131 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1133 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1134 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1135 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1136 := (m.upC 21 1 [23, 29, 53] (by decide))
  have Z1137 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1146 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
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
  have Z1182 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1183 := (m.upC 22 1 [23, 30, 54] (by decide))
  have Z1184 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1187 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1192 := (m.upC 22 1 [18, 30, 54] (by decide))
  have Z1200 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
  have Z1229 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1231 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1236 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1242 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1248 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1260 := (m.upC 24 0 [25, 28, 8] (by decide))
  have Z1261 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1281 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1286 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1287 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1292 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1299 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1328 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1333 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1335 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1336 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1337 := (m.upC 25 1 [24, 27, 57] (by decide))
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
  have Z1392 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1393 := (m.upC 26 1 [27, 30, 58] (by decide))
  have Z1394 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1395 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1396 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1401 := (m.upC 26 1 [24, 18, 58] (by decide))
  have Z1402 := (m.upC 26 1 [24, 10, 58] (by decide))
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
  have Z1415 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1416 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1418 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1419 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1421 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1423 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1424 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1425 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1427 := (m.upC 27 0 [25, 19, 11] (by decide))
  have Z1428 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1429 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1430 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1432 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1433 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1443 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1446 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1452 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1460 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1462 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1464 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1465 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1466 := (m.pinC 28 0 (by decide))
  have Z1467 := (m.pinC 28 1 (by decide))
  have Z1469 := (m.upC 28 0 [29, 24] (by decide))
  have Z1470 := (m.upC 28 0 [29, 20] (by decide))
  have Z1473 := (m.upC 28 0 [30, 24] (by decide))
  have Z1477 := (m.upC 28 0 [24, 20] (by decide))
  have Z1483 := (m.lowC 28 0 [29, 30, 24, 20, 12, 60] (by decide))
  have Z1484 := (m.upC 28 1 [29, 30] (by decide))
  have Z1485 := (m.upC 28 1 [29, 24] (by decide))
  have Z1486 := (m.upC 28 1 [29, 20] (by decide))
  have Z1488 := (m.upC 28 1 [29, 60] (by decide))
  have Z1489 := (m.upC 28 1 [30, 24] (by decide))
  have Z1490 := (m.upC 28 1 [30, 20] (by decide))
  have Z1492 := (m.upC 28 1 [30, 60] (by decide))
  have Z1493 := (m.upC 28 1 [24, 20] (by decide))
  have Z1495 := (m.upC 28 1 [24, 60] (by decide))
  have Z1497 := (m.upC 28 1 [20, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [29, 30, 24, 20, 12, 60] (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1502 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1505 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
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
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1593 := (m.upC 30 1 [28, 22, 14] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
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
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1801 := (m.upC 34 1 [35, 50, 2] (by decide))
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1820 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1823 := (m.upC 35 0 [34, 39, 43] (by decide))
  have Z1824 := (m.upC 35 0 [34, 39, 51] (by decide))
  have Z1826 := (m.upC 35 0 [34, 43, 51] (by decide))
  have Z1829 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1830 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1832 := (m.upC 35 0 [33, 43, 51] (by decide))
  have Z1835 := (m.upC 35 0 [39, 43, 51] (by decide))
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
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
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1917 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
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
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1967 := (m.upC 37 1 [33, 45, 53] (by decide))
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
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1987 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1999 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2003 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2031 := (m.upC 39 0 [38, 37, 35] (by decide))
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2034 := (m.upC 39 0 [38, 37, 7] (by decide))
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2037 := (m.upC 39 0 [38, 35, 7] (by decide))
  have Z2039 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2043 := (m.upC 39 0 [37, 35, 7] (by decide))
  have Z2045 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2048 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2051 := (m.lowC 39 0 [38, 37, 35, 47, 55] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2068 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2073 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2096 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2150 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2158 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2160 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2172 := (m.upC 41 1 [40, 57, 9] (by decide))
  have Z2179 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2182 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2184 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2192 := (m.upC 42 0 [43, 40, 58] (by decide))
  have Z2197 := (m.upC 42 0 [43, 34, 58] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2199 := (m.upC 42 0 [43, 58, 10] (by decide))
  have Z2203 := (m.upC 42 0 [40, 34, 58] (by decide))
  have Z2205 := (m.upC 42 0 [40, 58, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2211 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2213 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2215 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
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
  have Z2246 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2251 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2252 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2255 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2256 := (m.upC 43 0 [41, 35, 59] (by decide))
  have Z2257 := (m.upC 43 0 [41, 35, 11] (by decide))
  have Z2258 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2260 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2261 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2262 := (m.upC 43 0 [35, 59, 11] (by decide))
  have Z2263 := (m.lowC 43 0 [42, 41, 47, 35, 59] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2297 := (m.upC 44 0 [45, 46] (by decide))
  have Z2298 := (m.upC 44 0 [45, 40] (by decide))
  have Z2299 := (m.upC 44 0 [45, 36] (by decide))
  have Z2301 := (m.upC 44 0 [45, 12] (by decide))
  have Z2302 := (m.upC 44 0 [46, 40] (by decide))
  have Z2303 := (m.upC 44 0 [46, 36] (by decide))
  have Z2306 := (m.upC 44 0 [40, 36] (by decide))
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
  have Z2328 := (m.lowC 44 1 [45, 46, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2331 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2334 := (m.upC 45 0 [44, 41, 37] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2337 := (m.upC 45 0 [44, 37, 61] (by decide))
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
  have Z2386 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2393 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2396 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2397 := (m.upC 46 0 [44, 38, 14] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2449 := (m.upC 47 0 [45, 39, 63] (by decide))
  have Z2452 := (m.upC 47 0 [43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2470 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50] (by decide))
  have Z2491 := (m.upC 48 0 [49, 52] (by decide))
  have Z2492 := (m.upC 48 0 [49, 56] (by decide))
  have Z2493 := (m.upC 48 0 [49, 32] (by decide))
  have Z2497 := (m.upC 48 0 [50, 32] (by decide))
  have Z2500 := (m.upC 48 0 [52, 32] (by decide))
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
  have Z2530 := (m.upC 49 0 [48, 57, 33] (by decide))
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
  have Z2587 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2589 := (m.upC 50 0 [48, 58, 34] (by decide))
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
  have Z2644 := (m.upC 51 0 [49, 35, 19] (by decide))
  have Z2648 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2649 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2659 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2660 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2662 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2665 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2666 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2668 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2671 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2678 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2705 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2713 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2714 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2719 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2720 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2726 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2742 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2743 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2755 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2758 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2760 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2762 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2763 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2764 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2770 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2771 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2772 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2773 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2774 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2775 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2776 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2780 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2785 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2802 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2807 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2817 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2820 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2839 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2840 := (m.sepC 55 (by decide))
  have Z2867 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2870 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2872 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2873 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2876 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2878 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2879 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2882 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2885 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2887 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2895 := (m.upC 56 0 [57, 58, 48] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2927 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2933 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2947 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2958 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2959 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2962 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2967 := (m.lowC 57 0 [56, 59, 61, 49, 41] (by decide))
  have Z2968 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
  have Z2969 := (m.lowC 57 0 [56, 59, 61, 41, 25] (by decide))
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2972 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z2973 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2975 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2983 := (m.upC 57 1 [59, 61, 49] (by decide))
  have Z2984 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z2985 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z2986 := (m.upC 57 1 [59, 49, 41] (by decide))
  have Z2987 := (m.upC 57 1 [59, 49, 25] (by decide))
  have Z2988 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z2989 := (m.upC 57 1 [61, 49, 41] (by decide))
  have Z2990 := (m.upC 57 1 [61, 49, 25] (by decide))
  have Z2991 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z2993 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z2994 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z2995 := (m.lowC 57 1 [56, 59, 61, 41, 25] (by decide))
  have Z2996 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z2997 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3005 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3006 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3017 := (m.upC 58 0 [62, 50, 26] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3023 := (m.lowC 58 0 [59, 56, 50, 42, 26] (by decide))
  have Z3028 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3029 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3033 := (m.upC 58 1 [59, 50, 42] (by decide))
  have Z3034 := (m.upC 58 1 [59, 50, 26] (by decide))
  have Z3035 := (m.upC 58 1 [59, 42, 26] (by decide))
  have Z3045 := (m.upC 58 1 [50, 42, 26] (by decide))
  have Z3046 := (m.lowC 58 1 [59, 56, 62, 50, 42] (by decide))
  have Z3047 := (m.lowC 58 1 [59, 56, 62, 50, 26] (by decide))
  have Z3048 := (m.lowC 58 1 [59, 56, 62, 42, 26] (by decide))
  have Z3049 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
  have Z3050 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3051 := (m.lowC 58 1 [56, 62, 50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3053 := (m.upC 59 0 [58, 57, 63] (by decide))
  have Z3054 := (m.upC 59 0 [58, 57, 51] (by decide))
  have Z3055 := (m.upC 59 0 [58, 57, 43] (by decide))
  have Z3057 := (m.upC 59 0 [58, 63, 51] (by decide))
  have Z3058 := (m.upC 59 0 [58, 63, 43] (by decide))
  have Z3059 := (m.upC 59 0 [58, 63, 27] (by decide))
  have Z3060 := (m.upC 59 0 [58, 51, 43] (by decide))
  have Z3061 := (m.upC 59 0 [58, 51, 27] (by decide))
  have Z3062 := (m.upC 59 0 [58, 43, 27] (by decide))
  have Z3063 := (m.upC 59 0 [57, 63, 51] (by decide))
  have Z3064 := (m.upC 59 0 [57, 63, 43] (by decide))
  have Z3066 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3067 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3069 := (m.upC 59 0 [63, 51, 43] (by decide))
  have Z3070 := (m.upC 59 0 [63, 51, 27] (by decide))
  have Z3071 := (m.upC 59 0 [63, 43, 27] (by decide))
  have Z3072 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3080 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3082 := (m.upC 59 1 [58, 57, 27] (by decide))
  have Z3087 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3093 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3141 := (m.upC 60 1 [61, 44, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3151 := (m.upC 60 1 [52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3169 := (m.upC 61 0 [63, 57, 53] (by decide))
  have Z3170 := (m.upC 61 0 [63, 57, 45] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3216 := (m.upC 62 0 [63, 58, 54] (by decide))
  have Z3217 := (m.upC 62 0 [63, 58, 46] (by decide))
  have Z3218 := (m.upC 62 0 [63, 58, 30] (by decide))
  have Z3220 := (m.upC 62 0 [63, 54, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3265 := (m.upC 63 0 [62, 61, 59] (by decide))
  have Z3267 := (m.upC 63 0 [62, 61, 47] (by decide))
  have Z3268 := (m.upC 63 0 [62, 61, 31] (by decide))
  have Z3270 := (m.upC 63 0 [62, 59, 47] (by decide))
  have Z3271 := (m.upC 63 0 [62, 59, 31] (by decide))
  have Z3274 := (m.upC 63 0 [62, 47, 31] (by decide))
  have Z3276 := (m.upC 63 0 [61, 59, 47] (by decide))
  have Z3277 := (m.upC 63 0 [61, 59, 31] (by decide))
  have Z3280 := (m.upC 63 0 [61, 47, 31] (by decide))
  have Z3283 := (m.upC 63 0 [59, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3410 := (m.bitC 8 5 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3464 := (m.bitC 14 3 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3514 := (m.bitC 19 4 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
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
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3679 := (m.bitC 37 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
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
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3814 := (m.bitC 53 3 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3843 := (m.bitC 57 1 (by decide))
  have Z3845 := (m.bitC 57 2 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3850 := (m.bitC 58 0 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3856 := (m.bitC 58 4 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3877 := (m.bitC 61 3 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3983 := (m.poolC true [7, 14] [32] 0 0 (by decide))
  have Z4006 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4007 := (m.poolC true [7, 31] [32] 0 0 (by decide))
  have Z4011 := (m.poolC true [7, 35] [32] 0 0 (by decide))
  have Z4012 := (m.poolC true [7, 35] [32] 0 1 (by decide))
  have Z4015 := (m.poolC true [7, 37] [32] 0 0 (by decide))
  have Z4023 := (m.poolC true [7, 41] [32] 0 0 (by decide))
  have Z4027 := (m.poolC true [7, 42] [32] 0 0 (by decide))
  have Z4030 := (m.poolC true [7, 47] [16] 1 0 (by decide))
  have Z4031 := (m.poolC true [7, 47] [32] 0 0 (by decide))
  have Z4032 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4039 := (m.poolC true [7, 59] [32] 0 0 (by decide))
  have Z4042 := (m.poolC true [7, 61] [16] 1 0 (by decide))
  have Z4043 := (m.poolC true [7, 61] [32] 0 0 (by decide))
  have Z4044 := (m.poolC true [7, 61] [32] 0 1 (by decide))
  have Z4195 := (m.poolC true [14, 21] [32] 0 0 (by decide))
  have Z4198 := (m.poolC true [14, 22] [16] 1 0 (by decide))
  have Z4203 := (m.poolC true [14, 25] [32] 0 0 (by decide))
  have Z4207 := (m.poolC true [14, 26] [32] 0 0 (by decide))
  have Z4210 := (m.poolC true [14, 31] [16] 1 0 (by decide))
  have Z4211 := (m.poolC true [14, 31] [32] 0 0 (by decide))
  have Z4215 := (m.poolC true [14, 35] [32] 0 0 (by decide))
  have Z4216 := (m.poolC true [14, 35] [32] 0 1 (by decide))
  have Z4219 := (m.poolC true [14, 37] [32] 0 0 (by decide))
  have Z4222 := (m.poolC true [14, 38] [16] 1 0 (by decide))
  have Z4223 := (m.poolC true [14, 38] [32] 0 0 (by decide))
  have Z4227 := (m.poolC true [14, 41] [32] 0 0 (by decide))
  have Z4231 := (m.poolC true [14, 42] [32] 0 0 (by decide))
  have Z4235 := (m.poolC true [14, 47] [32] 0 0 (by decide))
  have Z4243 := (m.poolC true [14, 59] [32] 0 0 (by decide))
  have Z4246 := (m.poolC true [14, 61] [16] 1 0 (by decide))
  have Z4247 := (m.poolC true [14, 61] [32] 0 0 (by decide))
  have Z4332 := (m.poolC true [21, 35] [32] 0 1 (by decide))
  have Z4351 := (m.poolC true [21, 47] [32] 0 0 (by decide))
  have Z4352 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4362 := (m.poolC true [21, 61] [16] 1 0 (by decide))
  have Z4363 := (m.poolC true [21, 61] [32] 0 0 (by decide))
  have Z4378 := (m.poolC true [22, 31] [16] 1 0 (by decide))
  have Z4384 := (m.poolC true [22, 35] [32] 0 1 (by decide))
  have Z4390 := (m.poolC true [22, 38] [16] 1 0 (by decide))
  have Z4402 := (m.poolC true [22, 47] [16] 1 0 (by decide))
  have Z4403 := (m.poolC true [22, 47] [32] 0 0 (by decide))
  have Z4404 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4414 := (m.poolC true [22, 61] [16] 1 0 (by decide))
  have Z4426 := (m.poolC true [25, 31] [16] 1 0 (by decide))
  have Z4435 := (m.poolC true [25, 37] [32] 0 0 (by decide))
  have Z4451 := (m.poolC true [25, 47] [32] 0 0 (by decide))
  have Z4452 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4462 := (m.poolC true [25, 61] [16] 1 0 (by decide))
  have Z4470 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4495 := (m.poolC true [26, 47] [32] 0 0 (by decide))
  have Z4506 := (m.poolC true [26, 61] [16] 1 0 (by decide))
  have Z4514 := (m.poolC true [31, 35] [16] 1 0 (by decide))
  have Z4515 := (m.poolC true [31, 35] [32] 0 0 (by decide))
  have Z4516 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4519 := (m.poolC true [31, 37] [32] 0 0 (by decide))
  have Z4521 := (m.poolC true [31, 38] [16] 0 0 (by decide))
  have Z4522 := (m.poolC true [31, 38] [16] 1 0 (by decide))
  have Z4523 := (m.poolC true [31, 38] [32] 0 0 (by decide))
  have Z4526 := (m.poolC true [31, 41] [16] 1 0 (by decide))
  have Z4527 := (m.poolC true [31, 41] [32] 0 0 (by decide))
  have Z4530 := (m.poolC true [31, 42] [16] 1 0 (by decide))
  have Z4534 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4535 := (m.poolC true [31, 47] [32] 0 0 (by decide))
  have Z4536 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4542 := (m.poolC true [31, 59] [16] 1 0 (by decide))
  have Z4543 := (m.poolC true [31, 59] [32] 0 0 (by decide))
  have Z4544 := (m.poolC true [31, 59] [32] 0 1 (by decide))
  have Z4546 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4547 := (m.poolC true [31, 61] [32] 0 0 (by decide))
  have Z4548 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4555 := (m.poolC true [35, 37] [32] 0 0 (by decide))
  have Z4556 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4559 := (m.poolC true [35, 38] [32] 0 0 (by decide))
  have Z4560 := (m.poolC true [35, 38] [32] 0 1 (by decide))
  have Z4563 := (m.poolC true [35, 41] [32] 0 0 (by decide))
  have Z4567 := (m.poolC true [35, 42] [32] 0 0 (by decide))
  have Z4571 := (m.poolC true [35, 47] [32] 0 0 (by decide))
  have Z4572 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4579 := (m.poolC true [35, 59] [32] 0 0 (by decide))
  have Z4580 := (m.poolC true [35, 59] [32] 0 1 (by decide))
  have Z4582 := (m.poolC true [35, 61] [16] 1 0 (by decide))
  have Z4584 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4591 := (m.poolC true [37, 38] [32] 0 0 (by decide))
  have Z4592 := (m.poolC true [37, 38] [32] 0 1 (by decide))
  have Z4593 := (m.poolC true [37, 41] [16] 0 0 (by decide))
  have Z4595 := (m.poolC true [37, 41] [32] 0 0 (by decide))
  have Z4599 := (m.poolC true [37, 42] [32] 0 0 (by decide))
  have Z4602 := (m.poolC true [37, 47] [16] 1 0 (by decide))
  have Z4603 := (m.poolC true [37, 47] [32] 0 0 (by decide))
  have Z4604 := (m.poolC true [37, 47] [32] 0 1 (by decide))
  have Z4611 := (m.poolC true [37, 59] [32] 0 0 (by decide))
  have Z4612 := (m.poolC true [37, 59] [32] 0 1 (by decide))
  have Z4616 := (m.poolC true [37, 61] [32] 0 1 (by decide))
  have Z4623 := (m.poolC true [38, 41] [32] 0 0 (by decide))
  have Z4627 := (m.poolC true [38, 42] [32] 0 0 (by decide))
  have Z4629 := (m.poolC true [38, 47] [16] 0 0 (by decide))
  have Z4631 := (m.poolC true [38, 47] [32] 0 0 (by decide))
  have Z4639 := (m.poolC true [38, 59] [32] 0 0 (by decide))
  have Z4640 := (m.poolC true [38, 59] [32] 0 1 (by decide))
  have Z4642 := (m.poolC true [38, 61] [16] 1 0 (by decide))
  have Z4643 := (m.poolC true [38, 61] [32] 0 0 (by decide))
  have Z4644 := (m.poolC true [38, 61] [32] 0 1 (by decide))
  have Z4651 := (m.poolC true [41, 42] [32] 0 0 (by decide))
  have Z4655 := (m.poolC true [41, 47] [32] 0 0 (by decide))
  have Z4656 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4666 := (m.poolC true [41, 61] [16] 1 0 (by decide))
  have Z4667 := (m.poolC true [41, 61] [32] 0 0 (by decide))
  have Z4668 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4675 := (m.poolC true [42, 47] [32] 0 0 (by decide))
  have Z4681 := (m.poolC true [42, 59] [16] 0 0 (by decide))
  have Z4683 := (m.poolC true [42, 59] [32] 0 0 (by decide))
  have Z4686 := (m.poolC true [42, 61] [16] 1 0 (by decide))
  have Z4687 := (m.poolC true [42, 61] [32] 0 0 (by decide))
  have Z4699 := (m.poolC true [47, 59] [32] 0 0 (by decide))
  have Z4700 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4701 := (m.poolC true [47, 61] [16] 0 0 (by decide))
  have Z4702 := (m.poolC true [47, 61] [16] 1 0 (by decide))
  have Z4703 := (m.poolC true [47, 61] [32] 0 0 (by decide))
  have Z4704 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4722 := (m.poolC true [59, 61] [16] 1 0 (by decide))
  have Z4723 := (m.poolC true [59, 61] [32] 0 0 (by decide))
  have Z4724 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z4769 := (m.poolC true [7, 14, 21] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [7, 14, 25] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [7, 14, 26] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 31] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 14, 35] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 14, 37] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [7, 14, 38] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 14, 41] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [7, 14, 42] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 14, 47] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [7, 14, 59] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 14, 61] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 21, 41] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [7, 21, 42] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [7, 22, 38] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [7, 22, 41] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [7, 22, 42] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [7, 22, 47] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [7, 22, 59] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [7, 22, 61] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [7, 25, 26] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [7, 25, 35] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [7, 25, 37] [] 0 0 (by decide))
  have Z4830 := (m.poolC true [7, 25, 38] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 25, 41] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [7, 25, 42] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [7, 25, 47] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [7, 25, 59] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [7, 26, 35] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [7, 26, 37] [] 0 0 (by decide))
  have Z4841 := (m.poolC true [7, 26, 38] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [7, 26, 41] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [7, 26, 42] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [7, 26, 47] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [7, 26, 59] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [7, 26, 61] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [7, 31, 37] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [7, 31, 38] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [7, 31, 42] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [7, 35, 38] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [7, 35, 59] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [7, 37, 41] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [7, 37, 42] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [7, 37, 59] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 37, 61] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [7, 38, 41] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [7, 38, 42] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [7, 38, 47] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [7, 38, 59] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [7, 38, 61] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [7, 41, 42] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [7, 41, 47] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [7, 41, 59] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [7, 42, 47] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [7, 42, 59] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [7, 42, 61] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 59, 61] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [14, 21, 25] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 31] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [14, 21, 35] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [14, 21, 41] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [14, 21, 42] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [14, 21, 59] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [14, 21, 61] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [14, 22, 31] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [14, 22, 35] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [14, 22, 37] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [14, 22, 41] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 47] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [14, 22, 59] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [14, 22, 61] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [14, 25, 31] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [14, 25, 37] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [14, 25, 41] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [14, 25, 42] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 47] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [14, 25, 59] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [14, 25, 61] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [14, 26, 35] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [14, 26, 37] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [14, 26, 38] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 47] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [14, 26, 59] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [14, 26, 61] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [14, 31, 35] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [14, 31, 37] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [14, 31, 38] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [14, 31, 41] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [14, 31, 42] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [14, 31, 59] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [14, 31, 61] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [14, 35, 41] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [14, 35, 47] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [14, 35, 59] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [14, 35, 61] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [14, 37, 41] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [14, 37, 42] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [14, 37, 47] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [14, 37, 59] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [14, 37, 61] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [14, 38, 42] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [14, 38, 47] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [14, 38, 59] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [14, 38, 61] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [14, 41, 42] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [14, 41, 47] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [14, 41, 59] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [14, 41, 61] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 42, 47] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [14, 42, 59] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [14, 42, 61] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [14, 47, 59] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [14, 47, 61] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [14, 59, 61] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [21, 22, 38] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [21, 22, 59] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [21, 31, 38] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [21, 35, 61] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [21, 38, 42] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [21, 38, 47] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [21, 38, 59] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [21, 38, 61] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [21, 42, 61] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [22, 25, 31] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [22, 25, 37] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [22, 25, 59] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [22, 25, 61] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [22, 26, 35] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [22, 26, 37] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [22, 26, 41] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [22, 26, 61] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [22, 31, 35] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [22, 31, 37] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [22, 31, 38] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [22, 31, 42] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [22, 31, 59] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [22, 35, 38] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [22, 35, 41] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [22, 35, 61] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [22, 37, 38] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [22, 37, 41] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [22, 37, 59] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [22, 37, 61] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [22, 38, 47] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [22, 38, 59] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [22, 41, 59] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [22, 41, 61] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [22, 42, 47] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [22, 42, 59] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [22, 42, 61] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [22, 59, 61] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5590 := (m.poolC true [25, 26, 38] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [25, 31, 38] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [25, 35, 61] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [25, 38, 42] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [25, 38, 47] [] 0 0 (by decide))
  have Z5629 := (m.poolC true [25, 38, 59] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [25, 38, 61] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [25, 59, 61] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [26, 31, 38] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [26, 35, 38] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [26, 35, 61] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [26, 37, 61] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [26, 38, 41] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [26, 38, 42] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [26, 38, 47] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [26, 38, 59] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [26, 38, 61] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [26, 41, 61] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [26, 59, 61] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [31, 35, 38] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [31, 37, 38] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [31, 38, 41] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [31, 38, 42] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [31, 38, 59] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [31, 38, 61] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [31, 42, 61] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [35, 37, 38] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [35, 38, 41] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [35, 38, 47] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [35, 38, 59] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [35, 38, 61] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [35, 41, 61] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [35, 42, 61] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [35, 47, 61] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [35, 59, 61] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [37, 38, 42] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [37, 38, 47] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [37, 38, 59] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [37, 38, 61] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [37, 42, 61] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [37, 59, 61] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [38, 41, 42] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [38, 41, 47] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [38, 41, 61] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [38, 42, 59] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [38, 42, 61] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [38, 47, 59] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [38, 47, 61] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [38, 59, 61] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [41, 59, 61] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [42, 59, 61] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [60] 0 1 (by decide))
  have Z5960 := (m.poolC false [3, 6] [60] 0 1 (by decide))
  have Z5964 := (m.poolC false [3, 9] [60] 0 1 (by decide))
  have Z5968 := (m.poolC false [3, 10] [60] 0 1 (by decide))
  have Z5976 := (m.poolC false [3, 17] [60] 0 1 (by decide))
  have Z5980 := (m.poolC false [3, 18] [60] 0 1 (by decide))
  have Z5988 := (m.poolC false [3, 27] [60] 0 1 (by decide))
  have Z5992 := (m.poolC false [3, 33] [60] 0 1 (by decide))
  have Z5996 := (m.poolC false [3, 34] [60] 0 1 (by decide))
  have Z6000 := (m.poolC false [3, 39] [60] 0 1 (by decide))
  have Z6001 := (m.poolC false [3, 43] [12] 0 0 (by decide))
  have Z6004 := (m.poolC false [3, 43] [60] 0 1 (by decide))
  have Z6008 := (m.poolC false [3, 51] [60] 0 1 (by decide))
  have Z6012 := (m.poolC false [3, 53] [60] 0 1 (by decide))
  have Z6016 := (m.poolC false [3, 54] [60] 0 1 (by decide))
  have Z6020 := (m.poolC false [3, 57] [60] 0 1 (by decide))
  have Z6024 := (m.poolC false [3, 58] [60] 0 1 (by decide))
  have Z6032 := (m.poolC false [5, 6] [60] 0 1 (by decide))
  have Z6036 := (m.poolC false [5, 9] [60] 0 1 (by decide))
  have Z6048 := (m.poolC false [5, 17] [60] 0 1 (by decide))
  have Z6064 := (m.poolC false [5, 33] [60] 0 1 (by decide))
  have Z6068 := (m.poolC false [5, 34] [60] 0 1 (by decide))
  have Z6072 := (m.poolC false [5, 39] [60] 0 1 (by decide))
  have Z6076 := (m.poolC false [5, 43] [60] 0 1 (by decide))
  have Z6080 := (m.poolC false [5, 51] [60] 0 1 (by decide))
  have Z6084 := (m.poolC false [5, 53] [60] 0 1 (by decide))
  have Z6088 := (m.poolC false [5, 54] [60] 0 1 (by decide))
  have Z6116 := (m.poolC false [6, 17] [60] 0 1 (by decide))
  have Z6120 := (m.poolC false [6, 18] [60] 0 1 (by decide))
  have Z6128 := (m.poolC false [6, 27] [60] 0 1 (by decide))
  have Z6132 := (m.poolC false [6, 33] [60] 0 1 (by decide))
  have Z6136 := (m.poolC false [6, 34] [60] 0 1 (by decide))
  have Z6140 := (m.poolC false [6, 39] [60] 0 1 (by decide))
  have Z6144 := (m.poolC false [6, 43] [60] 0 1 (by decide))
  have Z6148 := (m.poolC false [6, 51] [60] 0 1 (by decide))
  have Z6152 := (m.poolC false [6, 53] [60] 0 1 (by decide))
  have Z6156 := (m.poolC false [6, 54] [60] 0 1 (by decide))
  have Z6160 := (m.poolC false [6, 57] [60] 0 1 (by decide))
  have Z6172 := (m.poolC false [9, 10] [60] 0 1 (by decide))
  have Z6184 := (m.poolC false [9, 18] [60] 0 1 (by decide))
  have Z6192 := (m.poolC false [9, 27] [60] 0 1 (by decide))
  have Z6200 := (m.poolC false [9, 34] [60] 0 1 (by decide))
  have Z6204 := (m.poolC false [9, 39] [60] 0 1 (by decide))
  have Z6208 := (m.poolC false [9, 43] [60] 0 1 (by decide))
  have Z6212 := (m.poolC false [9, 51] [60] 0 1 (by decide))
  have Z6216 := (m.poolC false [9, 53] [60] 0 1 (by decide))
  have Z6220 := (m.poolC false [9, 54] [60] 0 1 (by decide))
  have Z6224 := (m.poolC false [9, 57] [60] 0 1 (by decide))
  have Z6244 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6252 := (m.poolC false [10, 27] [60] 0 1 (by decide))
  have Z6256 := (m.poolC false [10, 33] [60] 0 1 (by decide))
  have Z6264 := (m.poolC false [10, 39] [60] 0 1 (by decide))
  have Z6268 := (m.poolC false [10, 43] [60] 0 1 (by decide))
  have Z6272 := (m.poolC false [10, 51] [60] 0 1 (by decide))
  have Z6284 := (m.poolC false [10, 57] [60] 0 1 (by decide))
  have Z6357 := (m.poolC false [17, 27] [12] 0 0 (by decide))
  have Z6360 := (m.poolC false [17, 27] [60] 0 1 (by decide))
  have Z6376 := (m.poolC false [17, 43] [60] 0 1 (by decide))
  have Z6405 := (m.poolC false [18, 27] [12] 0 0 (by decide))
  have Z6408 := (m.poolC false [18, 27] [60] 0 1 (by decide))
  have Z6412 := (m.poolC false [18, 33] [60] 0 1 (by decide))
  have Z6416 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6420 := (m.poolC false [18, 39] [60] 0 1 (by decide))
  have Z6424 := (m.poolC false [18, 43] [60] 0 1 (by decide))
  have Z6428 := (m.poolC false [18, 51] [60] 0 1 (by decide))
  have Z6432 := (m.poolC false [18, 53] [60] 0 1 (by decide))
  have Z6440 := (m.poolC false [18, 57] [60] 0 1 (by decide))
  have Z6496 := (m.poolC false [27, 33] [60] 0 1 (by decide))
  have Z6500 := (m.poolC false [27, 34] [60] 0 1 (by decide))
  have Z6504 := (m.poolC false [27, 39] [60] 0 1 (by decide))
  have Z6508 := (m.poolC false [27, 43] [60] 0 1 (by decide))
  have Z6512 := (m.poolC false [27, 51] [60] 0 1 (by decide))
  have Z6524 := (m.poolC false [27, 57] [60] 0 1 (by decide))
  have Z6528 := (m.poolC false [27, 58] [60] 0 1 (by decide))
  have Z6536 := (m.poolC false [33, 34] [60] 0 1 (by decide))
  have Z6540 := (m.poolC false [33, 39] [60] 0 1 (by decide))
  have Z6541 := (m.poolC false [33, 43] [12] 0 0 (by decide))
  have Z6544 := (m.poolC false [33, 43] [60] 0 1 (by decide))
  have Z6548 := (m.poolC false [33, 51] [60] 0 1 (by decide))
  have Z6552 := (m.poolC false [33, 53] [60] 0 1 (by decide))
  have Z6556 := (m.poolC false [33, 54] [60] 0 1 (by decide))
  have Z6560 := (m.poolC false [33, 57] [60] 0 1 (by decide))
  have Z6564 := (m.poolC false [33, 58] [60] 0 1 (by decide))
  have Z6572 := (m.poolC false [34, 39] [60] 0 1 (by decide))
  have Z6573 := (m.poolC false [34, 43] [12] 0 0 (by decide))
  have Z6576 := (m.poolC false [34, 43] [60] 0 1 (by decide))
  have Z6580 := (m.poolC false [34, 51] [60] 0 1 (by decide))
  have Z6584 := (m.poolC false [34, 53] [60] 0 1 (by decide))
  have Z6588 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6592 := (m.poolC false [34, 57] [60] 0 1 (by decide))
  have Z6596 := (m.poolC false [34, 58] [60] 0 1 (by decide))
  have Z6604 := (m.poolC false [39, 43] [60] 0 1 (by decide))
  have Z6608 := (m.poolC false [39, 51] [60] 0 1 (by decide))
  have Z6612 := (m.poolC false [39, 53] [60] 0 1 (by decide))
  have Z6616 := (m.poolC false [39, 54] [60] 0 1 (by decide))
  have Z6620 := (m.poolC false [39, 57] [60] 0 1 (by decide))
  have Z6624 := (m.poolC false [39, 58] [60] 0 1 (by decide))
  have Z6632 := (m.poolC false [43, 51] [60] 0 1 (by decide))
  have Z6636 := (m.poolC false [43, 53] [60] 0 1 (by decide))
  have Z6640 := (m.poolC false [43, 54] [60] 0 1 (by decide))
  have Z6644 := (m.poolC false [43, 57] [60] 0 1 (by decide))
  have Z6648 := (m.poolC false [43, 58] [60] 0 1 (by decide))
  have Z6656 := (m.poolC false [51, 53] [60] 0 1 (by decide))
  have Z6660 := (m.poolC false [51, 54] [60] 0 1 (by decide))
  have Z6664 := (m.poolC false [51, 57] [60] 0 1 (by decide))
  have Z6668 := (m.poolC false [51, 58] [60] 0 1 (by decide))
  have Z6676 := (m.poolC false [53, 54] [60] 0 1 (by decide))
  have Z6680 := (m.poolC false [53, 57] [60] 0 1 (by decide))
  have Z6692 := (m.poolC false [54, 57] [60] 0 1 (by decide))
  have Z6704 := (m.poolC false [57, 58] [60] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 6] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 10] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 57] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 58] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 6, 10] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 6, 17] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 6, 18] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 6, 27] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 6, 33] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 6, 39] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 6, 51] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 6, 54] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 6, 58] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 9, 54] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 9, 57] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 9, 58] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 10, 17] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 10, 53] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 10, 54] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 10, 58] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 58] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 57] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 58] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 27, 54] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 27, 57] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 27, 58] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 33, 54] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 57] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 58] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 34, 57] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 34, 58] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 39, 58] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 43, 53] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 43, 54] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 43, 57] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 43, 58] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 51, 57] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 51, 58] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 53, 58] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 54, 58] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 6, 17] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 6, 27] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 6, 33] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 6, 43] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 6, 51] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 10, 17] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 10, 18] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 10, 27] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 10, 51] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 54] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [5, 18, 34] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 18, 43] [] 0 0 (by decide))
  have Z6966 := (m.poolC false [5, 18, 53] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 43, 53] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 53, 58] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [6, 9, 17] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [6, 9, 43] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [6, 10, 17] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [6, 10, 18] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [6, 10, 27] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [6, 10, 34] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [6, 10, 39] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [6, 10, 43] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [6, 10, 51] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [6, 10, 58] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [6, 17, 18] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [6, 17, 27] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [6, 17, 33] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 17, 34] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [6, 17, 39] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [6, 17, 43] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [6, 17, 51] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [6, 17, 53] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [6, 17, 54] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [6, 17, 57] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [6, 17, 58] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [6, 18, 27] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [6, 18, 34] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [6, 18, 39] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [6, 18, 43] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [6, 18, 51] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [6, 18, 54] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [6, 27, 34] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [6, 27, 39] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [6, 27, 43] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [6, 27, 51] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [6, 27, 54] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [6, 27, 58] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [6, 34, 43] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [6, 34, 51] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [6, 34, 58] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [6, 39, 43] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [6, 39, 58] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [6, 43, 51] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [6, 43, 54] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [6, 43, 57] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [6, 43, 58] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [6, 53, 58] [] 0 0 (by decide))
  have Z7174 := (m.poolC false [9, 10, 17] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7210 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [9, 17, 54] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [9, 18, 43] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [9, 53, 58] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [10, 17, 18] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [10, 17, 27] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [10, 17, 33] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [10, 17, 34] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [10, 17, 39] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [10, 17, 43] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [10, 17, 51] [] 0 0 (by decide))
  have Z7315 := (m.poolC false [10, 17, 53] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [10, 17, 54] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [10, 18, 43] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [10, 18, 51] [] 0 0 (by decide))
  have Z7330 := (m.poolC false [10, 18, 58] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [10, 27, 58] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [10, 34, 58] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [10, 39, 51] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [10, 39, 58] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [10, 43, 51] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [10, 43, 54] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [10, 51, 58] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [10, 53, 58] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [17, 18, 54] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [17, 18, 57] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 58] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 27, 54] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 27, 58] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 33, 54] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 34, 54] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 39, 54] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [17, 39, 57] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 39, 58] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 43, 53] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [17, 43, 54] [] 0 0 (by decide))
  have Z7549 := (m.poolC false [17, 43, 57] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [17, 43, 58] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [17, 51, 54] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 53, 58] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7580 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 27, 58] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 34, 54] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [18, 34, 58] [] 0 0 (by decide))
  have Z7606 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [18, 39, 54] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [18, 43, 58] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 53, 58] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [27, 33, 53] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [27, 34, 54] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [27, 34, 58] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [27, 39, 54] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [27, 39, 58] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [27, 43, 58] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [27, 51, 58] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [27, 53, 58] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 58] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [33, 43, 53] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [33, 43, 54] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [33, 43, 58] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [33, 51, 58] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 53, 58] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [34, 39, 58] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [34, 43, 53] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [34, 43, 54] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [34, 43, 57] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [34, 51, 58] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [34, 53, 58] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [39, 43, 53] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [39, 43, 58] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [39, 51, 58] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [39, 53, 58] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [43, 51, 57] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [43, 51, 58] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [43, 53, 58] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [43, 57, 58] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [51, 53, 58] [] 0 0 (by decide))
  have Z7840 := (m.poolC false [51, 57, 58] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [53, 54, 58] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [53, 57, 58] [] 0 0 (by decide))
  intro h4 h12 h20 h63 h64 h72 h76 h78 h80 h84 h88 h103 h108 h120 h127
  have u4 := negOk (f:=f) (i:=4) (fun eq => h4 ((cell (p:=z) (x:=3) (s:=0) (by decide) (by decide)).mp eq))
  have u12 := posOk (f:=f) (i:=12) ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mpr h12)
  have u20 := posOk (f:=f) (i:=20) ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mpr h20)
  have u63 := posOk (f:=f) (i:=63) ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mpr h63)
  have u64 := posOk (f:=f) (i:=64) ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mpr h64)
  have u72 := negOk (f:=f) (i:=72) (fun eq => h72 ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u78 := posOk (f:=f) (i:=78) ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mpr h78)
  have u80 := posOk (f:=f) (i:=80) ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mpr h80)
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := posOk (f:=f) (i:=88) ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mpr h88)
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u14 := (R u78 Z671 78)
  have u16 := (R u80 Z777 80)
  have u24 := (R u88 Z1201 88)
  have u29 := Z1466
  have u93 := Z1467
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have u56 := (R u120 Z2840 120)
  have u61 := (R u63 (R u45 (R u29 Z3121 29) 45) 63)
  have u128 := (R u64 Z3264 64)
  have u77 := (R u109 (R u93 (R u78 Z654 78) 93) 109)
  have good : Claims4 f s26747 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),Z3762,(R u1 Z4 1),(R u1 Z4 1)⟩,⟨(R u88 Z1183 88),Z5245,(R u88 Z1183 88),(R u88 Z1183 88)⟩,⟨Z1990,(R Z5980 u4 4),Z1990,Z1990⟩,⟨Z2787,Z7119,Z2787,Z2787⟩⟩,⟨⟨(R Z244 u77 77),Z4243,(R Z244 u77 77),(R Z244 u77 77)⟩,⟨Z1406,Z5476,Z1406,Z1406⟩,⟨Z2209,Z6504,Z2209,Z2209⟩,⟨Z3033,(R Z7494 u108 108),Z3033,Z3033⟩⟩,⟨⟨(R u12 Z520 12),Z4616,(R u12 Z520 12),(R u12 Z520 12)⟩,⟨(R u29 Z1555 29),Z5605,(R u29 Z1555 29),(R u29 Z1555 29)⟩,⟨(R u109 Z2361 109),(R Z6756 u4 4),(R u109 Z2361 109),(R u109 Z2361 109)⟩,⟨(R u64 Z3283 64),(R Z7712 u108 108),(R u64 Z3283 64),(R u64 Z3283 64)⟩⟩,⟨⟨(R Z931 u84 84),(R Z4835 u72 72),(R Z931 u84 84),(R Z931 u84 84)⟩,⟨Z1820,(R Z5729 u103 103),Z1820,Z1820⟩,⟨(R u113 Z2556 113),(R Z6869 u4 4),(R u113 Z2556 113),(R u113 Z2556 113)⟩,Z3575⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3842,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R u93 Z1287 93),Z5274,(R u93 Z1287 93),(R u93 Z1287 93)⟩,⟨Z2045,Z6068,Z2045,Z2045⟩,⟨(R (R u120 Z2887 120) u128 128),Z7174,(R (R u120 Z2887 120) u128 128),(R (R u120 Z2887 120) u128 128)⟩⟩,⟨⟨Z304,Z4435,Z304,Z304⟩,⟨(R u12 Z1425 12),Z5512,(R u12 Z1425 12),(R u12 Z1425 12)⟩,⟨(R Z2239 u108 108),(R Z6576 u108 108),(R Z2239 u108 108),(R Z2239 u108 108)⟩,⟨(R u64 Z3059 64),(R Z7524 u108 108),(R u64 Z3059 64),(R u64 Z3059 64)⟩⟩,⟨⟨(R u12 Z569 12),Z4675,(R u12 Z569 12),(R u12 Z569 12)⟩,⟨(R u88 (R u80 Z1640 80) 88),Z5644,(R u88 (R u80 Z1640 80) 88),(R u88 (R u80 Z1640 80) 88)⟩,⟨(R u109 Z2409 109),(R Z6793 u4 4),(R u109 Z2409 109),(R u109 Z2409 109)⟩,⟨Z3392,Z7774,Z3392,Z3392⟩⟩,⟨⟨(R u20 Z991 20),(R Z4854 u72 72),(R u20 Z991 20),(R u20 Z991 20)⟩,⟨Z1856,(R Z5761 u103 103),Z1856,Z1856⟩,⟨(R u113 Z2612 113),Z6948,(R u113 Z2612 113),(R u113 Z2612 113)⟩,Z3632⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3881,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z1347,Z5300,Z1347,Z1347⟩,⟨(R u109 Z2115 109),Z6160,(R u109 Z2115 109),(R u109 Z2115 109)⟩,⟨Z2969,Z7309,Z2969,Z2969⟩⟩,⟨⟨Z357,Z4530,Z357,Z357⟩,⟨(R u29 Z1470 29),Z5539,(R u29 Z1470 29),(R u29 Z1470 29)⟩,⟨(R u45 Z2297 45),(R Z6648 u108 108),(R u45 Z2297 45),(R u45 Z2297 45)⟩,⟨(R (R Z3099 u108 108) u128 128),(R Z7548 u108 108),(R (R Z3099 u108 108) u128 128),(R (R Z3099 u108 108) u128 128)⟩⟩,⟨⟨(R Z745 u16 16),(R Z4772 u72 72),(R Z745 u16 16),(R Z745 u16 16)⟩,⟨Z1733,Z5670,Z1733,Z1733⟩,⟨(R u49 Z2502 49),(R Z6831 u4 4),(R u49 Z2502 49),(R u49 Z2502 49)⟩,⟨Z3463,Z7835,Z3463,Z3463⟩⟩,⟨⟨Z1095,(R Z4883 u72 72),Z1095,Z1095⟩,⟨Z1924,Z5796,Z1924,Z1924⟩,⟨Z2668,(R Z7009 u108 108),Z2668,Z2668⟩,Z3679⟩⟩,⟨⟨⟨(R u65 Z128 65),(R Z4043 u72 72),(R u65 Z128 65),(R u65 Z128 65)⟩,⟨Z1383,Z5441,Z1383,Z1383⟩,⟨Z2171,Z6272,Z2171,Z2171⟩,⟨Z2991,Z7347,Z2991,Z2991⟩⟩,⟨⟨(R u12 Z473 12),Z4571,(R u12 Z473 12),(R u12 Z473 12)⟩,⟨(R u29 Z1502 29),Z5572,(R u29 Z1502 29),(R u29 Z1502 29)⟩,⟨(R u109 Z2322 109),(R (R Z6724 u4 4) u108 108),(R u109 Z2322 109),(R u109 Z2322 109)⟩,⟨(R Z3208 u128 128),(R Z7612 u108 108),(R Z3208 u128 128),(R Z3208 u128 128)⟩⟩,⟨⟨(R u49 (R u1 Z840 1) 49),(R Z4815 u72 72),(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨Z1770,Z5708,Z1770,Z1770⟩,⟨Z2522,(R (R Z6849 u4 4) u108 108),Z2522,Z2522⟩,Z3533⟩,⟨⟨(R u88 Z1137 88),Z5217,(R u88 Z1137 88),(R u88 Z1137 88)⟩,⟨Z1960,(R Z5829 u103 103),Z1960,Z1960⟩,⟨(R Z2755 u56 56),Z7084,(R Z2755 u56 56),(R Z2755 u56 56)⟩,Z3716⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3769,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z1200,Z5253,Z1200,Z1200⟩,⟨Z2001,(R Z6000 u4 4),Z2001,Z2001⟩,⟨(R u120 Z2817 120),Z7124,(R u120 Z2817 120),(R u120 Z2817 120)⟩⟩,⟨⟨Z263,Z4351,Z263,Z263⟩,⟨Z1410,(R Z5483 u103 103),Z1410,Z1410⟩,⟨Z2213,Z6528,Z2213,Z2213⟩,⟨(R Z3046 u127 127),Z7498,(R Z3046 u127 127),(R Z3046 u127 127)⟩⟩,⟨⟨Z550,(R Z4631 u103 103),Z550,Z550⟩,⟨(R u29 Z1565 29),Z5615,(R u29 Z1565 29),(R u29 Z1565 29)⟩,⟨(R u109 (R u78 Z2365 78) 109),(R Z6761 u4 4),(R u109 (R u78 Z2365 78) 109),(R u109 (R u78 Z2365 78) 109)⟩,⟨Z3320,(R Z7734 u108 108),Z3320,Z3320⟩⟩,⟨⟨Z936,(R Z4840 u72 72),Z936,Z936⟩,⟨Z1826,Z5735,Z1826,Z1826⟩,⟨Z2575,(R Z6879 u4 4),Z2575,Z2575⟩,Z3591⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3850,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨Z1304,Z5280,Z1304,Z1304⟩,⟨(R Z2053 u56 56),Z6084,(R Z2053 u56 56),(R Z2053 u56 56)⟩,⟨(R u113 Z2928 113),Z7206,(R u113 Z2928 113),(R u113 Z2928 113)⟩⟩,⟨⟨Z310,Z4470,Z310,Z310⟩,⟨(R u20 (R u12 Z1430 12) 20),Z5521,(R u20 (R u12 Z1430 12) 20),(R u20 (R u12 Z1430 12) 20)⟩,⟨Z2248,Z6592,Z2248,Z2248⟩,⟨(R u64 Z3063 64),Z7531,(R u64 Z3063 64),(R u64 Z3063 64)⟩⟩,⟨⟨(R (R u12 (R Z587 u4 4) 12) u16 16),Z4687,(R (R u12 (R Z587 u4 4) 12) u16 16),(R (R u12 (R Z587 u4 4) 12) u16 16)⟩,⟨(R u49 (R u1 Z1669 1) 49),Z5654,(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u64 Z2449 64),(R Z6800 u4 4),(R u64 Z2449 64),(R u64 Z2449 64)⟩,⟨Z3397,(R Z7779 u108 108),Z3397,Z3397⟩⟩,⟨⟨(R (R u20 (R Z1010 u4 4) 20) u24 24),(R Z4863 u72 72),(R (R u20 (R Z1010 u4 4) 20) u24 24),(R (R u20 (R Z1010 u4 4) 20) u24 24)⟩,⟨(R Z1865 u108 108),Z5769,(R Z1865 u108 108),(R Z1865 u108 108)⟩,⟨(R u113 Z2616 113),Z6953,(R u113 Z2616 113),(R u113 Z2616 113)⟩,Z3642⟩⟩,⟨⟨⟨(R u1 Z100 1),(R Z4006 u72 72),(R u1 Z100 1),(R u1 Z100 1)⟩,⟨Z1354,Z5310,Z1354,Z1354⟩,⟨Z2133,Z6200,Z2133,Z2133⟩,⟨Z2975,(R Z7313 u108 108),Z2975,Z2975⟩⟩,⟨⟨(R (R (R Z379 u4 4) u16 16) u24 24),Z4542,(R (R (R Z379 u4 4) u16 16) u24 24),(R (R (R Z379 u4 4) u16 16) u24 24)⟩,⟨(R u93 Z1484 93),Z5549,(R u93 Z1484 93),(R u93 Z1484 93)⟩,⟨(R u45 Z2302 45),Z6668,(R u45 Z2302 45),(R u45 Z2302 45)⟩,⟨(R (R Z3103 u108 108) u128 128),Z7559,(R (R Z3103 u108 108) u128 128),(R (R Z3103 u108 108) u128 128)⟩⟩,⟨⟨(R u80 Z755 80),(R (R Z4776 u72 72) u103 103),(R u80 Z755 80),(R u80 Z755 80)⟩,⟨Z1749,Z5678,Z1749,Z1749⟩,⟨(R u113 Z2508 113),(R Z6835 u4 4),(R u113 Z2508 113),(R u113 Z2508 113)⟩,Z3489⟩,⟨⟨(R Z1118 u24 24),(R Z4889 u72 72),(R Z1118 u24 24),(R Z1118 u24 24)⟩,⟨Z1940,Z5802,Z1940,Z1940⟩,⟨(R Z2705 u61 61),Z7029,(R Z2705 u61 61),(R Z2705 u61 61)⟩,Z3684⟩⟩,⟨⟨⟨(R (R Z189 u72 72) u76 76),Z4203,(R (R Z189 u72 72) u76 76),(R (R Z189 u72 72) u76 76)⟩,⟨Z1389,Z5454,Z1389,Z1389⟩,⟨Z2182,(R Z6376 u108 108),Z2182,Z2182⟩,⟨Z2996,Z7368,Z2996,Z2996⟩⟩,⟨⟨Z495,Z4582,Z495,Z495⟩,⟨(R u29 Z1509 29),Z5579,(R u29 Z1509 29),(R u29 Z1509 29)⟩,⟨Z2329,(R Z6729 u4 4),Z2329,Z2329⟩,⟨(R u64 (R u63 Z3218 63) 64),(R Z7690 u108 108),(R u64 (R u63 Z3218 63) 64),(R u64 (R u63 Z3218 63) 64)⟩⟩,⟨⟨(R u113 (R u65 Z875 65) 113),(R Z4820 u72 72),(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨Z1789,Z5712,Z1789,Z1789⟩,⟨(R u49 Z2526 49),(R Z6853 u4 4),(R u49 Z2526 49),(R u49 Z2526 49)⟩,Z3539⟩,⟨⟨Z1167,Z5225,Z1167,Z1167⟩,⟨Z1968,Z5844,Z1968,Z1968⟩,⟨(R u120 Z2762 120),(R Z7088 u108 108),(R u120 Z2762 120),(R u120 Z2762 120)⟩,Z3724⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3795,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R u120 (R u88 Z1242 88) 120),Z5259,(R u120 (R u88 Z1242 88) 120),(R u120 (R u88 Z1242 88) 120)⟩,⟨Z2031,(R Z6012 u4 4),Z2031,Z2031⟩,⟨(R u120 (R u88 Z2870 88) 120),Z7143,(R u120 (R u88 Z2870 88) 120),(R u120 (R u88 Z2870 88) 120)⟩⟩,⟨⟨(R u78 Z281 78),Z4378,(R u78 Z281 78),(R u78 Z281 78)⟩,⟨Z1414,Z5492,Z1414,Z1414⟩,⟨Z2230,(R Z6544 u108 108),Z2230,Z2230⟩,⟨(R Z3050 u127 127),(R Z7515 u108 108),(R Z3050 u127 127),(R Z3050 u127 127)⟩⟩,⟨⟨Z557,(R Z4643 u103 103),Z557,Z557⟩,⟨(R u63 (R u29 Z1569 29) 63),Z5622,(R u63 (R u29 Z1569 29) 63),(R u63 (R u29 Z1569 29) 63)⟩,⟨(R u63 (R u45 Z2385 45) 63),(R Z6768 u4 4),(R u63 (R u45 Z2385 45) 63),(R u63 (R u45 Z2385 45) 63)⟩,⟨Z3337,(R Z7749 u108 108),Z3337,Z3337⟩⟩,⟨⟨Z980,(R Z4844 u72 72),Z980,Z980⟩,⟨Z1835,Z5741,Z1835,Z1835⟩,⟨(R u49 Z2579 49),(R Z6894 u108 108),(R u49 Z2579 49),(R u49 Z2579 49)⟩,Z3613⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3866,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z1330,(R Z5287 u103 103),Z1330,Z1330⟩,⟨(R u120 Z2068 120),Z6128,(R u120 Z2068 120),(R u120 Z2068 120)⟩,⟨Z2946,Z7210,Z2946,Z2946⟩⟩,⟨⟨Z323,Z4515,Z323,Z323⟩,⟨Z1443,Z5527,Z1443,Z1443⟩,⟨(R u12 Z2255 12),Z6612,(R u12 Z2255 12),(R u12 Z2255 12)⟩,⟨(R u64 Z3069 64),Z7535,(R u64 Z3069 64),(R u64 Z3069 64)⟩⟩,⟨⟨(R u45 (R u29 Z634 29) 45),Z4702,(R u45 (R u29 Z634 29) 45),(R u45 (R u29 Z634 29) 45)⟩,⟨(R u113 (R u65 Z1695 65) 113),Z5660,(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u80 Z2476 80),(R Z6807 u4 4),(R u80 Z2476 80),(R u80 Z2476 80)⟩,⟨Z3432,(R Z7798 u108 108),Z3432,Z3432⟩⟩,⟨⟨(R u29 Z1044 29),(R Z4870 u72 72),(R u29 Z1044 29),(R u29 Z1044 29)⟩,⟨(R Z1869 u108 108),Z5777,(R Z1869 u108 108),(R Z1869 u108 108)⟩,⟨(R u20 Z2644 20),Z6962,(R u20 Z2644 20),(R u20 Z2644 20)⟩,Z3649⟩⟩,⟨⟨⟨(R u1 Z104 1),(R Z4015 u72 72),(R u1 Z104 1),(R u1 Z104 1)⟩,⟨Z1358,Z5428,Z1358,Z1358⟩,⟨Z2156,Z6216,Z2156,Z2156⟩,⟨Z2983,Z7321,Z2983,Z2983⟩⟩,⟨⟨(R u65 Z434 65),Z4547,(R u65 Z434 65),(R u65 Z434 65)⟩,⟨(R u93 Z1489 93),Z5556,(R u93 Z1489 93),(R u93 Z1489 93)⟩,⟨(R (R u45 Z2312 45) u61 61),Z6704,(R (R u45 Z2312 45) u61 61),(R (R u45 Z2312 45) u61 61)⟩,⟨(R u109 (R u93 Z3151 93) 109),Z7586,(R u109 (R u93 Z3151 93) 109),(R u109 (R u93 Z3151 93) 109)⟩⟩,⟨⟨(R u80 Z759 80),(R Z4781 u72 72),(R u80 Z759 80),(R u80 Z759 80)⟩,⟨Z1755,(R Z5684 u103 103),Z1755,Z1755⟩,⟨(R u113 Z2512 113),(R Z6840 u4 4),(R u113 Z2512 113),(R u113 Z2512 113)⟩,Z3506⟩,⟨⟨(R u88 Z1124 88),(R Z4896 u72 72),(R u88 Z1124 88),(R u88 Z1124 88)⟩,⟨Z1947,Z5809,Z1947,Z1947⟩,⟨(R u113 Z2719 113),Z7055,(R u113 Z2719 113),(R u113 Z2719 113)⟩,Z3691⟩⟩,⟨⟨⟨(R (R (R Z193 u72 72) u76 76) u84 84),Z4215,(R (R (R Z193 u72 72) u76 76) u84 84),(R (R (R Z193 u72 72) u76 76) u84 84)⟩,⟨Z1393,Z5458,Z1393,Z1393⟩,⟨Z2187,Z6416,Z2187,Z2187⟩,⟨(R u63 Z3005 63),(R Z7377 u108 108),(R u63 Z3005 63),(R u63 Z3005 63)⟩⟩,⟨⟨(R Z509 u76 76),Z4593,(R Z509 u76 76),(R Z509 u76 76)⟩,⟨(R u93 Z1531 93),(R Z5590 u103 103),(R u93 Z1531 93),(R u93 Z1531 93)⟩,⟨(R u45 Z2334 45),(R Z6737 u4 4),(R u45 Z2334 45),(R u45 Z2334 45)⟩,⟨(R u64 (R u63 Z3267 63) 64),(R Z7698 u108 108),(R u64 (R u63 Z3267 63) 64),(R u64 (R u63 Z3267 63) 64)⟩⟩,⟨⟨(R u20 Z897 20),(R Z4826 u72 72),(R u20 Z897 20),(R u20 Z897 20)⟩,⟨Z1811,Z5718,Z1811,Z1811⟩,⟨(R u49 Z2532 49),(R Z6858 u4 4),(R u49 Z2532 49),(R u49 Z2532 49)⟩,Z3563⟩,⟨⟨(R Z1173 u24 24),Z5232,(R Z1173 u24 24),(R Z1173 u24 24)⟩,⟨Z1973,Z5855,Z1973,Z1973⟩,⟨(R u120 Z2771 120),Z7092,(R u120 Z2771 120),(R u120 Z2771 120)⟩,Z3735⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3814,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R u29 Z1260 29),Z5265,(R u29 Z1260 29),(R u29 Z1260 29)⟩,⟨Z2037,Z6032,Z2037,Z2037⟩,⟨(R u120 Z2878 120),(R Z7154 u108 108),(R u120 Z2878 120),(R u120 Z2878 120)⟩⟩,⟨⟨(R u78 Z293 78),Z4403,(R u78 Z293 78),(R u78 Z293 78)⟩,⟨(R u12 Z1419 12),Z5500,(R u12 Z1419 12),(R u12 Z1419 12)⟩,⟨Z2235,Z6560,Z2235,Z2235⟩,⟨Z3054,Z7519,Z3054,Z3054⟩⟩,⟨⟨(R Z561 u76 76),Z4656,(R Z561 u76 76),(R Z561 u76 76)⟩,⟨(R u93 Z1591 93),(R Z5629 u103 103),(R u93 Z1591 93),(R u93 Z1591 93)⟩,⟨(R u45 Z2395 45),(R Z6773 u4 4),(R u45 Z2395 45),(R u45 Z2395 45)⟩,⟨Z3375,Z7757,Z3375,Z3375⟩⟩,⟨⟨(R Z984 u84 84),(R Z4850 u72 72),(R Z984 u84 84),(R Z984 u84 84)⟩,⟨Z1848,(R Z5753 u103 103),Z1848,Z1848⟩,⟨(R u113 Z2602 113),Z6919,(R u113 Z2602 113),(R u113 Z2602 113)⟩,Z3617⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3875,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z1337,Z5293,Z1337,Z1337⟩,⟨Z2083,(R Z6144 u108 108),Z2083,Z2083⟩,⟨Z2962,(R Z7250 u108 108),Z2962,Z2962⟩⟩,⟨⟨(R (R Z348 u72 72) u103 103),(R Z4522 u103 103),(R (R Z348 u72 72) u103 103),(R (R Z348 u72 72) u103 103)⟩,⟨(R Z1462 u76 76),(R Z5534 u103 103),(R Z1462 u76 76),(R Z1462 u76 76)⟩,⟨(R u12 Z2260 12),(R Z6632 u108 108),(R u12 Z2260 12),(R u12 Z2260 12)⟩,⟨Z3080,Z7543,Z3080,Z3080⟩⟩,⟨⟨(R u80 (R u78 Z710 78) 80),Z4723,(R u80 (R u78 Z710 78) 80),(R u80 (R u78 Z710 78) 80)⟩,⟨Z1712,Z5665,Z1712,Z1712⟩,⟨(R u49 Z2492 49),(R Z6813 u4 4),(R u49 Z2492 49),(R u49 Z2492 49)⟩,⟨Z3437,(R Z7820 u108 108),Z3437,Z3437⟩⟩,⟨⟨(R u93 Z1082 93),(R (R Z4877 u72 72) u103 103),(R u93 Z1082 93),(R u93 Z1082 93)⟩,⟨(R u109 Z1905 109),(R Z5790 u103 103),(R u109 Z1905 109),(R u109 Z1905 109)⟩,⟨(R u120 Z2660 120),Z6987,(R u120 Z2660 120),(R u120 Z2660 120)⟩,Z3672⟩⟩,⟨⟨⟨(R u65 Z118 65),(R Z4031 u72 72),(R u65 Z118 65),(R u65 Z118 65)⟩,⟨Z1370,Z5434,Z1370,Z1370⟩,⟨Z2160,Z6252,Z2160,Z2160⟩,⟨Z2987,Z7330,Z2987,Z2987⟩⟩,⟨⟨(R u65 Z447 65),(R Z4559 u103 103),(R u65 Z447 65),(R u65 Z447 65)⟩,⟨(R u93 Z1495 93),(R Z5564 u103 103),(R u93 Z1495 93),(R u93 Z1495 93)⟩,⟨(R u109 Z2316 109),(R Z6718 u4 4),(R u109 Z2316 109),(R u109 Z2316 109)⟩,⟨(R Z3183 u61 61),Z7601,(R Z3183 u61 61),(R Z3183 u61 61)⟩⟩,⟨⟨(R u80 (R u78 Z807 78) 80),(R Z4806 u72 72),(R u80 (R u78 Z807 78) 80),(R u80 (R u78 Z807 78) 80)⟩,⟨Z1761,Z5693,Z1761,Z1761⟩,⟨(R u113 Z2517 113),(R Z6844 u4 4),(R u113 Z2517 113),(R u113 Z2517 113)⟩,Z3527⟩,⟨⟨(R u88 Z1133 88),Z5212,(R u88 Z1133 88),(R u88 Z1133 88)⟩,⟨Z1951,(R Z5821 u103 103),Z1951,Z1951⟩,⟨Z2734,(R Z7061 u108 108),Z2734,Z2734⟩,Z3710⟩⟩,⟨⟨⟨(R u65 Z227 65),(R Z4223 u103 103),(R u65 Z227 65),(R u65 Z227 65)⟩,⟨Z1401,Z5468,Z1401,Z1401⟩,⟨Z2198,Z6432,Z2198,Z2198⟩,⟨(R u63 Z3018 63),Z7490,(R u63 Z3018 63),(R u63 Z3018 63)⟩⟩,⟨⟨(R u12 Z516 12),Z4603,(R u12 Z516 12),(R u12 Z516 12)⟩,⟨(R u93 Z1535 93),(R Z5600 u103 103),(R u93 Z1535 93),(R u93 Z1535 93)⟩,⟨(R u109 Z2357 109),(R Z6744 u4 4),(R u109 Z2357 109),(R u109 Z2357 109)⟩,⟨(R u64 (R u63 Z3274 63) 64),(R Z7705 u108 108),(R u64 (R u63 Z3274 63) 64),(R u64 (R u63 Z3274 63) 64)⟩⟩,⟨⟨Z927,(R (R Z4830 u72 72) u103 103),Z927,Z927⟩,⟨Z1815,Z5723,Z1815,Z1815⟩,⟨(R u113 Z2552 113),(R (R Z6864 u4 4) u108 108),(R u113 Z2552 113),(R u113 Z2552 113)⟩,Z3569⟩,⟨⟨(R u88 Z1179 88),Z5240,(R u88 Z1179 88),(R u88 Z1179 88)⟩,⟨Z1978,(R Z5960 u4 4),Z1978,Z1978⟩,⟨(R u120 Z2775 120),Z7099,(R u120 Z2775 120),(R u120 Z2775 120)⟩,Z3758⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3763,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R u88 Z1184 88),Z5248,(R u88 Z1184 88),(R u88 Z1184 88)⟩,⟨Z1996,(R Z5988 u4 4),Z1996,Z1996⟩,⟨(R u63 Z2802 63),Z7120,(R u63 Z2802 63),(R u63 Z2802 63)⟩⟩,⟨⟨Z247,Z4246,Z247,Z247⟩,⟨Z1407,Z5478,Z1407,Z1407⟩,⟨Z2210,(R Z6508 u108 108),Z2210,Z2210⟩,⟨Z3034,Z7495,Z3034,Z3034⟩⟩,⟨⟨(R u12 Z522 12),(R Z4623 u103 103),(R u12 Z522 12),(R u12 Z522 12)⟩,⟨(R u29 Z1556 29),Z5606,(R u29 Z1556 29),(R u29 Z1556 29)⟩,⟨(R u109 (R u78 Z2362 78) 109),(R (R Z6757 u4 4) u108 108),(R u109 (R u78 Z2362 78) 109),(R u109 (R u78 Z2362 78) 109)⟩,⟨Z3317,(R Z7716 u108 108),Z3317,Z3317⟩⟩,⟨⟨(R Z932 u84 84),(R Z4836 u72 72),(R Z932 u84 84),(R Z932 u84 84)⟩,⟨Z1821,(R Z5730 u103 103),Z1821,Z1821⟩,⟨(R u113 Z2557 113),(R Z6871 u4 4),(R u113 Z2557 113),(R u113 Z2557 113)⟩,Z3578⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3843,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R u93 Z1292 93),Z5275,(R u93 Z1292 93),(R u93 Z1292 93)⟩,⟨Z2048,Z6072,Z2048,Z2048⟩,⟨(R u49 Z2895 49),Z7202,(R u49 Z2895 49),(R u49 Z2895 49)⟩⟩,⟨⟨Z307,Z4451,Z307,Z307⟩,⟨(R u20 (R u12 Z1427 12) 20),Z5516,(R u20 (R u12 Z1427 12) 20),(R u20 (R u12 Z1427 12) 20)⟩,⟨(R Z2240 u108 108),Z6580,(R Z2240 u108 108),(R Z2240 u108 108)⟩,⟨Z3060,Z7525,Z3060,Z3060⟩⟩,⟨⟨(R u12 Z575 12),Z4681,(R u12 Z575 12),(R u12 Z575 12)⟩,⟨(R u80 Z1644 80),Z5645,(R u80 Z1644 80),(R u80 Z1644 80)⟩,⟨(R u109 Z2412 109),(R Z6795 u4 4),(R u109 Z2412 109),(R u109 Z2412 109)⟩,⟨Z3393,(R Z7776 u108 108),Z3393,Z3393⟩⟩,⟨⟨(R u20 Z993 20),(R Z4856 u72 72),(R u20 Z993 20),(R u20 Z993 20)⟩,⟨Z1857,(R Z5763 u103 103),Z1857,Z1857⟩,⟨(R u113 Z2613 113),Z6949,(R u113 Z2613 113),(R u113 Z2613 113)⟩,Z3633⟩⟩,⟨⟨⟨Z87,Z3884,Z87,Z87⟩,⟨Z1348,Z5301,Z1348,Z1348⟩,⟨(R u109 Z2116 109),Z6172,(R u109 Z2116 109),(R u109 Z2116 109)⟩,⟨Z2970,Z7310,Z2970,Z2970⟩⟩,⟨⟨(R (R (R Z374 u4 4) u16 16) u24 24),Z4534,(R (R (R Z374 u4 4) u16 16) u24 24),(R (R (R Z374 u4 4) u16 16) u24 24)⟩,⟨(R u29 Z1473 29),Z5540,(R u29 Z1473 29),(R u29 Z1473 29)⟩,⟨(R u45 Z2298 45),Z6656,(R u45 Z2298 45),(R u45 Z2298 45)⟩,⟨(R Z3100 u128 128),(R Z7549 u108 108),(R Z3100 u128 128),(R Z3100 u128 128)⟩⟩,⟨⟨(R Z747 u16 16),(R Z4773 u72 72),(R Z747 u16 16),(R Z747 u16 16)⟩,⟨Z1734,Z5673,Z1734,Z1734⟩,⟨(R u49 Z2505 49),(R (R Z6832 u4 4) u108 108),(R u49 Z2505 49),(R u49 Z2505 49)⟩,⟨Z3464,Z7840,Z3464,Z3464⟩⟩,⟨⟨Z1114,(R Z4884 u72 72),Z1114,Z1114⟩,⟨Z1927,Z5797,Z1927,Z1927⟩,⟨(R u120 Z2671 120),(R Z7016 u108 108),(R u120 Z2671 120),(R u120 Z2671 120)⟩,Z3680⟩⟩,⟨⟨⟨(R u65 Z129 65),(R Z4044 u72 72),(R u65 Z129 65),(R u65 Z129 65)⟩,⟨Z1384,Z5444,Z1384,Z1384⟩,⟨Z2172,Z6284,Z2172,Z2172⟩,⟨Z2993,Z7351,Z2993,Z2993⟩⟩,⟨⟨(R u12 Z475 12),Z4572,(R u12 Z475 12),(R u12 Z475 12)⟩,⟨(R u29 Z1504 29),Z5574,(R u29 Z1504 29),(R u29 Z1504 29)⟩,⟨(R u109 Z2323 109),(R Z6725 u4 4),(R u109 Z2323 109),(R u109 Z2323 109)⟩,⟨Z3209,(R Z7616 u108 108),Z3209,Z3209⟩⟩,⟨⟨(R u49 (R u1 Z846 1) 49),(R Z4816 u72 72),(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨Z1786,(R Z5709 u103 103),Z1786,Z1786⟩,⟨(R u49 Z2523 49),(R Z6850 u4 4),(R u49 Z2523 49),(R u49 Z2523 49)⟩,Z3534⟩,⟨⟨Z1140,Z5219,Z1140,Z1140⟩,⟨Z1962,(R Z5830 u103 103),Z1962,Z1962⟩,⟨(R Z2757 u56 56),Z7085,(R Z2757 u56 56),(R Z2757 u56 56)⟩,Z3718⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3773,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R u88 Z1229 88),Z5255,(R u88 Z1229 88),(R u88 Z1229 88)⟩,⟨Z2002,(R (R Z6001 u4 4) u108 108),Z2002,Z2002⟩,⟨(R u120 Z2820 120),Z7126,(R u120 Z2820 120),(R u120 Z2820 120)⟩⟩,⟨⟨(R Z268 u14 14),Z4352,(R Z268 u14 14),(R Z268 u14 14)⟩,⟨Z1411,(R Z5485 u103 103),Z1411,Z1411⟩,⟨Z2214,Z6536,Z2214,Z2214⟩,⟨(R Z3047 u127 127),Z7499,(R Z3047 u127 127),(R Z3047 u127 127)⟩⟩,⟨⟨Z551,(R Z4639 u103 103),Z551,Z551⟩,⟨(R u63 (R u29 Z1566 29) 63),Z5618,(R u63 (R u29 Z1566 29) 63),(R u63 (R u29 Z1566 29) 63)⟩,⟨Z2382,(R Z6762 u4 4),Z2382,Z2382⟩,⟨Z3325,Z7739,Z3325,Z3325⟩⟩,⟨⟨(R u20 Z941 20),(R (R Z4841 u72 72) u103 103),(R u20 Z941 20),(R u20 Z941 20)⟩,⟨Z1829,Z5736,Z1829,Z1829⟩,⟨(R u49 Z2576 49),Z6887,(R u49 Z2576 49),(R u49 Z2576 49)⟩,Z3593⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3854,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z1307,Z5282,Z1307,Z1307⟩,⟨(R Z2055 u56 56),Z6088,(R Z2055 u56 56),(R Z2055 u56 56)⟩,⟨(R u113 Z2933 113),Z7207,(R u113 Z2933 113),(R u113 Z2933 113)⟩⟩,⟨⟨Z314,Z4495,Z314,Z314⟩,⟨(R u12 Z1432 12),Z5522,(R u12 Z1432 12),(R u12 Z1432 12)⟩,⟨(R u12 Z2249 12),Z6596,(R u12 Z2249 12),(R u12 Z2249 12)⟩,⟨(R u64 Z3064 64),(R Z7532 u108 108),(R u64 Z3064 64),(R u64 Z3064 64)⟩⟩,⟨⟨(R (R u12 Z588 12) u16 16),Z4699,(R (R u12 Z588 12) u16 16),(R (R u12 Z588 12) u16 16)⟩,⟨(R u49 (R u1 Z1675 1) 49),(R Z5655 u103 103),(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u64 Z2452 64),(R Z6801 u4 4),(R u64 Z2452 64),(R u64 Z2452 64)⟩,⟨Z3399,Z7785,Z3399,Z3399⟩⟩,⟨⟨(R (R u20 (R Z1014 u4 4) 20) u24 24),(R Z4865 u72 72),(R (R u20 (R Z1014 u4 4) 20) u24 24),(R (R u20 (R Z1014 u4 4) 20) u24 24)⟩,⟨(R Z1866 u108 108),Z5771,(R Z1866 u108 108),(R Z1866 u108 108)⟩,⟨(R u113 Z2617 113),Z6954,(R u113 Z2617 113),(R u113 Z2617 113)⟩,Z3644⟩⟩,⟨⟨⟨(R u1 Z101 1),(R Z4007 u72 72),(R u1 Z101 1),(R u1 Z101 1)⟩,⟨Z1355,Z5420,Z1355,Z1355⟩,⟨Z2136,Z6204,Z2136,Z2136⟩,⟨Z2976,Z7314,Z2976,Z2976⟩⟩,⟨⟨Z406,Z4543,Z406,Z406⟩,⟨(R u93 Z1485 93),(R Z5551 u103 103),(R u93 Z1485 93),(R u93 Z1485 93)⟩,⟨(R u45 Z2303 45),Z6676,(R u45 Z2303 45),(R u45 Z2303 45)⟩,⟨(R (R Z3104 u108 108) u128 128),Z7579,(R (R Z3104 u108 108) u128 128),(R (R Z3104 u108 108) u128 128)⟩⟩,⟨⟨(R u80 Z756 80),(R Z4777 u72 72),(R u80 Z756 80),(R u80 Z756 80)⟩,⟨Z1750,(R Z5680 u103 103),Z1750,Z1750⟩,⟨(R u113 Z2509 113),(R Z6836 u4 4),(R u113 Z2509 113),(R u113 Z2509 113)⟩,Z3500⟩,⟨⟨(R Z1119 u24 24),(R Z4891 u72 72),(R Z1119 u24 24),(R Z1119 u24 24)⟩,⟨Z1943,Z5804,Z1943,Z1943⟩,⟨(R u113 Z2708 113),Z7039,(R u113 Z2708 113),(R u113 Z2708 113)⟩,Z3688⟩⟩,⟨⟨⟨(R (R Z190 u72 72) u84 84),Z4207,(R (R Z190 u72 72) u84 84),(R (R Z190 u72 72) u84 84)⟩,⟨Z1390,Z5455,Z1390,Z1390⟩,⟨(R Z2183 u108 108),Z6405,(R Z2183 u108 108),(R Z2183 u108 108)⟩,⟨Z2997,(R Z7370 u108 108),Z2997,Z2997⟩⟩,⟨⟨(R u78 Z502 78),Z4584,(R u78 Z502 78),(R u78 Z502 78)⟩,⟨(R u93 Z1527 93),Z5584,(R u93 Z1527 93),(R u93 Z1527 93)⟩,⟨(R u45 Z2330 45),(R Z6732 u4 4),(R u45 Z2330 45),(R u45 Z2330 45)⟩,⟨(R u64 (R u63 Z3220 63) 64),Z7691,(R u64 (R u63 Z3220 63) 64),(R u64 (R u63 Z3220 63) 64)⟩⟩,⟨⟨(R u113 (R u65 Z876 65) 113),(R Z4821 u72 72),(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨Z1799,Z5714,Z1799,Z1799⟩,⟨(R u49 Z2527 49),(R Z6854 u4 4),(R u49 Z2527 49),(R u49 Z2527 49)⟩,Z3540⟩,⟨⟨(R Z1169 u24 24),Z5226,(R Z1169 u24 24),(R Z1169 u24 24)⟩,⟨Z1969,Z5845,Z1969,Z1969⟩,⟨(R u120 Z2763 120),Z7089,(R u120 Z2763 120),(R u120 Z2763 120)⟩,Z3725⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3799,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R u88 (R (R Z1248 u72 72) u84 84) 88),(R Z5260 u103 103),(R u88 (R (R Z1248 u72 72) u84 84) 88),(R u88 (R (R Z1248 u72 72) u84 84) 88)⟩,⟨Z2032,(R Z6016 u4 4),Z2032,Z2032⟩,⟨(R u120 Z2872 120),(R Z7145 u108 108),(R u120 Z2872 120),(R u120 Z2872 120)⟩⟩,⟨⟨(R u78 Z282 78),Z4384,(R u78 Z282 78),(R u78 Z282 78)⟩,⟨(R u20 Z1415 20),Z5494,(R u20 Z1415 20),(R u20 Z1415 20)⟩,⟨Z2231,Z6548,Z2231,Z2231⟩,⟨(R Z3051 u127 127),Z7516,(R Z3051 u127 127),(R Z3051 u127 127)⟩⟩,⟨⟨Z558,(R Z4644 u103 103),Z558,Z558⟩,⟨(R u93 Z1580 93),Z5623,(R u93 Z1580 93),(R u93 Z1580 93)⟩,⟨(R u45 Z2386 45),(R Z6769 u4 4),(R u45 Z2386 45),(R u45 Z2386 45)⟩,⟨Z3339,(R Z7750 u108 108),Z3339,Z3339⟩⟩,⟨⟨Z981,(R Z4846 u72 72),Z981,Z981⟩,⟨(R Z1840 u4 4),Z5744,(R Z1840 u4 4),(R Z1840 u4 4)⟩,⟨(R u49 Z2587 49),Z6895,(R u49 Z2587 49),(R u49 Z2587 49)⟩,Z3614⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3868,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨Z1333,(R Z5289 u103 103),Z1333,Z1333⟩,⟨(R u120 Z2070 120),Z6132,(R u120 Z2070 120),(R u120 Z2070 120)⟩,⟨Z2947,Z7211,Z2947,Z2947⟩⟩,⟨⟨Z340,Z4516,Z340,Z340⟩,⟨Z1446,Z5530,Z1446,Z1446⟩,⟨Z2256,Z6616,Z2256,Z2256⟩,⟨(R u64 Z3070 64),(R Z7539 u108 108),(R u64 Z3070 64),(R u64 Z3070 64)⟩⟩,⟨⟨(R u45 (R u29 Z637 29) 45),Z4703,(R u45 (R u29 Z637 29) 45),(R u45 (R u29 Z637 29) 45)⟩,⟨(R u113 (R u65 Z1701 65) 113),Z5661,(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R (R Z2482 u108 108) u128 128),(R Z6810 u4 4),(R (R Z2482 u108 108) u128 128),(R (R Z2482 u108 108) u128 128)⟩,⟨Z3433,(R Z7801 u108 108),Z3433,Z3433⟩⟩,⟨⟨(R u93 Z1070 93),(R Z4873 u72 72),(R u93 Z1070 93),(R u93 Z1070 93)⟩,⟨(R Z1870 u108 108),Z5780,(R Z1870 u108 108),(R Z1870 u108 108)⟩,⟨(R u20 Z2648 20),(R Z6964 u108 108),(R u20 Z2648 20),(R u20 Z2648 20)⟩,Z3651⟩⟩,⟨⟨⟨(R u65 Z115 65),(R Z4023 u72 72),(R u65 Z115 65),(R u65 Z115 65)⟩,⟨Z1359,Z5429,Z1359,Z1359⟩,⟨Z2157,Z6220,Z2157,Z2157⟩,⟨Z2984,Z7323,Z2984,Z2984⟩⟩,⟨⟨(R u65 Z440 65),Z4548,(R u65 Z440 65),(R u65 Z440 65)⟩,⟨(R u93 Z1490 93),Z5557,(R u93 Z1490 93),(R u93 Z1490 93)⟩,⟨(R u109 Z2313 109),(R Z6713 u4 4),(R u109 Z2313 109),(R u109 Z2313 109)⟩,⟨Z3158,Z7597,Z3158,Z3158⟩⟩,⟨⟨(R u80 Z760 80),(R Z4782 u72 72),(R u80 Z760 80),(R u80 Z760 80)⟩,⟨Z1758,(R Z5685 u103 103),Z1758,Z1758⟩,⟨(R u113 Z2513 113),(R (R Z6841 u4 4) u108 108),(R u113 Z2513 113),(R u113 Z2513 113)⟩,Z3508⟩,⟨⟨(R u88 Z1125 88),(R Z4901 u72 72),(R u88 Z1125 88),(R u88 Z1125 88)⟩,⟨Z1948,Z5814,Z1948,Z1948⟩,⟨(R u113 Z2720 113),Z7057,(R u113 Z2720 113),(R u113 Z2720 113)⟩,Z3694⟩⟩,⟨⟨⟨(R u1 Z195 1),Z4216,(R u1 Z195 1),(R u1 Z195 1)⟩,⟨Z1394,Z5459,Z1394,Z1394⟩,⟨Z2189,Z6420,Z2189,Z2189⟩,⟨(R u63 Z3006 63),(R Z7379 u108 108),(R u63 Z3006 63),(R u63 Z3006 63)⟩⟩,⟨⟨Z512,Z4595,Z512,Z512⟩,⟨(R u93 (R u78 Z1532 78) 93),Z5593,(R u93 (R u78 Z1532 78) 93),(R u93 (R u78 Z1532 78) 93)⟩,⟨(R u45 Z2335 45),(R Z6738 u4 4),(R u45 Z2335 45),(R u45 Z2335 45)⟩,⟨(R u64 (R u63 Z3268 63) 64),Z7699,(R u64 (R u63 Z3268 63) 64),(R u64 (R u63 Z3268 63) 64)⟩⟩,⟨⟨(R u20 Z898 20),(R Z4827 u72 72),(R u20 Z898 20),(R u20 Z898 20)⟩,⟨(R Z1812 u103 103),Z5719,(R Z1812 u103 103),(R Z1812 u103 103)⟩,⟨(R u113 Z2549 113),(R Z6859 u4 4),(R u113 Z2549 113),(R u113 Z2549 113)⟩,Z3564⟩,⟨⟨(R u88 Z1175 88),Z5233,(R u88 Z1175 88),(R u88 Z1175 88)⟩,⟨Z1974,Z5860,Z1974,Z1974⟩,⟨(R u120 Z2772 120),Z7093,(R u120 Z2772 120),(R u120 Z2772 120)⟩,Z3737⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3821,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R u29 Z1261 29),Z5266,(R u29 Z1261 29),(R u29 Z1261 29)⟩,⟨Z2039,Z6036,Z2039,Z2039⟩,⟨(R u120 (R u88 Z2879 88) 120),(R Z7155 u108 108),(R u120 (R u88 Z2879 88) 120),(R u120 (R u88 Z2879 88) 120)⟩⟩,⟨⟨(R Z296 u72 72),Z4404,(R Z296 u72 72),(R Z296 u72 72)⟩,⟨(R u20 (R u12 Z1421 12) 20),Z5501,(R u20 (R u12 Z1421 12) 20),(R u20 (R u12 Z1421 12) 20)⟩,⟨(R Z2236 u108 108),Z6564,(R Z2236 u108 108),(R Z2236 u108 108)⟩,⟨Z3055,Z7520,Z3055,Z3055⟩⟩,⟨⟨(R Z562 u76 76),Z4666,(R Z562 u76 76),(R Z562 u76 76)⟩,⟨(R u93 Z1593 93),(R Z5630 u103 103),(R u93 Z1593 93),(R u93 Z1593 93)⟩,⟨(R u63 (R u45 Z2396 45) 63),(R Z6774 u4 4),(R u63 (R u45 Z2396 45) 63),(R u63 (R u45 Z2396 45) 63)⟩,⟨Z3382,Z7761,Z3382,Z3382⟩⟩,⟨⟨(R Z985 u84 84),(R (R Z4851 u72 72) u103 103),(R Z985 u84 84),(R Z985 u84 84)⟩,⟨Z1850,Z5754,Z1850,Z1850⟩,⟨(R u113 Z2603 113),Z6921,(R u113 Z2603 113),(R u113 Z2603 113)⟩,Z3618⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3876,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z1343,Z5295,Z1343,Z1343⟩,⟨(R u45 Z2084 45),Z6148,(R u45 Z2084 45),(R u45 Z2084 45)⟩,⟨Z2965,(R Z7272 u108 108),Z2965,Z2965⟩⟩,⟨⟨(R (R Z349 u72 72) u103 103),(R Z4523 u103 103),(R (R Z349 u72 72) u103 103),(R (R Z349 u72 72) u103 103)⟩,⟨(R (R Z1464 u76 76) u84 84),Z5535,(R (R Z1464 u76 76) u84 84),(R (R Z1464 u76 76) u84 84)⟩,⟨(R u12 Z2261 12),(R Z6636 u108 108),(R u12 Z2261 12),(R u12 Z2261 12)⟩,⟨Z3082,Z7544,Z3082,Z3082⟩⟩,⟨⟨(R u80 (R u78 Z711 78) 80),Z4724,(R u80 (R u78 Z711 78) 80),(R u80 (R u78 Z711 78) 80)⟩,⟨Z1723,Z5666,Z1723,Z1723⟩,⟨(R u49 Z2493 49),(R Z6815 u4 4),(R u49 Z2493 49),(R u49 Z2493 49)⟩,⟨Z3439,(R Z7821 u108 108),Z3439,Z3439⟩⟩,⟨⟨(R u93 Z1083 93),(R (R Z4878 u72 72) u103 103),(R u93 Z1083 93),(R u93 Z1083 93)⟩,⟨(R u109 Z1906 109),(R Z5791 u103 103),(R u109 Z1906 109),(R u109 Z1906 109)⟩,⟨Z2662,(R Z6994 u108 108),Z2662,Z2662⟩,Z3674⟩⟩,⟨⟨⟨(R u65 Z125 65),(R Z4032 u72 72),(R u65 Z125 65),(R u65 Z125 65)⟩,⟨Z1380,Z5436,Z1380,Z1380⟩,⟨Z2161,Z6256,Z2161,Z2161⟩,⟨Z2988,Z7344,Z2988,Z2988⟩⟩,⟨⟨(R Z455 u77 77),(R Z4560 u103 103),(R Z455 u77 77),(R Z455 u77 77)⟩,⟨(R u93 Z1497 93),Z5567,(R u93 Z1497 93),(R u93 Z1497 93)⟩,⟨(R u109 Z2318 109),(R Z6720 u4 4),(R u109 Z2318 109),(R u109 Z2318 109)⟩,⟨(R Z3205 u128 128),Z7603,(R Z3205 u128 128),(R Z3205 u128 128)⟩⟩,⟨⟨(R u80 Z813 80),(R Z4807 u72 72),(R u80 Z813 80),(R u80 Z813 80)⟩,⟨Z1762,Z5699,Z1762,Z1762⟩,⟨(R u113 Z2518 113),(R Z6845 u4 4),(R u113 Z2518 113),(R u113 Z2518 113)⟩,Z3528⟩,⟨⟨(R u88 Z1134 88),Z5213,(R u88 Z1134 88),(R u88 Z1134 88)⟩,⟨Z1954,(R Z5823 u103 103),Z1954,Z1954⟩,⟨Z2742,Z7062,Z2742,Z2742⟩,Z3712⟩⟩,⟨⟨⟨(R u65 Z232 65),Z4227,(R u65 Z232 65),(R u65 Z232 65)⟩,⟨Z1402,Z5470,Z1402,Z1402⟩,⟨Z2199,Z6440,Z2199,Z2199⟩,⟨Z3023,Z7491,Z3023,Z3023⟩⟩,⟨⟨(R u12 Z517 12),Z4604,(R u12 Z517 12),(R u12 Z517 12)⟩,⟨(R u93 (R u78 Z1536 78) 93),Z5601,(R u93 (R u78 Z1536 78) 93),(R u93 (R u78 Z1536 78) 93)⟩,⟨(R u109 Z2358 109),(R Z6746 u4 4),(R u109 Z2358 109),(R u109 Z2358 109)⟩,⟨(R u64 Z3276 64),Z7706,(R u64 Z3276 64),(R u64 Z3276 64)⟩⟩,⟨⟨Z928,(R Z4831 u72 72),Z928,Z928⟩,⟨(R Z1817 u103 103),(R Z5725 u103 103),(R Z1817 u103 103),(R Z1817 u103 103)⟩,⟨(R u113 Z2553 113),(R (R Z6865 u4 4) u108 108),(R u113 Z2553 113),(R u113 Z2553 113)⟩,Z3570⟩,⟨⟨(R u88 Z1180 88),Z5241,(R u88 Z1180 88),(R u88 Z1180 88)⟩,⟨Z1983,(R Z5964 u4 4),Z1983,Z1983⟩,⟨(R u120 Z2776 120),(R Z7100 u108 108),(R u120 Z2776 120),(R u120 Z2776 120)⟩,Z3759⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z12 1),Z3764,(R u1 Z12 1),(R u1 Z12 1)⟩,⟨Z1187,Z5249,Z1187,Z1187⟩,⟨Z1998,(R Z5992 u4 4),Z1998,Z1998⟩,⟨(R u63 Z2807 63),(R Z7121 u108 108),(R u63 Z2807 63),(R u63 Z2807 63)⟩⟩,⟨⟨Z250,Z4247,Z250,Z250⟩,⟨Z1408,Z5479,Z1408,Z1408⟩,⟨Z2211,Z6512,Z2211,Z2211⟩,⟨Z3035,Z7496,Z3035,Z3035⟩⟩,⟨⟨Z531,(R Z4627 u103 103),Z531,Z531⟩,⟨(R u63 (R u29 Z1557 29) 63),Z5612,(R u63 (R u29 Z1557 29) 63),(R u63 (R u29 Z1557 29) 63)⟩,⟨(R u109 Z2363 109),(R Z6759 u4 4),(R u109 Z2363 109),(R u109 Z2363 109)⟩,⟨Z3318,Z7721,Z3318,Z3318⟩⟩,⟨⟨(R Z933 u84 84),(R Z4838 u72 72),(R Z933 u84 84),(R Z933 u84 84)⟩,⟨Z1823,Z5732,Z1823,Z1823⟩,⟨(R u113 Z2558 113),(R Z6872 u4 4),(R u113 Z2558 113),(R u113 Z2558 113)⟩,Z3579⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3845,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R u93 Z1293 93),Z5278,(R u93 Z1293 93),(R u93 Z1293 93)⟩,⟨(R Z2051 u56 56),(R Z6076 u108 108),(R Z2051 u56 56),(R Z2051 u56 56)⟩,⟨(R u113 Z2921 113),Z7204,(R u113 Z2921 113),(R u113 Z2921 113)⟩⟩,⟨⟨Z308,Z4452,Z308,Z308⟩,⟨(R u20 Z1428 20),Z5518,(R u20 Z1428 20),(R u20 Z1428 20)⟩,⟨Z2241,Z6584,Z2241,Z2241⟩,⟨Z3061,Z7526,Z3061,Z3061⟩⟩,⟨⟨(R u12 Z581 12),Z4683,(R u12 Z581 12),(R u12 Z581 12)⟩,⟨(R u88 (R u80 Z1646 80) 88),Z5650,(R u88 (R u80 Z1646 80) 88),(R u88 (R u80 Z1646 80) 88)⟩,⟨(R u109 Z2421 109),(R Z6798 u4 4),(R u109 Z2421 109),(R u109 Z2421 109)⟩,⟨Z3394,(R Z7777 u108 108),Z3394,Z3394⟩⟩,⟨⟨(R u20 Z998 20),(R Z4857 u72 72),(R u20 Z998 20),(R u20 Z998 20)⟩,⟨Z1860,(R Z5765 u103 103),Z1860,Z1860⟩,⟨(R u113 Z2614 113),Z6950,(R u113 Z2614 113),(R u113 Z2614 113)⟩,Z3635⟩⟩,⟨⟨⟨Z88,Z3885,Z88,Z88⟩,⟨Z1349,Z5304,Z1349,Z1349⟩,⟨(R u109 Z2121 109),Z6184,(R u109 Z2121 109),(R u109 Z2121 109)⟩,⟨Z2972,Z7311,Z2972,Z2972⟩⟩,⟨⟨(R (R Z377 u16 16) u24 24),Z4535,(R (R Z377 u16 16) u24 24),(R (R Z377 u16 16) u24 24)⟩,⟨(R u29 Z1477 29),(R Z5543 u103 103),(R u29 Z1477 29),(R u29 Z1477 29)⟩,⟨(R u45 Z2299 45),Z6660,(R u45 Z2299 45),(R u45 Z2299 45)⟩,⟨(R (R Z3101 u108 108) u128 128),(R Z7550 u108 108),(R (R Z3101 u108 108) u128 128),(R (R Z3101 u108 108) u128 128)⟩⟩,⟨⟨(R Z748 u16 16),(R Z4774 u72 72),(R Z748 u16 16),(R Z748 u16 16)⟩,⟨Z1735,Z5674,Z1735,Z1735⟩,⟨(R u113 Z2506 113),(R Z6833 u4 4),(R u113 Z2506 113),(R u113 Z2506 113)⟩,⟨Z3465,Z7844,Z3465,Z3465⟩⟩,⟨⟨(R Z1116 u24 24),(R Z4886 u72 72),(R Z1116 u24 24),(R Z1116 u24 24)⟩,⟨Z1936,Z5799,Z1936,Z1936⟩,⟨(R Z2678 u84 84),(R Z7017 u108 108),(R Z2678 u84 84),(R Z2678 u84 84)⟩,Z3682⟩⟩,⟨⟨⟨(R u65 Z130 65),Z4195,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨Z1385,Z5445,Z1385,Z1385⟩,⟨Z2179,Z6357,Z2179,Z2179⟩,⟨Z2994,Z7362,Z2994,Z2994⟩⟩,⟨⟨(R u78 Z491 78),Z4579,(R u78 Z491 78),(R u78 Z491 78)⟩,⟨(R u29 Z1505 29),Z5575,(R u29 Z1505 29),(R u29 Z1505 29)⟩,⟨(R u109 Z2325 109),(R Z6726 u4 4),(R u109 Z2325 109),(R u109 Z2325 109)⟩,⟨(R u64 (R u63 Z3216 63) 64),Z7625,(R u64 (R u63 Z3216 63) 64),(R u64 (R u63 Z3216 63) 64)⟩⟩,⟨⟨(R u113 (R u65 Z866 65) 113),(R (R Z4818 u72 72) u103 103),(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨Z1787,Z5710,Z1787,Z1787⟩,⟨(R u49 Z2524 49),(R Z6851 u4 4),(R u49 Z2524 49),(R u49 Z2524 49)⟩,Z3536⟩,⟨⟨Z1146,Z5220,Z1146,Z1146⟩,⟨Z1963,(R Z5835 u103 103),Z1963,Z1963⟩,⟨(R Z2758 u56 56),Z7086,(R Z2758 u56 56),(R Z2758 u56 56)⟩,Z3719⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3793,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u120 (R u88 Z1231 88) 120),Z5256,(R u120 (R u88 Z1231 88) 120),(R u120 (R u88 Z1231 88) 120)⟩,⟨Z2003,(R (R Z6004 u4 4) u108 108),Z2003,Z2003⟩,⟨(R (R Z2839 u103 103) u127 127),(R Z7138 u108 108),(R (R Z2839 u103 103) u127 127),(R (R Z2839 u103 103) u127 127)⟩⟩,⟨⟨(R Z269 u14 14),Z4362,(R Z269 u14 14),(R Z269 u14 14)⟩,⟨Z1412,(R Z5486 u103 103),Z1412,Z1412⟩,⟨Z2215,Z6540,Z2215,Z2215⟩,⟨(R Z3048 u127 127),Z7513,(R Z3048 u127 127),(R Z3048 u127 127)⟩⟩,⟨⟨Z555,(R Z4640 u103 103),Z555,Z555⟩,⟨(R u29 Z1567 29),Z5619,(R u29 Z1567 29),(R u29 Z1567 29)⟩,⟨(R u45 Z2383 45),(R Z6765 u4 4),(R u45 Z2383 45),(R u45 Z2383 45)⟩,⟨Z3333,(R Z7741 u108 108),Z3333,Z3333⟩⟩,⟨⟨Z962,(R Z4842 u72 72),Z962,Z962⟩,⟨Z1830,Z5738,Z1830,Z1830⟩,⟨(R u49 Z2577 49),Z6890,(R u49 Z2577 49),(R u49 Z2577 49)⟩,Z3594⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3856,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z1328,Z5283,Z1328,Z1328⟩,⟨(R Z2056 u56 56),Z6116,(R Z2056 u56 56),(R Z2056 u56 56)⟩,⟨(R u113 Z2934 113),(R Z7208 u108 108),(R u113 Z2934 113),(R u113 Z2934 113)⟩⟩,⟨⟨Z320,Z4506,Z320,Z320⟩,⟨(R u20 (R u12 Z1433 12) 20),Z5523,(R u20 (R u12 Z1433 12) 20),(R u20 (R u12 Z1433 12) 20)⟩,⟨(R u12 Z2251 12),(R Z6604 u108 108),(R u12 Z2251 12),(R u12 Z2251 12)⟩,⟨Z3066,Z7533,Z3066,Z3066⟩⟩,⟨⟨(R (R u12 (R Z590 u4 4) 12) u16 16),Z4700,(R (R u12 (R Z590 u4 4) 12) u16 16),(R (R u12 (R Z590 u4 4) 12) u16 16)⟩,⟨(R u49 (R u1 Z1678 1) 49),Z5657,(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R Z2457 u16 16),(R Z6803 u4 4),(R Z2457 u16 16),(R Z2457 u16 16)⟩,⟨Z3410,Z7789,Z3410,Z3410⟩⟩,⟨⟨(R (R u20 (R Z1015 u4 4) 20) u24 24),(R Z4866 u72 72),(R (R u20 (R Z1015 u4 4) 20) u24 24),(R (R u20 (R Z1015 u4 4) 20) u24 24)⟩,⟨Z1867,Z5772,Z1867,Z1867⟩,⟨Z2626,Z6955,Z2626,Z2626⟩,Z3645⟩⟩,⟨⟨⟨(R u1 Z102 1),(R Z4011 u72 72),(R u1 Z102 1),(R u1 Z102 1)⟩,⟨Z1356,(R Z5423 u103 103),Z1356,Z1356⟩,⟨Z2150,(R Z6208 u108 108),Z2150,Z2150⟩,⟨Z2978,Z7315,Z2978,Z2978⟩⟩,⟨⟨(R u1 Z408 1),Z4544,(R u1 Z408 1),(R u1 Z408 1)⟩,⟨(R u93 Z1486 93),Z5552,(R u93 Z1486 93),(R u93 Z1486 93)⟩,⟨(R u45 Z2306 45),Z6680,(R u45 Z2306 45),(R u45 Z2306 45)⟩,⟨(R u109 (R u93 Z3141 93) 109),Z7580,(R u109 (R u93 Z3141 93) 109),(R u109 (R u93 Z3141 93) 109)⟩⟩,⟨⟨(R u80 Z757 80),(R Z4778 u72 72),(R u80 Z757 80),(R u80 Z757 80)⟩,⟨Z1751,(R Z5681 u103 103),Z1751,Z1751⟩,⟨(R u113 Z2510 113),(R Z6837 u4 4),(R u113 Z2510 113),(R u113 Z2510 113)⟩,Z3501⟩,⟨⟨(R Z1121 u24 24),(R Z4892 u72 72),(R Z1121 u24 24),(R Z1121 u24 24)⟩,⟨Z1945,Z5805,Z1945,Z1945⟩,⟨(R u113 Z2713 113),(R Z7046 u108 108),(R u113 Z2713 113),(R u113 Z2713 113)⟩,Z3689⟩⟩,⟨⟨⟨(R (R Z191 u76 76) u84 84),Z4210,(R (R Z191 u76 76) u84 84),(R (R Z191 u76 76) u84 84)⟩,⟨Z1391,(R Z5456 u103 103),Z1391,Z1391⟩,⟨(R Z2184 u108 108),Z6408,(R Z2184 u108 108),(R Z2184 u108 108)⟩,⟨Z2998,Z7371,Z2998,Z2998⟩⟩,⟨⟨(R u78 Z503 78),(R Z4591 u103 103),(R u78 Z503 78),(R u78 Z503 78)⟩,⟨(R u93 (R u78 Z1529 78) 93),Z5588,(R u93 (R u78 Z1529 78) 93),(R u93 (R u78 Z1529 78) 93)⟩,⟨(R u45 Z2331 45),(R Z6734 u4 4),(R u45 Z2331 45),(R u45 Z2331 45)⟩,⟨(R u63 (R Z3237 u61 61) 63),Z7692,(R u63 (R Z3237 u61 61) 63),(R u63 (R Z3237 u61 61) 63)⟩⟩,⟨⟨Z883,(R Z4823 u72 72),Z883,Z883⟩,⟨Z1800,Z5715,Z1800,Z1800⟩,⟨(R u49 Z2528 49),(R (R Z6856 u4 4) u108 108),(R u49 Z2528 49),(R u49 Z2528 49)⟩,Z3542⟩,⟨⟨(R Z1170 u24 24),Z5228,(R Z1170 u24 24),(R Z1170 u24 24)⟩,⟨Z1971,Z5850,Z1971,Z1971⟩,⟨(R u120 Z2764 120),Z7090,(R u120 Z2764 120),(R u120 Z2764 120)⟩,Z3729⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3803,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z1254,Z5261,Z1254,Z1254⟩,⟨Z2034,(R Z6020 u4 4),Z2034,Z2034⟩,⟨(R u120 (R u88 Z2873 88) 120),Z7150,(R u120 (R u88 Z2873 88) 120),(R u120 (R u88 Z2873 88) 120)⟩⟩,⟨⟨(R u78 Z290 78),(R Z4390 u103 103),(R u78 Z290 78),(R u78 Z290 78)⟩,⟨(R u12 Z1416 12),Z5496,(R u12 Z1416 12),(R u12 Z1416 12)⟩,⟨Z2232,Z6552,Z2232,Z2232⟩,⟨Z3052,Z7517,Z3052,Z3052⟩⟩,⟨⟨(R Z559 u76 76),Z4651,(R Z559 u76 76),(R Z559 u76 76)⟩,⟨(R u93 Z1581 93),(R Z5626 u103 103),(R u93 Z1581 93),(R u93 Z1581 93)⟩,⟨(R u45 Z2393 45),(R Z6771 u4 4),(R u45 Z2393 45),(R u45 Z2393 45)⟩,⟨Z3372,(R Z7752 u108 108),Z3372,Z3372⟩⟩,⟨⟨Z982,(R Z4847 u72 72),Z982,Z982⟩,⟨Z1845,Z5745,Z1845,Z1845⟩,⟨(R u49 Z2589 49),Z6903,(R u49 Z2589 49),(R u49 Z2589 49)⟩,Z3615⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3873,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨Z1335,(R Z5290 u103 103),Z1335,Z1335⟩,⟨(R u120 Z2073 120),Z6136,(R u120 Z2073 120),(R u120 Z2073 120)⟩,⟨Z2958,Z7212,Z2958,Z2958⟩⟩,⟨⟨Z343,Z4519,Z343,Z343⟩,⟨Z1452,Z5532,Z1452,Z1452⟩,⟨(R u12 Z2257 12),Z6620,(R u12 Z2257 12),(R u12 Z2257 12)⟩,⟨(R u64 Z3071 64),Z7540,(R u64 Z3071 64),(R u64 Z3071 64)⟩⟩,⟨⟨(R u80 (R u78 Z708 78) 80),Z4704,(R u80 (R u78 Z708 78) 80),(R u80 (R u78 Z708 78) 80)⟩,⟨(R u113 (R u65 Z1704 65) 113),Z5663,(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u49 Z2490 49),(R (R Z6811 u4 4) u108 108),(R u49 Z2490 49),(R u49 Z2490 49)⟩,⟨Z3434,Z7806,Z3434,Z3434⟩⟩,⟨⟨(R u93 Z1076 93),(R Z4874 u72 72),(R u93 Z1076 93),(R u93 Z1076 93)⟩,⟨Z1871,Z5781,Z1871,Z1871⟩,⟨(R Z2649 u56 56),Z6966,(R Z2649 u56 56),(R Z2649 u56 56)⟩,Z3652⟩⟩,⟨⟨⟨(R u65 Z116 65),(R Z4027 u72 72),(R u65 Z116 65),(R u65 Z116 65)⟩,⟨Z1360,Z5432,Z1360,Z1360⟩,⟨Z2158,Z6224,Z2158,Z2158⟩,⟨Z2985,(R Z7325 u108 108),Z2985,Z2985⟩⟩,⟨⟨(R u65 Z441 65),Z4555,(R u65 Z441 65),(R u65 Z441 65)⟩,⟨(R u93 Z1492 93),(R Z5561 u103 103),(R u93 Z1492 93),(R u93 Z1492 93)⟩,⟨(R u109 Z2314 109),(R Z6715 u4 4),(R u109 Z2314 109),(R u109 Z2314 109)⟩,⟨(R u64 Z3169 64),(R Z7598 u108 108),(R u64 Z3169 64),(R u64 Z3169 64)⟩⟩,⟨⟨(R Z776 u77 77),(R Z4802 u72 72),(R Z776 u77 77),(R Z776 u77 77)⟩,⟨Z1759,Z5688,Z1759,Z1759⟩,⟨(R u113 Z2514 113),(R Z6842 u4 4),(R u113 Z2514 113),(R u113 Z2514 113)⟩,Z3512⟩,⟨⟨Z1127,Z5209,Z1127,Z1127⟩,⟨Z1949,(R Z5817 u103 103),Z1949,Z1949⟩,⟨(R u113 Z2726 113),Z7059,(R u113 Z2726 113),(R u113 Z2726 113)⟩,Z3707⟩⟩,⟨⟨⟨(R u65 Z221 65),Z4219,(R u65 Z221 65),(R u65 Z221 65)⟩,⟨Z1395,Z5461,Z1395,Z1395⟩,⟨Z2192,(R Z6424 u108 108),Z2192,Z2192⟩,⟨(R u63 Z3011 63),Z7386,(R u63 Z3011 63),(R u63 Z3011 63)⟩⟩,⟨⟨(R u12 Z513 12),Z4599,(R u12 Z513 12),(R u12 Z513 12)⟩,⟨(R u93 Z1533 93),Z5598,(R u93 Z1533 93),(R u93 Z1533 93)⟩,⟨(R u45 Z2337 45),(R Z6740 u4 4),(R u45 Z2337 45),(R u45 Z2337 45)⟩,⟨(R u64 (R u63 Z3270 63) 64),Z7701,(R u64 (R u63 Z3270 63) 64),(R u64 (R u63 Z3270 63) 64)⟩⟩,⟨⟨Z908,(R Z4828 u72 72),Z908,Z908⟩,⟨(R Z1813 u103 103),Z5720,(R Z1813 u103 103),(R Z1813 u103 103)⟩,⟨(R u113 Z2550 113),(R Z6861 u4 4),(R u113 Z2550 113),(R u113 Z2550 113)⟩,Z3566⟩,⟨⟨(R u88 Z1177 88),Z5236,(R u88 Z1177 88),(R u88 Z1177 88)⟩,⟨Z1975,Z5866,Z1975,Z1975⟩,⟨(R u120 Z2773 120),Z7096,(R u120 Z2773 120),(R u120 Z2773 120)⟩,Z3741⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z3823,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R u93 Z1281 93),Z5270,(R u93 Z1281 93),(R u93 Z1281 93)⟩,⟨Z2041,Z6048,Z2041,Z2041⟩,⟨(R u120 (R u88 Z2882 88) 120),(R Z7156 u108 108),(R u120 (R u88 Z2882 88) 120),(R u120 (R u88 Z2882 88) 120)⟩⟩,⟨⟨Z300,Z4414,Z300,Z300⟩,⟨(R u12 Z1423 12),Z5506,(R u12 Z1423 12),(R u12 Z1423 12)⟩,⟨(R Z2237 u108 108),Z6572,(R Z2237 u108 108),(R Z2237 u108 108)⟩,⟨(R u64 Z3057 64),Z7522,(R u64 Z3057 64),(R u64 Z3057 64)⟩⟩,⟨⟨(R Z563 u76 76),Z4667,(R Z563 u76 76),(R Z563 u76 76)⟩,⟨Z1606,Z5633,Z1606,Z1606⟩,⟨(R u45 Z2397 45),(R Z6775 u4 4),(R u45 Z2397 45),(R u45 Z2397 45)⟩,⟨Z3384,(R Z7769 u108 108),Z3384,Z3384⟩⟩,⟨⟨(R Z986 u84 84),(R Z4852 u72 72),(R Z986 u84 84),(R Z986 u84 84)⟩,⟨Z1851,Z5756,Z1851,Z1851⟩,⟨(R u113 Z2604 113),Z6926,(R u113 Z2604 113),(R u113 Z2604 113)⟩,Z3619⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3877,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z1345,Z5296,Z1345,Z1345⟩,⟨(R u45 Z2096 45),Z6152,(R u45 Z2096 45),(R u45 Z2096 45)⟩,⟨Z2967,Z7285,Z2967,Z2967⟩⟩,⟨⟨(R (R Z350 u72 72) u103 103),Z4526,(R (R Z350 u72 72) u103 103),(R (R Z350 u72 72) u103 103)⟩,⟨(R (R Z1465 u76 76) u84 84),Z5536,(R (R Z1465 u76 76) u84 84),(R (R Z1465 u76 76) u84 84)⟩,⟨(R u12 Z2262 12),(R Z6640 u108 108),(R u12 Z2262 12),(R u12 Z2262 12)⟩,⟨Z3087,(R Z7546 u108 108),Z3087,Z3087⟩⟩,⟨⟨(R u78 (R Z722 u77 77) 78),(R Z4769 u72 72),(R u78 (R Z722 u77 77) 78),(R u78 (R Z722 u77 77) 78)⟩,⟨Z1729,Z5667,Z1729,Z1729⟩,⟨(R u49 Z2497 49),(R Z6816 u4 4),(R u49 Z2497 49),(R u49 Z2497 49)⟩,⟨Z3460,(R Z7825 u108 108),Z3460,Z3460⟩⟩,⟨⟨(R u93 Z1088 93),(R (R Z4880 u72 72) u103 103),(R u93 Z1088 93),(R u93 Z1088 93)⟩,⟨(R u109 Z1917 109),(R Z5793 u103 103),(R u109 Z1917 109),(R u109 Z1917 109)⟩,⟨(R u120 Z2665 120),(R Z7002 u108 108),(R u120 Z2665 120),(R u120 Z2665 120)⟩,Z3675⟩⟩,⟨⟨⟨(R u65 Z126 65),(R Z4039 u72 72),(R u65 Z126 65),(R u65 Z126 65)⟩,⟨Z1381,Z5437,Z1381,Z1381⟩,⟨Z2162,Z6264,Z2162,Z2162⟩,⟨Z2989,Z7345,Z2989,Z2989⟩⟩,⟨⟨Z459,Z4563,Z459,Z459⟩,⟨(R u93 (R Z1499 u77 77) 93),Z5569,(R u93 (R Z1499 u77 77) 93),(R u93 (R Z1499 u77 77) 93)⟩,⟨(R u109 Z2319 109),(R Z6721 u4 4),(R u109 Z2319 109),(R u109 Z2319 109)⟩,⟨(R Z3206 u128 128),Z7606,(R Z3206 u128 128),(R Z3206 u128 128)⟩⟩,⟨⟨(R u80 (R u78 Z819 78) 80),(R Z4808 u72 72),(R u80 (R u78 Z819 78) 80),(R u80 (R u78 Z819 78) 80)⟩,⟨Z1763,Z5700,Z1763,Z1763⟩,⟨(R u113 Z2519 113),(R Z6846 u4 4),(R u113 Z2519 113),(R u113 Z2519 113)⟩,Z3530⟩,⟨⟨(R u88 Z1135 88),Z5215,(R u88 Z1135 88),(R u88 Z1135 88)⟩,⟨Z1956,(R Z5825 u103 103),Z1956,Z1956⟩,⟨Z2743,Z7066,Z2743,Z2743⟩,Z3713⟩⟩,⟨⟨⟨(R u65 Z233 65),Z4231,(R u65 Z233 65),(R u65 Z233 65)⟩,⟨Z1404,Z5471,Z1404,Z1404⟩,⟨Z2203,Z6496,Z2203,Z2203⟩,⟨Z3028,Z7492,Z3028,Z3028⟩⟩,⟨⟨(R u12 Z518 12),Z4611,(R u12 Z518 12),(R u12 Z518 12)⟩,⟨Z1553,Z5602,Z1553,Z1553⟩,⟨(R u109 (R u78 Z2359 78) 109),(R Z6748 u4 4),(R u109 (R u78 Z2359 78) 109),(R u109 (R u78 Z2359 78) 109)⟩,⟨(R u64 Z3277 64),Z7708,(R u64 Z3277 64),(R u64 Z3277 64)⟩⟩,⟨⟨Z929,(R Z4832 u72 72),Z929,Z929⟩,⟨Z1818,(R Z5726 u103 103),Z1818,Z1818⟩,⟨(R u113 Z2554 113),(R (R Z6866 u4 4) u108 108),(R u113 Z2554 113),(R u113 Z2554 113)⟩,Z3572⟩,⟨⟨(R u88 Z1181 88),Z5242,(R u88 Z1181 88),(R u88 Z1181 88)⟩,⟨Z1984,(R Z5968 u4 4),Z1984,Z1984⟩,⟨Z2780,Z7101,Z2780,Z2780⟩,Z3760⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z18 1),Z3765,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z1192,(R Z5250 u103 103),Z1192,Z1192⟩,⟨Z1999,(R Z5996 u4 4),Z1999,Z1999⟩,⟨(R Z2810 u56 56),Z7122,(R Z2810 u56 56),(R Z2810 u56 56)⟩⟩,⟨⟨Z259,Z4332,Z259,Z259⟩,⟨Z1409,(R Z5482 u103 103),Z1409,Z1409⟩,⟨Z2212,Z6524,Z2212,Z2212⟩,⟨Z3045,Z7497,Z3045,Z3045⟩⟩,⟨⟨Z538,(R Z4629 u103 103),Z538,Z538⟩,⟨(R u29 Z1564 29),Z5614,(R u29 Z1564 29),(R u29 Z1564 29)⟩,⟨(R u109 (R u78 Z2364 78) 109),(R Z6760 u4 4),(R u109 (R u78 Z2364 78) 109),(R u109 (R u78 Z2364 78) 109)⟩,⟨Z3319,Z7725,Z3319,Z3319⟩⟩,⟨⟨Z934,(R Z4839 u72 72),Z934,Z934⟩,⟨Z1824,Z5733,Z1824,Z1824⟩,⟨Z2574,(R Z6876 u4 4),Z2574,Z2574⟩,Z3589⟩⟩,⟨⟨⟨Z35,Z3847,Z35,Z35⟩,⟨(R u93 Z1299 93),Z5279,(R u93 Z1299 93),(R u93 Z1299 93)⟩,⟨Z2052,Z6080,Z2052,Z2052⟩,⟨(R u113 Z2927 113),Z7205,(R u113 Z2927 113),(R u113 Z2927 113)⟩⟩,⟨⟨Z309,Z4462,Z309,Z309⟩,⟨(R u12 Z1429 12),Z5519,(R u12 Z1429 12),(R u12 Z1429 12)⟩,⟨(R u12 Z2246 12),Z6588,(R u12 Z2246 12),(R u12 Z2246 12)⟩,⟨Z3062,Z7527,Z3062,Z3062⟩⟩,⟨⟨(R (R u12 (R Z586 u4 4) 12) u16 16),Z4686,(R (R u12 (R Z586 u4 4) 12) u16 16),(R (R u12 (R Z586 u4 4) 12) u16 16)⟩,⟨(R u88 (R u80 Z1649 80) 88),Z5653,(R u88 (R u80 Z1649 80) 88),(R u88 (R u80 Z1649 80) 88)⟩,⟨Z2435,(R (R Z6799 u4 4) u108 108),Z2435,Z2435⟩,⟨Z3395,(R Z7778 u108 108),Z3395,Z3395⟩⟩,⟨⟨(R u20 Z1004 20),(R (R Z4860 u72 72) u103 103),(R u20 Z1004 20),(R u20 Z1004 20)⟩,⟨Z1863,(R Z5766 u103 103),Z1863,Z1863⟩,⟨(R u113 Z2615 113),(R Z6952 u108 108),(R u113 Z2615 113),(R u113 Z2615 113)⟩,Z3639⟩⟩,⟨⟨⟨(R u1 Z99 1),(R Z3983 u72 72),(R u1 Z99 1),(R u1 Z99 1)⟩,⟨Z1353,Z5305,Z1353,Z1353⟩,⟨(R u109 Z2122 109),Z6192,(R u109 Z2122 109),(R u109 Z2122 109)⟩,⟨Z2973,Z7312,Z2973,Z2973⟩⟩,⟨⟨(R (R (R Z378 u4 4) u16 16) u24 24),Z4536,(R (R (R Z378 u4 4) u16 16) u24 24),(R (R (R Z378 u4 4) u16 16) u24 24)⟩,⟨(R (R u29 Z1483 29) u61 61),Z5544,(R (R u29 Z1483 29) u61 61),(R (R u29 Z1483 29) u61 61)⟩,⟨(R u45 Z2301 45),Z6664,(R u45 Z2301 45),(R u45 Z2301 45)⟩,⟨(R Z3102 u108 108),Z7553,(R Z3102 u108 108),(R Z3102 u108 108)⟩⟩,⟨⟨Z750,(R Z4775 u72 72),Z750,Z750⟩,⟨Z1736,Z5675,Z1736,Z1736⟩,⟨(R u113 Z2507 113),(R Z6834 u4 4),(R u113 Z2507 113),(R u113 Z2507 113)⟩,⟨Z3467,Z7846,Z3467,Z3467⟩⟩,⟨⟨(R Z1117 u24 24),(R Z4887 u72 72),(R Z1117 u24 24),(R Z1117 u24 24)⟩,⟨Z1937,Z5800,Z1937,Z1937⟩,⟨(R u49 Z2682 49),Z7022,(R u49 Z2682 49),(R u49 Z2682 49)⟩,Z3683⟩⟩,⟨⟨⟨(R (R (R Z188 u72 72) u76 76) u84 84),Z4198,(R (R (R Z188 u72 72) u76 76) u84 84),(R (R (R Z188 u72 72) u76 76) u84 84)⟩,⟨Z1388,Z5449,Z1388,Z1388⟩,⟨Z2180,Z6360,Z2180,Z2180⟩,⟨Z2995,Z7364,Z2995,Z2995⟩⟩,⟨⟨(R u78 Z492 78),Z4580,(R u78 Z492 78),(R u78 Z492 78)⟩,⟨(R u29 Z1507 29),Z5578,(R u29 Z1507 29),(R u29 Z1507 29)⟩,⟨(R u109 (R Z2328 u77 77) 109),(R Z6728 u4 4),(R u109 (R Z2328 u77 77) 109),(R u109 (R Z2328 u77 77) 109)⟩,⟨(R u64 (R u63 Z3217 63) 64),Z7689,(R u64 (R u63 Z3217 63) 64),(R u64 (R u63 Z3217 63) 64)⟩⟩,⟨⟨(R u113 (R u65 Z872 65) 113),(R Z4819 u72 72),(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨Z1788,Z5711,Z1788,Z1788⟩,⟨(R u49 Z2525 49),(R Z6852 u4 4),(R u49 Z2525 49),(R u49 Z2525 49)⟩,Z3538⟩,⟨⟨Z1148,Z5224,Z1148,Z1148⟩,⟨Z1967,Z5838,Z1967,Z1967⟩,⟨(R Z2760 u56 56),Z7087,(R Z2760 u56 56),(R Z2760 u56 56)⟩,Z3722⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3794,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R u120 (R u88 Z1236 88) 120),Z5258,(R u120 (R u88 Z1236 88) 120),(R u120 (R u88 Z1236 88) 120)⟩,⟨Z2030,(R Z6008 u4 4),Z2030,Z2030⟩,⟨(R u120 Z2867 120),Z7139,(R u120 Z2867 120),(R u120 Z2867 120)⟩⟩,⟨⟨(R Z272 u14 14),Z4363,(R Z272 u14 14),(R Z272 u14 14)⟩,⟨Z1413,Z5489,Z1413,Z1413⟩,⟨Z2229,(R Z6541 u108 108),Z2229,Z2229⟩,⟨Z3049,Z7514,Z3049,Z3049⟩⟩,⟨⟨Z556,(R Z4642 u103 103),Z556,Z556⟩,⟨(R u63 (R u29 Z1568 29) 63),Z5620,(R u63 (R u29 Z1568 29) 63),(R u63 (R u29 Z1568 29) 63)⟩,⟨(R u45 Z2384 45),(R Z6766 u4 4),(R u45 Z2384 45),(R u45 Z2384 45)⟩,⟨Z3335,(R Z7748 u108 108),Z3335,Z3335⟩⟩,⟨⟨Z979,(R Z4843 u72 72),Z979,Z979⟩,⟨Z1832,Z5740,Z1832,Z1832⟩,⟨(R u49 Z2578 49),Z6891,(R u49 Z2578 49),(R u49 Z2578 49)⟩,Z3596⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3861,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z1329,(R Z5286 u103 103),Z1329,Z1329⟩,⟨Z2067,Z6120,Z2067,Z2067⟩,⟨Z2942,Z7209,Z2942,Z2942⟩⟩,⟨⟨Z322,Z4514,Z322,Z322⟩,⟨Z1440,Z5525,Z1440,Z1440⟩,⟨(R u12 Z2252 12),Z6608,(R u12 Z2252 12),(R u12 Z2252 12)⟩,⟨Z3067,Z7534,Z3067,Z3067⟩⟩,⟨⟨(R (R u12 (R Z591 u4 4) 12) u16 16),Z4701,(R (R u12 (R Z591 u4 4) 12) u16 16),(R (R u12 (R Z591 u4 4) 12) u16 16)⟩,⟨(R u49 (R u1 Z1679 1) 49),Z5658,(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u80 Z2470 80),(R Z6804 u4 4),(R u80 Z2470 80),(R u80 Z2470 80)⟩,⟨Z3427,(R Z7797 u108 108),Z3427,Z3427⟩⟩,⟨⟨Z1042,(R Z4869 u72 72),Z1042,Z1042⟩,⟨(R Z1868 u108 108),Z5776,(R Z1868 u108 108),(R Z1868 u108 108)⟩,⟨Z2628,Z6956,Z2628,Z2628⟩,Z3647⟩⟩,⟨⟨⟨(R u1 Z103 1),(R Z4012 u72 72),(R u1 Z103 1),(R u1 Z103 1)⟩,⟨Z1357,Z5426,Z1357,Z1357⟩,⟨Z2151,Z6212,Z2151,Z2151⟩,⟨Z2979,Z7316,Z2979,Z2979⟩⟩,⟨⟨Z429,Z4546,Z429,Z429⟩,⟨(R u93 Z1488 93),Z5554,(R u93 Z1488 93),(R u93 Z1488 93)⟩,⟨(R u45 Z2308 45),Z6692,(R u45 Z2308 45),(R u45 Z2308 45)⟩,⟨(R u109 (R u93 Z3150 93) 109),(R Z7581 u108 108),(R u109 (R u93 Z3150 93) 109),(R u109 (R u93 Z3150 93) 109)⟩⟩,⟨⟨(R u80 Z758 80),(R Z4779 u72 72),(R u80 Z758 80),(R u80 Z758 80)⟩,⟨Z1752,(R Z5682 u103 103),Z1752,Z1752⟩,⟨(R u113 Z2511 113),(R Z6839 u4 4),(R u113 Z2511 113),(R u113 Z2511 113)⟩,Z3505⟩,⟨⟨(R u88 Z1122 88),(R Z4895 u72 72),(R u88 Z1122 88),(R u88 Z1122 88)⟩,⟨Z1946,Z5808,Z1946,Z1946⟩,⟨(R u113 Z2714 113),Z7054,(R u113 Z2714 113),(R u113 Z2714 113)⟩,Z3690⟩⟩,⟨⟨⟨(R (R (R Z192 u72 72) u76 76) u84 84),Z4211,(R (R (R Z192 u72 72) u76 76) u84 84),(R (R (R Z192 u72 72) u76 76) u84 84)⟩,⟨Z1392,Z5457,Z1392,Z1392⟩,⟨(R Z2185 u108 108),Z6412,(R Z2185 u108 108),(R Z2185 u108 108)⟩,⟨Z2999,Z7375,Z2999,Z2999⟩⟩,⟨⟨(R u78 Z504 78),(R Z4592 u103 103),(R u78 Z504 78),(R u78 Z504 78)⟩,⟨(R u93 Z1530 93),Z5589,(R u93 Z1530 93),(R u93 Z1530 93)⟩,⟨(R u45 Z2332 45),(R Z6735 u4 4),(R u45 Z2332 45),(R u45 Z2332 45)⟩,⟨(R u64 (R u63 Z3265 63) 64),Z7697,(R u64 (R u63 Z3265 63) 64),(R u64 (R u63 Z3265 63) 64)⟩⟩,⟨⟨(R u20 Z894 20),(R Z4824 u72 72),(R u20 Z894 20),(R u20 Z894 20)⟩,⟨Z1801,(R Z5717 u103 103),Z1801,Z1801⟩,⟨(R u49 Z2530 49),(R Z6857 u4 4),(R u49 Z2530 49),(R u49 Z2530 49)⟩,Z3543⟩,⟨⟨(R Z1172 u24 24),Z5230,(R Z1172 u24 24),(R Z1172 u24 24)⟩,⟨Z1972,Z5854,Z1972,Z1972⟩,⟨Z2770,Z7091,Z2770,Z2770⟩,Z3733⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3813,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R u29 Z1255 29),Z5262,(R u29 Z1255 29),(R u29 Z1255 29)⟩,⟨Z2035,(R Z6024 u4 4),Z2035,Z2035⟩,⟨(R u120 (R u88 Z2876 88) 120),(R Z7152 u108 108),(R u120 (R u88 Z2876 88) 120),(R u120 (R u88 Z2876 88) 120)⟩⟩,⟨⟨(R u78 Z291 78),Z4402,(R u78 Z291 78),(R u78 Z291 78)⟩,⟨(R u20 Z1418 20),Z5497,(R u20 Z1418 20),(R u20 Z1418 20)⟩,⟨Z2233,Z6556,Z2233,Z2233⟩,⟨(R u64 Z3053 64),Z7518,(R u64 Z3053 64),(R u64 Z3053 64)⟩⟩,⟨⟨(R Z560 u76 76),Z4655,(R Z560 u76 76),(R Z560 u76 76)⟩,⟨(R u93 Z1590 93),(R Z5627 u103 103),(R u93 Z1590 93),(R u93 Z1590 93)⟩,⟨(R u63 (R u45 Z2394 45) 63),(R (R Z6772 u4 4) u108 108),(R u63 (R u45 Z2394 45) 63),(R u63 (R u45 Z2394 45) 63)⟩,⟨Z3373,Z7754,Z3373,Z3373⟩⟩,⟨⟨(R Z983 u84 84),(R Z4849 u72 72),(R Z983 u84 84),(R Z983 u84 84)⟩,⟨Z1847,Z5750,Z1847,Z1847⟩,⟨(R u49 Z2591 49),Z6918,(R u49 Z2591 49),(R u49 Z2591 49)⟩,Z3616⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3874,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z1336,Z5292,Z1336,Z1336⟩,⟨(R (R Z2078 u72 72) u103 103),Z6140,(R (R Z2078 u72 72) u103 103),(R (R Z2078 u72 72) u103 103)⟩,⟨Z2959,(R Z7220 u108 108),Z2959,Z2959⟩⟩,⟨⟨(R Z347 u72 72),(R Z4521 u103 103),(R Z347 u72 72),(R Z347 u72 72)⟩,⟨(R (R Z1460 u76 76) u84 84),Z5533,(R (R Z1460 u76 76) u84 84),(R (R Z1460 u76 76) u84 84)⟩,⟨(R u12 Z2258 12),Z6624,(R u12 Z2258 12),(R u12 Z2258 12)⟩,⟨Z3072,Z7542,Z3072,Z3072⟩⟩,⟨⟨(R u80 (R u78 Z709 78) 80),Z4722,(R u80 (R u78 Z709 78) 80),(R u80 (R u78 Z709 78) 80)⟩,⟨(R u113 (R u65 Z1705 65) 113),(R Z5664 u103 103),(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u49 Z2491 49),(R Z6812 u4 4),(R u49 Z2491 49),(R u49 Z2491 49)⟩,⟨Z3436,Z7810,Z3436,Z3436⟩⟩,⟨⟨(R u93 Z1077 93),(R (R Z4876 u72 72) u103 103),(R u93 Z1077 93),(R u93 Z1077 93)⟩,⟨(R u45 Z1873 45),Z5786,(R u45 Z1873 45),(R u45 Z1873 45)⟩,⟨(R u120 Z2659 120),Z6984,(R u120 Z2659 120),(R u120 Z2659 120)⟩,Z3671⟩⟩,⟨⟨⟨(R u65 Z117 65),(R Z4030 u72 72),(R u65 Z117 65),(R u65 Z117 65)⟩,⟨Z1369,Z5433,Z1369,Z1369⟩,⟨Z2159,Z6244,Z2159,Z2159⟩,⟨Z2986,Z7326,Z2986,Z2986⟩⟩,⟨⟨(R u65 Z446 65),Z4556,(R u65 Z446 65),(R u65 Z446 65)⟩,⟨(R u93 Z1493 93),(R Z5563 u103 103),(R u93 Z1493 93),(R u93 Z1493 93)⟩,⟨(R u109 Z2315 109),(R Z6717 u4 4),(R u109 Z2315 109),(R u109 Z2315 109)⟩,⟨(R u64 Z3170 64),Z7599,(R u64 Z3170 64),(R u64 Z3170 64)⟩⟩,⟨⟨(R u80 (R u78 Z806 78) 80),(R Z4803 u72 72),(R u80 (R u78 Z806 78) 80),(R u80 (R u78 Z806 78) 80)⟩,⟨Z1760,Z5691,Z1760,Z1760⟩,⟨(R u113 Z2515 113),(R Z6843 u4 4),(R u113 Z2515 113),(R u113 Z2515 113)⟩,Z3514⟩,⟨⟨Z1131,Z5211,Z1131,Z1131⟩,⟨Z1950,(R Z5818 u103 103),Z1950,Z1950⟩,⟨Z2731,Z7060,Z2731,Z2731⟩,Z3708⟩⟩,⟨⟨⟨(R u65 Z226 65),(R Z4222 u103 103),(R u65 Z226 65),(R u65 Z226 65)⟩,⟨Z1396,Z5462,Z1396,Z1396⟩,⟨Z2197,Z6428,Z2197,Z2197⟩,⟨(R u63 Z3017 63),Z7390,(R u63 Z3017 63),(R u63 Z3017 63)⟩⟩,⟨⟨(R u12 Z515 12),Z4602,(R u12 Z515 12),(R u12 Z515 12)⟩,⟨(R u93 (R u78 Z1534 78) 93),Z5599,(R u93 (R u78 Z1534 78) 93),(R u93 (R u78 Z1534 78) 93)⟩,⟨(R u109 Z2356 109),(R Z6742 u4 4),(R u109 Z2356 109),(R u109 Z2356 109)⟩,⟨(R u64 (R u63 Z3271 63) 64),Z7703,(R u64 (R u63 Z3271 63) 64),(R u64 (R u63 Z3271 63) 64)⟩⟩,⟨⟨Z926,(R Z4829 u72 72),Z926,Z926⟩,⟨(R Z1814 u103 103),Z5722,(R Z1814 u103 103),(R Z1814 u103 103)⟩,⟨(R u113 Z2551 113),(R (R Z6863 u4 4) u108 108),(R u113 Z2551 113),(R u113 Z2551 113)⟩,Z3568⟩,⟨⟨(R u88 Z1178 88),Z5238,(R u88 Z1178 88),(R u88 Z1178 88)⟩,⟨Z1976,(R Z5956 u4 4),Z1976,Z1976⟩,⟨(R u120 Z2774 120),Z7098,(R u120 Z2774 120),(R u120 Z2774 120)⟩,Z3756⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),Z3830,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R u93 Z1286 93),Z5272,(R u93 Z1286 93),(R u93 Z1286 93)⟩,⟨Z2043,Z6064,Z2043,Z2043⟩,⟨(R u120 (R u88 Z2885 88) 120),Z7165,(R u120 (R u88 Z2885 88) 120),(R u120 (R u88 Z2885 88) 120)⟩⟩,⟨⟨Z303,Z4426,Z303,Z303⟩,⟨(R u20 Z1424 20),Z5510,(R u20 Z1424 20),(R u20 Z1424 20)⟩,⟨(R Z2238 u108 108),(R Z6573 u108 108),(R Z2238 u108 108),(R Z2238 u108 108)⟩,⟨(R u64 Z3058 64),Z7523,(R u64 Z3058 64),(R u64 Z3058 64)⟩⟩,⟨⟨(R u12 Z568 12),Z4668,(R u12 Z568 12),(R u12 Z568 12)⟩,⟨(R (R Z1627 u16 16) u24 24),Z5638,(R (R Z1627 u16 16) u24 24),(R (R Z1627 u16 16) u24 24)⟩,⟨(R u63 (R u45 Z2398 45) 63),(R Z6777 u4 4),(R u63 (R u45 Z2398 45) 63),(R u63 (R u45 Z2398 45) 63)⟩,⟨Z3385,Z7770,Z3385,Z3385⟩⟩,⟨⟨Z988,(R Z4853 u72 72),Z988,Z988⟩,⟨Z1854,Z5758,Z1854,Z1854⟩,⟨(R u113 Z2605 113),Z6946,(R u113 Z2605 113),(R u113 Z2605 113)⟩,Z3620⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3880,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z1346,Z5298,Z1346,Z1346⟩,⟨(R u109 Z2110 109),Z6156,(R u109 Z2110 109),(R u109 Z2110 109)⟩,⟨Z2968,Z7307,Z2968,Z2968⟩⟩,⟨⟨(R (R Z351 u72 72) u103 103),Z4527,(R (R Z351 u72 72) u103 103),(R (R Z351 u72 72) u103 103)⟩,⟨(R u29 Z1469 29),Z5537,(R u29 Z1469 29),(R u29 Z1469 29)⟩,⟨Z2263,(R Z6644 u108 108),Z2263,Z2263⟩,⟨Z3093,(R Z7547 u108 108),Z3093,Z3093⟩⟩,⟨⟨Z724,(R Z4771 u72 72),Z724,Z724⟩,⟨Z1730,Z5669,Z1730,Z1730⟩,⟨(R u49 Z2500 49),(R Z6830 u4 4),(R u49 Z2500 49),(R u49 Z2500 49)⟩,⟨Z3462,(R Z7830 u108 108),Z3462,Z3462⟩⟩,⟨⟨Z1091,(R (R Z4881 u72 72) u103 103),Z1091,Z1091⟩,⟨(R Z1920 u103 103),(R Z5794 u103 103),(R Z1920 u103 103),(R Z1920 u103 103)⟩,⟨(R u120 Z2666 120),Z7003,(R u120 Z2666 120),(R u120 Z2666 120)⟩,Z3677⟩⟩,⟨⟨⟨(R u65 Z127 65),(R Z4042 u72 72),(R u65 Z127 65),(R u65 Z127 65)⟩,⟨Z1382,Z5438,Z1382,Z1382⟩,⟨Z2170,(R Z6268 u108 108),Z2170,Z2170⟩,⟨Z2990,(R Z7346 u108 108),Z2990,Z2990⟩⟩,⟨⟨(R u12 Z462 12),Z4567,(R u12 Z462 12),(R u12 Z462 12)⟩,⟨(R u29 Z1501 29),Z5570,(R u29 Z1501 29),(R u29 Z1501 29)⟩,⟨(R u109 Z2320 109),(R Z6723 u4 4),(R u109 Z2320 109),(R u109 Z2320 109)⟩,⟨(R Z3207 u128 128),Z7608,(R Z3207 u128 128),(R Z3207 u128 128)⟩⟩,⟨⟨(R u80 (R (R Z828 u72 72) u76 76) 80),(R Z4811 u72 72),(R u80 (R (R Z828 u72 72) u76 76) 80),(R u80 (R (R Z828 u72 72) u76 76) 80)⟩,⟨Z1765,Z5705,Z1765,Z1765⟩,⟨(R u113 Z2521 113),(R Z6848 u4 4),(R u113 Z2521 113),(R u113 Z2521 113)⟩,Z3531⟩,⟨⟨(R u88 Z1136 88),Z5216,(R u88 Z1136 88),(R u88 Z1136 88)⟩,⟨Z1957,(R Z5826 u103 103),Z1957,Z1957⟩,⟨Z2754,Z7082,Z2754,Z2754⟩,Z3715⟩⟩,⟨⟨⟨(R u65 Z239 65),Z4235,(R u65 Z239 65),(R u65 Z239 65)⟩,⟨Z1405,Z5474,Z1405,Z1405⟩,⟨Z2205,Z6500,Z2205,Z2205⟩,⟨Z3029,Z7493,Z3029,Z3029⟩⟩,⟨⟨(R u12 Z519 12),Z4612,(R u12 Z519 12),(R u12 Z519 12)⟩,⟨(R u29 Z1554 29),Z5603,(R u29 Z1554 29),(R u29 Z1554 29)⟩,⟨(R u109 Z2360 109),(R Z6753 u4 4),(R u109 Z2360 109),(R u109 Z2360 109)⟩,⟨(R u64 Z3280 64),Z7710,(R u64 Z3280 64),(R u64 Z3280 64)⟩⟩,⟨⟨(R Z930 u84 84),(R Z4833 u72 72),(R Z930 u84 84),(R Z930 u84 84)⟩,⟨Z1819,(R Z5727 u103 103),Z1819,Z1819⟩,⟨(R u113 Z2555 113),(R (R Z6867 u4 4) u108 108),(R u113 Z2555 113),(R u113 Z2555 113)⟩,Z3574⟩,⟨⟨(R u88 Z1182 88),Z5244,(R u88 Z1182 88),(R u88 Z1182 88)⟩,⟨Z1987,(R Z5976 u4 4),Z1987,Z1987⟩,⟨Z2785,Z7103,Z2785,Z2785⟩,Z3761⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p26747 ok26747)
