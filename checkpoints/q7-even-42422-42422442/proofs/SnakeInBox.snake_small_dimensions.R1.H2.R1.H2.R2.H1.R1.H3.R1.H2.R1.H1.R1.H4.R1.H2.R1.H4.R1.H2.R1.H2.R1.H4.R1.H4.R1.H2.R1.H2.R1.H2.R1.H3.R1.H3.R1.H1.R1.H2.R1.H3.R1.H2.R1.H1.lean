import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H3_R1_H3_R1_H1_R1_H2_R1_H3_R1_H2_R1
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
private def s29388 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3539313) (lf 57349) (lf 57349)) (node (lf 828746454143238280) (lf 7379481350381815316524) (lf 828746454143238280) (lf 828746454143238280)) (node (lf 1613893) (lf 15838806024) (lf 1613893) (lf 1613893)) (node (lf 15638241445) (lf 16509747288) (lf 15638241445) (lf 15638241445))) (node (node (lf 1122313) (lf 963856087935901724) (lf 1122313) (lf 1122313)) (node (lf 2617548809) (lf 698139315229851656) (lf 2617548809) (lf 2617548809)) (node (lf 1663115) (lf 6789077436038792790028) (lf 1663115) (lf 1663115)) (node (lf 1657385142991847472) (lf 1062946280223146022) (lf 1657385142991847472) (lf 1657385142991847472))) (node (node (lf 96217938927759) (lf 7895891089861657165840) (lf 96217938927759) (lf 96217938927759)) (node (lf 105015240155279) (lf 792718756635082774) (lf 105015240155279) (lf 105015240155279)) (node (lf 117112149942421) (lf 7231871355800711905300) (lf 117112149942421) (lf 117112149942421)) (node (lf 1720444884026638398) (lf 9003083061446384140336) (lf 1720444884026638398) (lf 1720444884026638398))) (node (node (lf 99516339626131) (lf 963853888912801816) (lf 99516339626131) (lf 99516339626131)) (node (lf 93696104703966975552176150) (lf 1130537658029604902) (lf 93696104703966975552176150) (lf 93696104703966975552176150)) (node (lf 15101304989) (lf 101166076067876) (lf 15101304989) (lf 15101304989)) (node (lf 3506477) (lf 140753327751248) (lf 3506477) (lf 3506477)))) (node (node (node (lf 1335435) (lf 3473789) (lf 1335435) (lf 1335435)) (node (lf 103914386137229) (lf 9371954890327439704108) (lf 103914386137229) (lf 103914386137229)) (node (lf 98531217821732469624815622) (lf 8560036922513145774088) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 16040927463) (lf 6789149506826970382372) (lf 16040927463) (lf 16040927463))) (node (node (lf 900803497552822404) (lf 11543273516) (lf 900803497552822404) (lf 900803497552822404)) (node (lf 7046832137) (lf 137997836812296) (lf 7046832137) (lf 7046832137)) (node (lf 16040730767) (lf 1062977064804352012) (lf 16040730767) (lf 16040730767)) (node (lf 16443662517) (lf 8560172046994641551398) (lf 16443662517) (lf 16443662517))) (node (node (lf 44531361898505) (lf 94567664025616) (lf 44531361898505) (lf 44531361898505)) (node (lf 401455) (lf 12349300792) (lf 401455) (lf 401455)) (node (lf 103367511432038939215151174) (lf 129752304910356) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 3285391) (lf 1062963873617412152) (lf 3285391) (lf 3285391))) (node (node (lf 7822230218758660702340) (lf 7895918118056491204636) (lf 7822230218758660702340) (lf 7822230218758660702340)) (node (lf 516123) (lf 891820488761327684) (lf 516123) (lf 516123)) (node (lf 14967038111) (lf 11140792358) (lf 14967038111) (lf 14967038111)) (lf 3195205))) (node (node (node (lf 10000343173) (lf 900827137522073616) (lf 10000343173) (lf 10000343173)) (node (lf 999903581552459926) (lf 109963242962996) (lf 999903581552459926) (lf 999903581552459926)) (node (lf 48933166964745) (lf 8560117987306438590472) (lf 48933166964745) (lf 48933166964745)) (node (lf 16040960235) (lf 7231952429390097743908) (lf 16040960235) (lf 16040960235))) (node (node (lf 1946263557) (lf 117658683621430) (lf 1946263557) (lf 1946263557)) (node (lf 97318390292645) (lf 85221547114508) (lf 97318390292645) (lf 97318390292645)) (node (lf 794705) (lf 747675609374965774) (lf 794705) (lf 794705)) (node (lf 17114783975) (lf 1107976775717814310) (lf 17114783975) (lf 17114783975))) (node (node (lf 114910844559503) (lf 139647641436176) (lf 114910844559503) (lf 114910844559503)) (node (lf 16308936883) (lf 2056428) (lf 16308936883) (lf 16308936883)) (node (lf 53332287348809) (lf 17181098006) (lf 53332287348809) (lf 53332287348809)) (node (lf 3211535) (lf 1062958376864497732) (lf 3211535) (lf 3211535))) (node (node (lf 118207768879251) (lf 1144000075715231772) (lf 118207768879251) (lf 118207768879251)) (node (lf 2056363) (lf 138004279394392) (lf 2056363) (lf 2056363)) (node (lf 1153045214564942032) (lf 107764488110136) (lf 1153045214564942032) (lf 1153045214564942032)) (lf 3539277))) (node (node (node (lf 2617368583) (lf 10201096216) (lf 2617368583) (lf 2617368583)) (node (lf 125905692565637) (lf 1144037459110920246) (lf 125905692565637) (lf 125905692565637)) (node (lf 128107132035271) (lf 1153030365385375752) (lf 128107132035271) (lf 128107132035271)) (node (lf 8523735087) (lf 1044925280483475492) (lf 8523735087) (lf 8523735087))) (node (node (lf 774704907479523460) (lf 17047249022) (lf 774704907479523460) (lf 774704907479523460)) (node (lf 1433647) (lf 1098963530759962638) (lf 1433647) (lf 1433647)) (node (lf 16309199059) (lf 101165002326036) (lf 16309199059) (lf 16309199059)) (node (lf 140753999134952) (lf 882802289893998640) (lf 140753999134952) (lf 140753999134952))) (node (node (lf 14161191059) (lf 6641602569237720039448) (lf 14161191059) (lf 14161191059)) (node (lf 134702591025301) (lf 1044925283906158628) (lf 134702591025301) (lf 134702591025301)) (node (lf 1827037) (lf 7305739397988488773654) (lf 1827037) (lf 1827037)) (node (lf 3440925) (lf 8560226107782356140102) (lf 3440925) (lf 3440925))) (node (node (lf 31337759301641) (lf 8264952079822667284510) (lf 31337759301641) (lf 31337759301641)) (node (lf 8523341879) (lf 7231790284410349322248) (lf 8523341879) (lf 8523341879)) (node (lf 1990891) (lf 114362497499206) (lf 1990891) (lf 1990891)) (lf 3408225)))) (node (node (node (node (lf 155659) (lf 3211639) (lf 155659) (lf 155659)) (node (lf 237595) (lf 11543167020) (lf 237595) (lf 237595)) (node (lf 97926681115941660810297348) (lf 6493992579054663139336) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 16443547845) (lf 135255500439656) (lf 16443547845) (lf 16443547845))) (node (node (lf 4899151881) (lf 10603487262) (lf 4899151881) (lf 4899151881)) (node (lf 7046832167) (lf 738675560167014408) (lf 7046832167) (lf 7046832167)) (node (lf 182524299526212) (lf 127552744914956) (lf 182524299526212) (lf 182524299526212)) (node (lf 16577896691) (lf 7231952430489609371686) (lf 16577896691) (lf 16577896691))) (node (node (lf 10671480971) (lf 85771570872336) (lf 10671480971) (lf 10671480971)) (node (lf 131404458746023) (lf 1071941933532561430) (lf 131404458746023) (lf 131404458746023)) (node (lf 1098999269653364932) (lf 9076545763175022510100) (lf 1098999269653364932) (lf 1098999269653364932)) (node (lf 9445881521099734106334) (lf 9002893914660080746552) (lf 9445881521099734106334) (lf 9445881521099734106334))) (node (node (lf 99516339658901) (lf 117657945423896) (lf 99516339658901) (lf 99516339658901)) (node (lf 3825655861) (lf 891809493645049904) (lf 3825655861) (lf 3825655861)) (node (lf 6510338135) (lf 11006574628) (lf 6510338135) (lf 6510338135)) (node (lf 3359031) (lf 17181802584) (lf 3359031) (lf 3359031)))) (node (node (node (lf 7158066364012550996100) (lf 3383707) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 990895282651873428) (lf 109962840309806) (lf 990895282651873428) (lf 990895282651873428)) (node (lf 15503909063) (lf 1153012773199069192) (lf 15503909063) (lf 15503909063)) (node (lf 16577847527) (lf 8560036937906308562980) (lf 16577847527) (lf 16577847527))) (node (node (lf 5033287691) (lf 13087653934) (lf 5033287691) (lf 5033287691)) (node (lf 11745468587) (lf 1098963530357309448) (lf 11745468587) (lf 11745468587)) (node (lf 14966907023) (lf 90169483231246) (lf 14966907023) (lf 14966907023)) (node (lf 16443416757) (lf 1062958374851231782) (lf 16443416757) (lf 16443416757))) (node (node (lf 44533509398541) (lf 7822203192758487072784) (lf 44533509398541) (lf 44533509398541)) (node (lf 3288702993) (lf 16845930564) (lf 3288702993) (lf 3288702993)) (node (lf 118211661586583) (lf 90170020102166) (lf 118211661586583) (lf 118211661586583)) (node (lf 3416479) (lf 1071957873766629432) (lf 3416479) (lf 3416479))) (node (node (lf 47830433718291) (lf 8264916049926136627228) (lf 47830433718291) (lf 47830433718291)) (node (lf 1548467) (lf 138001863344196) (lf 1548467) (lf 1548467)) (node (lf 1843297) (lf 135251071254566) (lf 1843297) (lf 1843297)) (lf 3162439))) (node (node (node (lf 11074117765) (lf 963877532305375248) (lf 11074117765) (lf 11074117765)) (node (lf 319523) (lf 139650057355316) (lf 319523) (lf 319523)) (node (lf 44535120437257) (lf 9076626821371245559816) (lf 44535120437257) (lf 44535120437257)) (node (lf 9224444023324234301610) (lf 1062950678135504932) (lf 9224444023324234301610) (lf 9224444023324234301610))) (node (node (lf 86321394720907) (lf 13423370312) (lf 86321394720907) (lf 86321394720907)) (node (lf 130304007577765) (lf 1107970729880502284) (lf 130304007577765) (lf 130304007577765)) (node (lf 53331750363153) (lf 9002839848374808018958) (lf 53331750363153) (lf 53331750363153)) (node (lf 140204310323415) (lf 140753327407142) (lf 140204310323415) (lf 140204310323415))) (node (node (lf 114910844559497) (lf 8265096187314162008080) (lf 114910844559497) (lf 114910844559497)) (node (lf 64324987412517) (lf 16510050422) (lf 64324987412517) (lf 64324987412517)) (node (lf 53332287332377) (lf 9076536757075279380502) (lf 53332287332377) (lf 53332287332377)) (node (lf 3408145) (lf 1062963874422718532) (lf 3408145) (lf 3408145))) (node (node (lf 118208171532435) (lf 123155772080156) (lf 118208171532435) (lf 118208171532435)) (node (lf 4094074909) (lf 17181139032) (lf 4094074909) (lf 4094074909)) (node (lf 942183) (lf 127555697705016) (lf 942183) (lf 942183)) (lf 3424599))) (node (node (node (lf 4765048839) (lf 954846689523949592) (lf 4765048839) (lf 4765048839)) (node (lf 1026919682161262724) (lf 139651399532616) (lf 1026919682161262724) (lf 1026919682161262724)) (node (lf 114912455598217) (lf 1153035862943596552) (lf 114912455598217) (lf 114912455598217)) (node (lf 17114718439) (lf 140748494929956) (lf 17114718439) (lf 17114718439))) (node (node (lf 25840603766799) (lf 1008916280780783688) (lf 25840603766799) (lf 25840603766799)) (node (lf 61026184060943) (lf 738675560972320788) (lf 61026184060943) (lf 61026184060943)) (node (lf 16309182611) (lf 127553281785876) (lf 16309182611) (lf 16309182611)) (node (lf 140753864818872) (lf 1062958375522320432) (lf 140753864818872) (lf 140753864818872))) (node (node (lf 1220629) (lf 95667712540696) (lf 1220629) (lf 1220629)) (node (lf 9002857885867424759956) (lf 140748495478820) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 1810587) (lf 9076626829067826954262) (lf 1810587) (lf 1810587)) (node (lf 3359007) (lf 129755660353606) (lf 3359007) (lf 3359007))) (node (node (lf 48929945329673) (lf 109961766567966) (lf 48929945329673) (lf 48929945329673)) (node (lf 12819226783) (lf 6789077433839769534472) (lf 12819226783) (lf 12819226783)) (node (lf 1990819) (lf 135253218738246) (lf 1990819) (lf 1990819)) (lf 3514795)))) (node (node (node (node (lf 1204357) (lf 3342711) (lf 1204357) (lf 1204357)) (node (lf 1302683) (lf 109962706092076) (lf 1302683) (lf 1302683)) (node (lf 954873085387358340) (lf 1062939681140015112) (lf 954873085387358340) (lf 954873085387358340)) (node (lf 1892455) (lf 16510713974) (lf 1892455) (lf 1892455))) (node (node (lf 110511187370119) (lf 900806791725080606) (lf 110511187370119) (lf 110511187370119)) (node (lf 3825606693) (lf 792718755695558664) (lf 3825606693) (lf 3825606693)) (node (lf 182524299477004) (lf 738667310608580620) (lf 182524299477004) (lf 182524299477004)) (node (lf 16309182643) (lf 8560118003799113007142) (lf 16309182643) (lf 16309182643))) (node (node (lf 11745222791) (lf 6346391609265000529936) (lf 11745222791) (lf 11745222791)) (node (lf 8781442908838841073806) (lf 140754333909014) (lf 8781442908838841073806) (lf 8781442908838841073806)) (node (lf 9003002017000365523092) (lf 828743701202665492) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 17249067233) (lf 891813887195267128) (lf 17249067233) (lf 17249067233))) (node (node (lf 117110136316053) (lf 7896107267041817853976) (lf 117110136316053) (lf 117110136316053)) (node (lf 12416622745) (lf 882806692436803640) (lf 12416622745) (lf 12416622745)) (node (lf 6376054815) (lf 134151425392676) (lf 6376054815) (lf 6376054815)) (node (lf 3506487) (lf 1071986469256413288) (lf 3506487) (lf 3506487)))) (node (node (node (lf 2483101701) (lf 3506559) (lf 2483101701) (lf 2483101701)) (node (lf 34636696838159) (lf 139649654702126) (lf 34636696838159) (lf 34636696838159)) (node (lf 44535120453701) (lf 7674638242969750470664) (lf 44535120453701) (lf 44535120453701)) (node (lf 16577781927) (lf 1153012775078117412) (lf 16577781927) (lf 16577781927))) (node (node (lf 13624270987) (lf 13087703092) (lf 13624270987) (lf 13624270987)) (node (lf 15772016811) (lf 698139315498287116) (lf 15772016811) (lf 15772016811)) (node (lf 1071971074081079438) (lf 108861181181966) (lf 1071971074081079438) (lf 1071971074081079438)) (node (lf 69826975031351) (lf 936839987864404006) (lf 69826975031351) (lf 69826975031351))) (node (node (lf 10035389090457605750796) (lf 7822230214356251344912) (lf 10035389090457605750796) (lf 10035389090457605750796)) (node (lf 11879694508) (lf 13959299099) (lf 11879694508) (lf 11879694508)) (node (lf 999917328870719638) (lf 107762206408726) (lf 999917328870719638) (lf 999917328870719638)) (node (lf 3547567) (lf 1153049060304551992) (lf 3547567) (lf 3547567))) (node (node (lf 30238650327059) (lf 7822203199355556839452) (lf 30238650327059) (lf 30238650327059)) (node (lf 1564851) (lf 1098986071620747332) (lf 1564851) (lf 1564851)) (node (lf 193520556818520) (lf 108863462883376) (lf 193520556818520) (lf 193520556818520)) (lf 3293511))) (node (node (node (lf 13221798021) (lf 734172511369134104) (lf 13221798021) (lf 13221798021)) (node (lf 1368227) (lf 14227767350) (lf 1368227) (lf 1368227)) (node (lf 57730333810761) (lf 882780299661443080) (lf 57730333810761) (lf 57730333810761)) (node (lf 15906717868) (lf 7305793448880598712356) (lf 15906717868) (lf 15906717868))) (node (node (lf 95117487743109) (lf 14362001475) (lf 95117487743109) (lf 95117487743109)) (node (lf 130303739076749) (lf 792718756098211854) (lf 130303739076749) (lf 130303739076749)) (node (lf 14027399313) (lf 140747018534926) (lf 14027399313) (lf 14027399313)) (node (lf 16577896633) (lf 7305739412282139934768) (lf 16577896633) (lf 16577896633))) (node (node (lf 936845489248256140) (lf 7379400274593406222360) (lf 936845489248256140) (lf 936845489248256140)) (node (lf 93091568025198314593337364) (lf 747687708499165220) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 12691760790363645214744) (lf 7674593214670058078230) (lf 12691760790363645214744) (lf 12691760790363645214744)) (node (lf 3424531) (lf 140750642413636) (lf 3424531) (lf 3424531))) (node (node (lf 963857191877664914) (lf 8265096193911231774748) (lf 963857191877664914) (lf 963857191877664914)) (node (lf 499741) (lf 140753058881640) (lf 499741) (lf 499741)) (node (lf 1925349) (lf 108864805060676) (lf 1925349) (lf 1925349)) (lf 3293529))) (node (node (node (lf 13355786375) (lf 1008913529116033048) (lf 13355786375) (lf 13355786375)) (node (lf 127005338427527) (lf 123159664394326) (lf 127005338427527) (lf 127005338427527)) (node (lf 936859236700815496) (lf 140746615881736) (lf 936859236700815496) (lf 936859236700815496)) (node (lf 1144045712696983726) (lf 9003083054849314373668) (lf 1144045712696983726) (lf 1144045712696983726))) (node (node (lf 9961448974183116652550) (lf 963886881576763476) (lf 9961448974183116652550) (lf 9961448974183116652550)) (node (lf 91276186993368266130636814) (lf 882790749048438804) (lf 91276186993368266130636814) (lf 91276186993368266130636814)) (node (lf 48933972254741) (lf 17181081620) (lf 48933972254741) (lf 48933972254741)) (node (lf 3113076) (lf 1062963873080541232) (lf 3113076) (lf 3113076))) (node (node (lf 46732801155093) (lf 8264925054926368129048) (lf 46732801155093) (lf 46732801155093)) (node (lf 31339772698647) (lf 1130511269750145062) (lf 31339772698647) (lf 31339772698647)) (node (lf 1826971) (lf 936831191771381782) (lf 1826971) (lf 1826971)) (node (lf 3490079) (lf 1153056757825585222) (lf 3490079) (lf 3490079))) (node (node (lf 10330573028832560988180) (lf 139648580960286) (lf 10330573028832560988180) (lf 10330573028832560988180)) (node (lf 565315) (lf 91268592222216) (lf 565315) (lf 565315)) (node (lf 7047258181) (lf 15839395920) (lf 7047258181) (lf 7047258181)) (lf 3260771)))) (node (node (node (node (lf 1204359) (lf 3375485) (lf 1204359) (lf 1204359)) (node (lf 10478020865789331144716) (lf 139649520484396) (lf 10478020865789331144716) (lf 10478020865789331144716)) (node (lf 1630279) (lf 6789149491433807593480) (lf 1630279) (lf 1630279)) (node (lf 7449927751) (lf 135256305746036) (lf 7449927751) (lf 7449927751))) (node (node (lf 110511187435657) (lf 963857187447791646) (lf 110511187435657) (lf 110511187435657)) (node (lf 7046897701) (lf 891797947497889800) (lf 7046897701) (lf 7046897701)) (node (lf 14966988999) (lf 9002839847275296391180) (lf 14966988999) (lf 14966988999)) (node (lf 7852564565) (lf 9076626837863919976486) (lf 7852564565) (lf 7852564565))) (node (node (lf 9346855575561) (lf 7822131135164449013776) (lf 9346855575561) (lf 9346855575561)) (node (lf 1450033) (lf 11141341222) (lf 1450033) (lf 1450033)) (node (lf 65426915254343) (lf 9002839851673342902292) (lf 65426915254343) (lf 65426915254343)) (node (lf 3195139) (lf 9002902921859335503928) (lf 3195139) (lf 3195139))) (node (node (lf 117110136283269) (lf 9371909843336049639448) (lf 117110136283269) (lf 117110136283269)) (node (lf 499755) (lf 1044936279022436408) (lf 499755) (lf 499755)) (node (lf 17114603743) (lf 101166210285606) (lf 17114603743) (lf 17114603743)) (node (lf 3522875) (lf 9076897093423981297774) (lf 3522875) (lf 3522875)))) (node (node (node (lf 2483200005) (lf 878287698908119056) (lf 2483200005) (lf 2483200005)) (node (lf 10551960982613777399822) (lf 7896161322331974303790) (lf 10551960982613777399822) (lf 10551960982613777399822)) (node (lf 48933703852103) (lf 1153018270757289992) (lf 48933703852103) (lf 48933703852103)) (node (lf 15638257865) (lf 1062946280088928292) (lf 15638257865) (lf 15638257865))) (node (node (lf 1140957189) (lf 442403) (lf 1140957189) (lf 1140957189)) (node (lf 11068262641749675245580) (lf 792718755963994124) (lf 11068262641749675245580) (lf 11068262641749675245580)) (node (lf 1712209) (lf 17181032462) (lf 1712209) (lf 1712209)) (node (lf 13798700558169410289718) (lf 1153035864956862502) (lf 13798700558169410289718) (lf 13798700558169410289718))) (node (node (lf 97316511015053) (lf 109960827043856) (lf 97316511015053) (lf 97316511015053)) (node (lf 11879678096) (lf 2056280) (lf 11879678096) (lf 11879678096)) (node (lf 9076798001593970114710) (lf 127553416003606) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 3260681) (lf 9076870042139403075640) (lf 3260681) (lf 3260681))) (node (node (lf 84023517438318590189256710) (lf 8264952078723155656732) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (node (lf 1466539) (lf 1071965573368102982) (lf 1466539) (lf 1466539)) (node (lf 141302345474257) (lf 15839133744) (lf 141302345474257) (lf 141302345474257)) (lf 3391821))) (node (node (node (lf 1543577607) (lf 810731500307120152) (lf 1543577607) (lf 1543577607)) (node (lf 3557138469) (lf 963880277192015926) (lf 3557138469) (lf 3557138469)) (node (lf 99135164195684672269221896) (lf 7674737322161552801800) (lf 99135164195684672269221896) (lf 99135164195684672269221896)) (node (lf 8523735147) (lf 891802892078989348) (lf 8523735147) (lf 8523735147))) (node (node (lf 702640716170477700) (lf 15033983072) (lf 702640716170477700) (lf 702640716170477700)) (node (lf 8707655931444491223180) (lf 85221681332238) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 5839167571) (lf 1153003977911222292) (lf 5839167571) (lf 5839167571)) (node (lf 17248985321) (lf 9002839867066505691184) (lf 17248985321) (lf 17248985321))) (node (node (lf 1543675923) (lf 7379409281792660979736) (lf 1543675923) (lf 1543675923)) (node (lf 134702322573477) (lf 1130511269615927332) (lf 134702322573477) (lf 134702322573477)) (node (lf 778315) (lf 6789194535126662774806) (lf 778315) (lf 778315)) (node (lf 3277079) (lf 140753327652932) (lf 3277079) (lf 3277079))) (node (node (lf 1253401) (lf 8264916051025648255006) (lf 1253401) (lf 1253401)) (node (lf 103915929829532) (lf 78074452492296) (lf 103915929829532) (lf 103915929829532)) (node (lf 1925351) (lf 15839297604) (lf 1925351) (lf 1925351)) (lf 3490139))) (node (node (node (lf 11208417415) (lf 10469531676) (lf 11208417415) (lf 11208417415)) (node (lf 126455045701766) (lf 8265105225299742343240) (lf 126455045701766) (lf 126455045701766)) (node (lf 1663051) (lf 9076897037348888281096) (lf 1663051) (lf 1663051)) (node (lf 7047094321) (lf 7305703377987562766374) (lf 7047094321) (lf 7047094321))) (node (node (lf 9731956875) (lf 6641512492847125954576) (lf 9731956875) (lf 9731956875)) (node (lf 131403519221931) (lf 1098963531162615828) (lf 131403519221931) (lf 131403519221931)) (node (lf 12544182333624451366932) (lf 738671708655091732) (lf 12544182333624451366932) (lf 12544182333624451366932)) (node (lf 25502318652) (lf 1062977067220271152) (lf 25502318652) (lf 25502318652))) (node (node (lf 83418980840614172431630340) (lf 7896017195049270280216) (lf 83418980840614172431630340) (lf 83418980840614172431630340)) (node (lf 65424633159703) (lf 91269867700262) (lf 65424633159703) (lf 65424633159703)) (node (lf 2056395) (lf 1062977065475440662) (lf 2056395) (lf 2056395)) (node (lf 3326247) (lf 1062977069367754832) (lf 3326247) (lf 3326247))) (node (node (lf 101715094462601) (lf 8265105202209998159902) (lf 101715094462601) (lf 101715094462601)) (node (lf 1614019) (lf 108860778528776) (lf 1614019) (lf 1614019)) (node (lf 6778560549) (lf 17181573200) (lf 6778560549) (lf 6778560549)) (lf 3375473))))) (node (node (node (node (node (lf 90117) (lf 3195253) (lf 90117) (lf 90117)) (node (lf 101165338640520) (lf 7822203208151649861676) (lf 101165338640520) (lf 101165338640520)) (node (lf 5704851525) (lf 135249057988616) (lf 5704851525) (lf 5704851525)) (node (lf 16443613413) (lf 2097240) (lf 16443613413) (lf 16443613413))) (node (node (lf 1677860873) (lf 1008913529384468508) (lf 1677860873) (lf 1677860873)) (node (lf 7046750245) (lf 698140414741495816) (lf 7046750245) (lf 7046750245)) (node (lf 5436432453) (lf 90169349013516) (lf 5436432453) (lf 5436432453)) (node (lf 202317119488048) (lf 9002803832771928522790) (lf 202317119488048) (lf 202317119488048))) (node (node (lf 10671497359) (lf 6346382602065745772560) (lf 10671497359) (lf 10671497359)) (node (lf 131404458762415) (lf 882790749182656534) (lf 131404458762415) (lf 131404458762415)) (node (lf 134705007206597) (lf 7305658332095684329492) (lf 134705007206597) (lf 134705007206597)) (node (lf 14093884494345342271550) (lf 7305793459875714990136) (lf 14093884494345342271550) (lf 14093884494345342271550))) (node (node (lf 117108525670547) (lf 1008889885857595416) (lf 117108525670547) (lf 117108525670547)) (node (lf 93696104730989123407757334) (lf 140748629696550) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 14832803997) (lf 107763145932836) (lf 14832803997) (lf 14832803997)) (node (lf 3359023) (lf 129757942186072) (lf 3359023) (lf 3359023)))) (node (node (node (lf 1597579) (lf 3506557) (lf 1597579) (lf 1597579)) (node (lf 121506572181645) (lf 98967723868206) (lf 121506572181645) (lf 121506572181645)) (node (lf 14430052551) (lf 1062940780651659272) (lf 14430052551) (lf 14430052551)) (node (lf 16577798375) (lf 7231871364596804927524) (lf 16577798375) (lf 16577798375))) (node (node (lf 900803498022609030) (lf 13087637548) (lf 900803498022609030) (lf 900803498022609030)) (node (lf 7046897673) (lf 1044920334828765192) (lf 7046897673) (lf 7046897673)) (node (lf 16040681671) (lf 140753327194124) (lf 16040681671) (lf 16040681671)) (node (lf 134706483601589) (lf 1062957275339587622) (lf 134706483601589) (lf 134706483601589))) (node (node (lf 44533509398543) (lf 7822194185559232315408) (lf 44533509398543) (lf 44533509398543)) (node (lf 3288719377) (lf 16845832248) (lf 3288719377) (lf 3288719377)) (node (lf 103366625961301253300994070) (lf 140747421188116) (lf 103366625961301253300994070) (lf 103366625961301253300994070)) (node (lf 3293443) (lf 9002947957855609290808) (lf 3293443) (lf 3293443))) (node (node (lf 7822230220957683957892) (lf 8264852999531353325596) (lf 7822230220957683957892) (lf 7822230220957683957892)) (node (lf 417835) (lf 1130512371275055172) (lf 417835) (lf 417835)) (node (lf 2089183) (lf 127554489745446) (lf 2089183) (lf 2089183)) (lf 3260741))) (node (node (node (lf 11074084997) (lf 954842291477438480) (lf 11074084997) (lf 11074084997)) (node (lf 999903581552459918) (lf 116560312827956) (lf 999903581552459918) (lf 999903581552459918)) (node (lf 57729259986953) (lf 1062950676256456712) (lf 57729259986953) (lf 57729259986953)) (node (lf 15906726091) (lf 7305739405685070168100) (lf 15906726091) (lf 15906726091))) (node (node (lf 3020005381) (lf 117660831105078) (lf 3020005381) (lf 3020005381)) (node (lf 97318390292621) (lf 1044920335097200652) (lf 97318390292621) (lf 97318390292621)) (node (lf 6510223377) (lf 1062946278612533262) (lf 6510223377) (lf 6510223377)) (node (lf 17114783959) (lf 140748629147686) (lf 17114783959) (lf 17114783959))) (node (node (lf 97316510998665) (lf 7822320286348798918672) (lf 97316510998665) (lf 97316510998665)) (node (lf 16308920467) (lf 15973179502) (lf 16308920467) (lf 16308920467)) (node (lf 53332287348761) (lf 6789140491931134230550) (lf 53332287348761) (lf 53332287348761)) (node (lf 3244303) (lf 1153030369411907652) (lf 3244303) (lf 3244303))) (node (node (lf 87421443301511) (lf 109961632350236) (lf 87421443301511) (lf 87421443301511)) (node (lf 9224227824150015983770) (lf 15838412827) (lf 9224227824150015983770) (lf 9224227824150015983770)) (node (lf 140752589668560) (lf 108863999754296) (lf 140752589668560) (lf 140752589668560)) (lf 3391829))) (node (node (node (lf 4764852231) (lf 13087473688) (lf 4764852231) (lf 4764852231)) (node (lf 810742502000967812) (lf 116561655005256) (lf 810742502000967812) (lf 810742502000967812)) (node (lf 114912455614601) (lf 936823495189987336) (lf 114912455614601) (lf 114912455614601)) (node (lf 17114718443) (lf 129753378652196) (lf 17114718443) (lf 17114718443))) (node (node (lf 1171471) (lf 954873077803057219) (lf 1171471) (lf 1171471)) (node (lf 26941189349391) (lf 698140415546802196) (lf 26941189349391) (lf 26941189349391)) (node (lf 14295916691) (lf 107762072190996) (lf 14295916691) (lf 14295916691)) (node (lf 140753999134904) (lf 8560172052492199690288) (lf 140753999134904) (lf 140753999134904))) (node (node (lf 12013723795) (lf 94568200896536) (lf 12013723795) (lf 12013723795)) (node (lf 134702322458773) (lf 138004548321316) (lf 134702322458773) (lf 134702322458773)) (node (lf 1810643) (lf 7674674279463350894614) (lf 1810643) (lf 1810643)) (node (lf 3473693) (lf 1062963874556936262) (lf 3473693) (lf 3473693))) (node (node (lf 48929945346057) (lf 10603642910) (lf 48929945346057) (lf 48929945346057)) (node (lf 4228243487) (lf 9076464691784659927048) (lf 4228243487) (lf 4228243487)) (node (lf 1925315) (lf 13288276038) (lf 1925315) (lf 1925315)) (lf 3440993)))) (node (node (node (node (lf 77978150488493595035746308) (lf 3252619) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 253979) (lf 963864884029079596) (lf 253979) (lf 253979)) (node (lf 117111478853765) (lf 6789140484234552836104) (lf 117111478853765) (lf 117111478853765)) (node (lf 16443547813) (lf 17181769832) (lf 16443547813) (lf 16443547813))) (node (node (lf 79791760533807327459983364) (lf 10940039198) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (node (lf 3825524745) (lf 1130493675550572552) (lf 3825524745) (lf 3825524745)) (node (lf 1495239061718728716) (lf 15838838796) (lf 1495239061718728716) (lf 1495239061718728716)) (node (lf 16443662547) (lf 7305739406784581795878) (lf 16443662547) (lf 16443662547))) (node (node (lf 11745222795) (lf 7379400270195359711248) (lf 11745222795) (lf 11745222795)) (node (lf 131403384938639) (lf 1098963531296833558) (lf 131403384938639) (lf 131403384938639)) (node (lf 990909030104334484) (lf 6789194534027151147028) (lf 990909030104334484) (lf 990909030104334484)) (node (lf 9445881521099733975230) (lf 9076680890955053170744) (lf 9445881521099733975230) (lf 9445881521099733975230))) (node (node (lf 117108525703317) (lf 123155503644696) (lf 117108525703317) (lf 117108525703317)) (node (lf 31339772813337) (lf 96767425839152) (lf 31339772813337) (lf 31339772813337)) (node (lf 8523620447) (lf 127554355527716) (lf 8523620447) (lf 8523620447)) (node (lf 3408183) (lf 140753461166168) (lf 3408183) (lf 3408183)))) (node (node (node (lf 1089541) (lf 3408255) (lf 1089541) (lf 1089541)) (node (lf 990895282651873420) (lf 116559910174766) (lf 990895282651873420) (lf 990895282651873420)) (node (lf 14430036103) (lf 6789194527430081380360) (lf 14430036103) (lf 14430036103)) (node (lf 16040911047) (lf 1062940782530707492) (lf 16040911047) (lf 16040911047))) (node (node (lf 9597722763) (lf 12080021539) (lf 9597722763) (lf 9597722763)) (node (lf 11611234443) (lf 1107970729612066824) (lf 11611234443) (lf 11611234443)) (node (lf 16040648847) (lf 91268994875406) (lf 16040648847) (lf 16040648847)) (node (lf 134705544077493) (lf 8781541983078813581350) (lf 134705544077493) (lf 134705544077493))) (node (node (lf 44533509398537) (lf 9371729694952907980816) (lf 44533509398537) (lf 44533509398537)) (node (lf 401425) (lf 13288128539) (lf 401425) (lf 401425)) (node (lf 135804116164759) (lf 91269531746326) (lf 135804116164759) (lf 135804116164759)) (node (lf 3449251) (lf 1098979471933505592) (lf 3449251) (lf 3449251))) (node (node (lf 30238650343447) (lf 9371720694350722990108) (lf 30238650343447) (lf 30238650343447)) (node (lf 1548459) (lf 1044942876092203076) (lf 1548459) (lf 1548459)) (node (lf 53332690018385) (lf 17181229094) (lf 53332690018385) (lf 53332690018385)) (lf 3211591))) (node (node (node (lf 13221601413) (lf 1008913528579162128) (lf 13221601413) (lf 13221601413)) (node (lf 352291) (lf 7822320306140008218676) (lf 352291) (lf 352291)) (node (lf 57730333745221) (lf 1153022668803866632) (lf 57730333745221) (lf 57730333745221)) (node (lf 15906717924) (lf 9002839860469435924516) (lf 15906717924) (lf 15906717924))) (node (node (lf 95117487743115) (lf 14228414548) (lf 95117487743115) (lf 95117487743115)) (node (lf 103915728511117) (lf 698139315632504846) (lf 103915728511117) (lf 103915728511117)) (node (lf 5436416017) (lf 882783598196326414) (lf 5436416017) (lf 5436416017)) (node (lf 1144050111280365782) (lf 9076870032243798425638) (lf 1144050111280365782) (lf 1144050111280365782))) (node (node (lf 792713258540826760) (lf 9371900831738748370960) (lf 792713258540826760) (lf 792713258540826760)) (node (lf 64325255864357) (lf 16846340214) (lf 64325255864357) (lf 64325255864357)) (node (lf 48933972287513) (lf 6494001593950499291158) (lf 48933972287513) (lf 48933972287513)) (node (lf 3457297) (lf 1153035866970128452) (lf 3457297) (lf 3457297))) (node (node (lf 118208171532423) (lf 139648446742556) (lf 118208171532423) (lf 118208171532423)) (node (lf 499765) (lf 138004548878440) (lf 499765) (lf 499765)) (node (lf 843811) (lf 15839199288) (lf 843811) (lf 843811)) (lf 3490135))) (node (node (node (lf 9597689991) (lf 954870333587488792) (lf 9597689991) (lf 9597689991)) (node (lf 1368103) (lf 117661971955796) (lf 1368103) (lf 1368103)) (node (lf 128106595131529) (lf 1044909887320686600) (lf 128106595131529) (lf 128106595131529)) (node (lf 140203773452463) (lf 1062977066414964772) (lf 140203773452463) (lf 140203773452463))) (node (node (lf 25840603750411) (lf 1144024264971190339) (lf 25840603750411) (lf 25840603750411)) (node (lf 61026049810471) (lf 747682760227078164) (lf 61026049810471) (lf 61026049810471)) (node (lf 8929188018558074372242) (lf 15838904340) (lf 8929188018558074372242) (lf 8929188018558074372242)) (node (lf 2089211) (lf 9076689893756261417008) (lf 2089211) (lf 2089211))) (node (node (lf 46730922074131) (lf 7379481339386699038744) (lf 46730922074131) (lf 46730922074131)) (node (lf 9002839869819446395028) (lf 792724804284579878) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 1827027) (lf 1153022669743390742) (lf 1827027) (lf 1827027)) (node (lf 3408159) (lf 140750776631366) (lf 3408159) (lf 3408159))) (node (node (lf 48932092846101) (lf 116558836432926) (lf 48932092846101) (lf 48932092846101)) (node (lf 17114325167) (lf 7674521149379438624776) (lf 17114325167) (lf 17114325167)) (node (lf 1597603) (lf 17181491270) (lf 1597603) (lf 1597603)) (lf 3539297)))) (node (node (node (node (lf 1335429) (lf 3449251) (lf 1335429) (lf 1335429)) (node (lf 1269907) (lf 116559775957036) (lf 1269907) (lf 1269907)) (node (lf 1026930679425286276) (lf 9002749773083725561864) (lf 1026930679425286276) (lf 1026930679425286276)) (node (lf 7986815079) (lf 2097388) (lf 7986815079) (lf 7986815079))) (node (node (lf 84122371432581) (lf 900827138461597726) (lf 84122371432581) (lf 84122371432581)) (node (lf 3288637449) (lf 828747552714588168) (lf 3288637449) (lf 3288637449)) (node (lf 14027415751) (lf 7305658327697637818380) (lf 14027415751) (lf 14027415751)) (node (lf 9224480056519836713138) (lf 1062950678269722662) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 11745353871) (lf 6420178585559972954128) (lf 11745353871) (lf 11745353871)) (node (lf 8781505959783715651726) (lf 11006148635) (lf 8781505959783715651726) (lf 8781505959783715651726)) (node (lf 1098999269653250196) (lf 8560117993903508357140) (lf 1098999269653250196) (lf 1098999269653250196)) (node (lf 17249059040) (lf 8560181064089500958776) (lf 17249059040) (lf 17249059040))) (node (node (lf 99516339626117) (lf 7896161310237346398232) (lf 99516339626117) (lf 99516339626117)) (node (lf 12416614552) (lf 1130511270958104632) (lf 12416614552) (lf 12416614552)) (node (lf 8523603999) (lf 135250937036836) (lf 8523603999) (lf 8523603999)) (node (lf 3359035) (lf 1099008067020685416) (lf 3359035) (lf 3359035)))) (node (node (node (lf 4630585349) (lf 3539327) (lf 4630585349) (lf 4630585349)) (node (lf 10551816850382935736334) (lf 7822320302841473335342) (lf 10551816850382935736334) (lf 10551816850382935736334)) (node (lf 48933166964805) (lf 8560081958509419560968) (lf 48933166964805) (lf 48933166964805)) (node (lf 15503777959) (lf 6789194542823244169252) (lf 15503777959) (lf 15503777959))) (node (node (lf 7453250302387237781643) (lf 900818886352986164) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 1417261) (lf 10403020812) (lf 1417261) (lf 1417261)) (node (lf 1071978771065159822) (lf 114358739402766) (lf 1071978771065159822) (lf 1071978771065159822)) (node (lf 65427854778423) (lf 8560226090190170095654) (lf 65427854778423) (lf 65427854778423))) (node (node (lf 10035389090457605750792) (lf 8264952072126085890064) (lf 10035389090457605750792) (lf 10035389090457605750792)) (node (lf 97318457409680) (lf 13959913552) (lf 97318457409680) (lf 97318457409680)) (node (lf 1108007568553951382) (lf 108861718052886) (lf 1108007568553951382) (lf 1108007568553951382)) (node (lf 3178761) (lf 1099008063799459896) (lf 3178761) (lf 3178761))) (node (node (lf 47832446984211) (lf 9371729701549977747484) (lf 47832446984211) (lf 47832446984211)) (node (lf 1564843) (lf 1107993270875504708) (lf 1564843) (lf 1564843)) (node (lf 193520556818512) (lf 114361021104176) (lf 193520556818512) (lf 193520556818512)) (lf 3342663))) (node (node (node (lf 7231862348606289805445) (lf 711652308504789016) (lf 7231862348606289805445) (lf 7231862348606289805445)) (node (lf 1400995) (lf 14362001462) (lf 1400995) (lf 1400995)) (node (lf 48933703852041) (lf 8560172030501967134728) (lf 48933703852041) (lf 48933703852041)) (node (lf 130307833233580) (lf 882795692824231972) (lf 130307833233580) (lf 130307833233580))) (node (node (lf 95118293082253) (lf 14362894422) (lf 95118293082253) (lf 95118293082253)) (node (lf 130304812884109) (lf 828747553117241358) (lf 130304812884109) (lf 130304812884109)) (node (lf 15101206673) (lf 1062977064938569742) (lf 15101206673) (lf 15101206673)) (node (lf 17249001705) (lf 7674674293757002055728) (lf 17249001705) (lf 17249001705))) (node (node (lf 936845489248256136) (lf 6420178589958019465240) (lf 936845489248256136) (lf 936845489248256136)) (node (lf 101716973740197) (lf 792723704772952100) (lf 101716973740197) (lf 101716973740197)) (node (lf 12691792317210438467608) (lf 747680007421476886) (lf 12691792317210438467608) (lf 12691792317210438467608)) (node (lf 3178773) (lf 1062977068562448452) (lf 3178773) (lf 3178773))) (node (node (lf 963853893275631750) (lf 8265105201110486532124) (lf 963853893275631750) (lf 963853893275631750)) (node (lf 12685058221) (lf 1108016360619688046) (lf 12685058221) (lf 12685058221)) (node (lf 1990885) (lf 114362363281476) (lf 1990885) (lf 1990885)) (lf 3359067))) (node (node (node (lf 10134610055) (lf 878297595318222876) (lf 10134610055) (lf 10134610055)) (node (lf 95668720124038) (lf 139652339056726) (lf 95668720124038) (lf 95668720124038)) (node (lf 1044945627757707400) (lf 1062977064535916552) (lf 1044945627757707400) (lf 1044945627757707400)) (node (lf 7449944145) (lf 9076897052742051069988) (lf 7449944145) (lf 7449944145))) (node (node (lf 9961448981879765196806) (lf 1008922877850550356) (lf 9961448981879765196806) (lf 9961448981879765196806)) (node (lf 91277957943850287122169894) (lf 891797948303196180) (lf 91277957943850287122169894) (lf 91277957943850287122169894)) (node (lf 64327403610133) (lf 6125057704176870785044) (lf 64327403610133) (lf 64327403610133)) (node (lf 25502318652) (lf 1044931877553242160) (lf 25502318652) (lf 25502318652))) (node (node (lf 46732801187861) (lf 810731499434704920) (lf 46732801187861) (lf 46732801187861)) (node (lf 65424767508519) (lf 891803996086911014) (lf 65424767508519) (lf 65424767508519)) (node (lf 1728715) (lf 1153035863883120662) (lf 1728715) (lf 1728715)) (node (lf 3522847) (lf 1044949469739286608) (lf 3522847) (lf 3522847))) (node (node (lf 10330573028832560988168) (lf 7896107270340352737310) (lf 10330573028832560988168) (lf 10330573028832560988168)) (node (lf 581699) (lf 96766150443016) (lf 581699) (lf 581699)) (node (lf 7047258149) (lf 130855843250256) (lf 7047258149) (lf 7047258149)) (lf 3309923)))) (node (node (node (node (lf 1335431) (lf 3391869) (lf 1335431) (lf 1335431)) (node (lf 1279038238836817932) (lf 9371900847131911159852) (lf 1279038238836817932) (lf 1279038238836817932)) (node (lf 12027736550504451858498) (lf 7231871349203642138632) (lf 12027736550504451858498) (lf 12027736550504451858498)) (node (lf 7986798663) (lf 17181868148) (lf 7986798663) (lf 7986798663))) (node (node (lf 684626317392527492) (lf 963877533244899358) (lf 684626317392527492) (lf 684626317392527492)) (node (lf 7046733833) (lf 1130512367248523272) (lf 7046733833) (lf 7046733833)) (node (lf 16040730823) (lf 1062957273594757132) (lf 16040730823) (lf 16040730823)) (node (lf 7852433461) (lf 1153022670817132582) (lf 7852433461) (lf 7852433461))) (node (node (lf 26939175854093) (lf 8264852992934283558928) (lf 26939175854093) (lf 26939175854093)) (node (lf 26941189365777) (lf 16845684774) (lf 26941189365777) (lf 26941189365777)) (node (lf 48934106488855) (lf 9076626827968315326484) (lf 48934106488855) (lf 48934106488855)) (node (lf 3219847) (lf 9076689898154307928120) (lf 3219847) (lf 3219847))) (node (node (lf 6641530511650192507012) (lf 711654506655629340) (lf 6641530511650192507012) (lf 6641530511650192507012)) (node (lf 499739) (lf 138004548485176) (lf 499739) (lf 499739)) (node (lf 15101321375) (lf 107763280150566) (lf 15101321375) (lf 15101321375)) (lf 3350935))) (node (node (node (lf 4630683653) (lf 10939924496) (lf 4630683653) (lf 4630683653)) (node (lf 86441664369572064459407374) (lf 9371900848231422787630) (lf 86441664369572064459407374) (lf 86441664369572064459407374)) (node (lf 57729796874311) (lf 7231952413996934955016) (lf 57729796874311) (lf 57729796874311)) (node (lf 15638241481) (lf 9002803831672416895012) (lf 15638241481) (lf 15638241481))) (node (node (lf 24740957921293) (lf 1335350) (lf 24740957921293) (lf 24740957921293)) (node (lf 11068316686594672508940) (lf 828747552983023628) (lf 11068316686594672508940) (lf 11068316686594672508940)) (node (lf 6510223433) (lf 738668410120208398) (lf 6510223433) (lf 6510223433)) (node (lf 13798732086115580952630) (lf 1044926379995103270) (lf 13798732086115580952630) (lf 13798732086115580952630))) (node (node (lf 114908697059469) (lf 116557896908816) (lf 114908697059469) (lf 114908697059469)) (node (lf 1466419) (lf 15570526312) (lf 1466419) (lf 1466419)) (node (lf 53332287348821) (lf 15838920726) (lf 53332287348821) (lf 53332287348821)) (node (lf 3326217) (lf 9076897063737167347768) (lf 3326217) (lf 3326217))) (node (node (lf 84023517546404981246148614) (lf 10469425180) (lf 84023517546404981246148614) (lf 84023517546404981246148614)) (node (lf 1466523) (lf 1044949473161969744) (lf 1466523) (lf 1466523)) (node (lf 1153045214564942032) (lf 130853695766576) (lf 1153045214564942032) (lf 1153045214564942032)) (lf 3440973))) (node (node (node (lf 2617319431) (lf 83567380447256) (lf 2617319431) (lf 2617319431)) (node (lf 88255274414894044026257412) (lf 1008916274136809526) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (node (lf 114912455614661) (lf 891787498916200456) (lf 114912455614661) (lf 114912455614661)) (node (lf 7449960495) (lf 8560181053094384680996) (lf 7449960495) (lf 7449960495))) (node (node (lf 774698310208405636) (lf 17046683683) (lf 774698310208405636) (lf 774698310208405636)) (node (lf 8707709976289488486540) (lf 1044920335231418382) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 5704933395) (lf 90169885884436) (lf 5704933395) (lf 5704933395)) (node (lf 17248985273) (lf 9076626843361478115376) (lf 17248985273) (lf 17248985273))) (node (node (lf 82814444134824463330082835) (lf 7822131139562495524888) (lf 82814444134824463330082835) (lf 82814444134824463330082835)) (node (lf 103916265447589) (lf 891802896575283236) (lf 103916265447589) (lf 103916265447589)) (node (lf 778267) (lf 792716003695263766) (lf 778267) (lf 778267)) (node (lf 3424537) (lf 9003083072441500418116) (lf 3424537) (lf 3424537))) (node (node (lf 13745439023113) (lf 9371720695450234617886) (lf 13745439023113) (lf 13745439023113)) (node (lf 1564735) (lf 81372987424776) (lf 1564735) (lf 1564735)) (node (lf 1990887) (lf 134153572876356) (lf 1990887) (lf 1990887)) (lf 3539291))) (node (node (node (lf 13355901063) (lf 13087506460) (lf 13355901063) (lf 13355901063)) (node (lf 1035923583015338118) (lf 9371954913417183887446) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 876619) (lf 1153056753664835592) (lf 876619) (lf 876619)) (node (lf 202317522337840) (lf 7674638259462424887334) (lf 202317522337840) (lf 202317522337840))) (node (node (lf 87420906365063) (lf 83572547584016) (lf 87420906365063) (lf 87420906365063)) (node (lf 105015240155303) (lf 1107970730417373204) (lf 105015240155303) (lf 105015240155303)) (node (lf 12544308436063486623764) (lf 9076536755975767752724) (lf 12544308436063486623764) (lf 12544308436063486623764)) (node (lf 2089087) (lf 1153049059767681072) (lf 2089087) (lf 2089087))) (node (node (lf 86321931657363) (lf 9371756720948718764056) (lf 86321931657363) (lf 86321931657363)) (node (lf 93694038668630720082395158) (lf 137999850078246) (lf 93694038668630720082395158) (lf 93694038668630720082395158)) (node (lf 1663131) (lf 1153049058022850582) (lf 1663131) (lf 1663131)) (node (lf 3375405) (lf 1153049061915164752) (lf 3375405) (lf 3375405))) (node (node (lf 101715094446217) (lf 9371909846634584522782) (lf 101715094446217) (lf 101715094446217)) (node (lf 1630403) (lf 114358336749576) (lf 1630403) (lf 1630403)) (node (lf 15906709733) (lf 15570108504) (lf 15906709733) (lf 15906709733)) (lf 3408241))))) (node (node (node (node (node (lf 155655) (lf 3277173) (lf 155655) (lf 155655)) (node (lf 101165338624136) (lf 7895990184446622285868) (lf 101165338624136) (lf 101165338624136)) (node (lf 6778691653) (lf 17180983304) (lf 6778691653) (lf 6778691653)) (node (lf 15906676933) (lf 15839592552) (lf 15906676933) (lf 15906676933))) (node (node (lf 40133852274697) (lf 774706001822973982) (lf 40133852274697) (lf 40133852274697)) (node (lf 3825606695) (lf 10402988040) (lf 3825606695) (lf 3825606695)) (node (lf 5033730061) (lf 96766418878476) (lf 5033730061) (lf 5033730061)) (node (lf 7986913395) (lf 9076590809066900946982) (lf 7986913395) (lf 7986913395))) (node (node (lf 11745239183) (lf 6420169578360718196752) (lf 11745239183) (lf 11745239183)) (node (lf 131403519221903) (lf 85222218203158) (lf 131403519221903) (lf 131403519221903)) (node (lf 121510330671253) (lf 747678907909849108) (lf 121510330671253) (lf 121510330671253)) (node (lf 141304358953199) (lf 882806687940509752) (lf 141304358953199) (lf 141304358953199))) (node (node (lf 117110136283283) (lf 109961363914776) (lf 117110136283283) (lf 117110136283283)) (node (lf 93696104730988573316399126) (lf 828759098861748272) (lf 93696104730988573316399126) (lf 93696104730988573316399126)) (node (lf 123160135106716) (lf 108862657576996) (lf 123160135106716) (lf 123160135106716)) (node (lf 3457327) (lf 140753058463832) (lf 3457327) (lf 3457327)))) (node (node (node (lf 1335443) (lf 3539325) (lf 1335443) (lf 1335443)) (node (lf 846763051944411276) (lf 11677384750) (lf 846763051944411276) (lf 846763051944411276)) (node (lf 13490512007) (lf 9002758780282980319240) (lf 13490512007) (lf 13490512007)) (node (lf 15638257863) (lf 7305658340891777351716) (lf 15638257863) (lf 15638257863))) (node (node (lf 900803498022609028) (lf 963864884028997667) (lf 900803498022609028) (lf 900803498022609028)) (node (lf 1400875) (lf 138004548091912) (lf 1400875) (lf 1400875)) (node (lf 13624729743) (lf 9076897039547911536652) (lf 13624729743) (lf 13624729743)) (node (lf 16443547861) (lf 7674737338654227218470) (lf 16443547861) (lf 16443547861))) (node (node (lf 26939175837705) (lf 9371720687753653223440) (lf 26939175837705) (lf 26939175837705)) (node (lf 3288702993) (lf 13153894427) (lf 3288702993) (lf 3288702993)) (node (lf 103367511432038939215151126) (lf 1062977065341222932) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 3318163) (lf 9076734934150581715000) (lf 3318163) (lf 3318163))) (node (node (lf 7822230220957885309060) (lf 6420241642551826022428) (lf 7822230220957885309060) (lf 7822230220957885309060)) (node (lf 11584834534455200006170) (lf 936856485035114564) (lf 11584834534455200006170) (lf 11584834534455200006170)) (node (lf 1826975) (lf 15839051814) (lf 1826975) (lf 1826975)) (lf 3293509))) (node (node (node (lf 13221568645) (lf 954870333050617872) (lf 13221568645) (lf 13221568645)) (node (lf 8191210140077751713934) (lf 117659824472116) (lf 8191210140077751713934) (lf 8191210140077751713934)) (node (lf 48933703852101) (lf 8781478916191355863048) (lf 48933703852101) (lf 48933703852101)) (node (lf 15906726059) (lf 828752497295687716) (lf 15906726059) (lf 15906726059))) (node (node (lf 3020136461) (lf 13423108168) (lf 3020136461) (lf 3020136461)) (node (lf 103915728511141) (lf 1071941932861472780) (lf 103915728511141) (lf 103915728511141)) (node (lf 663569) (lf 7674674275065304383502) (lf 663569) (lf 663569)) (node (lf 16577781975) (lf 1062977066549182502) (lf 16577781975) (lf 16577781975))) (node (node (lf 114908697043081) (lf 7896107262643771342864) (lf 114908697043081) (lf 114908697043081)) (node (lf 1089970077883973778) (lf 16375832692) (lf 1089970077883973778) (lf 1089970077883973778)) (node (lf 48934106505241) (lf 7231862349700968775702) (lf 48934106505241) (lf 48934106505241)) (node (lf 3293455) (lf 936856480538820676) (lf 3293455) (lf 3293455))) (node (node (lf 118208171548823) (lf 116558702215196) (lf 118208171548823) (lf 118208171548823)) (node (lf 1548349) (lf 130852286480472) (lf 1548349) (lf 1548349)) (node (lf 140752589652176) (lf 114361557975096) (lf 140752589652176) (lf 140752589652176)) (lf 3424597))) (node (node (node (lf 2617434119) (lf 900803493190197272) (lf 2617434119) (lf 2617434119)) (node (lf 1026919682631049378) (lf 117661166649416) (lf 1026919682631049378) (lf 1026919682631049378)) (node (lf 128106595147913) (lf 8560226073697495678984) (lf 128106595147913) (lf 128106595147913)) (node (lf 140203773485231) (lf 1071946878650351652) (lf 140203773485231) (lf 140203773485231))) (node (node (lf 17043571204107) (lf 954873085252239432) (lf 17043571204107) (lf 17043571204107)) (node (lf 26941189316623) (lf 10403086356) (lf 26941189316623) (lf 26941189316623)) (node (lf 16309215443) (lf 114359142055956) (lf 16309215443) (lf 16309215443)) (node (lf 135256306679992) (lf 1062957276010676272) (lf 135256306679992) (lf 135256306679992))) (node (node (lf 14161207443) (lf 7895981166252251250712) (lf 14161207443) (lf 14161207443)) (node (lf 6936804533563976614036) (lf 1071946881670430756) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 1810635) (lf 828744800714293270) (lf 1810635) (lf 1810635)) (node (lf 3490077) (lf 1153035867104346182) (lf 3490077) (lf 3490077))) (node (node (lf 48932092846103) (lf 900806791724974110) (lf 48932092846103) (lf 48932092846103)) (node (lf 8523341871) (lf 1153002877594271752) (lf 8523341871) (lf 8523341871)) (node (lf 1925283) (lf 127556637229126) (lf 1925283) (lf 1925283)) (lf 3473761)))) (node (node (node (node (lf 1106053) (lf 3277175) (lf 1106053) (lf 1106053)) (node (lf 221203) (lf 1008900880973873196) (lf 221203) (lf 221203)) (node (lf 125907571875973) (lf 738665111585325064) (lf 125907571875973) (lf 125907571875973)) (node (lf 15369543845) (lf 15973843054) (lf 15369543845) (lf 15369543845))) (node (node (lf 84122371432583) (lf 10603749406) (lf 84122371432583) (lf 84122371432583)) (node (lf 7046897703) (lf 747682759421771784) (lf 7046897703) (lf 7046897703)) (node (lf 182524299526156) (lf 135249326424076) (lf 182524299526156) (lf 182524299526156)) (node (lf 16577880275) (lf 7674674288259443916838) (lf 16577880275) (lf 16577880275))) (node (node (lf 96217938911367) (lf 7822122127965194256400) (lf 96217938911367) (lf 96217938911367)) (node (lf 7010555477762724118670) (lf 1107970730551590934) (lf 7010555477762724118670) (lf 7010555477762724118670)) (node (lf 1098999269653364884) (lf 7231952420594004721684) (lf 1098999269653364884) (lf 1098999269653364884)) (node (lf 9445881521099197104318) (lf 1153029269094957112) (lf 9445881521099197104318) (lf 9445881521099197104318))) (node (node (lf 99516071190661) (lf 139648178307096) (lf 99516071190661) (lf 99516071190661)) (node (lf 3825655833) (lf 1044931880975925296) (lf 3825655833) (lf 3825655833)) (node (lf 6510338079) (lf 15839035428) (lf 6510338079) (lf 6510338079)) (node (lf 3424567) (lf 1108019656671527000) (lf 3424567) (lf 3424567)))) (node (node (node (lf 872488965) (lf 3441023) (lf 872488965) (lf 872488965)) (node (lf 8117414155484147122316) (lf 117659421818926) (lf 8117414155484147122316) (lf 8117414155484147122316)) (node (lf 8486466154191170060422) (lf 7231916385199915925512) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 16040911015) (lf 9002758795676143108132) (lf 16040911015) (lf 16040911015))) (node (node (lf 13624254603) (lf 12080930868) (lf 13624254603) (lf 13624254603)) (node (lf 15772000427) (lf 140747891343368) (lf 15772000427) (lf 15772000427)) (node (lf 1071978771065159878) (lf 96766553096206) (lf 1071978771065159878) (lf 1071978771065159878)) (node (lf 1103514964915290292) (lf 9002902911963730853926) (lf 1103514964915290292) (lf 1103514964915290292))) (node (node (lf 10035244958226898321416) (lf 98965710602256) (lf 10035244958226898321416) (lf 10035244958226898321416)) (node (lf 97318524526737) (lf 13288824902) (lf 97318524526737) (lf 97318524526737)) (node (lf 135804116066455) (lf 96767089967126) (lf 135804116066455) (lf 135804116066455)) (node (lf 3482023) (lf 1107986671322464312) (lf 3482023) (lf 3482023))) (node (node (lf 47830836387863) (lf 783712100693688348) (lf 47830836387863) (lf 47830836387863)) (node (lf 1548443) (lf 138004548583492) (lf 1548443) (lf 1548443)) (node (lf 1585320401457315920) (lf 101166881374256) (lf 1585320401457315920) (lf 1585320401457315920)) (lf 3227975))) (node (node (node (lf 11074183301) (lf 1143993478645571600) (lf 11074183301) (lf 11074183301)) (node (lf 417827) (lf 8265096207105371308084) (lf 417827) (lf 417827)) (node (lf 48933166948361) (lf 7305793433487435923464) (lf 48933166948361) (lf 48933166948361)) (node (lf 130307833233580) (lf 9076626836764408348708) (lf 130307833233580) (lf 130307833233580))) (node (node (lf 95118293049483) (lf 14227767363) (lf 95118293049483) (lf 95118293049483)) (node (lf 130304812916909) (lf 10403037198) (lf 130304812916909) (lf 130304812916909)) (node (lf 6510223377) (lf 891790797451083790) (lf 6510223377) (lf 6510223377)) (node (lf 17249001717) (lf 9076897053841562697766) (lf 17249001717) (lf 17249001717))) (node (node (lf 936828446616682632) (lf 9371954874934276915216) (lf 936828446616682632) (lf 936828446616682632)) (node (lf 64325255864341) (lf 2097307) (lf 64325255864341) (lf 64325255864341)) (node (lf 53332287234073) (lf 6789149499130388987926) (lf 53332287234073) (lf 53332287234073)) (node (lf 3522833) (lf 1044942872669519940) (lf 3522833) (lf 3522833))) (node (node (lf 711652314142883974) (lf 7822320292945868685340) (lf 711652314142883974) (lf 711652314142883974)) (node (lf 4094009373) (lf 1071984265065775208) (lf 4094009373) (lf 4094009373)) (node (lf 106994141370981130044981282) (lf 135252279214136) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (lf 3211609))) (node (node (node (lf 10134560903) (lf 963853888912908312) (lf 10134560903) (lf 10134560903)) (node (lf 3691372583) (lf 123159530176596) (lf 3691372583) (lf 3691372583)) (node (lf 128107132035209) (lf 129751499603976) (lf 128107132035209) (lf 128107132035209)) (node (lf 16040911023) (lf 1153049058962374692) (lf 16040911023) (lf 16040911023))) (node (node (lf 25840603750407) (lf 1144024269602144328) (lf 25840603750407) (lf 25840603750407)) (node (lf 61026049810447) (lf 792718756500865044) (lf 61026049810447) (lf 61026049810447)) (node (lf 1744981) (lf 134150351650836) (lf 1744981) (lf 1744981)) (node (lf 2056435) (lf 936845485422542896) (lf 2056435) (lf 2056435))) (node (node (lf 29139004497941) (lf 7822203197156533583896) (lf 29139004497941) (lf 29139004497941)) (node (lf 9002857884217955877012) (lf 828753601303609382) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 1827019) (lf 1153029266813255702) (lf 1827019) (lf 1827019)) (node (lf 3440927) (lf 1062977068696666182) (lf 3440927) (lf 3440927))) (node (node (lf 48932092846089) (lf 117658348077086) (lf 48932092846089) (lf 48932092846089)) (node (lf 17114325151) (lf 1153003977105915912) (lf 17114325151) (lf 17114325151)) (node (lf 8929278100447367282850) (lf 13959364688) (lf 8929278100447367282850) (lf 8929278100447367282850)) (lf 3162467)))) (node (node (node (node (lf 1597573) (lf 3187075) (lf 1597573) (lf 1597573)) (node (lf 1269899) (lf 117659287601196) (lf 1269899) (lf 1269899)) (node (lf 8412670170696942895236) (lf 1153011673687425032) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 7047274567) (lf 135255903092846) (lf 7047274567) (lf 7047274567))) (node (node (lf 110510650499205) (lf 954849988058832926) (lf 110510650499205) (lf 110510650499205)) (node (lf 7046832165) (lf 1130504670667014152) (lf 7046832165) (lf 7046832165)) (node (lf 16040730827) (lf 1062946278478315532) (lf 16040730827) (lf 16040730827)) (node (lf 2007157) (lf 8781478932684030279718) (lf 2007157) (lf 2007157))) (node (node (lf 6420178585566483398790) (lf 86871082516496) (lf 6420178585566483398790) (lf 6420178585566483398790)) (node (lf 8781505959783715618958) (lf 11007123492) (lf 8781505959783715618958) (lf 8781505959783715618958)) (node (lf 1761367) (lf 1062950677061763092) (lf 1761367) (lf 1761367)) (node (lf 3162371) (lf 1062958376059191352) (lf 3162371) (lf 3162371))) (node (node (lf 117108525670533) (lf 9371900836136794882072) (lf 117108525670533) (lf 117108525670533)) (node (lf 516157) (lf 101165472350264) (lf 516157) (lf 516157)) (node (lf 15101321431) (lf 17181212708) (lf 15101321431) (lf 15101321431)) (node (lf 3391803) (lf 140753327947880) (lf 3391803) (lf 3391803)))) (node (node (node (lf 1409392645) (lf 684626312694005776) (lf 1409392645) (lf 1409392645)) (node (lf 10551960965571011592206) (lf 7896107279136445759534) (lf 10551960965571011592206) (lf 10551960965571011592206)) (node (lf 57729259987013) (lf 9002803816279254106120) (lf 57729259987013) (lf 57729259987013)) (node (lf 1908841) (lf 792723700276658212) (lf 1908841) (lf 1908841))) (node (node (lf 1155085) (lf 954862087988478004) (lf 1155085) (lf 1155085)) (node (lf 26941055082509) (lf 738675560435449868) (lf 26941055082509) (lf 26941055082509)) (node (lf 1071978771065127054) (lf 15838855182) (lf 1071978771065127054) (lf 1071978771065127054)) (node (lf 13798732086116386390102) (lf 1062963872409452582) (lf 13798732086116386390102) (lf 13798732086116386390102))) (node (node (lf 10035389090457605734408) (lf 9371756716550672252944) (lf 10035389090457605734408) (lf 10035389090457605734408)) (node (lf 97318457409680) (lf 720923) (lf 97318457409680) (lf 97318457409680)) (node (lf 1108003719927611542) (lf 114359276273686) (lf 1108003719927611542) (lf 1108003719927611542)) (node (lf 3211529) (lf 140753327554616) (lf 3211529) (lf 3211529))) (node (node (lf 30238650327047) (lf 98966515908636) (lf 30238650327047) (lf 30238650327047)) (node (lf 1564827) (lf 138001997561926) (lf 1564827) (lf 1564827)) (node (lf 193520556769360) (lf 11811881008) (lf 193520556769360) (lf 193520556769360)) (lf 3457353))) (node (node (node (lf 1105927) (lf 774702703288090648) (lf 1105927) (lf 1105927)) (node (lf 1466531) (lf 15033172022) (lf 1466531) (lf 1466531)) (node (lf 57729796874249) (lf 1062957273326321672) (lf 57729796874249) (lf 57729796874249)) (node (lf 15906668716) (lf 8560172045895129923620) (lf 15906668716) (lf 15906668716))) (node (node (lf 95118293049477) (lf 15033720928) (lf 95118293049477) (lf 95118293049477)) (node (lf 6936768500368374268044) (lf 882790748645785614) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 123709085524113) (lf 9076897040647423164430) (lf 123709085524113) (lf 123709085524113)) (node (lf 17249001657) (lf 828759094365454384) (lf 17249001657) (lf 17249001657))) (node (node (lf 936845489248239752) (lf 6641539518842936737816) (lf 936845489248239752) (lf 936845489248239752)) (node (lf 101716973740181) (lf 828752501791981604) (lf 101716973740181) (lf 101716973740181)) (node (lf 12691792317210304249880) (lf 8781397859094644441110) (lf 12691792317210304249880) (lf 12691792317210304249880)) (node (lf 3195157) (lf 1153049061109858372) (lf 3195157) (lf 3195157))) (node (node (lf 963857191877664902) (lf 9371954881531346681884) (lf 963857191877664902) (lf 963857191877664902)) (node (lf 12685058205) (lf 76974940848136) (lf 12685058205) (lf 12685058205)) (node (lf 1876163) (lf 13154058308) (lf 1876163) (lf 1876163)) (lf 3391835))) (node (node (node (lf 11208351879) (lf 810737553593761820) (lf 11208351879) (lf 11208351879)) (node (lf 126455515504802) (lf 139653010145376) (lf 126455515504802) (lf 126455515504802)) (node (lf 1044949476249747592) (lf 1153049057083326472) (lf 1044949476249747592) (lf 1044949476249747592)) (node (lf 7449944113) (lf 6789194543922755797030) (lf 7449944113) (lf 7449944113))) (node (node (lf 87420906365067) (lf 1144031961552699459) (lf 87420906365067) (lf 87420906365067)) (node (lf 91277957943850287122169870) (lf 85222083985428) (lf 91277957943850287122169870) (lf 91277957943850287122169870)) (node (lf 64327135043605) (lf 6789140490831622602772) (lf 64327135043605) (lf 64327135043605)) (node (lf 25502318652) (lf 129754183958576) (lf 25502318652) (lf 25502318652))) (node (node (lf 83417800140907063963435012) (lf 98966247473176) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (node (lf 65424767508503) (lf 1130512369261789222) (lf 65424767508503) (lf 65424767508503)) (node (lf 2056403) (lf 129752439128086) (lf 2056403) (lf 2056403)) (node (lf 3195173) (lf 129756331442256) (lf 3195173) (lf 3195173))) (node (node (lf 84122774184073) (lf 8265042151815214858270) (lf 84122774184073) (lf 84122774184073)) (node (lf 614467) (lf 101164197019656) (lf 614467) (lf 614467)) (node (lf 7852564549) (lf 134154378182736) (lf 7852564549) (lf 7852564549)) (lf 3342691)))) (node (node (node (node (lf 1597575) (lf 3416479) (lf 1597575) (lf 1597575)) (node (lf 1279055281468424212) (lf 8265105209906579554348) (lf 1279055281468424212) (lf 1279055281468424212)) (node (lf 12027664485213765386246) (lf 7674593206973476683784) (lf 12027664485213765386246) (lf 12027664485213765386246)) (node (lf 7986798631) (lf 17181884534) (lf 7986798631) (lf 7986798631))) (node (node (lf 7379382255801213173892) (lf 1144021518340046878) (lf 7379382255801213173892) (lf 7379382255801213173892)) (node (lf 3825606665) (lf 936833943771676680) (lf 3825606665) (lf 3825606665)) (node (lf 14027382927) (lf 129751768039436) (lf 14027382927) (lf 14027382927)) (node (lf 13724904574675183108148) (lf 7305793449980110340134) (lf 13724904574675183108148) (lf 13724904574675183108148))) (node (node (lf 44531361898509) (lf 9371657637358869921808) (lf 44531361898509) (lf 44531361898509)) (node (lf 3288719405) (lf 11812429872) (lf 3288719405) (lf 3288719405)) (node (lf 65426915254295) (lf 9076680871163843870740) (lf 65426915254295) (lf 65426915254295)) (node (lf 3227907) (lf 1153030368606601272) (lf 3227907) (lf 3227907))) (node (node (lf 7822122132367603810436) (lf 86871887822876) (lf 7822122132367603810436) (lf 7822122132367603810436)) (node (lf 516147) (lf 1071957876786708536) (lf 516147) (lf 516147)) (node (lf 1827031) (lf 108862791794726) (lf 1827031) (lf 1827031)) (lf 3547567))) (node (node (node (lf 4630814725) (lf 9664225296) (lf 4630814725) (lf 4630814725)) (node (lf 855771350710796430) (lf 9371909855430677545006) (lf 855771350710796430) (lf 855771350710796430)) (node (lf 44535120453641) (lf 7674674271766769500168) (lf 44535120453641) (lf 44535120453641)) (node (lf 128108541542600) (lf 9076590807967389319204) (lf 128108541542600) (lf 128108541542600))) (node (node (lf 1946296333) (lf 548918) (lf 1946296333) (lf 1946296333)) (node (lf 11068316684945203691532) (lf 882790748511567884) (lf 11068316684945203691532) (lf 11068316684945203691532)) (node (lf 663625) (lf 6789149494732342476814) (lf 663625) (lf 663625)) (node (lf 17114783987) (lf 129753512869926) (lf 17114783987) (lf 17114783987))) (node (node (lf 97316511015049) (lf 117657408552976) (lf 97316511015049) (lf 97316511015049)) (node (lf 3691421747) (lf 16846225512) (lf 3691421747) (lf 3691421747)) (node (lf 48934106603593) (lf 130851950936086) (lf 48934106603593) (lf 48934106603593)) (node (lf 3178765) (lf 7674737355146901635140) (lf 3178765) (lf 3178765))) (node (node (lf 84023517546408279781031942) (lf 963856087936057372) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (node (lf 2056371) (lf 1071971070926241872) (lf 2056371) (lf 2056371)) (node (lf 123709958095056) (lf 135251742343216) (lf 123709958095056) (lf 123709958095056)) (lf 3457357))) (node (node (node (lf 4764803079) (lf 10200834072) (lf 4764803079) (lf 4764803079)) (node (lf 99517413499013) (lf 1008923970718318646) (lf 99517413499013) (lf 99517413499013)) (node (lf 128106595147973) (lf 8560181037701221892104) (lf 128106595147973) (lf 128106595147973)) (node (lf 8523735143) (lf 9002902910864219226148) (lf 8523735143) (lf 8523735143))) (node (node (lf 774704907479523466) (lf 17046986878) (lf 774704907479523466) (lf 774704907479523466)) (node (lf 8707709974640019669132) (lf 1071941932995690510) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 7718232147) (lf 91269397528596) (lf 7718232147) (lf 7718232147)) (node (lf 16443580601) (lf 1153022671488221232) (lf 16443580601) (lf 16443580601))) (node (node (lf 10134659219) (lf 7895918115857467949080) (lf 10134659219) (lf 10134659219)) (node (lf 101716973625493) (lf 90170356072484) (lf 101716973625493) (lf 101716973625493)) (node (lf 680011) (lf 9076590800270807924758) (lf 680011) (lf 680011)) (node (lf 3375389) (lf 1153056757691367492) (lf 3375389) (lf 3375389))) (node (node (lf 31337759301653) (lf 95668115193886) (lf 31337759301653) (lf 31337759301653)) (node (lf 4228309039) (lf 6124985639985762959368) (lf 4228309039) (lf 4228309039)) (node (lf 1892547) (lf 135253084520516) (lf 1892547) (lf 1892547)) (lf 3318163))) (node (node (node (lf 13356032135) (lf 900827138327379996) (lf 13356032135) (lf 13356032135)) (node (lf 3288653861) (lf 698134917183275016) (lf 3288653861) (lf 3288653861)) (node (lf 614411) (lf 78074720927756) (lf 614411) (lf 614411)) (node (lf 1657385142991847472) (lf 792724799788285990) (lf 1657385142991847472) (lf 1657385142991847472))) (node (node (lf 96216999387271) (lf 7379382255796850196496) (lf 96216999387271) (lf 96216999387271)) (node (lf 97318524477583) (lf 10403102742) (lf 97318524477583) (lf 97318524477583)) (node (lf 12544308434414017740820) (lf 6494001592850987663380) (lf 12544308434414017740820) (lf 12544308434414017740820)) (node (lf 1720444884563640382) (lf 1071986465498316848) (lf 1720444884563640382) (lf 1720444884563640382))) (node (node (lf 99516071190675) (lf 10200989720) (lf 99516071190675) (lf 99516071190675)) (node (lf 93696104730989123407855654) (lf 1044926383417786406) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 9224371956932425629850) (lf 91270471270436) (lf 9224371956932425629850) (lf 9224371956932425629850)) (node (lf 3391789) (lf 1071986467645800528) (lf 3391789) (lf 3391789))) (node (node (lf 84122707067016) (lf 783720896786710572) (lf 84122707067016) (lf 84122707067016)) (node (lf 1663171) (lf 9127526408) (lf 1663171) (lf 1663171)) (node (lf 16443580645) (lf 1933400) (lf 16443580645) (lf 16443580645)) (lf 3457393))))) (node (node (node (node (node (lf 548871) (lf 3309941) (lf 548871) (lf 548871)) (node (lf 1269787) (lf 98967589650476) (lf 1269787) (lf 1269787)) (node (lf 5704818693) (lf 6125057697579801018376) (lf 5704818693) (lf 5704818693)) (node (lf 15906676901) (lf 130857453863016) (lf 15906676901) (lf 15906676901))) (node (node (lf 4899086345) (lf 810734798842003486) (lf 4899086345) (lf 4899086345)) (node (lf 3288653833) (lf 16845438984) (lf 3288653833) (lf 3288653833)) (node (lf 5436383245) (lf 114358605185036) (lf 5436383245) (lf 5436383245)) (node (lf 7986896947) (lf 1153018272770555942) (lf 7986896947) (lf 7986896947))) (node (node (lf 96217938911371) (lf 6641530507245635469328) (lf 96217938911371) (lf 96217938911371)) (node (lf 131403384971431) (lf 1044920335768289302) (lf 131403384971431) (lf 131403384971431)) (node (lf 134704470204565) (lf 9002758786880050085908) (lf 134704470204565) (lf 134704470204565)) (node (lf 141304358887615) (lf 1062957276547547192) (lf 141304358887615) (lf 141304358887615))) (node (node (lf 86321931657349) (lf 116558433779736) (lf 86321931657349) (lf 86321931657349)) (node (lf 1515577) (lf 882802294390292528) (lf 1515577) (lf 1515577)) (node (lf 1826911) (lf 114360215797796) (lf 1826911) (lf 1826911)) (node (lf 3424565) (lf 130857722298456) (lf 3424565) (lf 3424565)))) (node (node (node (lf 1597587) (lf 3359103) (lf 1597587) (lf 1597587)) (node (lf 990878240020267148) (lf 963865983540707374) (lf 990878240020267148) (lf 990878240020267148)) (node (lf 118210990497927) (lf 9076545756577952743432) (lf 118210990497927) (lf 118210990497927)) (node (lf 15638257831) (lf 747687704002871332) (lf 15638257831) (lf 15638257831))) (node (node (lf 1006739467) (lf 11677491246) (lf 1006739467) (lf 1006739467)) (node (lf 3154485291) (lf 1071941932593037320) (lf 3154485291) (lf 3154485291)) (node (lf 16040845511) (lf 6789077437138304417806) (lf 16040845511) (lf 16040845511)) (node (lf 16443547829) (lf 891803991590617126) (lf 16443547829) (lf 16443547829))) (node (node (lf 44531361882121) (lf 95667175669776) (lf 44531361882121) (lf 44531361882121)) (node (lf 401453) (lf 13154607172) (lf 401453) (lf 401453)) (node (lf 135804116164807) (lf 9076897043945958047764) (lf 135804116164807) (lf 135804116164807)) (node (lf 3326211) (lf 129754720829496) (lf 3326211) (lf 3326211))) (node (node (lf 1237015) (lf 94568469331996) (lf 1237015) (lf 1237015)) (node (lf 1564861) (lf 107762542116932) (lf 1564861) (lf 1564861)) (node (lf 17114587295) (lf 134151559610406) (lf 17114587295) (lf 17114587295)) (lf 3342661))) (node (node (node (lf 10000375941) (lf 963849490866397200) (lf 10000375941) (lf 10000375941)) (node (lf 303139) (lf 123157382692916) (lf 303139) (lf 303139)) (node (lf 57729796874309) (lf 9002839845076273135624) (lf 57729796874309) (lf 57729796874309)) (node (lf 16040943819) (lf 8560118002699601379364) (lf 16040943819) (lf 16040943819))) (node (node (lf 80999653353768227677749252) (lf 13422362691) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 97318390243469) (lf 1098963530625744908) (lf 97318390243469) (lf 97318390243469)) (node (lf 6510223433) (lf 828740402667782158) (lf 6510223433) (lf 6510223433)) (node (lf 140204310421719) (lf 1153049059096592422) (lf 140204310421719) (lf 140204310421719))) (node (node (lf 114910844559501) (lf 8265042144118633463824) (lf 114910844559501) (lf 114910844559501)) (node (lf 1482805) (lf 16846323828) (lf 1482805) (lf 1482805)) (node (lf 53332287332425) (lf 8781388851895389683734) (lf 53332287332425) (lf 53332287332425)) (node (lf 3375377) (lf 8560226106682844512324) (lf 3375377) (lf 3375377))) (node (node (lf 118207768879239) (lf 117658213859356) (lf 118207768879239) (lf 118207768879239)) (node (lf 4094074925) (lf 134150821412952) (lf 4094074925) (lf 4094074925)) (node (lf 942181) (lf 12348751928) (lf 942181) (lf 942181)) (lf 3359063))) (node (node (node (lf 4764917767) (lf 954852741401444376) (lf 4764917767) (lf 4764917767)) (node (lf 1026915284114751620) (lf 123158724870216) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 128107132035269) (lf 1062963870396186632) (lf 128107132035269) (lf 128107132035269)) (node (lf 16040943791) (lf 1107975676206186532) (lf 16040943791) (lf 16040943791))) (node (node (lf 25839664226311) (lf 963880284506996808) (lf 25839664226311) (lf 25839664226311)) (node (lf 61026184060967) (lf 16845537300) (lf 61026184060967) (lf 61026184060967)) (node (lf 14430134419) (lf 9932832788) (lf 14430134419) (lf 14430134419)) (node (lf 140753999036600) (lf 8560181059691454447664) (lf 140753999036600) (lf 140753999036600))) (node (node (lf 7748434236364146507923) (lf 783709901670432792) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 9002857885867424759972) (lf 1130537657895387172) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 2056413) (lf 8781478923887937257494) (lf 2056413) (lf 2056413)) (node (lf 3522845) (lf 1044943972181147718) (lf 3522845) (lf 3522845))) (node (node (lf 31337759285257) (lf 1008893184392478750) (lf 31337759285257) (lf 31337759285257)) (node (lf 8523341855) (lf 82472499068936) (lf 8523341855) (lf 8523341855)) (node (lf 1990851) (lf 15839313990) (lf 1990851) (lf 1990851)) (lf 3490145)))) (node (node (node (node (lf 1138821) (lf 3309943) (lf 1138821) (lf 1138821)) (node (lf 1286299) (lf 1144008871808253996) (lf 1286299) (lf 1286299)) (node (lf 1026937276696404162) (lf 8560027915313891016712) (lf 1026937276696404162) (lf 1026937276696404162)) (node (lf 9003074085041038983332) (lf 16376496244) (lf 9003074085041038983332) (lf 9003074085041038983332))) (node (node (lf 110510650499207) (lf 13087522846) (lf 110510650499207) (lf 110510650499207)) (node (lf 7046750217) (lf 1130494775062216712) (lf 7046750217) (lf 7046750217)) (node (lf 182523896823820) (lf 17181016076) (lf 182523896823820) (lf 182523896823820)) (node (lf 16577880243) (lf 828753596807315494) (lf 16577880243) (lf 16577880243))) (node (node (lf 10671480967) (lf 9371648630159615164432) (lf 10671480967) (lf 10671480967)) (node (lf 8781505959783715651750) (lf 140747891458070) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 1098995421161226388) (lf 7305739396888977145876) (lf 1098995421161226388) (lf 1098995421161226388)) (node (lf 9408965512754617893054) (lf 7674737348549831868472) (lf 9408965512754617893054) (lf 9408965512754617893054))) (node (node (lf 117108257235077) (lf 7822320290746845429784) (lf 117108257235077) (lf 117108257235077)) (node (lf 3825639449) (lf 140749300785200) (lf 3825639449) (lf 3825639449)) (node (lf 8523604055) (lf 130852890460196) (lf 8523604055) (lf 8523604055)) (node (lf 3473719) (lf 140753998102616) (lf 3473719) (lf 3473719)))) (node (node (node (lf 1409359877) (lf 3473791) (lf 1409359877) (lf 1409359877)) (node (lf 1302559) (lf 123156980039726) (lf 1302559) (lf 1302559)) (node (lf 1646665) (lf 7305703361494888349704) (lf 1646665) (lf 1646665)) (node (lf 16577781959) (lf 9076545771971115532324) (lf 16577781959) (lf 16577781959))) (node (node (lf 11476787339) (lf 12080144436) (lf 11476787339) (lf 11476787339)) (node (lf 11745452171) (lf 140754333794312) (lf 11745452171) (lf 11745452171)) (node (lf 999913480043151502) (lf 101164599672846) (lf 999913480043151502) (lf 999913480043151502)) (node (lf 2023543) (lf 9076689888258703278118) (lf 2023543) (lf 2023543))) (node (node (lf 10035389073414974177288) (lf 7379508356586416799760) (lf 10035389073414974177288) (lf 10035389073414974177288)) (node (lf 97318457409680) (lf 16845946950) (lf 97318457409680) (lf 97318457409680)) (node (lf 1108007568553951430) (lf 101165136543766) (lf 1108007568553951430) (lf 1108007568553951430)) (node (lf 3514795) (lf 1062977067757142072) (lf 3514795) (lf 3514795))) (node (node (lf 47832447000599) (lf 95667980976156) (lf 47832447000599) (lf 47832447000599)) (node (lf 2056381) (lf 1071964473856475204) (lf 2056381) (lf 2056381)) (node (lf 1585320401457315920) (lf 107763951239216) (lf 1585320401457315920) (lf 1585320401457315920)) (lf 3260743))) (node (node (node (lf 13221666949) (lf 1144021517400522768) (lf 13221666949) (lf 13221666949)) (node (lf 1351843) (lf 13422362678) (lf 1351843) (lf 1351843)) (node (lf 57729259970569) (lf 7674728314962298044424) (lf 57729259970569) (lf 57729259970569)) (node (lf 130307833233580) (lf 1153022670682914852) (lf 130307833233580) (lf 130307833233580))) (node (node (lf 86321394720901) (lf 14228676692) (lf 86321394720901) (lf 86321394720901)) (node (lf 130304007577741) (lf 738675560569667598) (lf 130304007577741) (lf 130304007577741)) (node (lf 15101206729) (lf 936826793724870670) (lf 15101206729) (lf 15101206729)) (node (lf 16577896681) (lf 7231952435987167510576) (lf 16577896681) (lf 16577896681))) (node (node (lf 7674638247921714299016) (lf 85772107743256) (lf 7674638247921714299016) (lf 7674638247921714299016)) (node (lf 64324987297813) (lf 2097403) (lf 64324987297813) (lf 64324987297813)) (node (lf 12691792317210438565960) (lf 7305658333195195957270) (lf 12691792317210438565960) (lf 12691792317210438565960)) (node (lf 3391763) (lf 129755526135876) (lf 3391763) (lf 3391763))) (node (node (lf 7895918115861830975622) (lf 8265042150715703230492) (lf 7895918115861830975622) (lf 7895918115861830975622)) (node (lf 499757) (lf 1108013062084804712) (lf 499757) (lf 499757)) (node (lf 1892581) (lf 17181376568) (lf 1892581) (lf 1892581)) (lf 3277145))) (node (node (node (lf 11208302727) (lf 963877532842246168) (lf 11208302727) (lf 11208302727)) (node (lf 88859811120685952352403462) (lf 139652204838996) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 1044949476249747652) (lf 1107960283043397640) (lf 1044949476249747652) (lf 1044949476249747652)) (node (lf 17114718383) (lf 140753327390756) (lf 17114718383) (lf 17114718383))) (node (node (lf 9961376916589078724614) (lf 963886874261880867) (lf 9961376916589078724614) (lf 9961376916589078724614)) (node (lf 61026049777679) (lf 828747553519894548) (lf 61026049777679) (lf 61026049777679)) (node (lf 64327403610181) (lf 135249863294996) (lf 64327403610181) (lf 64327403610181)) (node (lf 2056427) (lf 8560226095687728234544) (lf 2056427) (lf 2056427))) (node (node (lf 46731190542357) (lf 7895990173451506008088) (lf 46731190542357) (lf 46731190542357)) (node (lf 9002857885867424645268) (lf 882796796832153638) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 2056415) (lf 1153030366324899862) (lf 2056415) (lf 2056415)) (node (lf 3473695) (lf 1153049061244076102) (lf 3473695) (lf 3473695))) (node (node (lf 10330573011789929414664) (lf 123155906297886) (lf 10330573011789929414664) (lf 10330573011789929414664)) (node (lf 139650795946142) (lf 90169080578056) (lf 139650795946142) (lf 139650795946142)) (node (lf 7852597349) (lf 127557308317776) (lf 7852597349) (lf 7852597349)) (lf 3195235)))) (node (node (node (node (lf 1138823) (lf 3219847) (lf 1138823) (lf 1138823)) (node (lf 1286173) (lf 123156845821996) (lf 1286173) (lf 1286173)) (node (lf 1026937276495052932) (lf 6494001586253917896712) (lf 1026937276495052932) (lf 1026937276495052932)) (node (lf 7047274535) (lf 17181818990) (lf 7047274535) (lf 7047274535))) (node (node (lf 110511187370117) (lf 963857187447529502) (lf 110511187370117) (lf 110511187370117)) (node (lf 3825508361) (lf 882790748243132424) (lf 3825508361) (lf 3825508361)) (node (lf 14027415695) (lf 7305739392490930634764) (lf 14027415695) (lf 14027415695)) (node (lf 7852679253) (lf 9002839861568947552294) (lf 7852679253) (lf 7852679253))) (node (node (lf 1187857) (lf 7379409277394614468624) (lf 1187857) (lf 1187857)) (node (lf 8781505959233624260750) (lf 16845668388) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 48934106587159) (lf 8781478922788425629716) (lf 48934106587159) (lf 48934106587159)) (node (lf 3187075) (lf 8781541992974418231352) (lf 3187075) (lf 3187075))) (node (node (lf 117110136348821) (lf 8265105198911463276568) (lf 117110136348821) (lf 117110136348821)) (node (lf 499763) (lf 138001058037816) (lf 499763) (lf 499763)) (node (lf 1843423) (lf 96768163708966) (lf 1843423) (lf 1843423)) (node (lf 3506491) (lf 1153056760107286632) (lf 3506491) (lf 3506491)))) (node (node (node (lf 4630618117) (lf 702640711203520528) (lf 4630618117) (lf 4630618117)) (node (lf 10551960982613777399830) (lf 8265042160611307880494) (lf 10551960982613777399830) (lf 10551960982613777399830)) (node (lf 40136939708425) (lf 9076590792574226530312) (lf 40136939708425) (lf 40136939708425)) (node (lf 860233) (lf 8560081973902582349860) (lf 860233) (lf 860233))) (node (node (lf 1140957195) (lf 1008913530995081268) (lf 1140957195) (lf 1140957195)) (node (lf 11068316686594672508964) (lf 747682759690207244) (lf 11068316686594672508964) (lf 11068316686594672508964)) (node (lf 1071978770662473870) (lf 135249460641806) (lf 1071978770662473870) (lf 1071978770662473870)) (node (lf 13798732086116386258998) (lf 9076734924254977064998) (lf 13798732086116386258998) (lf 13798732086116386258998))) (node (node (lf 79724190736521) (lf 9664118800) (lf 79724190736521) (lf 79724190736521)) (node (lf 11879694480) (lf 1269848) (lf 11879694480) (lf 11879694480)) (node (lf 1108007568553853078) (lf 10067050518) (lf 1108007568553853078) (lf 1108007568553853078)) (node (lf 3227913) (lf 9003083065844430651448) (lf 3227913) (lf 3227913))) (node (node (lf 47832447049751) (lf 7379508363183486566428) (lf 47832447049751) (lf 47832447049751)) (node (lf 2056383) (lf 1044943975603830854) (lf 2056383) (lf 2056383)) (node (lf 141302345490641) (lf 127555160834096) (lf 141302345490641) (lf 141302345490641)) (lf 3375437))) (node (node (node (lf 1006706695) (lf 810737553325326360) (lf 1006706695) (lf 1006706695)) (node (lf 1351717) (lf 17046683702) (lf 1351717) (lf 1351717)) (node (lf 57730333745161) (lf 1153029265873731592) (lf 57730333745161) (lf 57730333745161)) (node (lf 1957999) (lf 1062957275205369892) (lf 1957999) (lf 1957999))) (node (node (lf 6346382602072256233604) (lf 15033172035) (lf 6346382602072256233604) (lf 6346382602072256233604)) (node (lf 8707709976289488486564) (lf 891797947900542990) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 123159329702032) (lf 82473304375316) (lf 123159329702032) (lf 123159329702032)) (node (lf 16577798329) (lf 8560118009296671146032) (lf 16577798329) (lf 16577798329))) (node (node (lf 1204243) (lf 86871619387416) (lf 1204243) (lf 1204243)) (node (lf 99517816152213) (lf 882795697320525860) (lf 99517816152213) (lf 99517816152213)) (node (lf 778323) (lf 9076545764274534137878) (lf 778323) (lf 778323)) (node (lf 3277077) (lf 1071986466840494148) (lf 3277077) (lf 3277077))) (node (node (lf 963857191810515078) (lf 94568603549726) (lf 963857191810515078) (lf 963857191810515078)) (node (lf 12684992669) (lf 6124949611188743929864) (lf 12684992669) (lf 12684992669)) (node (lf 1876131) (lf 127556503011396) (lf 1876131) (lf 1876131)) (lf 3473755))) (node (node (node (lf 13355835527) (lf 10940022812) (lf 13355835527) (lf 13355835527)) (node (lf 1035923583015338118) (lf 7896161336625625464904) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 1044949476249731208) (lf 140753327161352) (lf 1044949476249731208) (lf 1044949476249731208)) (node (lf 7449747505) (lf 7231916401692590342182) (lf 7449747505) (lf 7449747505))) (node (node (lf 96216999387275) (lf 5756068777307456864272) (lf 96216999387275) (lf 96216999387275)) (node (lf 97318524510375) (lf 1044920335634071572) (lf 97318524510375) (lf 97318524510375)) (node (lf 12544308436063486623812) (lf 7305649324896429572116) (lf 12544308436063486623812) (lf 12544308436063486623812)) (node (lf 3113020) (lf 140749300236336) (lf 3113020) (lf 3113020))) (node (node (lf 83418980732527781374738436) (lf 7379508360984463310872) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (node (lf 65424633258023) (lf 936839992360697894) (lf 65424633258023) (lf 65424633258023)) (node (lf 1728667) (lf 140747555405846) (lf 1728667) (lf 1728667)) (node (lf 3309863) (lf 140751447720016) (lf 3309863) (lf 3309863))) (node (node (lf 101715094462613) (lf 7896161313535881281566) (lf 101715094462613) (lf 101715094462613)) (node (lf 680003) (lf 107761266884616) (lf 680003) (lf 680003)) (node (lf 7852564517) (lf 135253889826896) (lf 7852564517) (lf 7852564517)) (lf 3285391)))) (node (node (node (node (lf 1204363) (lf 3441021) (lf 1204363) (lf 1204363)) (node (lf 1279055281468424204) (lf 9371909854331165917228) (lf 1279055281468424204) (lf 1279055281468424204)) (node (lf 12027736542807803314182) (lf 747672310840082440) (lf 12027736542807803314182) (lf 12027736542807803314182)) (node (lf 6912794663) (lf 6494001601647080685604) (lf 6912794663) (lf 6912794663))) (node (node (lf 900799099506311300) (lf 11544059948) (lf 900799099506311300) (lf 900799099506311300)) (node (lf 7046897713) (lf 85221278679048) (lf 7046897713) (lf 7046897713)) (node (lf 16040845521) (lf 140746884317196) (lf 16040845521) (lf 16040845521)) (node (lf 16443662549) (lf 882796792335859750) (lf 16443662549) (lf 16443662549))) (node (node (lf 26939175854089) (lf 6420241635954756255760) (lf 26939175854089) (lf 26939175854089)) (node (lf 3288719377) (lf 16845766704) (lf 3288719377) (lf 3288719377)) (node (lf 65426780905495) (lf 936830092259754004) (lf 65426780905495) (lf 65426780905495)) (node (lf 3260675) (lf 936849883469054008) (lf 3260675) (lf 3260675))) (node (node (lf 7822230220957885309074) (lf 7379409283991684235292) (lf 7822230220957885309074) (lf 7822230220957885309074)) (node (lf 516139) (lf 1130537659237564472) (lf 516139) (lf 516139)) (node (lf 17114587351) (lf 114360350015526) (lf 17114587351) (lf 17114587351)) (lf 3178821))) (node (node (node (lf 9463472261) (lf 13087408144) (lf 9463472261) (lf 9463472261)) (node (lf 999886538786652302) (lf 12080037940) (lf 999886538786652302) (lf 999886538786652302)) (node (lf 57730333745223) (lf 828737104132898824) (lf 57730333745223) (lf 57730333745223)) (node (lf 1925227) (lf 1153018272636338212) (lf 1925227) (lf 1925227))) (node (node (lf 3020038157) (lf 1597494) (lf 3020038157) (lf 3020038157)) (node (lf 11068316686594672459788) (lf 891797947766325260) (lf 11068316686594672459788) (lf 11068316686594672459788)) (node (lf 5436416017) (lf 7674593210272011567118) (lf 5436416017) (lf 5436416017)) (node (lf 16577880279) (lf 1098969576328855590) (lf 16577880279) (lf 16577880279))) (node (node (lf 114908697059465) (lf 123154966773776) (lf 114908697059465) (lf 114908697059465)) (node (lf 12148170899) (lf 1933467) (lf 12148170899) (lf 12148170899)) (node (lf 48934106603545) (lf 135249997512726) (lf 48934106603545) (lf 48934106603545)) (node (lf 3162383) (lf 891820484265033796) (lf 3162383) (lf 3162383))) (node (node (lf 87421443301523) (lf 1008892084880850972) (lf 87421443301523) (lf 87421443301523)) (node (lf 1400987) (lf 127553751547992) (lf 1400987) (lf 1400987)) (node (lf 140752589668572) (lf 17181311024) (lf 140752589668572) (lf 140752589668572)) (lf 3490125))) (node (node (node (lf 1543626759) (lf 10939990040) (lf 1543626759) (lf 1543626759)) (node (lf 125906229502117) (lf 1144031961552699446) (lf 125906229502117) (lf 125906229502117)) (node (lf 110514274869385) (lf 1062958372837965832) (lf 110514274869385) (lf 110514274869385)) (node (lf 7449927727) (lf 9076689887159191650340) (lf 7449927727) (lf 7449927727))) (node (node (lf 774704907278172292) (lf 17046683715) (lf 774704907278172292) (lf 774704907278172292)) (node (lf 8707709976289488437388) (lf 1130534357884059662) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 14430150867) (lf 96766955749396) (lf 14430150867) (lf 14430150867)) (node (lf 17248886969) (lf 7305793455477668479024) (lf 17248886969) (lf 17248886969))) (node (node (lf 12013707411) (lf 8264852997332330070040) (lf 12013707411) (lf 12013707411)) (node (lf 134702591025317) (lf 137999715860516) (lf 134702591025317) (lf 134702591025317)) (node (lf 1558297153620230170) (lf 1153018271696814102) (lf 1558297153620230170) (lf 1558297153620230170)) (node (lf 3391773) (lf 936857580050448454) (lf 3391773) (lf 3391773))) (node (node (lf 48929945346069) (lf 98966650126366) (lf 48929945346069) (lf 48929945346069)) (node (lf 4228309023) (lf 6789068426640514777096) (lf 4228309023) (lf 4228309023)) (node (lf 1892515) (lf 17181474884) (lf 1892515) (lf 1892515)) (lf 3375457))) (node (node (node (lf 7305658333200028598407) (lf 954852741669879836) (lf 7305658333200028598407) (lf 7305658333200028598407)) (node (lf 3825524773) (lf 698136016694919176) (lf 3825524773) (lf 3825524773)) (node (lf 1925323) (lf 6051207673089068548108) (lf 1925323) (lf 1925323)) (node (lf 202317522141232) (lf 8560081975002093977638) (lf 202317522141232) (lf 202317522141232))) (node (node (lf 9731956871) (lf 7822104113566684741648) (lf 9731956871) (lf 9731956871)) (node (lf 131403519221927) (lf 738675561106538518) (lf 131403519221927) (lf 131403519221927)) (node (lf 134704470319301) (lf 6789149498030877360148) (lf 134704470319301) (lf 134704470319301)) (node (lf 1720444884563509310) (lf 140753327489072) (lf 1720444884563509310) (lf 1720444884563509310))) (node (node (lf 117108257235091) (lf 954846689523843096) (lf 117108257235091) (lf 117108257235091)) (node (lf 93696104730989123407855638) (lf 138004548337702) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 15101305045) (lf 96768029491236) (lf 15101305045) (lf 15101305045)) (node (lf 3457325) (lf 1099008065410072656) (lf 3457325) (lf 3457325))) (node (node (lf 101165338640532) (lf 95669054717996) (lf 101165338640532) (lf 101165338640532)) (node (lf 1728707) (lf 127552476479496) (lf 1728707) (lf 1728707)) (node (lf 15638241477) (lf 16375513176) (lf 15638241477) (lf 15638241477)) (lf 3482023))))))
set_option maxRecDepth 524288 in
private def p29388 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x1e823e6c2511fc5144e0fa80a08a1f143c2b185128f4313c401d85510f9a1f4440b87dd0f42203c20485c70d7142ee392869ca173010405050b7a116206a20ac3f9082942d6177841f216703c43a187aca163160c11350af8ae615b4297509b8f42205c034909aa15b15cc29747b187f2012c20947a58f621e9435c50ab8f4213c440b87cd0aa909061209060a1530bf46d850a78bba177c01450a58c32107a851c05d083d428635e85eca13f0174849509d88ba18f23f7c8170fde17323d2c7dd101d1c9639287a48d6f1adc045509b8f56411a84ad095011540ee3af876a8d7712ac0a946b7a0761e822e4c6bb0b921ada84cc0331035425e3138502a12b1cec3cd87b3208d424e1f9861b0a321082848c2ff1b61423e1f685a72041423634286b885970b2c16183c2a1173f943d547178e2e1e7a844c5e10ce1206e1f885f509de102229bc3fb08be206a29ac5350ad614da843c4df0a65421627884089f6f0fe47db50838c5e01c4216480b807e04dc82e474390161d0a840c011001a073283fc00d039d1d663fb875886df134c815436b86de0ea41b5507d8416162c1f386ff1f4a08da83dc59d084614ba83cc57f20ef16542de4fe380fa3f8a83ac1c50b4214ca839c18b0b061432404c5cd0d6a1fbc40b88089fd30fac7f441e7879e281a0eac1d519c207a46e341d583ce07b467341d183aa00640e85071a0e241cc6c582971b9141ce14d82a31b0141c65ff8bf505322fba837c24f0092098a0eed06f19ce371c0ee8d36a0df41bc67081e519ad41be0f581df1a5d19560ae819a8ca315fc2de45d18caa1744328506d817e408c15d906b90421dfe3ff877ea0d312d425680b102291406280857c84870eb41d3859b0485419e0848028a0cb05740e747858b9e174433842f58f0a0bd2831c15d034141860558114a0bf16742be505d8156036a13dc2510c6209ea2e2c5610b89416e2cb85bd0b8b1594256441787f215fc20b42418b4a09022e1c5c50ac2170a82cc5812055415e4198799874a1e743cc505586fe20b43c6c8130f19414e1fc8609082e160c2838f9a9fd70fa47f5422b841e08aa828c59b0b79413e05580d889c31384349504d8f56200e40b8802a097094c15580288f531c1433847178e2e1ea420f5049803617b2823c61f083f0fcc20f470786061c1c338504587e601a421048058fee2012821c3ad077e0b52820c2510c5a17b281fc597095d40f6316806f04ed40ee40b8734a0731ea440a8732a06f207c3e2c8130f89206e02284148e53206c39487e10b61106e1f9841aa06b20543d45033a06640d46d1827d1b1540d614a82891af940ce6bf8db70506365a818c06d013940be0358071095d40b61e586f28d171bb4345502b8b2e16f2345c68b0af902be15480af022940a68148129023632ca814cc7d0246321a813c15d033903862d383ed0e19037606e800f01c1409610583df035608da811c3cf0ded40861088240a03f151c2d641a588fe1bbc2d186630e1a0ecc324419f833e00440d240a5849e010c305835f04d1028e052800d0145407603680a2a037013c208471b89ce1274298471980161c6c38c5019815a036a80bc5b31fb71c043adcfa30fbd001e409875a8003001c0008fdaa02b0fac38750138bfe103a808c6010c79403e3e587388a07094413c44ff89fe140c2be4db184a2189c13b47cf87f61184312842c8e431c843e78550996305740e9470f8dd61c3a655ccab024a016c02e805700aa32c46d88d9d05fa09ce12882729957049c02d8057201e367c24e8caaa01f01541288fe2a01b0fe420b4adf87f2093c0288028900f181420747558c0a105a002c00500021d52392c725100d126624984990a5215f256ecadf15ba15f2805c60d00a2104a3aac1790eaa15423bac8170ee9402628a8550a00f13c44c7415f82be0f0a059c21501650bde17d82f707853f6e2a88fdb08111f2e3fb87ce8ed31f2c3b447318ee616cc39887eaa00b007c0eb4ff59fea1da2801c22d0ace0f0a800c6eb04f618b4318870e9fff18c413c4ffd84a209ea7fdc16303993fe60ae81cc9f3f16047cf4ff787ae08a27fac8290fbd3fce0ca81830051063e0bf818f00513fc615483128453160c1144fef894212ac6f04fed9fbe16ca7f5c5a50422044c1214fe98dd6168c337870c9fcf0944319827a9fb31e8c3abc7f70ead1d567ec87549fcb205c3d04fe38c6609e23e3c8290f8d3f863af87e08efb20743be4fdf9f521f823e5c82910311f263f487ca8e571cac3e44fdd8aa23f6e3d08fd9902e1f327ebc3e514513f56320864c8ffb1ff433f47878f0e204c40f4fd385520c3a413c72f10451ff641388290ff11cb639687fc9fa30f3437b4fcf9f4620627e6c25304aa0f0a7e5c2a905b50d560fe835504053f26396874b02611d7e40e875e9f8f04341214fc587fa0ffc2be4fc389b214927d5cfab0d053f0615483d307850876104821c9f7f0f540c48f9a9f7b08ac11383d503413eee1368d969f7306441024fb78c1210523f6c7170fda17323c2c701105e1ffc3c24fb585ea1fe43c1c8290f053ece0ae80289f6308441214faf89be14327d6c67f0dee3eae3fd8fa9903a206a7d3c8290ed13e9641887718fd21dc27d1c829104d3e861e982d69f3f0f5c115472f8e5e1d927cec75f103a1d22114c20f031608a27cdc20f0451) (ReplayFast.packedGroup 6 0x411c3d787d90f56396c1f98947035606b46419133090e01046c185071b22365436a908d1b25450e4c8851b1b1144fe4a38d2892b344944ac5131928a361c03880a1008a00fc8988c828e3b1c74078513b808a44e289ac1231afd396e30b861f1cb5449e03880a0a237361c88d8d8a928b44fc4a286270c7a17ec6c64945a24e251c72c913b128a050c89f914303f636146948d890a36438c89a8a770dba336c2798d90a28735f46c082851afd44fe89f913b00de09e425851418f5e1f2c2a9513fa27639648938947128a050c81949459b0e20544a2912f099a29e289ec33f02cd44ee0389119103a449c89d81431b16363c33a8d7ea27701c4886c03f013d39666c3910d1cb144e62ff8412a26b443c36e850ca19b43347238e21051238ca893cc831b0e449c898c4871b05396672c8071103a360c2238d8a8e3b1d0c38e512b8ada16f281ec2ff2079449e654912b0bfe447c8934c9198fe146c648512ba25644c40fd9134a26f166c11f51359b0e44848868947128a02340a884b1226a405c6be51359b0a0fcc82387ab226701841248cdb190634a40ac8035014e1c62898cd87224244ac886912d00de44c4836d06d02a144c64a38945928a44be6c28d890a3634a2896cd7d1f6f36041468d8a8a0f141c7db512b80e210b42e780450825447e038881ca21b447c038910d1b0d44a62d38244a23f447c40e85ff224f1f74258511fa23e361a892c5a5047d35261b883731a91251e4a39124a22717ec31e501d80da074a4a3d12700da444c40e901d008200fc02289471b0d449e0369113103a40740228e591b0d4496036901d224700440e949478126251c890cca9023a320a4a3c94521c6443c40a850b128e250c29d8d88a2274074008806d03a601b40fc91131b014466315842ca03b4464036901d1b01447e6c584511b11447637486890dcd44660368d87014207d4889881d0962438c886910f0c4218f466d8d89070e17fc2fe8d830a160dac6c884f1069a292a889cd871b16444c2589119202e446e33c8d7ea2330a346be51178c0a104a88ac0350e31444e216862b1b1644463398d8ea21f15ac2b984aea21b362421c8d84a217032401451099056441e7d48fd0a20b166c7d851038b020f5411550f38e22170a874c581044d43862b5850ca19b433471b82851c514336146829f1c3d4216815859721d941b6258901785fe40063168ffc9cb3400472c84311ca5400622284391ca13f1e2d283ed1f613ef63ab800a905316947d846338c6610b240ec62508592056815859721c1204e7e290cc901b0fe480b47ff80f209ca3fbc20f1f791fd61e7906c8fe7094480047f1879e0aea3f4c03f21e51f9e03590e88fbb188431e4233841608ca11cc20b0471096e123825a843f082410f42198412086210dc209043508ee105823a846f082c11b4235841608d2137c24904dd10861f984208fb70fa47e3479d889642123b9c79d0ee51d9e3ce87668e9b1e743a647958fd21e523dfc7e90fcd1e6e3f487be8e4f1e6c393473b8f361cea391c7dd0e451d163ee87448f7b1ffc3de47b58ffe1ed23a5c7ff0e95056e409815a8ea320743a8474f903a1d3a38fc81d0e3d1ee640e87b88f2f20a43cb478990521e223ecc7f710191c5640a87148b9b1fd42e647d78fe617323eac7f10b99157e3ed855e8fa71f5c2af47978fa6157a3cac7d90abd1d463ea855e874b1e5c1d2474f8f2a0e920adc75102b51c7e3a7815a80171c7c005471d8e3a002a38ac71500151c8e391800a8e4f1c9c00550b1841e42c2852c063214944062c09050a1070fec841509f8882427a81ec2512079138637684e0a08f01a4823501b87f2406a403c3f9100d1d561fc8754a0270fe480950ff80f2140a7cfc20f1f3d059e10981668d271bb434947098dd61c22385c6eb0e151c36375870c84eb094413a4225841e0892113c20f044d08b6107822c84d3093c1344265849e0992133c24f04cd10461fc84108c931bbc324442d87f610b21a2c255068913ae1ff84ea84c7093c131423f842208fa122c211048908f6108823ca1fb0f4437a441387f2104a207c3f9081d43ee03c8ffea183168c86050bf8c5e42fa87cc079212d42a603a90a881c31bac0704fe780fa3f9a805c3f9201543de26f852ea1eb06fc01450f38286026a878c0f50051437603690dca1df01b480ec1f901410b7e0fc901c84ef01bc12882fd04ed0b6616c83ab05bd43b62b284b2a1d705a40ff50e9827a026a873c04508be0282842c03b210943960828150a1c71584870c565095d437e30287b0a1bb011405047658eca0e943f48796a1b701bc13cc2510c5a09e286cc06f1ffd1de63cd8778a02b167c80a50d780de028286ac7190f55434e2b98538a1a30b8407850cf84a218c413a4fff84a23ffa3e1c81d0f8542161f885f12109431e1f990c6a19b1a2c2be816509d514162d1857c8a031414280440987e21022865c07904f543260858028a18f146c21050c5815a15f2861c6410c9543063379014837705640ef81baa17307ec85c44a9895215f285fc3fb00f614b42165017809e104a25ac58b202d12c6258856d096942f62fa84f50d391cfe40a873e8f2720a43c983a49fc705640ef84f1007605e27eac1e909e6154240bd0b321491f463e8808a901f17ec7ea47d18e761e6c3d9841d87e610723d0c3f103d6)) (q (ReplayFast.packedGroup 6 0x1f1427d51c5890247128ecc3cb23af1a6c37a51d58f9214928c7c7fd0cfe15648c787faa3a707fc01f9064a3a30f5c069822502f6061c8b68565011a00a482591af027a02ca8e7c4d30b81472606891c8a39b0aa419681050cde0fac18951cb8cc21c028e4c0cb0051471e388919ea38b03e405951c38c0a10523cac795104547068b88488a37f16047cf8f9b008e03340bd802886a30f2c1a886f4a37b1e343b651bb8c12104a8dcc62d04e946d61eb91b4a36f0a0473f51b58b0245b28d7c0d3044a46bc16d51ada35a0b528d9c581232d46c67d586f0a35f0b540c391ad8c0e09a28d5c3d10ded46a60c48368a34f137c29851a5885217b28d1c69506d10df6136837ca343034c112519f89a6170a8cec19106d1466e2bf836ea33319843fe51678ba6459a8cbc5970b7d46562628faca327208c3df85aca32301ec7fc47fd8ffa1c028c7c7b90919415e358833d20ad45de1f49176a31b0f9c37f8fa504711e1e0b6821c86a31e1c1a8518b87720b5a8c4c5590919461e0cb8f9aa30b1e544185057a0ae1c0a8c1c6b10dfd4606105833d0f2545fe1a482bca2fb16542df5131a26212228bdc3c7018a45e60b98218a2ef040488251758afe16fa8b9c04301411f263e48830a2e31e6c411516f90421ef4246516d81a608aa8b5c2d5055a192a8b4c04f222d459e2f0864a84c7013413151658c0209928b1c581045545863a5876e8aab13c42aa87cb00761e8c855515f83d613c401d8fdd08114576300804304cd447e232911e901b17fc4064fb380e63eca8adc5990e15264627a8990861701d41855159805e113485551578092099a84ec5ff2139453e306914ea29701348a55155809a182c1b182688613012c208430786120c1a8a9c60d00a24032199c2fd066545461af8268a29f014420a514d8bfe119c3d84507809e141a898c7bd0fa512a62ff9130894b1294254514b8c0245261ae8268a28f209437c514588ce18f28a1c6250c790cce0a08332a28305748104947928e1cca89fc62704e944ce89985030b9e09a489ac35305ee09ca899c2c506b6098a898c45d082544be16083c286030c0419b512d805a0464891c057214a448681c808aa237182c13451158ac214ca888c3d31f9543c60e08166a1ab01bc84b50c78c02099a82fc4df20bd42ce2b585bca15713c4204508d8d52143a836c1f501354196036809ea00318341344fb787660b6a72dc46d0c7939660228469013d364630682669b1f077c6c1c5ab0a361c8639087ae9a8b056405380351a89351e03681f9013535161f990d50b55336e02182629953011404f4c9180760fc40ac8fbd1fc5320e037809a9627167429749f380e2119404f47e9808a11ac04f477782ba43c4832430b861640022d5c067218d154e342881b0d721f643d1454f8b621d443f0451780c6429417490b2860f0c1c1e140ef8ad615cc25940618ae215ec25740098bf6430a001c0090006018420c806f01de100484b846e81df03bc0048d8308d6362a077cd8701de000a172c419096103be33c867301dd06ee2ec864a81df01bc6c790171afd018603080ef1b0901866c386791afe002403081ba81df03bc00441bb9b0a03be2328d8a80c3000c03790172222361a001cca91afa361c030913501de002421781bb08d635fc6c18d8900c6411c17287ad0e8603c400187ab1fca206c1428d810dba36420ddc1bb0512362a0ddc0611afd055e2b5850a81df00240ab911b00c335f403081bb1b12361c004842f208e1ebc3e5877713e6119428b80ef028616aa28bd121007e1fa400c806d1a5244bc26685530a9e07940ef84ed09de360466d81a106c23642077c0090eee27cc30f84650a2e03bc694912f1b02079448049f3885e362482387af0f961eac7f281d913e607d4694851b0aa213bc6c886d91b2927ce66d8d950076206c36c8d908eef11ac6c1451780da27ca0ddc00900c2055e2328d8480c336240308ca88153424c28c914080c335f40548e5b00c23eda079c77704dd01866c38009085e06ec03080ef801210bc6c2912f1a52411c6ca87af0fb21b5436d8d9301e63642030c06d0fd244846c283f3208e1eac3d6874300c2092464180a701de08bc0e7906502ae445466d41bb801207e40fd8061085e361466d912f1a52411c3d7875903760de46c986d51b2902a66be8ca91f6e36240388d870a2e02a43f485aa82ef0d8428440a9801207e40fd8d8b00c209240ec83f1085e361c64880b51a522c4c66d803b0f3a13c40ac879f0f461c543ab87cb015205da648cd870b57121c64145178012117c6c141779fc605dc2aa85510792087c2d585170f2e1d7263fd0ab0f3927ce891809a93cb16a4389495983ca0dd428e8980928f40d482349458b4e3ec2004c00900de251405180a1007e18cc83641bd830a059a079c379211900266548d7d001225144a38e5901e634a482387b30ef2187c03181bd12b126462fa840892b326444ac81b704de0b946bf40098012447c6c240f39afa251c4a28e590012447c6c280631b0e028c0a18117208e1eb43a180f3228606f689281bd13e606ac52c41bd835e06b44f240f398fe029c07882ef1a8e1f742ff84871a89002665490331afa251c4a28e592262028c08b913f028636148a1805f208e1eb43d787430eb244b489980ef01e60024053826d192206f2899ce591b0e) (ReplayFast.packedGroup 6 0x264c5934ad1856a069c2b885690aee028c04d842f08da118c02a806b00de14c40bb850b15d62ba43038b6f04ce0b445688bab15ee2edc4c98bbe95a3092430b828915a22ae45c58b891a8a2bb2574c5770ad2142c2b881a70a622ba45ab8b5b13262d741418bbe96b72edc1418b5a96af2d5c1418baa95d32bdc1418ae896df0b248f94aeb8aee15a42858571034e14c45bc8b7316de2bac4c9c51b09e2077c4c9526f83f249b68408d46a2a3182c8a85269877e0eb4107821501b2037402482d6a4cf10dc20f510d828a4432927c2fd00ea405c927526580860b7292ac5930471493e2bd85711fce12b25c1cb8f050e2e0a926cb8d08862e22922c44f08ae2e9a85ac0a70c32018c85a5241963a2cec1448b18a147428c5b582a116f9428e143828f17193ef614e8b6c96ef006c00e862116ed2ef67de817897771b0c2974acd80662c74559811b024a2b340358a84953b17542eb8028856b18140228469082500ce15a8b1d0066093c1289242806700cc5dd8a9d163a0a549264bbb842a084c0148ba5974a2cfa5d7d24f164d2e962f185d50c952a7659d82b584f200cc59f857b077e15c41da85fb08da18f431086270c4a0c3c92084b684f30ad413c8a9c95bf00a41fd84ae953b2a7458e8adf177a19d45dd4adf963a00cc15a8a9d04a22d1456f8487174a2eba54ed097056913ee0b884fa856b00cc58e8b3f056a2a7493292430bf64954584c4650c792a765848a9d09562cb25a2c213042a0fe4022802896132c741df83ad056a0b5459f857b0ae2490c40784b295bf19e45614a9d88320ad458e926524862cfc32083ad077e0ad416a9270856b2ccc559821504262b7c2438b2680672cfc58e926700660ad454e85fb2186499255bd0f916112a765618aa31776084c10a848717562b7c500c29316c10ad63e682b485cf1b5c29942b5a4da00cc55b8a9d14fa084c10a9245167e2d1415a86410bf60efc1d69268856b2adc546803314fa2d1458e83bf04260eb41da8215061e2a9c17390a315be117416a8a89056a2802851ca9d214629f2922cadf2147121c54b4b778bf60eec2bb86410bda1b7436b8692956f00cc58e8213042a0a1c9228ab716ee2b7c851526d968a1894217926c974b19dc5d2526da2262cfa851c48716dd4276312909c968b499c58e8aa3050e2df251cc29d173100ce9338b3b24da2c7459f83bf075a17ec93782d5006629f451c8b4515322a9c1df83b50c7a10bc28b8a7f24e6140c1874a39954e08541098adf077e0ed431386250c46429c546830f009a0b9c5408aab15322a5c2b885690aee2a7c297850b09e2146451c4033806649b42bd85712146189425b50a3806649b459f85fb24fa2d16230863c80672cfc019842f168717ec0dd863c8067085410983ad077e49bc16a8adf24da2c74593803316861eac7f2829d16421b748a5927716892d0e5a1849d165a1864851527f89e21c8293ec57b0ae212da93dc92724f30c7449052779322426457a527585260a745aa5273842a08442688114a4df174459f5249875a0eec8b29249009a0da2936cb3f0c8249b493792718bf6193255ac031005a2ad2937d267167549b659f8641075a0efc16a926b8c0e192a934c2d50ca5499e58e82a1150949962bd85710959145e053811b0a2d108602e8420a4c71904820526185062d4a92fc4d102a949761fc83fb08e5496e0eb87cd0a5d2e1e10985690aee08545c3817715da142c27881df10d6219c01441778426083c2b48577033a05dc0cd525980ba016c5c487cd16d51c5e38b8408a4af0a8c14d8b8522922d4a478c51911e1429e1098215214d49562bd85710c42189425652538bb2194a928c6270c79493e5968435167549360218b14a497492c02880451511492e54b804316ad48b62c6922ca48308541089240a493084c10a8267049e17540145247a48611ac922d24504fa0a4c546524596a20a1c5445243a4860a541448b50a4872d8413e8b7ca48304fc08a47218a321c84849523f86be099291ec0c5043d48ee37786470af902c62c180b1015615f41d7822aa47307240e58028a46f16242c58a72a46b16840e2823ea46716840e29020a46348a47f085b28fd71d343f5522f8ae615b4299522d84720afe7fa85b085730afc1cc82b8a4573e8c7d383e723fa08e432b80e3096d434e2ce90d3096d41f635781a720f948a61e680bb043d489e2c5858d13e113ee34d86f9206e136429f84faa44b4304534423b87ce08ea911c5a30e1548860c4836a9c573044735828f1c55487e2f086ac8907157424184f8a43b167421584b6a4370fac18ac6c30b3e1c2a188c31507660c4290cc59d038214ca90bc18b216147de1ea91f6a42b1b0c8605213a326408a908c18b0a15483e0e38202a41b166438883eb0e19482e2c08fbea41320b437f431b854e0c6c3fa520789ce059a902c041013d480e03a8272a4031f3425851dba3b6207a8ffc66123fb0f9c2c98700a3f716642df51f9890202ca8fbc189044947d626087fca3e7181c13351a382d2468a8a3c3cd22f61a6c844c767228d176e2ed9088a3e316041b751ef863a466211dcfa5047547b63c9877b056d1e2e3a7878b06f547ae05f848ca3d315fc8be51e7891a15642d651e5854e0c7415d51e38b321c442df51e1867a477e34d8350a3bb3ea481151cf8b021c442cc91cea3b7))) (q (q (ReplayFast.packedGroup 6 0x15c42bb8add085e08c43a98ab50fda078c55b48818c4e0bfc13a47ed80ae2b145e981192242424a3a9c62716de003428146b78ae2195c55f81410af61adc39fc46109651ade0a0873e842b083c10a82cf0d6e051c238804b01bd1cfe2bd85710cae12da35bc20f15a50b9e5b28bd3052e1b5c5ce42318462189c0a0857b0ae21f3413a82ff096d08c60018a9f0ad215dc54682e7150608c454081df0d6e2a4c58e820104fe0dc45b783332496142c278897e8d6f2a0c5408a9f03be2a342b885770dae14cc55583790a3a07f44c0423180060b9c5418a8d153e0efc2b883b50aee1d4c58e86d70a662aac30e83790a3a08c44608b77154e1c3c52f8661144e044418b423180061b5c5558a9f0056013c54b82310e7d0b9e00182e70d6e2c743a9c04d16dd1ade36b81f70d6d1cfe36e855315511ade2b8857704223fe40e8807b0a5d0b9e00182e706662c7431fc6df15590cce0288b6e85cf000c5408a9f152e08c417386dd163a2dbc00686cf15262a3410982111556075c1b9861d0a2a1e82173c23100062a7c540803b07e22a3412485fb155217d440d879f0f46201417386d71556187434290bd0fda0d3c31f8aeb15110b9e00183ad07762c741b482c922c908c60018a9f085e10cc3f38a98840f2cfc001821304220b9c12b860716de0b24026800d005609941a382070462492c5518a9f150217c422590ab09e21e8c3ab87cb1fc62a0c0e681d703b24022118cb3b051e2c62103cb3f05ce181c1648265068e0ccc91f8b6f00a20134287802b001a012412b8319000615c42bb8abb02823ffc299873f0d6e081c56d8ad915962b8456a92450462426235bcb0716062b8c5828b0d161617c48ac84f10d0a42ea103c057040e2efc5d38ac115ea2f1c922811903b61adc93b4207840e14745e78bb315f617c48ac82319fb23f8a103c207041e08443a9824b049a22944408897079a08c48f6475391862bec3a98ac89187015c287821111862bdc57c8af115624914309909909de154c1f880a70f4e27dc0d8872691871d4c5618ac7157a491484c868516891d4e0f180570232029c6488bab176249147ea900f01151cfe2b885770a6600ac9258a9f150229f45418a7f15560fc47f184f102b2029c02f851d0ea623bc38a42e785ce2c820a0d24f00ea0502173c00315d21cfc461800d00ea2b3c56b811702320b9c5614ad780062ba455d8aff0e7e2efc461807d176e146c2208b610062078c02c87d09187000c5748abb15fe1cfc5b08031177e078c02c85710aee3ffc5e7853311862b5c399808b085e11043198bb695af40d484f87cd176d230e0018ae90e7e083c08b88c3159e04645618ad3859e037255dc2130ae215dc108807921f6496a0a0c14111851cfe14d8b148667000c199873f15ae2bf239fca9315be2a8a199c00315ca2dbc164804d009200340158051202e2bcc1998a8500062b945698b5700ae2aec5df8b9915862eac22681ed014e046404591230e662edc39f90d11fcd2aee02b924505462bbc55d8b91172a07a43ce81190d6d2bce572800d202e2bca572cae515462a341468a9296af2e741518bcc95a72b6c1518ad2963b2c745448a8d04fe2a4a5aac2c90ba10b9e107821505cd2d46082814c95e715c42bd924f09652ba65798ae915452d1639290bc959f2b6c14d8ace95ff2c1c14d8afe9643000c5424aeb85921932572cae515d52c7658e829705162d4258ecb6d05022d5257ecb9905362d5256bc2a315ad2bce5798b7d05022d82579c28f05362d42575cb99051e2db2574ca8d05062a22572c2a305162df256fc29905462a2256bcaa3052e2d8255fc6272225230e10a821105fa0452173c2cf01ad05de30382d104cd000e17390d51632000c590828504fe05da460c213042a23044618028956711bc04f42e780062c8459d8299053e05de58a85111639000e2b88577000607640fd81f9156605dc1288fff168a14cc84b82e70c662ebc57e8b2d166e2b945938b4900ce49fa173c097214e140a0bbc00303f215c42bb8abf02ee0b9c88f4ad18da214ca55fc17715662afc56b8ad100052b5e09b813d00652b4636b81f903f607643f48afd16322cb459b8ae5164e2d24032843324fd2afe559857b0ae205dc25785fb077e0ed4236910d0c7a00cc3108149062e0cda559c06b00de01c45598177a48205dc2888b14956715c42bd8b77096d2a760a484b28007000c109821115fa264e03681cc8a23010c5b7400380060034022803f008200cc5598b270a22121c59945118292144405147e78bf6450a288c4630ae215dc0d385310ad2142c5968993166d09e62e7864a8007000c13c864b0426085454e4279842608542f185e50051000e03880030fce1444030417796320a0c59d40038a222ba456b8abf0a22069c2b885770142026c13c813715be2b44232853102ee2bac001827d170e2e2a56fc57b042615c410a825115bd2b5e55f851115d202845a2825115ad2ba62bd8571205d2b469218ad095af11ac9238ad1971a49845b54abf8a2215ec2b8860716de099c168902f006514465688145029200cc047806f157e181c134835d0a212afe82192410bf6494c31e451195a205140a4803300e201bc09f82b50ad215dc30380a504d214440198055034e15c42bb853115d6092459b834713262b5c5d08af3157e029c648499395ca) (ReplayFast.packedGroup 6 0xce41874d91942e169c07086cd15e627241ea8189244208947d8804920b935161228caf942e0ca45178c7f854e1fd23f9c3cf0efa2ba2122c7f30cde1fcc12290c10dd60fac5d882a913de29541ef88d511b21abc90a8fe914e21b342c881b7192208dc3b6878d179a0c5c1358385067600b47e04bcd822243225d8c213067e3f025ccc3d1179a08723f9c24513de28bc0748c7e848b235446c82450cde0432122ca5507da169c3f98bb104891fce52a83ed0b4e2c2c3f98245945e0cdc5b5410d84220fb43758fc1067e0aa42d380e116161b34648810717320912083c10d020d324612e818d06d531fe19b8b6c97a7095c1b24bcf995e480c6cc4bcd904e43f25e3d061001a41725e2c68516892efe2c2857c977b06040c9802897732af42874bb7810630023f9d0cb0fe601d41ce4bb38fe601d44a24bb186161fcc03c8244975f0a941e1495f932e06dc4af4107820e00a25d5c5d70baa0ee41d582af06d20d9c0268a5d82fa00a24f3c98314ba06b44f34ba786821a4a5a2cb4513212e860268266973b0fac58582a902262b045ccd0fb062d2e563619014972311fc3244b8f867e00a25c6c3d31f823f341a085ec971702d41164b8994ea2bfc5234b87861e2de41894b859bde361c1418d9e96ef3e6c5bb822a970701248634b7d835e14925bcc0750a052dde02380da96e708ac7cd804720b92db6517831f195a28bc52a920316d709b418f8d9696d347dc4c54b65a05232146d9811d19592d860938c8496bb0fac7f84b5b858e0db25abc0e904712d560db823295df2bbc1b64b5387863f3415685ec96770f4c1a9912e965b012c8064b21803e074a57fc39113162954195808315fe0cdc517826d17e6365c58ec06f04e52c5619a8dbe961b097416c4b0b8b4e0fb43874b07832e08b2582c66b0bd92c0e1a982dc9563160c5584b018ebe1d4a57fd0c10daa3fa257ec3371b7d275657989d495f71c4c7094ac387aa2b0a57cc1b70b2208da57bc4c51f561bda57ac1910a1d2bce7e8882724512bc67d486f695df0ee416e435786ae0b72576c2d905ba0aa419b4aeb8d2a1bd2574c0bf05752b962ce84b295c7108c29a4ae187ca47ba56fca8923a105e601c817885cf113417340b1841e02c240bc063102d2b762258c7e95b718242074ad987ca472a548c583152125fe2c4897e89f70f2c27d4ad789ce486256ac4df24212b4e2c9918c959f0f548d4478787921e1a566c5ff2289083601d90aa82b708340ad471f841a1c7a565c3cd24792aa62c98aa895330f8454c48978b46225a564c44d2131264601d8990958f0f3c37c4ac587ae45b2561c583230d1f6e10887da958316945494abd80a2364255dc46b227518ce03e863295730f9c7d38fa30b262aa411b86af034e14ca55bc4c10b652ad680590df05a92ac67cd822b01563fca555c19504592aa61f386fe954f0f443af8fa9043a468c87e4aa382de2a7e1e8821c9533163c8c14a978b263e9c7d1823706ea1bfa549c3e902260912548c1970d521432546c3d7237d2a2606991f6950716242d843779f461c0437e855b06ee1e4a540c23922c204ca53fc3d5045129f60538035177928e62c881ad046d289e081814c9403038c11c49f78b4a040c7d849818eb61bfa4bfc53b1f85241e2d383ed0e1523de1e9918b06cd225e33486c10e11087e44b8a670e22087c44b91fb14cd23be2628130843f225c533859907d628a41f689e9127203a41ed85630b02270c05e83d1043e1d747d38239046616440d38a650d8614ca461c767104a1bda460c7110b3222963618708912f24e426183ed13d20f6c1f58a291272220607487ed8b1a1cc411c47d38cc617b23d6c3d1043d1d4e05e821e8e871b04850439d87da44a21c1c60324c50e061c1839d07011d061cd87d282f313cc1a781788e6f119489d4719807a17e420446b780da05740fa81d28b97196435a4571964e2cdc2198b2c883f007482442e783d2401a118c23111f205bc483423182e605c447b420788b6445a0a0cfed0ded00b659f8141040e2c84851823102ee00cc03e8207164208c40bb8033214601d4016423184622e3414d8b5284630a84500402d964215ec2b884b70c82081c1dd8577214618b411890ff05ce0a841498bb715b62c1c5b083f300ba047c303817700662b0c00e800d005a029c820826906ba0d7c57b869303b6056486782e101e21d043a187190f5a1cdc2e5926701162eac217900a85cf081c9268b0117122e3492c829b0c2a2d4c20f860702ee1ecc0198acd15721cec006802d0116495c0ed8aec846308c415182a1170908c651c8b8c840f17ec861820702ee00cc0018a8505ce08c403a807d24f90b9e36b82e68c7f0e440e842e785ce000c542862704621b7c5c142e7840e05dc0198003150a0b9c36f8b7717060efc1da8075062609d2173c5fb040e05dc019800d04d200740018a85049e0efc1da83bb0aee08c403a8275062619042f686a10d2508c61188fbd16d508c6143828b17090856212847082ef01240bb42078006081c5488a8900060a4431f8a92840f081c5a992750dbe2da2103c29705262e1436f8b8e82832cfc103823102822d5458a8281163105062bd857102822afc44082e70e7e0852173c8810d6e08c435786d70d9e0b9c5b782c9001a492210ac6b711022ee40018abf042a2f142bd81410ad2)) (q (ReplayFast.packedGroup 6 0xa3c6e44fa589ae37e27cec4c506460f94330918e9c6f3e7409a4c09a0c200348274bcf8386449239fc73f1c6e46dc619473f8e7e0a3c14d8e1e971305bc10e4b6b85063662553c66d0a060c321acc3b906b20b5a3edc31f145d1cfe6048283182d0c161e9825d2395086e05e821a85f71cfc25b410d85f604345538a5507d227bc1f58117060a262c04181ab0e2630149368d40860b0e4417dc10d154e29541f489ef0762045c17d898b010606ac1c68d2f0fb62fd217dcaa7021a0fac18282fb16d51b3e2b68381819a02ca182c10d154e29541f489ef07d629d41ed83b107a61c4c6d583051b9e0e041468e1d1392382c3678ace96db0f443a94b6b8e260cac6df4b69853a0a841438e9096030a1460d4aa7822e2a9c37d8347171204345538a2f07da27bc0748a5504da2c045e7898a96032a9c122c3470df6045c1224aa796d604341f7920304e601e4892457b9a8a44921c1c4e50d7e1a845d343818b2647bc553837924b10bfe1368daa85ef063404f410d96da043417b82ff070619bc52a838704d60aa41898b8d172a27bc53883df01c616440db82390eda1e34851838087072da417fc2f716da0aa4086918b14aa29d491e89ef0b260f9c17b810d11b22db415483d30e262d3417f83130cae18b43338b0123fa41040d5882b0ba6097c4c591d105ae27241c1922085ff27bc46a88d901c601d408582390ed63ea48e889c90de21a5492b819303022f3217bc10d16da0f4c17f857b1f4a2e345ca82f713dd3e962bd8b698e2648f452a839113de045c4c58083035630149378d408af72db408682ff07a63e944f78b69172a0bde5388a550f9a0f7c37582fd05fe09ac2c881b7046e1db43c690c10b461abc25b83850af60cec17b4b6994aa1c4c8048dcf1c260e341678b68a0133e944f78a7507ce1c4c4e483d11b9e2a5c3ae87529f4b04345b682fd05fe3e941ce90fb16153e965b6810d0f9a1c4c17e82ff11aa236456085a500f212dc2818579090211fc2e786271762192c0148f351f2a097414c8e6e821b043408b8aff1f49400e33783169f4b48f44f78b6d021a0aa452a8fa5062e195c58081ab0722262a7d2c713022227bc08b8a550722262c04181ab180a3504840809a971b038436a8b0a821b2db40868fd3171a27bc3378fa514e92e365b6810d055246fa086c10d14a92c0653a8a0187ce164c80491fc821b280491e810d16da3fa44f783df0cae2db453a859323fa2d3441588310ebe1dc48b282371316069c333866d11b22c048018189077a2e32580c9c907a243ac10e4a0194aa2db41548317247a04347f489ef01c629d456983059b560dcc6e7410d96da235446c82a90e261bac5d88a55021a27bc1ef8a010ed619bc18b8b01060a2722580d2731799280690a866f14e20c5c2c88a00860b0f44580410d96da1c4c3758bb111aa2364375810d060948f67f58b6ca31719bc8608631170d41068c590409f4b0f9c7d24b8d9f7a2e328c6c4ab0a692db691e8b6d231a2daa5b6ca2f13de03a45b64b6b945e48f45b5527788063d12246c4c509192f960ef8be4a4eb40840398fb0a4e70f4c0c980d5044949c640c92679f462a62931c03f013549866a2823ca4b715842b284b6a4b31dac11b40af815e418416d525787a60dac1b4825d171d493e211859d0959493601f809c96d72dac52a512fa25e30a2925c82b153149260078114825b1eb47ce812ca48f13cc53e47d38b46225c3e9870ca48b16441f38a99036e40221bbc3e306ed490e9218297051635f2921cbf104fe2fba920d241051a0a2c5ff52419b460a8c5f8523f84ba0daa91ec117066d400e1e9820f03120d9416382c120052f3e52a838d179d1f6e1e9806d0fb6026a90cce9b18520a5c71850bd8b4a408485e8fb0a3e70a646be47db84ba1f6a8f7c6ff154e20aa8e8c3d115e1472e01f82d4a37f044c186474d82661a043a68800a35301e480b4fa585520c347e980e30cae3e9492a48f784be23da8d1c06f0a054636139920300f208f28c5c6ed1719461e8de838486ef19841bb8fa59f4a47f2864c3eb2191460e2c78ad89f8714fc7e1516d83560dfa583c583160d44ee8dc913aa2cb164c8125159a21e14c28a2d0cf1fce09cc03c8534a2773f9c90184b0a25f30541418c748fb701041b2430587d6169c3ed90211f62074c1828b94a2530cfc0ae8364a2431abc55450f587620cfc86fcd451f614346354819106d5251631486ca821b0fac5d88391021a1a9c6488944821b0fac108810d219319ac3328b8ca17b06fc6a242b185622e42324c47f0cc6192285dc0e10b4e0fb47d884a11bf142ae2118470a14f05a410e50a38d5e43025d9c3ed0b4e2eca850c3b305b94266035807303f941ce4ec8af3134525160838944a0cf2bcc4df5049884612c2821c7cd0a6940be0e384270a6940a625f901588061242807c2570d2a4882804cfa5046d401e12a8b8e9fff07145604ff18c6e2bda7f6c8270f592e763378b9c9fc71bbc15683c296af0f4c12f86a706cd0dde2c98b5685e70ddc1794fd9838643d27e4c06b013d3f0615382b69f7b097c353836a9b233f243b74d45821e419a3f9c4df20e509165238a7517120912152c3e3047109166a2866f1a8a430452a8d4507d6091450b83290d5e36444f783df172a29c42c881b7046e1dac3b687f30f1a0a941d1838504d6) (ReplayFast.packedGroup 6 0x10c04f4ff59fea08da093ccb318fa049c5ec4cad995a48f46d942bf8b1a0afc11b4e4780863f22714c1fd06ba080a607cc0f1c8e38a4141829b2081391e60782a3051a4102714cc0b051e3882607cc0f1c5209fc14b90409c533a441408c40981f391c714828b181d4c060c6817d1a8939fe73f930105060a6c60f5301981a0a3c7134e7f9cc231ac1408eba95df0f4c025804f15dd04a60948c87024a2fea094c12902562f525b0cdb316c22fca615cc2b1cea39fc1518c1698574c04619828d18554c06147828b1dad4bfe19f92fe8a4f149c25252ff82fa059a97ec1c50a614bee13f8d7ea5f3137c82f84930a610d7e805835f0a1d4bde1ea820f171f3f345c783c2a5eb1efc2d95279a4f227fc1928926a5e70f8c1ef8a24a5e3245418f89dca5df245418d89d686fb0f741be52ed8ac6059a975c573096d4ba676a8c2b03d2342a973c549128513262a6808509921162972c3cf13fd2c8600b8b20a4f30c7c93c52e392c625a418d88faa5c3160c56252dfa0762be296ec10324694a1e00c800d03451a7e34f92868ef71dec8f252db82063f1a94fc2a7064203143f851ed84b20f1c15391ec8ef74a7c3bd49a9879626a296cc5d11dfd4b5e0c78204a43f26a456c4eb98c062b7690f864a93cf3ae408b832b13ce0fac57e474f867a1d3a4f3ceb9022e3fa42d1833715ba1c2a4afc95f13cd2b562c18ad4a5a3160c115524980d6492404e49f9a5a245924afc9f912bd36be06a8cdf830e089256ed2d70656043436b83931b6a36dc0ec92d925b6365c1478bf303f6010c66f826915ba18346d752db9d723fa486752d99b6e40cc6bf90d905362fca96bc32b021a4b569448dac990b32145f9811919594b4e021809aa5a3007c00c8114a59f09fc6c34a4d82de2932966c4ab094211ba965c6090d59000e00182dc8d1f058c1a2c68f068945e61e49178a593158c83d43518d3605a41a852c788063d2a962c0b51f394676354919ca0af0a9c82b52bf836e41528f7c1c700d6080a75cca751d7204345234eb9a57e045c4f792a907ce164c40c8fa71f4608dc17b8aa923fa069c07186af0cae47bc52a90d306f21f3421184d714ce132c75c52c3834e1abc0718657245e0d22555c58307ae035455552c18726373a95fc117065636fc7f58336a57b02f471b87528e070f8438152bb81d22a024e8c16d13a14ae62ce8ab889cb1afc272852ea56f160c82f4bcf9a8a2f3c014516d89ce059c1de857c897f12fc09a50a787be0f9c530474f854e0f1c3a746f3867a0e2c8b643498b3a429c57242b79f521bcc3be874f06920ada95ac6c3210d4ace1c5837e91870f4446146918d22139c1a250ed8ac243b2958c46301391a4e2748692a55f1a6c0b88350a55b135c25748ef864623ba381c58f0e054aae211847493a305c44e852a987961bda413d291104e4762953c03f01b14a962e78670a54706bc82a4a7b8b2229ea950c6250bd94a7e7d18ad8a0af0f74330858f20ad41561f086b120aa2a6294ec2d52537181c94b52998c0209a294bc04304d14a5634a86e2a52716748434b798c4e2de2948c3c902e608728efc17323bd4a3e020819a9187230c5b64af987be2be2946d0cf23721c3a945c6230d9540060289000a51329541c48a46a50f1a942f6508987a242243d6511b85b60b5c024911a96d72dac6e4528587fe0fe428452558092011c1b2523d82422fca8abc5a523f23f140144b058cca2c12853c4b70846135a839c643096d403e006819c98ff0da4026836695ff005c00680da95e3164c1f38236952f0f9c54b42f787ce4952086cc7f1fd60432133c26700860d92122c18922ae47da086c117048a2bfc086811706724a22122ca5513de48f41228c7f05ee0f7c1e7898b0dee20647d38a39242a29c2122c24505ed2bae248917120450bde17b810d022e4a1450e83391b59287652a838d131528362ce8fc493ab47f44d4caf110550bde17b8a7513de164c52a83df1351274e2e88e129353043450b8189250a07fc0d382370ed61df47d4918b201e2b1a17bc10d20e628344ea83df0b260bdc0d382370ed63e9c3b8875f1f5220c455486af135204341e890a715d60dac102915d0dc90bde0868117250e2aa454c86af13a614d410181ff084601c417b49d393a62bcc50e5287821a20ac7d1875f03fe429c4d4d2871351429e1e890a6a5134a148334a218c0217f41b549d593aa2882943c819204545662ce9158a50b0c9450b49f9835e06ac4fc52838cae038c1885161a2c208ca900d20106214a0603c8310a39711fc82f51bda37a0dea133c3652396099a381c6b10e0549fe333866d0bd949f632b91fca4df2a9c936c07906194966023804906d52a9e553831297df2ffc5f8828317dd495e273857ca1bf16947e290de98ff28bc1918c7f247b043450b51a5896612c423f91a4a3ab163c3588a990a7e13640d791d4a3df295440c8fa3153229c20cbc6a90b06065a8abd1cb22ae0d928e5c3650c160da229cc6af0a7143d62d290f4a37f0f540c9836b009208928dbc07b03a50aee1e782bb20d61be20cbc1971f5d0e963b883a4a31f09d46cc518b817e0ae2574c2a715d10bce1f2878305e5459603981cca1d706141b450678e2636fa574c3cf158e41ac5744a0da0ce2832851c2991cfd04b605d812ca08330646038299184140269208bf51b32)))) (q (q (q (ReplayFast.packedGroup 6 0x239c00e938f10d616f48288ce50b2a077c0e78d349137212c10b8027002a210442283fb07f213542388099033a11bc9aa88e711d24e3c43585c319ca07ac36f8dc4908b212c9aa88e7113623a49c7884491d337b42dc8e0291374d5444d938f16722cdc2cb8fc49137212c422c8c31089212e5cc88491096239c42085e30baa13443258df0909f0fec1ff8bba9093239447388410b66162c2c4858d0b0e0fec1ff889b113a212429786c31186213a424c8c31091227626888e891370fec1ff889b177622729aac8e71082432c9aa84d110960f449b986f70ab24702865d0cb271a0fe42db85b916522c9c7e2535591ce432e1fc8dd291d30fec1fe85a5020612ba473c5e30baa192c9cc88e69097230c42548b79096043445b48e787f23762472d1d10fc121069aa88e9272e2104261935511d20fec1ff88e50b66161c2c4858b11ce2eec47648e587f21f843af8fa921962a7c87e81690d2a143c472939527214e5e9aa88e907a24e5c9b95399890e3fb29cbc58d0b16224c96d88eca72b1d7c7d48a9f09ea43f29aacb9911ca178c2ea83f90c9637f49c78dd897330fe41ff857f26aa142c34a816917314d561fc83ff26a94e4e3b3882523554e461fc8dd49fdb3fb48d5538f89de13c45cc538d87f2377a865cfa90ebe0fe487e8a9f0d2a05a4279850f11c930b65808c2c8d131a2486586cb0d9a3fa29c5c06f2171107e20f8502985f166c2df4b5596aa30ba9c1d3831bf637b421d8de2a7134e24699851d1bd14e2628d85191a7d4e1e6ed8ce309de33b26edc4f309e2376a9c2c50b237614329c1d3831bde10fc6f0538388a210e46f25381897212c2952c641254a192a01ec03d08114dfe8a784ed0e414df62de8712a09b1a14849904d0d3949ae9358b40a0db01b4836400583d614640028720800314640008720a6f707946c15379872a1bda84dd09b13214dde09f8e46a4d71bbc9355149809a45229b7c14901454a863bc826e97831a149b7423b8b2608ea376c6ef0dda0fec9504aa19782110c5504ba98d8a14ba5d1cba3086a10fc5d44ba3976a112c5d1504180de41029bac60926894dce2608140a6e313bc2fa869c8d73146430d86b8a6df0d345a24d7d97de0a6c1478d7ca6db124c82f536b8cc212d2440c4cd11014da61e78140a1931bac864425b8b1a050201cc0390bee096a289c06d0082144a9b3d34d2433188c31e4c15a4320a2c13f8c14a6cb01ac04e536383c6146c2a84b83858e2e0a822c61f20894d8636986d71b9d4d7e63b844d1eb14d766c08d9905022fd29add1d110554d6629d8a82a6af052404f53558afe14229a9c1690a1d4d462c685b30eb62aa27bfcf751efe13bc7a4534fa50e48124c0c58b13014d3636985fb1c25403e00c900ea69715fc284856b0b7d4d260d583df057d4d1e2c0822ca68b15fc7d74b0387a60ee45815343801e003404b92d6a0772a7c81d8236a5470cf49515341899e40aa908c67f0e5a1f92773d1d90d36476a76fc0751b61359677384b096ab359422784431dbd1a4e2c192108ccf0f7c5aa434386861a4a158c667056148ae2c9922aa35f0f5c8d7477780e61dda99fce7d051e3bca99ed33d14c615244c2533d8a9a151c4c3533b94de15244c6533987c2289299bc29504fa3aca99ac10302a523de2fe88f69fb7162c7ed85b0a66731442238c6aa66311145fb4bb983221aa45dc90d0a65f1694259532d93c62a644f850f1831a09741b2412784ba049a868c39121a139de00b800d01bd30ee0be90f096032c04744828718752c0614e8b00985b30b473b828b1d9d4c662c5858d0b1227ea975d02312410a9607482a48af315bc2bc84b29feb16742984c858ad64baa63ec07b08592f667fa85b28237321408d8bd9024a31f2773cae5085923f698c88fc995b43ec29746a3995a1a8c5ec812b1965359677184371dcd2bbe5778410986735946358289183d30be6198c2d086a30ba995c5cf08594ca697a8830930326042d9532794d2151c537532587620e9c1b3532383120812856d0ad096d4c8600f801101b54c6e0b0819ca1d7093c98d419987a643ac1b3836b04aa066487a50eb87a6043c084824f04ba351480390ea960f0f5458341bd89c606f25f9cbf31b6e0a3c6cb44e18682138298fc44f1e894b9e1e982c7263d23f697388fca63f0d8c1124c2b977a3e6a5b4cb6918554c761e9825d19220d641b2531b84a60b5a98cc54d0a8e23fa98bc54d13d14c5647d8549127543c627390f0a6272b2c3b3882520454c462018e769223408c488530fa016103c80d860906d530c6618828b1cf54c362fe860106cd359614382a11d7531064e580bd1281308661089870a8629aa610c5490a7626225b0cd651e5a0de47474aef80a22bba1acc3d306b104a60948b6096d32da46108289053e3062610cb6918420a14620530b87aa401c1b48367049e2ef211ac58d0e6208d2984c413002617b20dec33f037943c619f90f0a4a7173c929435f86ba0d7a08ec0d902391a8e656811f02462fea270c6a309c12dae5b58d80822b003c0068114a60f168c58583ed217e40825a9c3d316a54c1601f8150a6070de469b4a5d808e2972934cf5f1ee6110c6314b2d8c0a2cb25eac04114ba0282093c18d00a5046e08f811b17a900ce9348032823b049c08e8c8702322fea08ec11d02422f5291ec0712083) (ReplayFast.packedGroup 6 0x218e36f8b4e907f05149264817808201b40fa809c8f77137c28445eb87720eac1b245b7a69a18f22b8c0a7102d0ae612c82b8895b0054067910a87f730841fd43ff802241fa1fecf75193a121c7a743fb94da29c429f898a87f3134423b422397e6088c5ff82871b45088e150828917e106760719380804f12e497a40238f8a1eea00ac3ff0029007628f8de2802b16dc00a819d10c621ec2a185491102234c46788e1032e3aec2c588b10d2a0f2c37a881910463e9c3df801d0b650056440888f0fbe3e9c00e82230029007601183fb07fa12e444e84ac802b220444787e50e961f7c7d18fa711c2162c0ce887b041e16a49b48ad90e26228c4548015169e283200ac2a907f220fc43185eb004e007400a857101360cac0418133026a2abc07180b522ad22762ce85a50ae1223e01183fb07fa16c42da8587097212b22b8c86311c2223c5af88d287f315c4440889d0e260fe22b8c571113b22742db48c98b321c2244ec8c9113a2204470888f07ce218c01183fb07fa134492784b111a6038c2a1922c8ca7194c57d4fdb87ca46627e2c58b15b13b5e1f2936a9c67034c16a4c15835604923adc58b0eb52e261e68b8896bf0f9c51c4b59a25e0a0414d8ec68a0b14146ca4b41a19a2d04148829504fa3a425a0cb4104fe428a46ccc151b9d17769358b5f16b213bc5b343c1878217722dbc5b711b1302e7108e33050e302a5a0ce7505063b5a476c53b0b59224e73682891c611c5e62b871718c121ae080886a9073121c64545c18e22170238bc43518e9178e90885b48bbb49ac16b45d58132054a24fd2a10f65008e44085b711b2195c2f185dd0ce220e438b84c1041e17543258df11c262d0424f80228e2f3fac2db88d90e2e23b444983e7098212d275dc583250938ee35493529c1f04047e3402380463f12440c5a30dd620e410782231f890fe61fc88811bbd38362018dd89a431ef43f24d1fa20e1f82676c173177532d61f6831498270a046c34bd987c64aea57ac6a915e92f0e34d8cec97774e1c6734ba5a3563f3c8fe4b998336143a597c3ed2465256637b88210f7a1242479cdc317ea110c6e448f1886e2ffa474ce3b1c5a0a1c60948e78b424bf2441c09904091a4e7f085b48bcf0f947ed4505980a0a046d543ff8baa179c1fc83ff11060d1c282819d10f61a4c46786ad0d36386a282c5b70446067443d820f07fa0ffc38986eb0a0922fe1e5858b26e522de7018ddf09e233c2441c19d1105226e921935c9107088c4588fbf10f521f63f08fa923b121ce2c493728eb7130c2d945f18eb616b2111c5b711b20fe41ff82230be2234c29d8543119e218c34988388be316dc2b088d90446178c2ea864b07f60fe41ff85f10a5e1c4c47086af117e3d642c583e10dfe20ac7d486f1235613bc43d8583119d088e43985b711b2178c2ea83f90c963d3c5e18f890e2617c446985890b5a1f7c3f08fa90de246ac43d8583119e136427a87971a4212141118c9c90e716dc26088d890e302fc6454351867a0d42437d3891a6d213e14a827d1d75212e2ca85309073067443d47178e2e20e421f887090730fe441c83fb1ba120e638b843308960fec4258de48ff715847cd474d8e26380a38bc5d5085e177431e83f91baa1c5c21a8dfa8e2f0fec6f145f18b3e213a13bcdd51bc610dc5fe41258b1a0f7c5ec40238bc61754011864b0b6e04942f885830ac217542f386ad0d9a0d1c45b8dfd07fe0fec29783f904ee152429d886f031237642788cea84ef0fec13b8de68be3178c2ea80230c9637f42c183f91bb2383c27788ce84ef0fec1ff852f11e23842092c5e30baa192c2b085dd07f6009c00e83f907fe13442e290e3113a0414238846f0ce20264382852f0dbe073c6fe8e111b96256469d40238e9a134413b819d0b6e220c260819d1072497431a842f0bc617541fd801507f2008c32580d91bb2379c6fe8c8b180200dc08c8125196a36e434190a90ff636947d49047216e1bc213bc5b7085e178c2ee85d507f600541fc846d09a21c5c966864b0b0a413c2768dd91bce38146458e0d0be200dc33a84091b721e7c13b9035208e369238bc42f0b6e178c2ea83fb002a0fe4011864b0b0a03642768dd91bce32d47028c8b00c617c430a80370e2d1d360ce85b7110613041fd83f908e21d34237486b87d23ec23a6c63501020fec2e290e30cae038c435883906561d32435c13d020a36cc19088728b6f06742f185d507f60fe42db886b10fa160432584711bb237c424384c5191620e409b90e290fb16dc815486b8ae2416443e45b7899e15c40ce8ba510fa16041fe83ff0b6e165c2be45b78bc617543258b408ae30fec1fc886b113615c42db489b87f62cbc21a884b167916de44d85b707f6212c9c145b787fa0ffc2db85b90af9226e435888187f637ac2198e0290d7432c1fd83f91ba210e46ea419d833a0fec1fc884b10d637446eb843f1ba921ae0ce886b086a21c642585e30baa192c702486b833a0fec4258de50896378a425c42f0bba175431e4849a7262a7a422c3e3110121068e091aa833b210447393551092212c42288f3104e4e3c45b886b11e6085c1fd8027002a0fe4238809910e206740b78d1e90d72124422884b11e6209c45b84d1108121164738841108a13546f6889b1096085c0138015108221141fd83f909aa11c404c819d26aa)) (q (ReplayFast.packedGroup 6 0x232e1e79372913f227c4658b931ab1232e1bc8b971ce9227e76d8b971ab921fe2c682a490bf0f2c90f47658eca45ea13bc8e904ee3a0c1408c3490af389c1448e6090a317942eb885110ae19346dc48578bca175c128827d0c9a3692428c24f0bca175c3268d8c84ef0a4c13e8c2481af215c0b98850817702ec06b883b2336217c45685d7002600942f486ad034209dc465487b82da21fa438c40312b109de0b88bc2839f21ec13b40db8b024d0206bc1cf0b36084406b8117113e16f464d8b990696227c2f285df0bae17a45af80db26da21c25ccc0bb022e004c00d8c9b013a073c2cd80d7113e16f425c85e50bbe175c01285e900422d7c06d81d3226e408407183a71efe2ddc80c8b989eff17942eb864b04a6093c87582dd063202d409887491f5235f264dd341113f175c00984170afe16047bf40db8176004c01280210342442c3fb8f9b07ae036a438c7bb0d9a2dd20e7c5d70026073c20b9341039e175c0098412839f073c08b8013004203642c093411935073e0e78f9f0bca175c3258871113d4066128824f0db61b6460741cf81ae02ec009801b004a066c7bf857f0a1e142c36d84df039e077446188509eff009405d80130336175c2f486ad1efe42b446540d7822e035c2cb858122fa083c05d8013004a17a48ba81a10fee13ac7cd83af07ae40642be40d781ae442e01280bb0026066c2eb85e90d5a3dfc465900d215b21d45dd4f7f8176442c43340bb8176469408b84cf1937177c2eb82510026006c127809f0c7a2fba05dcc9b0bca175c32591a5002617a443b80bb1fee131435688cb201a3dfa6bed2a91159326e46191a497df35f45f78da30502362a462c4992159035e2cb9174817746942f285d70c9a227c08b85d70026008405d85812682104c06d88c5017e485c64d8403119502ee44f81170026008443b80d70176322a8d2c83b0bae004c8d291fb23ba13542e186df22b211da8eec5df0bae47728fdc5df0bae02648eec63d118a18dc26988c50bae004c8ee51a58bbe175c1288013049e469404c863d16820524462863723bb165c3288413119612f42018f46a34b08141b78013004a46928e4cd051a0e13bc68051a58afe16040d151998afe478a8acc41706dd2b462bf84df15a23eba8abc33d23bd442e42b882710a121d60b7817110e922ee1c488baa20f165c26785baa1eb117c29750cd8b3e4ad2865d0cb2199438608c8c04a1b32f9c0f28bfc9827304c6cf50cd84a2093c6c08d9904fa36b2865c251049e4bec6cb50c9867a4aca85ec0bf017a26aa85bc07300f6438a851c58d26e541fe00b800d01b1412e57a900b21a12f362ae84f8976b1c442cc86c3176a478c2e185631799401e0d68543057d3fce08191249fb30fa4080823c9f670fa400a4ebb8b02478a6a5c1a7046528068ac84b1034e195c50045c18b3217026a2d1dd0fc11fae3f58132993b09d46074c2b9f6249d45464b4789ce072429946c9803e00645a346c78d921b1c2f64a838a862a0a5f9c5970a6a14cc24d85630b752fc62c5872923b12f562118ff482170aa4066810b23f12f3e1c881fe979b126c2974b5d8cde2d725dec0b51f3d2ed62cf8708802b166c882801520412e8e26785c2973f16048fd4b9b8cd2198c2f64b9786ea0dc47424b939aba0dcc6a54b8f812e02440144b81a21e41ea204c0370811011e055804700292dfe7d885f9874e08aa01ec5f909e200f2315c6410c5617b2345c68b09fe1ab2090cdf7196e04846014b7b8fda0e540a04a7d953e29f43d64b758b2a43da5b8d0e122e92d9e2d1847f0cc612ca00ac0151f652d8e00a934296bf00549844b53802a30aa5a3c01526152cf600a8b52967300548034199802a0662594c01526012c8e00a92d6963f00545c74b1b802a4bda52ec01514b92c5e00a8bd4960b00545de469f802a1a7a57dc015179d2b9e00a8fd88af700542bd4adf802a49fa56cc01516092afe00a91a48fa700543e94ab1802a4982557c01521792a8600a90f4953700545e64a95802a3512083c015020d2a3e00a90c8951b00545584743802a1d0a545c01515192a1e00a9238831f00540c74a0d802a3fca470c0152391234e00a8ade8eef00543bb48cf802a412a2f6c0150bd900a600a8028914b167c45248b1827e3f2244ec04508be104a43dc87b17f210cc5fb487b889a11046e84555808a10421a5c34b0aaa21ec14c8b228bbb0ad4708434b8aaa2d3c59e86d90bba21ec1a58b228bbb2cf444e8abb077a2cf45a7889d0aaa1b6486a926b075e0d9c2b385750a12290c2ee88b1119e13bc5cf827f1701233e5cb827f16f522c65c9827f16e122a69358b9b16c609fc5bf489d967a155444e88a9157e2a92454d26b15162a5413f8a8e913b15549358b17052e2c8a1a5c34b168d223e30486e490c704f47e445f3a40a07fa2aac8a90aaa49ac14a8b168aab2c7c43d8283169e1bac44e87130b5221ec2f98863111e2c6c59c829b150e01bc9c5936f02922b9c0ec8e590aaa2ca2447c8b116f6223c55087cd176922c621f844b08ae22c444787cd1535223e037936f029207e472c888f174522c65ba8b71151e01c402293568be71b6c2f9489d913a2d3a16fc13d05bd22a64318b3c914719643f7489d8ade159c375937c8be749ac2f985ef16cd223e2b7857521b214cc31948818bae192a43dd26b162d) (ReplayFast.packedGroup 6 0x448c69f91a91c29022e017808b1bb9048617290d5180600bc6ee807519de00ec0908cb700ae04ac3d3873b0117022c2268e00825736f486a8c0312020a746e6412180a20b9486a8c03005e377403a8cef007612746f4843700ba022c39a8fe5132212a2028cdf721aa04843e88dcd18061cdc0178ddd21aa300c6fb81210fa2373414b8d9317060142090cdf7180604ac09090a91b791f4686a8c0321f234fc02c802f1bba1124172807519de00ec04587351fca26443e842e5a1aa300c03a8cef03b643e469f40758c4e01d48d18c0280eb01d46fb802f1bba251c6c9848705c9251e14b85dd8c1a373203ac0750bba11845668e00920300bc6ee86dd1c022b2470c47d18dba386203ac0750c1b1b7c70e407580ea177631391131c2101d603a8de900fa425a254ce1908d31b6470e4075a1aa300c02e842f1b9a00bc6ee8e01083a1eac7f28ac9052e38648aa8d9280a3121c646402f805e300c0288abb1c1101460288d93005e300c2ee84691bee19e46de828323f636a2028c5dd005e300c2348df70cf20142017c02f0c1a38242548d932296373403a8d3f21f20c061458da880eb00bc3068e091c0212a46c9914b1b9a07b404081a704060a2c6d4909700ea0c0439bc29d1b7912a63e8860d1c12380401890f91a7e078c1498dbd215212a44a3460d8c1a0a6c6c9460d805e1774700828f1b521cdc6f48615085e1834480914922a601e46e684ed26f634fa39bc07d0e6d240648082a11b792406017804f16920a8c14d8dcd1afa364a39bc5dd08b637dc8ee85dd08b637dc80b86791b79177601785dd1b9a18b46c9829b0506300c9c58da88c5b18348a445dd805e013c1518299051a300c6c98da9233a18348a7819104d1016e70a81490c5901466de805116de3842017c02f1c121774601805b1bd21f341478da88e670a6c601462d8ce637da02dc5dd180600bc704805b0546373202dc02f1c1218546778e010bba300c22b805b1b7a2d2414d8d9300a2454470c84f31b1e0a3c69f8da900f235f22eec62d1b2600bc704805b1b7a0a0c6d4903d1c2a19cc2ee8df68c5b016c091d2111b79016e02d8cb7005e382433c8df70cea48b202dc05b1b2600bc14a8e0880b7016c601812300de1f342818de90c5a3854805842f0a2e0b9664681771c21048e0178e09051236a202dc02f05423822017c9011b7a00bc6f4873718064a0c02d402f920236f40178df708ce2aec8058c0300b70a4c6c9402f80b632dc03189011b7a17fc677812305ca1f7420c842f08d6300c700802f050e07a46d4808b0e6640d420e8acda1f24e22172c05b09720b92480c9011576300a480ce0100b633bc01781e91202251e65b85ff128e453423387dd213a323470a8de9088244b24a3ccb7010237dc090845324ba015c0458733206a411c8918da921223852480ccef1c0207a4017805b196e015c04089011a7e01ec03c8de91b5211044a381212129251e2ff914d08ce1f74646912d1c2924066778e0103d200bc02d8081034e07f470083011b2612a43e8c2811b5112a665b80570102189c03e8acd1bd24e2409084410fa10c0600680811c0232dc5c18c8d023212a403f85352712189c4808acd0299016e6778301001a01cc035807700ea34fc6018de91b52076c01792391b260a1c6de90c7253238048d7844100b640e482243019c0232a46c992831bd2425c6d4805119de4984601802f03d2110493f8dbd218e4a644a3805b80b62d24145808b1b9a045c1808b3aa5070144254527f9952364c9308c03212e0a1c6d45261a12e36a4028846b248602848758dbd07220a146e64ca9a47236a493090a91b7a49fc1498ca9180549fe8548dbd08d60a4c6015261820a3b7a92ecde908ba1f9e3f38e10a47309f46de9239248701ac09e87e8a4730a046014d83808a360a916c4a11c29360e038845f013d351e1518c0285fb380431a842f1bba490c6f4846f029248e46d482fd1907373414c922c85fb40f470a861519060104677879d0f3e40d48528cb705fa2c72641cc831a8e07640fd8d3f1b0613c4677524388c637dc8fd8da924730a0c916cd932423144470851fba07a47763398e14a35f01cc03b93888bf308fc11e85610bf14696008800d03a5467602190d6a31b2a248d746898c621a22899c38b25453e8618e8fa08b7715fc2dd510b8afe441a836c04120d92d1e2d08b468d93004436447bb8afe1eea01cc34f007143ae300929687830ebc1e050df8422437a82bc3c720ad2afe2ce8abe9f83063498e4aef900e2bba5a9c3d516a52cee9358b3a9f430f3c7e04d7da4d644ca47bc5fb11ed2a861c8919c8de70f7c379488184aa2a82428c3a713ed1eb6428831921d6220412782531c6621dc16c8fa1016a1eb43b388251af943ae195883a9c670f5c719485186322142865c8811c2542b619e92bea03309f414a8ec691770f243a948ad917622b25c0c42317013dfe81581c5246a127429a4e61899a4daa6c6c2ef1be535761d38253049e220416e81431a4709441278bef0dbe226a440c5e51101326e8c68b0a986b1c4418a4bc382062e662699084972f1abc83d4b9384a2093c86590330dbe36fa5afc33d255d22d617b928323f921ee6388d7703b6348a2ddc5950b7521d62c5870085e70a9c33082f290cf15242d840d790ea035c433487590ea21ec45a48e98b1a))) (q (q (ReplayFast.packedGroup 6 0x47fc41788310e5a1dc4340819d05ed20e631c86230c4e188431a883914d220ec58589e90b1a4da42d98a110fca1cb441f8a2906421a0a41fc3eb107d194e082831109620cb42698652907f0cb47e9483b94d21fec53348398c72188c3108a690ff6130453347fb8e2223223f3c639149d1f4e2608faa893f01a424f90468fa30de452c851d0a3e3c423d6c7ad0fa225440b9898e8fa305b40b889cc8f5b26dc4bb816f14951e9e32090728f47051401f806b209e094c41f479f8c464d3472d4777869e2f1234ec13724c504ae2f7869c8007000c0954075800601d2023c003008d1d0e0018b8e8c57000c315473b80062e6a363c0030d8d1ce60018fb2802b000c00a4737800630aa256c00309591cd60018b628ddb000c376473380062d4a38ec00316511c560018b228e0f000c52e469f80062c5a327c00316091936001869e8c3f000c57d461580062b9a2bdc0030af518360018ade8bdb000c56c45e980062afa2f2c0030fa5177e0018ab08baf000c55745798006437a254c0031535121e0018a94820f000c083446180062a3217ac0030e850b960018a86831f000c0c742a18006283214fc00311c1095600188d284a7000c545425180061dda127c0030bd900a601480038f5a000c5c940d7844a089c1d380bb8ac24082012c3e505e90086260936a802738ac0098ec5050231ca009c29b0506308a001c2e5090e050c010800300250086012848701ae093c009401b9be220e46ec401385ca121c09e83310952009414f80d7029217942ef85d704a2193438980bb1152004c38390848027094400982530036008418b8b1b0cae222c43b8ba511b9093e172813d029217942ef85d70bd209546ae832d049e19c43898579167a02ea127c2e51aba09542ef85d70bd21bac59e80bb05ca0524456860d1b89035e1728487028604f40a480250bbe175c12885e904aa093c36f82a10dd612a406b833100062cf405d860d1709000e129824f075a000a150c02505ca121c09e82a10dbe0524128824f08c22e12306c4c111a911862f285d700261c4c1b788770c96105c9cc8dd885430b9415086eb0952035c230833081af035c17244879a460092150d1f10e250a7e1728feb13ee035e6ae8330804b0b94128824f01ae185401240d785ca177c2eb8251049e0524268863d0a7100962f285d70c96094412780250c3e2aec06b4025890e0a7c127825305ba0f4c15082e504a2093c09e802501af1c746ca40258bbe175c00980250c7a0264232819b21c6443c678850b01ad121e17285e50bbe175c30f81490286183431e846b0c9e3e0465184871eb1183630687148e3b382c1418daa8c1b17942eb864f0c191c561278d948c3f093c12885048c2b050c282460d8c1a0a0c7ca460d84a23b222eec27f1d8d16ae7988e9b0506393a29ccb59225e38c41478e6c8953094412983eb200511a61f28e6088c3083c1eb8fcc86b713349b44301a326476217ec1a70a710b9617e82e510750bf619b833907ae083c86582fd0e261bac1f58fcc85fb004c00d80bb2416026c69142e5918621da16fc4cd1bf10a86128824f1a46141214fc253049e0f5c16e412b8d3e04aa14accb921c2323a132c4df0b3a10a45d4417984461b7c6df8c05050e36aa095c583141a3eba091c7cd195904868dc90cf0e11047e12e8b3880b7056402f87148077017c053871c805f00bc6ee803b1c12016c2258e00814b1fec810405b80a200ec704802f1c22029470a805b180619d417e8dbc80b7047c6d4803b1c122d245a582a105460a6c6de8dcd00b6364a08fc03b1c120a3c14182891806364c2888dbc814b00ec704811f1b7a02946d4828f0506300c2888d92814b047c6de803b1c122d245a580a500b640f43998d92823f00ec70482a10512300c86d8da8814b00ec7048dcd1906351a028c05118062d2c5a4803b1c120a846de82a31b9a0a3c6d4829b1b26384402dc60705922dbc132800d06b644d2028ce0100a236a401d8e0900b6364c14c8dcd271633bc14a8dbd207a385408f8de90c2a00bc6ee879d0f3e40d42d590a51a7e0b7c65b405b823e01446d4803b1c1200bc021805b1b7a0a7c6e68e01014a43bc9c593890a1e4e1c29a8a7680b7410401d8e09207a016a08fc0510f9a36a203ac0410a2600a40b0853280a300ec70480511b260a24091405180760a0c704403b807636a40288d930c1a09fc6e640519c020144601808b1bd245741278075007636a40178ddd024233bc8a59155023e386428a85350bea13bc822806d02ba41b43d588e11fca05e2090c46900ea00bc6ee81211b9a38642fa915f0a2a04aa090c0511806022c6f48075007636a40178ddd014a04820bcc409191904ae0288c03007636a40458de900ea00bc6ee811f19de11a4090d09b1c31047e6e6803b1b520144601808b1bd2187c03a802f1bba455470c84ef26f61adc69f408b8c0218945844075805e377470084331bd210bc3f340518bba0c0401dd0d5180600ec6c98051052e3732028c03b1b260b9486a8c0300ea33bc87c89010dba34fc3d18e011c3205643ab8178807700ec86a8c0300a236f408f8b79196d014601d90d5180642a45c18cb70232323201dc05105ca4354601802f1bba01d4677803b0c4e04848548cb700ae022c39a87391fca1f2c4808dcd052e364c808842f08c238046f484f126c6) (ReplayFast.packedGroup 6 0x172413786611ce2453c7ad40058c46189c68c8d070ca6349a000c02b006e0dc436f86390c46189c308800500022aec0288cff17be0a0467a83331a2901460288d0905162f8a028c05117ba017414b81ed26fe33ca028c0690a321a141b9851280030014015803706e20fcc36c86df0c46189c31086110a1e000466e824900d2014468d8d171a1a146434290930bea172a028c62300a213bc3298d1c80a309fc03486390c4602a452590eb071e1c8467d400180a233fc8e48d091a022f742fa81ed00010146034829309de014415a8d1b17be424c8458ac8856b01a4145838f0e422f8a149cbe105163432028c06905260a2c5f1805117c10a4e68d8d0d00a317d4826400586e2001402840a986d618e4313862122ba010c16082c510c60da43f383b104da0c5c519405186e2014403484f30dbe188c0548abb05261c840f48bf48527188c0174291855e02ca054c0690152424c3d58fe513223702054d09b1e150146279802b06e21b7c31c86230c4e014474c868501523a242fa8b450eee00041a38e2103d243ac60c40a98c4e188c74c85190c2213cc6c78d4d01521ebc3e58fd50aa230640ec90dc815318843138e950c2210848528c19248632f2028c371000b001431c862300a100ae01b83710db21b7c31c86230c4e188401580a905223a0c73e8e75000a33f2148c2911d1e3a5c67f8e9509e619dc7468e9314c6143c15a900b18320a4c7104291864202a4148829d06ea0d34612800517b90dd675f8d051c4e2f048058e9e869b0d3467980051c590d36875915d07a60da41d88fd3145102a67608ecb1d0a3a646848ecd0cee0c8414e829109e63adc61380a91c5d00ae01b86d90dbe18e431186270c4200ac1a68edb04fe0a2c71e8c3721d645741e9836907621f9c7e9826d14510d361908287050a09f46248d1b1e5a3ce479d8e4d09e619dc79280a9a6ee402c188850f146500ae1b88069006e1b6436f86390c46189c31086250b9e184432980a9050e09f40158d11187e391479590eb0d0a0d1c5a2900b1e0900ae19090930f563f940158c0b188e2f7c4c8900b160100ae28c837500563cdc72586771e464ddc8868cc90a2e3262015d0930f563f9401580a103b21c8427684f309de1054686402b8056206c1a6437580d601b4188853514690d3602180451c8102a60348d0b1daa3b64279909301521c843d5889f03b24ba47f2806d132202840228ece815301a428c90930f5e1ecc3ec87790d72172413786850cc23c02002c4f3069a001201bc03706ea194c05445138f4a424a054c37506e200dc05486d90dbe18e431385131b5a01a4143827d187e311c60590930d0a1fa43d583471006402c9b88b008a270dd401b80a906e21b7c31c86230c4e188431285130a6a1f9c3e8889f04da2d846b385190cee20ec6b14375806e02a41b886df0c72188c31386210c4a0dd476d8f2d1e720c84143867718923c94289883b0a3635a21bac6390c46189c1458285186e144c44f87e6806f02a41b886df0c72188c31386210c4a00dc7608ecb1d0a3a6433b8321053a3adc613883b0a26146c6ab403781520dc436c86df0c72188c31386210c4a173c308883f006e144c3f3889f06ea0c846aa8d530cee146441d8d50806f1fbc60f8c25182e14641488c0718460134805817710ee2c045eb85f5006e154c1c680008fdf01743f7829d1d0639f40f6872109da13bc8a78c2c907f39d47478e971d2a0c8428c86771d1a20ec60c8293213e38843d5900b1fca2b24580483b8a26010429a88b1062228d23f7c2971c4e07b441f45f784920a046228c470d0a17dc45186b481531b7c31c86230b9e02a45d0883b0fde144c3f388a900a20de469748a984fe3522445c88b187e0a04722488b84fe0a2c606483b8b9e02a45d086df10761fbe36f888a8b971eac3d787ef0fb2172a445c627113521de27684ef082a306a41fc05d052e1c8471684ed09de388c0278414907718e431186270a261f9c0288d9906ea34aa41ccf2904fe39920cec0290336068406692d0815318e4311819d015248923f4c04d253102a631c86df033a0cb41b886fb0e2602a4392c9c3118624e2054c5a9065a188c01786390c4e3e7c16380d51136027c40b80a300aa076405487e7260636820cec19d066d08ae1eb822a8adb0e248f043718c4e18946ce83710dbe18946e1828b17f11026154831686e31b6436f86230c4e1884312840910721c942b687e71b860dc469941dd862e07fc0ee896a8adb1b6436f86390c461894289806d0fd20dac8ae8b83058209741e9809f06d204f41d88163167202cc2b690af1f62075a3f4c06d0c72144c36c86df0c46188431290eb0fd220ec13f8e5f1cba33dc5e08e5090773c6478d8d0f1c861ddc78147258c4a188431386230dbe1b6420488390c723a2c7568eaf0e4a144c0368d0317823a743f4d2430fd2052425847258c4a188c3138eaf1d16353c1ba87e688131c947458ead1d4e3aac75782910d0a19dc7128ea51d5243ac15a8177068e3a742048c928e4b0a1413e8f171e223c6478d8e430cee1a148758f0f1e2a0d1c15a81771e06325c204c5f509de4dc4392840890731b7c31186270c4a3b4473c8eeb0ca70dcc3f3419d90721bec31386210c4a17642e786530c72188431286351fae28a4190819d13d2040c25884b909a64dac533419d8cc2)) (q (ReplayFast.packedGroup 6 0x2c440d88cd0a8e0dd40e2923307b60fcc21188c687e7162c1fb83f307ea14d435786ff10562cac3a84571815607f484c803f00510dd62a383751f7e15842b18c3b0ae2161c44845718b161bec1fb83f504160f9c3a8882b0ed61bfc3578533034e15c22c3d1f7016a06242798391019a0ebe3a1820486eb162c1ba83f707ea22cc44891d904161e521bac58b075e1f7c40c85b323b212e4443842306e90ebe1fb83f307ea0eba10bc189187647dc25681c7011a07f2058c81b042e1534058845b8a922332213c6ff0e021abc32b8586875f1e5c2118b2a8163162c1fb83f50162082c1f38751105620f437f40b1911a231c056c5a11586137c2c1820f01623ebc7cd850b044e1a941d383af08161a2c81080ad05c902c62d084df030606541d080b105ca00a421383708743168426f8583041e08fc7d88b7f05ca0edc86242178982085c4018854842f206c2608217106a162c1f883f5158a4b842b188690a8e21941d087b709110e861fb83f51f461e5c1d08b970dfd085e08b858b042e0fc41fb83f307ea130c3ad87df0f2e2c945958b3108b6135a427c3d7234120fe1e593729037206c37d82170e9920f635781dc9037206c10b88df11ae23441fb83f5107a20fc446483d8d862c2c32b92db218220f445384cd0646178a426c1c503122f3a41fc20b0b1a153a41dc4e70392060489e483987ae08922fcc0f50bf113ce1f883f509e6221241bc821204503d607d80f5005108f61f481070479206e3d2858907ee0fd459a854e8f4b085c46b4719854242c22fbc71313cd14de038932b0a6d157e03891188a4305cc27c42178abe17dc10b83f707e6231c468853d0e32237c2c788bd07c21ac4290872b2411157e2af88df233223322afc55f119a21e43d2888d0b2e082c2fb88d10b1e194425c883a8f4b2b0c457910109721e9441b88608f4b17dc46891331179157e46682090bee23442c783f507ee157c3b3857f16da206a011c02309f1188e1ee81ab01d21e922fbc839111a085c46384bd0bee0dbc26992dd0afe37b4430854b119917de41e85f71072223441e862310f120e641c8217118e082c2c984bd10770fc41fb83f5226120e646f8719842e231c8f185810e3221e241bc721100621e47fb88a08f831f043b38aca90370dbc41e480387e20fd48e090228c473fac45385810c460c6c40183c5114222bc8b18f9b24e603340c082e50af5200e1e586228fdf3f1c25593068beb17d43f3c51d15511f461a5857c8f670fb42eb47a5a2c204ca39cc3d71f3e03347cd80d50e711e86208840f001a4caa3bbc17b0c3d1c861f883f510811c661f883f5097a2102382c42320f61b4c23a46b9a04216041eb8f9f0ca7011c7cd462387e20fd426291c10ded18462b18ff48a2f158c5ea44f3a046123e41087bd091d085e30884f3107a223426a8217220221e210bc611107a13cc446862310c213542e188bd042e1c4446f851710323e8c54c92dd11a1188e10b8611107a1354279888d0b3619444669177114e188c46f83e50ca614fc82888d10ac6145c40c86611f462e5c37e46538c2220f426a84f3111a166c32888cd02de085c1f883f709f21f1440f85168c47184441e84f325b62232308c4f3111a133c88088790bef0fc41fa84c5108117d610583f707ea157c3b982368b970dcc071823915a61dc4357883124fa133c2c3c423215e493a2b8caf111bd154e2c085bc8a271b0c83d44f38b2e144c26a84f304160fdc1fa85bd0b021e5c40c8517a35621e2279c4d50b86161c2c885bd0ac61594279859311bd144e26793410b86158c2b285810a2e164c2c888790a2613ce26784f311a1144e1e883f1109a1314289451784160fc41fb83f50f2e1edc40c91ab106e13142444513817a2562288c09903f913ce927870520f5108604c814c86eb082c1fb83f50b2628043a880e30ed60bda1b9c42314010dc62d091a6869b213c42b433386663d5421b8f6e8667113c2218f42861f02f415280e906463642178c75b056b3f8445d429387ba09b418f82f0828309942c1820f084605020eec2650b3a160c10784df0a5e41ec0a0c42b0696417c23f8481000502a61fa83f70ea101a61e8814080bb15248ec8ee71046155c3df886680a301dc40e403d80d210cc849908b0e3100de55185490d2500ae61c828b1d0d0016187813d062d000631386df0db20dc401b802b0002001401e8e8f1a22426c78280511576222a028c3331e4d00f636f86d9000a188c313803d1d8234145e08e9f00a20ccc75e40519c4e0a5c55d8c1e807b1b7c36c80050c461884308827f007a222c7338cf910722f041b98e53248632ec177849e807b0a2c311803d0ca631ba01ec6d90dbe18e4313862121d6457402182c1058a218c1b487e7076209b418b8a28800b188c3138ebf1e56194c7c64001805600dc1b883f30db21b7c31c86230c4e18843088001000a014474b8f3b00d2146484987ab0f5e3f943ec805d1c9600f42fb8abb1e110176034805d188e07a439084ed09e2453c784405d8a223cca028c001005600dc1b886d90dbe18e431186270c4201447668f9904fe0a2c7398c79170643ac8ae8043194a0b04162886306d233541d882ef0ae2077408b906480a31b7c36c8037000200141b886390c4e18843088da70a3207ac034827f06e6411439087a10f5e1ecc27687d90ef2) (q (ReplayFast.packedGroup 6 0x22444519227114e2b0c41f89de914f224445189570b5227ac2a4874c91470654450c4cd113f16a43898e03267616a43898ed71fd625a451585491c0522661d99275119d224642d89f110b621a41eb82291122277a44ac87d0b6522464f591d91fbe1d6a446c26d06f5222e215853490db16a44f484d710d921de014902f0daa21da443c4bb203d22160e0802890d349cc4344879884611ca43bc0290e86483a436c54724ed21a60c48c3b23ee033401481c7179d155e2ab8ee6832b0f5c2c1822b032a3e6a432c38b16bd218641d92730af6121c0e582e5119e0e0242dc74110ad21663a09235038a14d45a3907500ee158c01480ab0455215e91983b1246a0714084861f0eee481a398c58d0e6221fa42ac019001a06822bcc5a5228215e2429c547080616bc6908490908f0354014481b9fd628b235ec6bd0bd920260b881f08d1b1a340b284ea8d9f01e4428423d8cb619fa083c93d06560052052c3e905520f5c3a080a5047a041c30a86cf1f6102960df817b0149201639d885284e3011410241138dc64d9c3744015802a09c449e8113241629141e5858115ee4d0431b8a648fe316043a083d704a63e6c00b87768f330fb42eb874187ae36ba309c8090cbe184c340468fa0d61fc2012c6610049183e7e791d8883f03342b1861f0c2a059a189c7230fad09c649e8a710986183c00a88c3138e3fac4f6858d04b62adc1ad8b7b07961f843f28a1501c629147d4872d05520e440c486f10cfe042c7de86950cae2b3c91083b10682047c1898317059209c4158841e858b0b0416283c28c1f005449e8a71145a206c18d88c30c1e27b450a89c70dd60fb410885a707ae3fdc7d8902114d6294c071874107ba12fc52286570796476419e8b0b26e62094347855b175e1e623eac8050fa91ce60b380288153160439c405b8152016a01dc0a90075210e0548a7c906b02a4923400b8152002a393c0a90e4d1f5e05487d68b9b02a42e647d581521f52391c0a90e4520260548808802b00544c447498cc212fe26283231f5a19fc1cc83951f690ef604284be85430f7c0d5816f2075005600a88468227230c4e340ef83c6350200ac113127a005415083bd01b61a2c53984c513da29940428749065602142c983e7098a1ff45408ff10cae038c1e580ef152229123a4ca6514d6100c6e988070822011463346239eea201c7a243bd927a133c1de832b127a133c5328ff1079620d21deca6514d6152c2018dd5054b0c2480d90e8854327b449e8a2d06ee29cc19184c5054104c607481310e8e1d247d387b923120a92150c9ed0e22074452981ab0c4635cc04284cf14c900567f58113145a24f400a831b142900562c083d704563e6c05a80cd01aa00547ce83ed14e5044e5388989127a211c42182a1099a044c50a837d86b6408c2ac88210f7a47aa089cb9d246e044c41f8a4482272e74539923702161334560811307d216cc3f08fa905520f5c9b986f1072a1a5425a8657062e01e4428864f077a49ac1b642a1945a215452282a1142a408c410877f04b23e82150c855148a210c49e860f145a211c1eb83cb0646133437b8fad1032208432b837d0f121d2c58582a10d5e0e7452981a707ba432242ac843127a183c5168323099a211c561837d984216d42f187df0fc2195c3c48fa916161bdc357839714a60e341be42a18b06038c087810902620a845c5438189020e02429c6cd161521465d881d2908f271c461893c8e9f162c401460f94e611a4516425784ae183a174c3e50e9d04be09a82e9025d210e538893d13da16344c484cd0b661f7c7d3902514a520f62c6835a906b2b0c522481b908a28b2401c4cd00d11e963ef8fa7204a297a3cacfa322411d0693991f70156185205dd2731f7e47dc0c48563019a185405d83b102ce187a390c1d11a5917962d1870b0d7a179237ac3911f7900861f280208d7f0f449b9468b8e223fa2247cd1f156d122e2568cde81531e9405484c10e4111862ff873a870b0dfc146838487431b1435f824e86e3137c95c422187ae034c1164195844206541d0804708c201dc1b840a981521e9222dc6c319360e72054c0a910f10fde9178ae487e710ac7fa437584520e9c91940b183ba050483e8ff48153206c05883750152116c43040a9815221842a6854307e623442d380ad0d86137c1fac7ef0a5d0fce47580ad11e902a646f83f107ea082c2c680a90ed60fcc4368af910b50fd6429854311310fce2a188d087e31b0c0ee437586ea0fcc34a88cd07e20fd47fb9217016a123c56388a087e7233411487f3078a21cc4684375903602c4276837507e61a2c2768189270e454c1c8836a87e7206c05884ed06ea0fc41fb83f50d160f548fb884d016a122c37a8b2507e61e5a37ac04b20a5122e1f883f50f6e1304245468b91be2cbc457888d0beb0f2c8514587a3b213ce81b84fc87e7163444640b1903602c42c588d10d160fcc11483c526e50fce2c588d10b0e1a2c2a0853b11c60fcc2fa84b9098613cc04c8ff3144e070c0df84ac8d4b2144114468b8a8614ec4348ac3117e21622c3c3f707ea082c8c285868beb0fc41fb83f509121ef441087410ded161e1f385f489e7211c29d884287e7226429d889486eb234429d88cc816302c42c583f707ea0dd41148ff7242e1fcc1d383c5016a1a5491986f510321e5c10584f286eb) (ReplayFast.packedGroup 6 0x7042ce84e5085e076428a907b005e186c20d87af0f9615442668deb005e186c0d3842f1bf205e41068c850952025c118863b08ce1ab445b81f70dc508c637092cb08e50836306866d0c76140c3738e0b1b5607e41478c0482f309cc19b8dab1b7e4bc4092823501d2127a08ac4231bd6380c2ce84e5085e145437d86c30e1200bc3318639041a1b9c0fb8cf0815f133406685a9015e2b8c3618712815f16a413785a90e2616a40c180cd084616742728027038a08c40e386eb0a261b0c2b1857704e60cdc0bc83490e1e23141d383b3022a30248d680ae8693198c39d86390dca182c8194179838e09cc0fc8178846308c4137d2150e2508c60e281c70846167483487130846071c2ce84e50a26198c33485730c723ff42308def1b3e07e41468dc480cb34d428a8065005d03362d484d7098237e42d48183004e1c4c2d484d70982145437d86c3242a00bc0668d3500cb14d40328fe71b3d0196032861d06f21724408877904de0c7c0dcc3371b6503362d48585165e135c2608ded069606e42a3823106924e0c0668de086932ccc2ce85291fce15f42528d9f094636346594231918626c20dcc1a70b5216141a5859d037242bc25780e3181208d464380bd133d06e6599859d0a5215f4251821f0e1d060e01385a9033e060c0dc823080733f943ba89910072377c8a98d948373009c2d483490846060c3898deb033e33c4701842f0a2a171c6a0815903be019c20e87af0eb206e42c684c91129171e01385a90b0a0d2421181830e262d345a7859d09ca0a542e39081039a139c297857d08fe18e41c990fb01364022106c61b08361eac3d78fe50fb2083435a4295a0fe01cc03682948b8f060c450420d8b8e1a141068e1b2596377a118c2310e2633c21a4c1830b521c4c99e8e028307060c21185a90b3a1b0c90a8ae320f642bc27281650a9a3f1c1a481cd0cc601e403686391162454c5f7454d93f22c2c24384a10cc61cec206863908dd060e013819f030623f467382318462243447f816d1261060e0138182845b453c8e182dc82370cdc08d41838b521b0c90a819f0982135c67287ad030637b42a3854d12b621144b641839f8e2c2c3f78fef270637b4066d0130866374a013c3d70306009c26f85831556062c46e822d019a216e4428bd4907311d423885e98bfe4032230c423249e42ac2308474833b30f474682871da5009e0c180270d862cbc0ce859f0b52485442d84d710720e0c0c486f509821cec38785e907b6038c3f6833706e64bc4776485b8d862b5c42d4839804e060c3618ad7165e067441c885ba05e144c42388d690730b9c2608373032b16342d987e11f52238a0c1c02703060652329c4d709823dda173c5a909ae13046f6419d804e0f5c1738583155643340c1818b110a03341164183a19a1b0c2cf84df0a5e01ec2c1819715560f5c32981830339194e1eb8f9a85cf009c361819515ae0b9c29a88df08562382173c0270d86065456b81c7108e0b9c46b907a85cf009c361819515ae071c42392150b520b9c0fa84d706e30cdc09442e7804e1b0c0ca8ad7038e211c41c41a1898221b44f54195804e1b0c2cf85a9032a06841b884d70982194c03d885b01aa0c2404e8ce51bda2fec1738dd290b7009c0ca81a106e220e2329c3d70a5e0894273910f00e6211a1b8c5a906e201ec3f78ff886e31b0c2cf852f11ae011c26b910e83431b0c1eb907b0ac6139c11581a1108e01b403c86530b3e108c27286c3215e16a41a486630e7618e412f8bee832b009c361859f0a6a237c299842b09ce2382056c3230cfd009e1b889410b1602b40138371127212ec2d987e11f52238c47a8371015a162c0138939097616cc3f08fa9032a238a1b9c9170a8e2462056c027032e23441b8893b1272100c2d487131bbd009e1b8894106e2216c46980ad06e2245401386af205e4b2445440278b162b4c55480e31062009c1b9485b90b602b61b8894111d60dc405688f581622452056c0ad11d70dc498a874d8b521d32471c93b23b224b2470c8470455237646e8ad491530f5c0c48c3b1151237e2b1911491bb46ec3f948d78ac608aa46ac4df1fe9234e4a088bf12590d5e1dc83568ea30e6c3a847eb8fd616d2468cadb15dd23365ab8b3c91930f9499c48c783960b9446780b2917b12947fa46398c7218ec12748bb88521b1429a405d82e2017238bc6d30a690cce19987169167159405948b1a15e11cc95648af990a3fd2456c5a91f4e3e8c17b8af115524b0c8fe414189be05047fa4885838e2212454c22d108f0334423489191521f7a3adc59d14561d6c2a387df115228a2434c1c70a6201c40fe4371912221a41b888ac912b25ec44a8994915b16344c684c30b661f7c7d388a7a04a295a058c4df016106861eb856309ce08ac7cd80d503410dc644888a7098616342d983710fbd229e448875b0fbe3e9c7d18af115521abc45344c98eb61f7c7d191fd0cae2aa43578fa715e2069c17b80e30fca1ed43f08fa925521322453c1a710d216a429a874d08464cf2451c07125611326521897521a6108c20c8a4108061322434c8a310d20f5c11488910b1a2924537889589862252451c8910b521d3443483d70452228c57881a7114d22a62118ab90ae648aa453c75b0fbe1f847d18fa915521abc29a92a91486151c2118a4091473e9c3ef875a9123)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x2b8c273854d1f8e32140e689930cc601e41fa4653860a16a426b84c1003e49e46d943498daa14d2197c653093a108c182801f0b521304389832f0fde2f1c1a44653884616a426b83050856108c00f84c1065e1a8c9268b64865f174493d8ef0800709940014305803e0cba14ec6d50a6508d602180410bd60c12015c02b1dba3a6c1438c4a805700ac14e82348c17182c6c34629808a40322f3c6610bcd0a2637791ca80c3108c03082888c3b402c55a82d68513108c2ce904908fe443c14442839b420a0c6c4461b98262fea305d3370c151866301836c8c1739ec1418eee8bbb07e40fb8053110917260f08d708b8f0ee40b388ce8b6f367c9678dc48b5719d46f9455189be13d4264809c81670aac05944f5808a010428544c980da01c48d3447f8846438a1a6c59d096212bc857847f0c521ea21a2c1c9090d0a161a68e351cfa0a0c779419d833a30c414e8284851b3b54779828d1cf9060e1e18183068a14ca25ace871df60a0c71f44a58d8a16da24fcb6b093e0a348f9449f9b1609fc6d144678b56119c14682991c61119e2ee8e6c83ab07545ed8bf503d62ff20ddc5cf0375116e5dd8dff09ea3752206c7850fb90ebe7788f790cea3df21d0c8850405057e109815e870345ac16c43738c862b921a4d24902510c2e77b8c71050e3b0a142c28518390a560dc82db0f4e192a144d23b0ce108d61428c2884634184039888a841b158c46f91910a5d06e616d860705a9060e2ba86910785046e01488470165018e155838080730e841a28fe2804f115c2258c4e803f007c013803912120f44260937304b63fb42c589152176310201cc01f0072137c01384cd00c6046c0c1858d0b662f543ef81a71f4e049443f830b1fd22892031c5a1099a009c00f803909be14547f581831bf210bc2118bd50a5e37ac14a827b00c636ac3d787cb1c0610bc2768551051211b49b081ed180900e601c81b9003e486c4a08feb122a16742c5818311222ada0dcc039003e3fac90d9227099a16cc3ef87e10ebe007c0138feb2436046c456820c80cb16d43f0875f00ca3b5c4d78a2b154625a2032ca6f13962a8c4c6403980ca00e4033c9270042250201cc02700ca007c01c82350236380c1bb875a807300e4013801f00ca133444f83911876019c21188e703724a9464281090e3a0eba0dcc423099a00e40138c3b0722071447383371f82177c24383db190a195c25a89cb14620c8c1e88fac80cf019c11881b880cb007c01c86c30306380c03283492629019600f80270072060c361806506930e4420641b9837229a200fc01f13c90c2e578830a803f485400f42318a8e08c4993430f90ce3f84551411594a2100c527401f804e16a400f8909124e130476b894107a24dcc37b858d104624543df811506e5007e2d4801f0e250b9e237804508e9007e2668027003e2cbc08d858d0b661f7c7d3887f0343230c4d7411b9186267200fc01f0072009c032c51309ce1b0c571842307060d242a681cd20fe01b408d401f804e1b0c37d84cd007216a426b801f165e412c03288d1034e0684092858d13760c3c512401f8d86167c01c80270b520b9c99e8115219a0de400f441d838a48d438e8bce88374204813440d9b9e1b9c8178db1066e36ac1428dbe87eb18e411142899c160a2457e4115822a1c4a1bcc4df0a5e01ec843401f89ae412c00f41158b42137c361852f084604521b9cbb30d862c2c7e3803907061cec1a484ab0942097c35384c115de37846c38df50b6a374c0178d9f09de00f21a4c4230d863f1c1f6921515c62d1c919854c8617049452b426f8d264a4211ac9f1108a28c2118c74f138908365b689ca83731d3c4e14195881611ca08ec045222d00e601c84df09da009c28a811d030610bc2118bd5032a380c6f580630f5e1f2c2a881d9210206e432a8cf080c71074823841b00c636ac30c8cb90616385a0dcc7af0f9615440f592c0832b137c5ea8423085e0994276851511ce07240e58e031fd637ac7fe8dab208e1ebc3e58551258207ac0f68cf1251e30120c1c5a904dd047601c84df0b5204742898712823b16a42ce8039023a069c0c184c109ae1c4c90a8195069224520cac195046a04940748a24832b4bc40dc411da19a1c4a00fd08113f2073404e801f0239060e26f8713022b1b0c1fa40678b52194a01cc027041a108c0ca81830566145401c8067030608340ca811511a508360ca8067004e083470183730b1a08c2137c4c11f4908c61378547121a131c034420d80ce009c13784c7004e019c13781831ffe065465a85a9041a151c26b8f76832b060c0338231032a108c2ce84e50b521c4c48a86c315c642bc0d383490972493c23086630e7607e431c888f08dd0d26092893684df242c4a18827125d06562d4823100ce130426b8ded06e6019c0ca4231830607142d4845b0e2508364a58ed7125105e60bc820d086a23c2106cde5089e2fe20bccdd11bae110c5fb40cd8426495a057c045009e07f2033c0af019a108c0c18027056614540bc803997aa2b8c273842f03b2380c6f58d4100ce10743d587af0f96154401c8e1b0da2080c0ff8097034500e601c84ef19e2377c02781a282f303342ce80af0306009c2d48b4d169e05e42958bbf0382108c2ce84e508fe12041d086390e862214206847282f3060c06680af038a108c6f58e03038e) (ReplayFast.packedGroup 6 0x15be2b787a513961ed64728a828f5749b442847a58ade1e942a185890b621b3e3ef8fa315323f147f58a248adf002c53987a50016162c4e384c1091e16cc76b8a150fc228b4196875f07d204044358fd905521e1c2b7830d0d9e29123d2c00b26321eac3d285430b621f2c3f047af8a8616c43f08fa926f2401a3d2d31913f61e9455b47ab80164c643d784c10f551ebe98c87af0f6a06ac3ecc4c102491ed635f89bc8f5f1afc4d047ab8a8616b43ef8fa30fc23ea48d587aa8f5b04049378fd8811f03fc04747ab8eb62a644cd475b87ce401a380c3e3200d1bfe26385b48d0f1334918464d81060e340f945498a5a1b82063c38b101102c68d589b48017002c7f580c70162255a132c2650c990ef619382591c71023e047815281871eb48fe40b1818e030c06384c1077a02c48e6800a8163031c05880c38982007c1de40b1818e263426080c70a921f7c7d191fd0cae3e9c17b8af1022e163400582e10d0e1bfc4b1885d12fa06c40588065130e261406188528dff1f843af89631596253a343c5490fbe3e9c17b80e300163e8c8fe8657065a1eac18845498b1a2ada1dec58d0d0d0df619282b8818f031c90a800a818f130437f80c7003e0ef44ed837d12390ef6063801f0b1616cc3f087e50f721d2c396854913ae02fc1948135077a1244341808113d2100431a88788a93162c2a485b28dff130406386ff0b1a16cc3f08fa92046007c2c685b30fbe3e9c8128a0e8dff16342d987df0b52031c37f801f0ba237c237fc75b09ad15263f08fa9122110167d18fa715e222d40d39042852b0f5c069832d1f96192c0cbc3d70552034c0dc40fd855238ca063c00b0fda031c4f187d900161f7c7d19215001627c491383e10dfe1c04357865700ca077499e89eb0b3a041426087af06020f5c15480d3065a042c4ef8295044a10ac32740f781ee03f401440c78b1a2adc26080c70fb2002c1eb82a901a60cb47e581b90b1a1f7c7d390250982192c41f8641147e2e540cb8a5714a215243ef8fa705fa2bc420c8423149e1f943da87e10f861ee420240c3818600ea3f7c83f140d1f6600587d90fdb2adc3eed215244d1f663f087dd0b1a1f6455b47dda3a226723ecc58d0fbe1f847d3902523a226ea3e5d1d113951ebe90989d68f5b195c032c10500c91eae3e682fc8f530f4485147a38982484a3cdc40108e51de626087790f0247923bcc7bf0f36479a3bbc4c115c11b1626086610d891dd61e78acb018a1d743b190890f261dfc8bf4765a0c608923adc42305f91d6603f829e8eaf1f7c17ecfa31f4e16749158af1155215cc17e473d8b1a123a334d0bd121e03144924003841e160c0a086690512072c24080028237233c08d4731842645b2245c01109151bbe3d1880a8d6b061c3bb469d8b2a2b42197c5db065d19a610792b686af0f4c1ab455b803e041a29bc45f0a6d1166035869c87ef167497c41758afe2dc2075c82b0ed62aa48fe8af105ee1abc32b81a701c60fda04dc59d08461394361851315c642bc5c084e7249e118403986630c720b9c01480f90135002e260800a80bb05b481d400b82ea002c02e922712d203ac4ee4407a552288a0baced700ba002c91385b30fbe3e9c0ba88a713e1101620184590912076c5e643f581a62c1a189c407080a0c4a0bac00b1dae2632076c1590075002e02e800b12d227742c680eb8b661f7c7d390251449002e02e800b003e4bbc2c687310ddd002e2ad83e30b1a0fd42d980ed01d61f7c7d382370016031e2c685b30fbe3e9c3f08fa90d0e409402dd0231411002e15981a70b1a16cc3f087c30f721f7c7d381170016409445c91d1107e26ec51f80d3160e29442a486c315c6293c08a88530912157427c803500b61cf4063400b834e16342d987e10f861ee442e897d23a206c441f894f12ea034c58389870d862b8c4c2933d0806214c244855d09f200d40ba87570015156e02e89570d86156c01b91ab13d6208c26f87bf20f64c5c2da455b8ab62672032c4d120910176032896900ba007c49389ff0caa0c169b490230ab245ba02ed2db1462162c2d993690fc227fc7d491ab135e4b841728a2b00ba288a032c065003e0c142a6858b26d2019400f866912411a1e9b4896280cb4b6c03286868d47286498989ca8d0f16a4309c71313a5019635a92db00ca4b841728ed70d450196343806507a23b5c8d593731046156439788410f0e2a7c2008e3b1491019630980648a9b15344a046ad854e1ab2384c0c512411bbe9b489208d0f3b5c4e546138a923b5c537455b8b3a145436181dd13d6152438485590ab61bbc37d888913ae17441539023079e0c743628e111032208432b865b0f7a1cb4387848907b610143c986870c251c26361921313ae1bbe1eb8ac501a6083411246c5879e0c747d646a38d46295a35ac305131a162c4b486b505ca217c4ba46b592d20c144c6858b129e1a4e1e8921e80c301843628b80860b32d496d830485cb168441d8693019e032407a82e5047d1a4e2d0883b0d2617e417280f50ca51ab61e68209067a1d92351ca6f10ca2922349c3d503260892348c31d0cfd19a600f83050cd22c52342c31b12d119a6191832913fd195605f89fe8ca73ec41d988b316fd18ae1c186a7049d1536518831b14310fd697987ec865f1e1431543058b3a0cbc32984e5060a16a438986c30a26)) (q (ReplayFast.packedGroup 6 0x3d1c7b9844d18c902e623b862508e102de4b4832311f502c61c083b90c31026e0ac884280c301844c580b1129e230c47d809b25b6255a04dc8c311f646ac40c931312c6134c1178fa71fda02d44be8af913121c4436188c101360c542dd8bf3130a0e9c1d98987210212f411692c68163473c05b80b112c502de47d868b0d0902c62cc80b112ae0fb435c910481630f5c4be88fb098a1a2c4b4832301d204c425f80b50cae196c32f934702d202c47d38af911822622058c0b7017202d41ef84c510ba1d1c3fc881902661a0c37b92a90de232ac2f7839712ea2c1c4c386970fae1c8c26d81b10466056c3b64061931a0184058898b11f603044ab80c712c603967f58684818f1604054822b258a25a2060c97d11f6131406080c712c602fc19483cf20462bac57b881910420bf43a58423026a113c4c240c792fa030447d837712d2164c1f084c507ae042c06387b710324aa43788975025620c43b88af105ee069c0d881b501c6039419587fd0cae197432c858110ba0504457898708561a5c189864f17161242095c5950b2625f41f08581155247f4357865703ba261c095834b130a100c2488489016a11e49a380cd0326193c254921c8257133c21340c78b2a0bf42158ab909ce211c7cf40b180c247c44c54061931a031c058894f2356018440c8fa30256460c4c4412b82d62a64095898282d7265c8bb896e825745dc4b34061a62604ac4c5806112c504ae4c58975104e134c83c898680c33fcc0e581c9053e134c83c810322ee2f0c03092a511a2006a058c0b1018f23ec461894e816302c44ab40c1a48a2622058c97d131a045c2c9885d129e46ac1e88fed1032487c0608fa715e20bdc0d8803a810706bc0d689e280ab06bc3588fc2806f13048c4848e800f002c01b81170986015408385890a8616bc3f087e31f52001c2b7805a80ab015401b80830b52045c2ad85890a86130c2d787df0f8e002c06380b10fc21ee4095865709860cac2f1412b87da2c2c0708b8d0d5e1b4c36686c90202121c2ef81a7203a46dc29284b10aba135c3cd84888203064c91f40b1973a045c2ad81010d5e2c2c32b80b08203150c26185890b5e1f9439687e11f52101c0568543098616242d787e50e5a1f847d487df0f8e1a444558a3f035e197c191823d0a4a3f0c378868309ba17bc3ea812a818f045c2ad85890a86130c2d787e3000e1f847d4856f073902c62a184c30b1216bc3f2872d0fc23ea40568406810700dc08b847d0a86130c2c485af0fc23ea43af87df0f8e015418f92a916da277c4ce8ac313d6136404189dd01624302041c037022e11f418f85430b124dcc1cd84c30b5e1f843af8b6d133a3ea495489df158627ac26c854f08f61bc434b88890fc6001c3f2872d0e961f0c191867f0cbe020a058c6af16fa278a01bc03700aa002c0638037001604042c485430b621f847d480b0820327b44748a14818f031c2c485430b621f847d492db25d5031e96d893c8163016c811934913ad00de00580b1006e031c08389370b12150c0d785b10fbe1f843f287e30f123ea4396800709821bdc1ca8397071a07cc1bd828f050e1a0a063c3d300aa002c06980c7211e3f1c8d282510449031e00580d3160e3084107805502d616242d887df0fc21e247d480c705520fac1968197052a2a3c2ec8b86818f1c040d7934913ba1bdc1cb83dd0d6500de058800b0b9a0f4c02a800b018e00dc2c485430b621f843f18fa9000e0e740d7908f16424694080832d17660e340f981f1010205a40f7830b058217aa185c5a707da08443759275163d07be1f68211167607bc48393610a7107be36f8e7e82030fb437581ef055204043d541ef976600dc2c485430b621f843f18fa9000e07bc1ce838d03e60c2c76a82871d1d0c2e040830b01021b7c619933e873b46ac4dd41ef834e040c1ce40c780aa002c8e6816b0b12150c2d887e11f5213e2058c055001602c41eb871f0b12150c2d887e3000e07bc49b892d035e4d24063891512760fb42d3873683df1a648e681ee8e03289438089e28e3f02c449e816b0d33034c1eb908f25c246943b2416b89821e92058c0b102d5173608387b5121113e68d589af0e02267201bc9c7098246ac1e8803710464dcc535872f0ab22a7c42081690802423227bc5b10fc23ea4378431f8b121eba058c5430b1216c43f08fa9016107be0f789df0e02288a0f7c5890a8616c43f08fa9255102c695480b082d729140b589c70f0e29120d4c3e90f5905ae3b38825255104be1dc83ab06d1039e98989bc81071364261854301060c7c09787eb016e02e407381a902d61c9c18985cd0d3213da0d4c4d909f207bc0d4831280ab002c02a81070a861d32367c5d11bf91ace1c6888c8d23162441f464d8b124da22b7c1af0c9911f6005810680ab002c2b78691246e29cc2a184c10d9e01549098a1880ab48dc5398ff3034e27dc1d38a57098216b43f08fa90f861f7c3e388db01a64b843a8822514de157423d847d0dee1bc40b48cb112fe13e41cb869700aa1acc38f83128ea33ea49708a6f0dee13643a846cf80161a4491b8a730f5e27c2348c56f0016162c3ad84c10d22150c36785ac8d23206c260858b0b523f14330882f10621cb43df86910b5a285497083fa8eb7162c26087a50a861d6c2d689e324ce1f7a3d2c9ed182a294a15cc3270571) (ReplayFast.packedGroup 6 0xe441d883a7154227144bf81a718fe05f61b4817d0af512b605d850c89170084003898c8387040c2d289f71fe60e9c0df81c3095a122c329861e872f213c562874102f615941cb442193ee0ecc7f98a27238a10822ccc58b0cc247d22b7cbb907a60d022aec5470dfd153e1e989f7063e0ec487840fb9f7e47dc06780c901f508fe11f818d047e071404981fc8a871ac454c87c912fd13e67e383ed072213e42eb871d19221bd435088048a431ac44c044db965e136a286d279066a16a4833434187221aa455086e90dc60d0494544f987da179437a818d0f65136e2c4810688cf024c0fd8738856f0f2c15b42cd867a09b457c81b7237900f61e5869b23ae136429e91da800b291c2868005065a285a002c03d0662001416484f8800b00f400284db0e260b3479a82cd000a136c38981bb254a119c88985fb09a2192c321852102064cba290c3cb0dee20647d18a2f14ea47fc4f7450d807a0acc2e884f9800a1c4c0ec84db07263cd2203c027080d1376008800d03ad0a6e09e8fc6807b4b6c01e406f80de0a6c14b829918e50a6e621829b1e5d01be7248e6b0546304201ec00509b600f419685d100de372a01ec03d09ba2e0c0028143227e07641c9889a89bb001426d81d9007a137419685d10726372a26ec00503b2050c19882c7072641c2013c4dd004e030226ec44508a2114c629403d859a001426d803d1b9512fe6738cd703c62f6a217cc6524d210fc62c4407a666318a01ec03d059b0014037c1d9072500f608b85d1065a0b3416480050376076426d84bf222617ec217864b0c8200f4452827512be07446a68d671902350c1408be9027a119426e403d800a0cb40ec803d1b620064006806f03aa2154970819a807b1b4c00284db080e226c2768abb08ca36646e08d811b8e370c01e802e880f1b4c217800509b6076444d813d08ca025427c8225080d13e608b819f20c62b1446f895f1a9a359c64084dd994e42d46b044bf8ba206ec25f44db871e291a25fc32d059212fc7fe806f20e112fe164849e88cf393c798846705363ff40378c4a80ab01543e4870289230344586447d864228ba23dc1050c1a0c42203c1d9033e101c6708a4d1371109e04c925e847f48d461d80f481f718542b18561204208fc1d880fb01ea1c1c0b344218126185202ac58f00a9101e0cf89d119c11016554882d0f1a1bca1d5c1b7230e2be21cec59314f50c5618f809306290e6e04c8202872b296c0db8a78870b0cb4154918c800b0184002839b0dee20647d1839513de0e1490f8a2f1ffe29c454c8a54872b0014030839b0dee20647d1859313aa487c32b8a2f020a0e54196831114aa2a641ac8a70872b0e54002439b87960f441e78a4713922a2450b41a9865a0aa40d4439781a603d42fc81c302350e5637d8612871b03fc01443858b1e4b745384381897212f407185d514cd0dee26c852086b31f34642859d024622ba1a8c4d10ba90c7e4fb8ff3076606fc0e18615053e471218acff3020606fc0e182fb853e052a13cc79508090016030800514ea4b6c8e689ef145e2954136832105f60d648e685a3062a480c7f382750f4e09e218ad1cd145e0c847dd8a5485f7018453a8005239a4b6c4f78a2f14aa09b41c082fb239a28bc52a826d059e0c540498099163a218c0a48a6716ce12f431b864b0bf63aca18aca550722291c19e83cb070e28bc13692db13de0f8c18a8a71067a4aa440c878906f6069c866831f03f90c5613683e3041606dc18a878a863f0d445364315864209b41f181b706f61e3c3c8872d0ee2199c07182ed029a0a5425c8a670c6e19f217dd1cd145e0c8452a826d25b627bc18a92d5063e0bec1acc3591d010c7e5178a5504da026458e8a67209623449888a6c85f7168c18f864b0bb2190c33182751cea2da460b9113052e134417d8e1f02aa38a40238204863f173c30385fb19390c5601691cd145e295413692db13de0c5418f83819b4a0d6652a914504ea44ec1398a710c4e134403c81b714ce18dc6bc431f87a62a248e685a30dd60b3c164828721a2161418f864b0bc21764321866304ea15f41ac80930132218c54e4359a1a2303c88984d1249e080c89484ea863f173c37a85fb04ea0aac0468c0e862b4a246e58a5525124734517826d05920c5432585d9231d0c565178a5504da173c2fd82751d22303c31b809914cd0c4e09c814721d909361568648800b29d450b85d1062a0c4c4e4824d07d60f3c33790c11fd20ac436086d50d9a0bd437b882110461dfc397821902d20ae41028a47011a468c5d5800486270f3c70789ef14aa0f7c90a90c11fd229c435786d50da61b340db83130dee291c9448819067a3cbc3c48384862b28bc52a83dd142e0a9c1e786f7103220843bf91e5016a093496d91f713de46045234313a3ee1b2499191bf01920c2e046802885fb02647dc408f89a2023a17bc0e31a9607f2157c4bd20290aae0be818d00510a562688420851f1da457c428785564712126ca17018a2722125c24b049a1e4a128c4cf0846171483b40e581ca23ea11ecff3020642dc119d0ed2232438a116d271204507ce2c7921e81c31c4407041f188963bd20f7c1d11abd072e2c9921e836b0a9c3ba41b18afe14320c9c3ab055e2dda0b5c0bf1f39056e1968fca8283038c88241338cee381a095c3592235031e214824e8183))) (q (q (ReplayFast.packedGroup 6 0x69c2a18a0922f61d743b0875f0f2e1f143f084830b590afe00a8a19228e2922122cff3034e272c2a189ba842f284c1748a508403137473b900501bd0366082814a819f063404b8204816f1f4c8d5405b9fd601a200ac347002a06640348589037e016c05b87a30a762ee44f540b780b60d1c00a806913ad016e1a381bf00b606241ea801502020f8c1058391016e0a9c8fb80b50401016e1a38015037e066405b80cf0a76016c5dc89c480b70d1c00a81990a7604041f18589037e07641e8805b2045033e1a38015033216242d887e11f52408c05bc347002a04040cc81bf016e2ee428a84ac816f0f8c15f81b71411017e31984b680b720644118fa70e5e08dc7d3820b0472092c02f4015837e2ee406c81bf002a085c7f5805b13ae27ac05b89ec802b3fac02d89d7122a0d6c19485890fba005202dc1bf01b20e440c483d500b647dc06480cf048a2ce4046820480b706fc06c858d031212040758107095e016c29d835b1275016e2c685b10fbe1f847d38fa915f2016a257c92101762822240c58d0902041c2578d4526b216cc266893a895f041c50c92451411120647486cf0b1a28645098921099a151c2d98481142112b6509853b142912062118756879b151c4f440d981b20f347f589d6879b03643d489a681d70e441c186c3172a19ac33285ed0c56288437240d99fd60364989899c81b30f3498980d901d6272a1e6d313242a036219dc7cd0a06189c23a42bd8f9a1204281407380e64a020dfc1bf068e0c3c15e91cd000e0f34005833b12ad0c2e0db87d8857b06fc2ad8589000e0f3426085b30fbe3e9c18541bf879a001c0df8589057903ae2c6902301d64da219dc33b131106fe003800b037e23a44b2448b8f9a468c240c6310a69118625a8893203212d220ec43d1ecd0f9677a8f870cea3e0a1e6c3471fd60c3a1dbc5d30b9e1b2a19dc97d248a2632187c199025a01a40038589061e1afc4a7430f92ae0f8c28a85a915860fec15f81b712f90c2e4ab8af912f90af646589628403408c1e7820081d712e47d480ea857719845d2428b81260c2a11fc04704050876153831d0d1e408a100c81910421e4c3bf833b17a60af20e9c01f12124c4c4904199834204b403489ed0332163435f89c683331634083819909822a248fb8a7f142a02d453582a7063a0f3c909895909de0aea0dfc00712b9068609680690342002c2c681bf042e074c01086bf1395074e0df800b072230ec1f1858d0d8613042d987df0fca3e9c3968237034e22ec29a842b03a60a7c14382ab0052024c10041d38d860e442e881d30cae198c31586e50c6a0c8434041d38d8616741c883830e1e0ec41d383b3172218ac127930d0dc906fe2c6801f108a232c49041298a2613442b98128834306844ce83d1001613049b991ab0ab2208c42087bf080216d457a938f13d506860d082170015068600f92ee8333001c4c4417d89be167421184d1013211c4205885b090203e4257412d8202288a092cbef0dbe141205dc4cd017504060808069025a27740928a890f5226ba092c9dd0ab605f449384cd024a28920bec1b7144904b603489dd0b1a4b949b941298132118204dc5e908e9017e02f809b04390406034800712a6002c4b7858d156e1f7c7d38af912cd02ee0db812480d301a408080bb144608fc5128a2d25b628c40948589098217c454c4129847e28b41c885410a7628a417e8a2a8177040403480bb1445039639491aa8177249c0728a31025202ec096412981ca28c449389ff025204b63a789ae82530394518858b124e130c1ea8229109a28ac083853b2425039649380e503410406034800712d101a603492db025101a6094806914923f142c588310f7e04043628a0709824b74081831f0b5a29140688541052a2902094c069125a04a40808069025a1e6446189b4825b04a4034801f149248dc26693291f8904a6034892d00d20c6c503410180d202b207dcb4119b62da2056c00712e901a603483ed13ee03ec03484f9015903ee056806924f20cd45978bb301ca2ee41c88fc701c6365c6d680d904da0a2c49b812d141103961c8818923ee1ecc01f8204815b01a496d80ac81b3269c4e289c7016f408c7ef9358815b01a407280ad211e007c1f685a724ea074c0ae83d31f8e04248d28337067e156c2c480b70d5206641b6800701b22e3496988fb094204a205bc5a907f636d405b832312120c3c49d40e5800e03944b140ad87da03ec00f855b0b12001c47d84cd0b661f7c3f087e50f8e3ea439686f1015a1a5432b8b0b171a1abc3648101090e177c0d391b712fe3214548898681f7001c9714069891601a407d8391047e05f44e58a730a9e28645dc83cd018a29bc29d877882fb16a4389823f246e0e4407d82110b5215bc08185a513ee3fcc2a783b1074e0edc0df817d0972108492a80df090212cc2ed84eb177d05f61f2841d1f8a20c43df85ad0a7605f4509441d87ca28540bec31d0b3101a6245817d1282133420e8af31432007c91b806882fb12b400f8107083a11a449b8fc50d6220b4395882b1f52007c08383d3072216a4389834121fa24ec34a897f1922069c440817c895b1074234892122123f1220ec4ad1396162c48483910a1a007c4e389bb15321ac441688310e561efc26185ad0a7616944e286a9033210747d8450d8636269a20ec41d138e) (ReplayFast.packedGroup 6 0x2da40bb91f90e850a1e005806904f206642c48ab70fbe3e9c1434199801606642ad803712e90a1e2ad800b025a211457c8936803f26744228908801705f40058691020d002e005801f006d09e601b801512c223e441e895484df09e40bd86b504de005c42342798e82175c1d883d7044a107c7cd426f8b4a061c0bd86b5090e194a113c2eb044d098e35790c8836b082c0da4227867a0f7c1d5421da0de098c1134195871206520e9c6a10e7506561f182cc82fb05f42c680b70016001c0df8195107e25e20cac0b7037e001c0be8195061625ca0cac5f502fb02dc0df800b000e06547f592db016e001c094800b0d2205f44cc419592ba1a444aa417d8016001c010896e82530a1c034895481cb07fc101808d031d016e1a8805b084d02de0ca87a9032a00dc13c832d052a0afc05b89eb01ca1454094819913d2277c263854704dd039614a80b713d606540e989ed0a76039205bc195052a0f4413c8319016e18dc4f4817d04390afe14a9227006e09e419689dd13e21a4c0ca4295806e09e41968319032a4b6c4fb825b07b6134415f8599052a29a215fca29052b18dc05b427984f204141a88037062a27a413c84c1239a489c4f88195235620644118fa30f7e16b42a089ed13c60f841784279806e0c540ca89dd098246ac40c882110463e8c3de87bf1f8a27c413c89eb057e27a409489ed03a623b213cc037062a27740ca91ab10323e8c7e289f110461efc26083d126e616d40e981290b460c5406589e90a8227b486686c3110a43dc0688093029612740aa425b863e03442104245a096234210bc14b02f606a6065838c8343139c42d4195806e065412a839701a62b14544838507ae08947fb87410ac605a40bd81a10b1a20fc2c680370196130455b80290fca03fc396814b052a0c6452086370d0506864ef89dd13d6008412284c113e227b412d8513079906560d081a9032906860d4899d0b1a00dc4da81a1156e1f7c7d391cd03322be44dd41a1806e26d41e981a9133a16342d489cb0e2606841968ab70fbe3e8c10b8279138d06864e589b5025a06640d085e70a760d044e241a983524b6c4e541a9806e06a401089ae85db109c047829e85c73e9c1f1820b067a199c3c982e305da19fa178c105006e0cb443a865706b20c42174c32d21c904ae1dc812a858b49ac16242df89a64cd215cc58d0739065e196819681fb0cb407e4287868e0c3a0ccc347033104061a381008197032c143400783b2001a106c561041907260e488c6856b02fc15c425b8aae0c0211fc23f0409016e04c823f110500de01b805b13ae163400a87ee806f016c01b84c126d20c142c680bf122908769b981d38b1216344f64037806e016c2e8821d056a13046f883cf2046096c41187bf09a2074a10ec05b043a23a44f641298b3e108c2728128857f12ec20188870ab2122215ac18b15aa42c402580c911ba2214288421d898219320e9c9eb0aba27a20dac33d074a2be201bc1b5006e163400a873d0fdd06d600a89b5134e0f1c851803780b626744eb87c113ae031401b41958bea2672073cfa71f461f9c578405b8982016c07381951fd60cd493c85a91b660fb42eb8fc709ae12845c68734832b06d40ca80e700b6041c2d081c5210e3ffc0e984c30d5e23244c041d380b60654073810706ea074a0dac05b032a039c08383750d450656073805b0b5206d4389821d05be08a41d3818b09ae16942eb840b012e3ec42878205093a1b740ca421d836a0874073805b04520f142c482b5243e3fac48f42b581ce016c90b80b504520f142c4877b1fd6249a10ec0e700b6485c05a8925043a3fac49541b5836a16247f58069057e133415a85b2857f0afc0da8feb05d211a44d242e982d608b44d642bf9fd606d44d5831b136506d62c480e71fd606d415f8feb00d20f242c480e705d2487c48f42e98b12123a15fc9250cd2087449541b5921e240c3bb890481cf4b6c0da82bf00b64b7435280e7141506d61748feb00d20f2c2c482bf05e206d490f89fc836b01a410488c9036a2892178d313141d0ba67f580690796162415f805b0d4a270490f89ac857f016c96e82e91fd601a435289c7057e162c1e582f1243e2812178c3e1041201a43ba82a714590afe1048a1f057e28f2174cfeb00d20ba454c833d07c21ac4416878d1fe6069c1c4837e85d33fac034805b0d4a272c1048a19057e28c202dc05b165e0bc417481071fd616241ad848312750d6e1ad892885e3016c59782f080b70f5402d8feb0902162c1ad84838636284a1adc35b1405120650d831b14750f567f5806900b60ba44a589231252162c1e3921e80b70ba41ea8feb0902041c02d80d7a46a071442b8011030e15c406b448180d214ec5f843d585d20bc47ff854c85e30ba40838feb048a01a2174c1c300b70ba402d84db05e2284c02d82f112761a1c4e282f185e22cbc17442f19fd601a402d8245020d0ba61ea82e91fd601a424082f114dd12061ea805b12750f561748feb104e01a2174cfeb00b626bc48484691395091643e9358842f272c54c89ba80b74b6c1228feb00b64b740348a6b0412085c5374245938a016e02d92dd048a271a15fc2a707ba1dd210bcfeb1456294410b924a80b7005402d82bf1fd627dc96e83db142a28b43568a52857f01a47ff8a4480b708242c4853b09b20afc02d81731fe6)) (q (ReplayFast.packedGroup 6 0x46c2096cf51100e3e22094c1452539046e1988350804705cc26c8022803b4e2400e802e806f05cc26c91d91032208c3cb872f006e45e208ac4d304b504360058107041e04342c180e70fe5043600b800b020e043475d86c321820302086c007002e17442fb8581205612e406d82a5021a284c7068a10821b02fc8118aeb1bfa20843bf872d021a298c194844b0d05043620182b5148103a600385f681cf0a2413240c1800e32ba054c007148e29b48f08a54814b12640bc4027880e009c05280c108923d32052c455263d018e0038a1704b2291a01ec007142e0c9449f401787ae002c083820f04521d0401c82a900c616542c082531f3e3aec2df8f9b002e00640e380b510ee05a41a58183007a0f6c35780a90cae029405686fd10561ee47d492a9148240a452140ad94ae29242b68a6e814b018c129800b020e16542c085bf0e8240ac00b801910ee0f5c7cf80b5097208a4496893b12720f2c4384063800e00e4005810700c61b0c1eb8229014a1abc2fb80071266253448d89490c1e2aa2031c00b020e00e43a0803d82162b5c442888b005100e6137800b020e00f436183ef0016041c01e86c307ae083c031858104a6006401c87850153071c2ce85bf08560fcc36a857323de12da031c0070bee008201ec00b020e216401e859d046208ac2b1852f11be12741eb822503ea3e7c1b88020807b002c083874107ae018c4428535245e237c7cd842b0029008e34d84f2802b061c0bd811a8017001c005920b021a001c005920b127d002e00580ad125a005450381e706522bdc06d8637148100562c083d71f3e3fdc7cd80b5148605a426c80db148214f42018023055d002e05691b3015a160400a803d0db6002c0c983390152062c11492170a1e0e9c57f804b20ba2a9a054c0ad1d76002c2c0821d0152036c152811481530ce42e880e6807b02b400a8515001603a47f580a9054a00f408ac5d1255220647d18a99022a293c528853d1e9d02a60c5921715fe02a201ec0ad01d2002c75d803c815343a40ff932103ad00f65348a6f1282286426583cb080602fc4ac400b81d202b47cf80b51fee00540548ebb007a002c1e592a910323e8c54c8115098a2562074c0db0159002e49b800b122900f67fb803c81cf0ef450c40ad800e291c00380ad142e24fc41b80bf0efe0df205dc007142e0ca42fb85d1017e1bdc2628af715d6208431a84010efe4304158918b0d9a095c17a40ad800e005405289ef0796001c52a828f0ded0056056920b002a288c05680bb0b1e039c3f8910124f212e47ed40e7817602b4905801501ce0ddc4ef40e7815a482c00a892c817702b475d920b002a292205bc007021902b6003801500ce04340104067800e291a00ac0ad1d760054024c9a9144a2a64518401580ce00540568ebb009244042c08c2f01b602dc114818b242e0e9c57f910d0bae081402586db0a1d02de537893b02d6284a024c0ad002a476440f87c510323e8c34d84d909da019c28a8ebb01b601240b48ee709fa14f408a8a9914d101262c080db06960cd4880859b041e43a47cd8aff074e090c12085d70dde125c0248813240609da056c007145e0054003893f063609bc50b406784de005201bc69b090a161a00ac067002a00dc1e584c5255220843de80db145202b493c833513fe19542e88af703e22baa056cf9f1fee02d41578a2a80cf019c01b83cb1d7607cc4f84067802a03a401b8ebb015a02dc0339216816f49e41bb80b70d3629ba05bc37715d22862056cff706ee00f6537858107ae3e6c0b4803d01b629a2033c33524f217445e38cc2802b24544938591006e0f2c90f8014806f001c4f78007145e001c105802101d20f8c03383231fee285c15382b70ed600da033c021000e03a453691d910323e9c01bc66714a90086003893e803f001c4f3893e802b3aec4a0400b871242b2003c01f1fd6001c00581bf016e00540338915006e278a003c00b037e001c05b801500ce4914010874f1375005600a89f1001606fc03380b7002a250405d8a568017002c05680e707a221cc03340e78016001c4da403787c21ac42668980800f001c01b406987ae056a01bc069022e007c01b812d025100de0738037037e01a408b855b099a04b44b983e10a4104b645f80e682533fac13c40e7802a263401bc06901ce007c01b80a500ce162400a84cd0b661f7c080cfa32659039e0348067020249142c480150b5213349a885b30d5e1f7c0738713107e28fc27b8391252904060338589002a13342d987df1f4e2be452b406982fa23ec00f803700ce0294010801512810086010891480cf00dc05b855a803f007c0058068803f05f400f4021a48a24da00fc0150042007c4f8846913b9008600f8015123a0084489401f80ce0404422801e80cf163403388450251019e2c68067025320fc09640678b1a008400a883f1269007e0338015825206fc00f86eb002a0fac5d882a91fd2430433783910d821b3464884a9062e43ec8d182028253002c09489df003e001c4ba8b9d006d04a60be800b0b1a24b4266883d0b66281c3ef855b1f4e2be451f401f82fa001c0cc8589001601a41438915099a16cc3f2872d0fc23ea43ef87830252277c1c8812d0646200c9b9801f07321bc434181890d2a18d42d18acf06d61b2409789e3066e0ec413682930c6e4a3474080e313d2) (q (ReplayFast.packedGroup 6 0x45dc0628a2b0b36046e2698650818b3fcc96d812b22ee289408d8969146203148ea8a2c818b45dc08d896905ca26bc1e8816f2356208c3978219016a031426989f702060dbc5cc89ff074e0ecc0a68565254a49940e4412b823645dc4b48a2302e228941c591e08237134c96e811b025308f41b7411b89a6096c08191770235001e104800681db06b469d40cd899e07c202fcfab2355014e26292bc809b45f449e40258b1e009201bc48d22e24aa201ac32317b100ae15d8d98802b013c806400787a246ac4248fed103200d47d3824b046e03b411c4001802a032c026805f00020c54029800702b609dc120828f00ce473415c83d1045200dc4ea82930cae1c540398202800f03341e9800100a6017c0268015000e0aa48e681050c3a1c4c0a580b5005604a47f68230825318cc19988f724a1001e17580cd00020c5402f804d02523f9c3ff8275048a06ec3138b550512001c69d412982520334000805f002a0994095814b16d223dc31e914d0c4a073a095c0cb01fe0aac10241298002017c00a8153024f08fc0aa40cd80be005404dc0cb0135000602f801501960014000809b85fa134444182ab031a109404d82148003001402f804d002a0914000826502f205cc31992408003017c00280cd048a0f4c00a80cb16861b641018205055601ec093835706ce40440e78000824f0cb400a805f04061ffc163889a819b017c00a80cd01cb382c6e782a3180903365a18e1281530344093405f8196024c0468099002a017c002814902860f4c34f8b39048a0d94164801a80eb12f4097405f812609540468099009a0054065805f168601d40ad82eb0d3e2ce41e983690db236fa03ad0d5055204145538311074e19b480882d680bf032c145808d0132013400a8075055247340828aa70e260ec41d3805f01521ba4373911d0d12251418840a9a5fe059c1668169031e02a202fc105055215ac2b984e900be173c0dc842d028a443a02fc10508f6183402f407584aa0264026815b048a2bd400a8b1d0519013600a80cb0b3a01341cd80cd051630ec0028074819b0054101804d802a032c4428093009a00140c68204809b032c00a81c7110a024c06881c105da052c0828205009a0b640dd8ffd2226088a00cc22b04da0a9a00ac015070e006418a839100a6056c8e68277054e0a3c03390ad0451014e3a0825501a60f5c10b8224805b0ebc33b86791f2100562ce80cb002a071c0fc888503820a7c00c82ed02aa052c0958105005a09848a282230dbe18f40dd82eb1dfd00b60fc81c1038e0a7c0fb85dd05b200b40dd860521ee3ff490c86c3062d005600a80198722001200ac12901ca167406584d103fa00642158493093a04ac0c780150b0a0d2c066401981ca0064268859d0a62139c02980d905b204ec3ac40d98376444c5f740538b3a14c4273853500a60a7c06c827a80a716742988563158a15dc2ba8573234e07f407f9287243a0f4c1aa8307237100b614f802905b2201c029401981ca16740bd8019005a0b4438d814a82f703942ce812b03fa38a47fa91a7009a068c2b18ac4825710ac24e82fa805b0394065802d005201340fe402d805a0f04094859d09ce04ac0bf817b0b0a3fd4249857c825703940fe412981ca032c0aa815301a2034c07f8029005a04a41e081fd09ce05fc2c288bc825303940a9810502aa0b4406880cb01fe00a40d0914506a22fba072c59d01960264046828b1876139c00282bd06a2039494d829d08c1039604c80cb051630ec04690b90126139c2e3859d000a481c1d48ff501ca0d4430e82bd0762095409582db0a1e04dc2c2830d0e62128c1d781f3053a3bfa072c14509ce024c04692070b8e0ea409482da80eb032c04988850516139c7fa87cd0196024c44280e50516139c7fa81ff04aa16141a8808d005a2d04935857d00ea128c188834086a3129456b41f383e60f9433b84451ead07ce19081f286830b34192c2eb1b5901d6273817f00ea16142938ff4863f07e4233428d85d60a4c132828f0a7a0a3218bc7130a710c3e0e58228861711ac0228414860b112c7ee879c860337ec28d8de485e30ecc94e8182800f001c1ca42eb800e11f2002c00700090186003806085d3001c4af42e3800e279a166c00725110afe00390a68577001c50e42b7800e1f6a15ac00712e10abe00389be854f001c52a4295800e2982149c00714d90a3e0038a708513001c4fa4287800e268a13cc00713c109de00389ee84df001c4c54265800e299a12cc0071305095e00389d884a7001c50b4241800e2722118c007139d08ae0038a2e8453001c53a41f3800e28da073c0e71f5d07c62c985ca81df30140778e02815702ac09b92a683cf16047df810c83af3efc00b41bf837e41640eb810713da271c2c983d126263fb490f8a15016a0ba451641d7a48a2a649ad899c837f001c4f7924514e1066652b89bb0576278a0c9d2df16d9062e26790f2830f1c440c383eb22b5061e35e920c83070e9c7db417d80e210b20bbc0071b8e2fd4697820303c601820b9cbf51b92115c6e3415b800e056c4e48007145e29c44f78005148e295400383c9235620644108fa70e5a199c1c082e282d7001c0ad89ef145e29c42c889c9148e0f2490f8a74806f082401b415b9fd6001c52a89c9148e082400292db000e28bc5388a7520ae0c5450b412f8c6e) (ReplayFast.packedGroup 6 0x3c7a052c09b087631aa04dc0750112114421c8c5c81131154229841c80ff1c442f2407982de212203ac42f24d2115c2208f6080bf158c8594049874e428200ac605002900ae09e90e30abe43b2011c0230056052409e8b9902860cb440a85c30e224a943c2889d0035008e015832d00460a6c3898b1d04560bfc1534023865a08ac011802b0292050c09e800500be0124196824104ee0f441f191ab061e212440c85a316ce05a40b78fa7052628e414784c900ea384c00d90e7069901d632586ab0c0a143a02fc3d301962b14112864f00e2438a024c02300c100ae01180610092134c2e1871100920dbc26985c300be00ac19680750dbe10345a185c50296450a03ac32d0092134c1b7807500f2008c2cb8651201e01fc02f900906ba2fba03fcfe7202e1712024c07900ea017c0158023065a01fc1ae836101121c4c0248539219e1b82024c713227e0122044c05f00ea0cb4011802b00f201fc1ae83d30b46026c9b386df112e1c2c090863d22260ecc2ff82dd028e099430d808926622ff204dc32d00ea01e4011805f005601fc1ae809b04e62fba04dc05f00ea0cb4011802b00f201fc1ae809b1fce2fba04dc07500f2008c80785a30dd6017c196802b00fe0d741e9826502f24e0c8b4814705ba0ecc1df80c5092a140203fc07f25b6168c15d8bf51b8e078c697841b03a23fe41bc842b04ca4d9c479407f8e26044c3548363201e03946d880a480f301d402f802b236a01e4973835d00fe1c4c089407f80be01d403c835d04be0b2456291b500464b6c126807f03a2026a03fc6c7041901e6562805f00ea032c327802b236a008c03f809b00f2029496d8bef03a24d9c10640a58e26236204dc2bb02ed01fe06980750196017c32780ff029a2b142b285610ac6060493991b507a600ac011832d013617e41f980a500fe3f9c8dc84b680ff01fc24d80c50766036416e40c58e1e1b5438640a58e260ba46a0409b80ea032c02f864f01fe2b142b285610302034c939802b07a6008c196807900f612dc04d92db11324a9416e409b97de4d9c106863e80eb017c1e991a1015a075402f83d30056008c03a835f0136051c354836d0a1e0ec458189f72102445a04dc02b06be026c1e980230d520db47fd81d1216e3eba04dc3d313ee040c1d8814d0d522d6a03ac0ad03aa017c1e9802b00460cb403a926b058e0b24160914f04be09741a9809b029a040c0d4821302ca0f0c1f781d10b46093417a8383018e14ba04dc023065a134c04d84d300561b7c38992db049a18fc1328383018e05e203ac3d30056008c196807509a623442c2809b0dbe1c4c1a586db25b60db431f82650776029204dc7ff013501d6011832d00ea170c89d809a80eb0f4c011832d0db60db41d8833f13ee459431f81cd08560d3202fc023000a46d42cb84d30ca2017a015c02309a200ac00291b50b2e1944030805f833e0e4c0ea402b80564d042b484d121e6032c196913b00be053408180ff07de01d405440b383da34da054c125113501d608f82c480bf00ac9a085690ace134487985c307a6032c19680d105860b1c09c8313102a1e142128417053e2c7c23b83ef0dbe44a4892402b89a2008c196802b058e04e402f92db22761c4c282405fa276226c5f786d7170218fc1748d2b17ce0a04694402b89a2053408180ff005601d415d8ff900be0d74092405f9a5e0ba4955936115c500ae03a80a903aa0ad402f802a815301d404d87130dbe02a423a92ab09560ba469e8d350ce634e2056c4bf015a076c0f48d36815b2ff40ef8be6815307448b284e70a25026e6788c051c0636ac0f482b500bf09b412c404986ba1412011c0b300be026c000805f0166008c012d3410ac6135438285c28047017c00084d5065a04542e191b502b602cc011820303fa1b7c36a816921e60fe40568049009e1d540cc80a90d623842011c00100be4d048da85690ace032c08a84d50b86056c059832d0632069c26e90b70052058c0ae8205070e1b7c87983f907de1004165814d01c601240cc80a9004600941d19054815306fc5394025804a008a024ca2d0092288a011ca4914de272c01191d881370e4404d40759fce3b7c23a405f8002056c0598319236a031426980cb00be27142018075097a188c34d853d136a271c1c888d101520e8202fc63700bd03168da80b3065a031426989e91452270c09583e3103221247f68fa7016a05a417b814c822b0454000405f897a017a0b5c22b07c609da0adc15b0afe00020adc36f000102ce000813d0286052404c8093011a05cc059828b02b6063c2bf84e32709056e09e81490002056c196816b012602640a184110292006a0b9c565225505c646f902a82d74a94842415b80020524879414b8f0a3ef45ab88f706260d5a026c5810016013209dc32704a504be129831d0455031602a812f1fd627dc96d80011fe6070c96e83b1074e1c4c2e8816b1f1204ec1c880c48277063435b819108224d7a062c2670409015696d826509a63fcc53480c50cc204ec4c2805520f2298c8f889c302de27dc1d983a7020645dc83b812b173215941e8882110464a943bf872f253e086450880b505ba053402181c880ab134c527859b14ca01543288a628277099452780c514d219847f981c514ca1c0c415877d038604544e1929f142104be26992dd025104ae8d589c2818b))))) (q (q (q (ReplayFast.packedGroup 6 0x1b5c46f41f183f6000c0ca815703f216540f8856311be0a7436b81f39c06377c0e48e0a83e306540fc8003028a01c408b809f007e07ec0ab869d009a45f436f86db039a33a46fd8c891bb602ea0abc04502ad077e0ef81a9039237420efcde3032637520edc6d102e9065604c8195020e01340ed81df139649144dd41df813206540ed88c303bd079e6fd851d1a71077e083838712820e4449b90ad1259076e0c58002832b000c0fc81678a2e4d020b1d341099e11fa0a2c5950a620d242b185be81930f4c16d4089811a0264269836f00be4bfc14580f904650136001804d03f616047cd83a921d20514064805f0111013600181fb21d200fc0b1810d03f2002c57f804d020e027c1a4846320b104fe1958321124d03d62cd9021076244dc049813f01ea017c0b3417f8b3640841d8934125da15ea060c3011a71018e319923d050500f6142860b030204247508ee304fa3952001c0030042000400180210722336c002825300c60c9c6bf4003816e000c01e82528007000c17186d5218203a2001c391022e03040bf8241003208ac58e82a703f207ec1c38067067a2c648ef8293000609dc0ca80e7020d000e08b908f000608a408386b11b561b5401741d7807203a20e7c01d020d00de2268036839b18dc01b41cb889e00da0e4c44b006d021e0438036838f112401b41c5888e00da0e1c453006d07062a28036837f14f401b41b9888600da0dac441006d06a621f8036834710f401b41a1887600da0cfc439006d066621b8036832710d401b4191886600da0c7c431006d063622b80368313115401b418188a200da0a4c3df036900ae0a4802a82ff2b140eb410d822e079a069c117021901a6069806882f714ac346416b8bfe0c2a097c58121d201043fb4109888a00da01ccbb5007103660928db2807304bc01080d900720434137810907e200e6120812f007104d6084826e825f48540978001026904be063816b01b20a9c13b822b04a6019c105833d025d04d606c8393059a001419240d9976a0362062c135018904961988023066d036690a914504560b8417580d9054e09b40928d968223152c01b40cf847647f2037c02301321744067806f22a60fe2067c023000a17441988099022231dc79a8297019e39ba088c63b0046044438940cf8046033c86341798c022e8200ec01d10dd02160428036805b00b477c83af0ce63bf20b0c04703a904ce10281d500c102b60fe80ac817f04cc0b080be826b04d40f685c8804f009c23b803682ef12f401b41618cf216aa0a0cdb91be219e470241339b6e04cc6f7413598c607945f5413180e2124c087842c822343042e882b105e9042e0b7826e80eb11d403a803681d7019c14780eb045103560bc803680ab100c01bc0371272099402a91c714d100de132805514d200dc5328117043e30d201bc26500aa29a401b89c3149e1c4406a8177233e24e206ac05514d2035496d893881ab015453483ed006e270c1e882650ea602f43b1874b1fd628a40a088ee817f36cc3398dba80ab00dc3928117017e01544f440bf845e045c01b89c313d201ce1f38006806f09941a58581006e28a4039831b14220f5c05f89e91f3e3e6c05a80d51f3a15e41f68a68817f00dc51480730636284419184c5177a04c201bc03700e747c449c4037841e3fac4f4811703ce018405f810b0b2e0f5c1a585811f3e3e6c05a80d500e60444254873302c2290401b857c80e716047f589e9022e079c03080bf07ae3e6c7cf8597098a16f41958073059e4dbc5db407393d22d7453483e70b261ff432b8a4f035634b40398ff8817f131450885d1017e408c194881910421fd47d3874b0f7a0e7c09a848d0ab208dc0f18dfc80ab015449c4177832627a2056c0ad00c105be1c7806682cb45f40834163a36a005e905801682b7165402f812282af104c9ba8410829724dc49d890922ae24b2097c32123d9014e1e48052823f16048748f9b249a01ac121411584824c4c12940eba2660a9a01bc479006d030601080a50b06030413780b70211030601080e9023e02942b08563021a045461d818910d2211c07580c0823f0084147811f00420d1c097810d014904be13784fb0526160c052c8c30481026e09780608113023418f407580ea026c04480a518b504e62bf815722e904ae082812a825f067c0ea412b89a60542092c023066100f608b810d048200f43c0872f245100f608b82b3007a018c8c5411f816e019a08ac11723ee0432089c7bb009e4d12087c57f20bd0426033829310ca0a9a081c0bd017e269a072c0c70041036605b802081af13c418240bb817a271200fd235003e071410181ff0082042430f81a10e3a043c0c780d725ba4d3a00fcfff038a007c46f8f7f0a6a48d424e80ba803f1b540e29235003e45f42e18563093a3fd200fc6d525ba007a001cfeb00060a9a05dc2a72276031c010822b06460cdc13684c51cf5000e0018241018e00e646180208007031c01080bb04a6218401c806704de03a4375800310ca0a4a05dc2b3018e007c01083cf01760302063c0c704a60364072824105ca4b6c14782a7045a08a2072c0c704a60f3c7f5822b025e3f4440c92db04520bcc15340d99fd6031c09785d1000a36e2063d2db1fd61c4c01182eb1b7d02c61e980230922097405882d4800f0f440e58593000d03166b18c3d03c6) (ReplayFast.packedGroup 6 0x46ac1e888191f462a6453783ed0bae025c2628af712b218d4200802684231a4c537417b852643cc1f682930b360844882908f0942125c386870f02f6008a10bc71302764b6210ac18d006e3d52105c20b18e108360e1819f02123132104cd6f0a3a3dc2025c04b02a9064e7988f0d03263c72100c2bf04ed06661c98d2e828f1c44175413d82c64b34128407980f2018c03884ab027a00fc0a380030141051e03c8063011637f40cc820121aa051a100cf2102123c1a0ccce570212361a0a3c27f1d6a0424751413d800a0542031c13d00c604240cf8f40827b3dd47a7818f1ed101e603c800508da1884808849b21aa066409e814680f3134424d8078805b12ac01641e7800a055203cc1e700f208540d48f4083cf3d3c7c181931ed106666ec81911bcd062624c8c7c82bf331413f8cbe828f3b9477481911de904f6731827d1d79045608a8bfd1baa06646f1411583ce00dc0da8dd081ef371c5fa80371b8103b607681b5006e3d0a076cc610322315a041c1991ed500960128f45189e06d479e4025804a00dc0cc8f5e804b31640c88c62804716e43e84005800a165c2698651010603b4011802501ee285453589c717121d9c4128083004603b47e88a14820306240a190131f0503b6002836f0046174400284d301da158c08081771be1040600284d302c641ec211813d022903b601189d28107008c2e88515041a00940ec81d101da057c041820d004600144eb899d0b02440c0a385c113e208b44f14083841a008c4eb80831fa2040440c4083841a008c28a802503b208040e8808313d614fc2e88d7482bf08340af89eb004a083427d89de82bf057c0024201a33200120bcc00d0859056e06a911702f100ae59b8b27006e0682012c06102b600ac01280048057056c015800500c2080436f919e84030014092800309a641e4013830916a105e61008179035206e4636417998be06347b441238b2a1f34091884a82b700ac002806102f2134c0ad420198e63e0c0da8f6c82b700142e1820d0006056c36f8027233610420afc57f02bd05e6015800500c2135404c85c3029a05e400284d50132008c55e85ff0c0a01d43e6801282f3083400284d50132170c0ad91590299057e1b7800482b71374057814d8dbe009a0a1c1c703863d3a015c00500c200ac0a18025813200920a1c0f700460014092820920f241dc2b38143040604cc0af815b02f2226a0a1c00502e6008c09e8143012602341488b990516221418182f9029a07fa0afc1332036009a015c061041a008c01581430406080407bd1f1000900ae03080f7013200aa0a6c69f07b2057a015c00500560dba07bc061000a04941068203026613740ae80f70299085603c8f52829b134c0a6420d9fd60492104c4d3000907ce5fe81a917f107c67c281891eed06f60de8f511eee071c63841bd837a3d2c0e18c56837b042401b8c6883432ffc1048bfc82db377c701803718090586184855502a903d609b8160818f07cc2dc81f101e902c610680b11bae063c6f240b1838a06846e84079839206447b64029818e085410b802900f227aa014c0c7042e08540ec82e9034e137c98988491fda095c0b4816d016a032c13c80b1037a0fcc0144217818e085408b81ab042e0afc0038294842f0764063803905d1085615781ab050d08366f08dd3032637ba105cc750392315a0edc49d03b508260e48bf683f72d0c0ef41f998e231d40d48c6083cf2fe40c88bf683b71f3424d8310832b000c8e941658016041a0a5cfeb0295055e19189ae8297045c09f413983be013c1384131808a104c2aa85cf02610456369807481eb375c0ab8dfa811316542bf85bf09be4d1428586090db61b3409990f50111030e5fa8dc703c634ba044c4130a0e13d4099406f8b02002c0b240639ec606447a44005800a031c13b40058112018c2768319079e1bdc410872d000a0e1c15d806f00d705dc035400580c6008c2e88089079e1bdc410872d10321f1c7d182a7024a08bc2768319000a01840d580f5039a045401c80c3045104561fd81d11ae903d627686830cf612e40bb8657020a0194258828f07f6106426c85910a45001601185d100c613b4002839100de4c3c02a8f068113008c129406b839a1a0a031c293000a008c561811480a701541bd404d8a6a118c0b84003800607e40fd814b009a014c2cd913701ea40840358e471f920e9c1d983e9008a00fc09281df003e127416a842d24a60502029c04d00a601142088063000607e40fd869d011227b400e86d503b5014e00181fb00a6143c36d813880a701340a5806303f6014c0f9417f91be45f2029c6db13d64e1c22d404d800607ec0fc8099010201340318097072205fc48a899d13be0cac029414b80c6000c0fc81fb0dbe1b5c2cb85bf11be447c00e810701ea27b2031c1950296018c044800303f2165c2aa857f06de16fc08386d500390226022800300e214dc8cd809e80c7018c0a5804d03f207ec88f86dd0a1e0e4436b801d14d6271c6768a4480c7052c0ca800303f2077c0388633085a173c031809309a60dbc044802b04d200f2031c1df210600bc08381e700c614740e48d3083bf077c6f28dfb0322375a0f8c1f1038a07246f641f19baa06046e94157821237ba0a5c195009a000c0fc81fb070e0e4434e815703e2082436a817109a6052a104d19703e6)) (q (ReplayFast.packedGroup 6 0x2cda014c6df0052009c048880680531b5401786db0dbe00540dd834b01d200a40159169013f068404f818d0396375204fcdfb006e375a014c02902b6201c0898107011237ec28c8de4811307cc0c681b91bc500ae056818918fa00ac0448806802b030c06b8015027a048c0cb80c700be1b4c2998050802b045c0dd80d7024631f40cb80c70dbe17ec00a8105013d00560dd8005032e0cbc87685d1027a034c63e801500c214b403d80f502aa028475c8b430dc904e61d382f081af048c06b80b08247011488b40d78012090a050c2350141027e32590c306e5010e0a3813b0aa10096012820d004a010c628818f18b50146002911f00a2054a048c13b02e501a6049824a80cf07040834043804a068c0e38f3e802f051c048801700d2042c02f804300ce1194369852e811b1b4c08540438122005c0a3808d013e010c02f8123000605dc2db409180d2051c036807101223fd42b180fd014b1c5c0ef401780d2000c0a3808d03b2053404b803f008601040ff80a501ae343c6868d110a5a005c0e48d1281af145409c8dc101ae371a09cc1390a5a129478941399b92370c00bc529002d0296001814d008207fc01f80970086051c04681390a521f34296849f002f051c31280a5222618f400b8023075a00cc57683388273010c6c2813921aa09fc6ce41398006025c09c414d80d2051c046809f08da019a034c147011a01a40c984c91cb101a68a98147011a360c6c28069028e02346c180031b8501a60b58147011a360c14c8de4802b064c034801500be051c0a68027011a07d4298807100ce48120a6c10b0da605c403481f5032600548558b4280d3042c03486d9032605340bd817300ce031a034c069029a000c0ff819302f6051c046805f10d2042c1b5820500861b942968ab2840b051c369808b0a5d01a60a681470216017c03486d30a5e11945a14069832605cc0a6817b018e053400181ff032605ec237852d0dca01a456e414d8326053440392ab040a094e36f810a829b08140a6810a84a3001419c424d827a0232125cdd51bc6063c6f640178bfa4d343714001802e0002011c0230001048e0918000818f031c000408981120002037c06f0001058e0b18000828b0514000416782ce0002026c04d000105fe0bf8000826304c4000424597460002097c12f000106c60d88000825704ac0004243a0b60002089c1130001090681f8000821f043c000411f823e000211fd0f3000105c60b88000847b466400040cd819a000211dc55300010386070800080ff01fc000405f80be000211cd1f1000108de8be80008317062c0004233973200020c3c18700010436086800084630944000422d854a0002115cebb0001036e06d800084531a2c00042258ff60002111d077000108865e18000843f16ec0004219a216000210bcb9f000108465ba800082eb05d40004201a69600020f7d20b000107868f4800083bb45d400041d7a3c600020e8d1b5000106be8428000835743a40004199902a00020cbc36f0001064e83c800082e740ac000416f8ca200020a3c595000104f62cb8000827715fc00041358b36000208dc4cf0001045e38880008217170c00040fd8b7e0002075c5bd000103a62dc800081331604000408d8002023404c800501d2378c06186511bda05840c78dd481d30004046809909a60004002865102c2024e0498de10322374a049c19f02123742046c00101d2134c0b9911f013218940499139011a0d44889828b01f201e46b240e98002026400280c30ca216f40b080c681ab070c7c140d382360002061c4d30001029624990ae80d317ec30186e480cf04f4000406590f601945f28bec80cb07a40f18cd880bb1264658402988e60352010d1070001001e9a08001800e01940528021239a00e400081d9005205bc06181d105d20294010800505d60e4c6ac402980ce0294010806500520fd402e800103b2030c00287130072051c17481d107f6356a014c05d0002076406180a5004200140338713005200e40a3872080cf017417580e880bb0174032400180c20294010800100cb02942e88021000a04ec6dc405d814a00848e68006809700140a94019a0021fa401340078c26034c13780a50e26034c15d80c30042001400380191dba0bac07e8197054e09dc02e81ab1ad607441c1847b0c1a1f3487c80652016064a00cc0a5004200141c98019020a03f40cb806906ba430c110920103b6496a00cc0a5004200141758067228a006474340078096001c12040e9814a00840028dbe80cf030c0528021000a0ba40f7405d818609dc1148593054e06ac069804b00ce04d4075840500ba1abc0ee824081cb2074006913881a702940108001000a085a025c0c30401001e06180a50452001c13b4045800a011402540c3814a0392007c00f001a00fc38c40b78f9a2fba052c1d7022e02dc0308165014902de05b822f018502de08b81d7020e09dc15381af016e03ac7f5822b07ba0adc03383cb2552465440c86570f12098c58540c3822e034c07440b38102030c0f080b281a700840528021016e034c0308039020e09dc0d6810b03a206620bdc6050c5104a68a982d90c0a430a05dc293003e02ec49d800505be134c04c812881770a4c08680bb003e29ac1498feb043205ec537858f021a27141088a2a84330a4c08689c50296007c5358a51099e) (ReplayFast.packedGroup 6 0x3402687ce806f00dc023403b84920164037810720fe327c08c80a701e200ec3a281b301e5011e0238c70806f44e4077805b006e013400b804b0a3a4d9c63d405b8036005c02d81070a3a4d9c7ae405b802e315c0f1804d8116018200bc05b1ae6046c6bb80171af6016c6b98b0f162207240d4818d1ada35bc0988bec802f016c6b9807108da2aec6b68d77032235bc0268017223d01c602d8d7302362fb45878b111aee00dc0da8d6d1ade404c072813b07ed016e25c810a809b030c0518d7717da00dc0c68d6d1af620340328060807f147c28c8d768023004401f812e804307d4000401381860934010802700b60e44800801b000a054c03a80770676109c0508b2d0025007649b81b712290066000820303fa006402681cd0c5a01c4083808d0dae427400e408d97de18cc06040718002080c04580b70289006604681670002080c1c881fd02ca4a1c08d8019067602a2026c00104060e440fe809f022a1b7c36e808b103a01bc1009286800301c404b824d012600044f986d3009a073a000c0af0d5e000c12680ab013205940f78001043a0ce42458b408157024c08b8071000607fc0b4824d01560204058832b016613144ce89cb15a6164c1f387fd01c6195c08d81ae8167131405e8e37043502c64248908815f01c400181ff049a013408386e522aa00743e6849e80e309340578071000617ca057c093015e1b4c12680b0815f093405780b18a6a073a057c09303be02bc208841311aa045c1db40ab9fe6449409a9021074e02ac04c800116e502ae09a8a93163a049400181ff224a02ac810801f0e3a04e407d81070126447c369801c8127042c08d8092812b08247b540938126025409e81dd0aaa077c84180030dcd025608580d70126447c083879f0039024e00b823708321842044c08917fe37ec0da8de480b7001402d801a811b04ec0034047810201065a18056805f047c020881726ca4492012c0430aa90026004880f0186023401280990476088c0178dfd012602b2012c009101e02340108061004a030c0858dfd0dbe372c0f281ed03d634ec6008ceb02ba119404a901d008e2c4a049c519094e379a010c02501860014129805a8013009406180050042002435d80c680130024012818b01860014232824d012a024c22c81988127188416c80b321d602c43384021804a030c09d80c9004211ac28486d90215008601280c30c420024064802108e2102c31d800501ae1b4c36c86df0362016c06984e1030a093c32382ad01260a7c06180ff0481034e0d8813b03a2066c1098343049e04f491d40218276009422e85090db20082064c0c300bd024e061800501260b6406484ab200211c2063c0c3000a11c441c80d102510316384890881670b64888929881630ab4064409181221e82056c239020d024e002814e80fb0ce4204812480af015c6fe407983ba103a02bcc01036a379c6008057006e37f202bc1cd00ae2f2c5d685ff0dd9015e03c81cd167e01f42498dd900d2024c214810f00ae404c031818901d21b82049d00b0c6603940094057967e01a4805849d0926043c184901b20263e0c6508d251cd6334c7c98d7902b207a41238057069e20d2045c2030dae1b7c0bf407d80fa01e40a18f4880fb01e40e68b3f00fa022c08790131ef2070c080407d80f2073403e808b81ca022a03ec56500f2073459f807d011703547bc407da02620340734079839a2cfc62a8c73154a17fc20784130276003440e905f092605ca034cadb027a124c27f4063892642fc087901b0159014600d80a28097041c00dc13d0036030c002816f02c100960128abb0035011e26f931a807b00f40238c61033e31a2023c1c3036a3d9201ecf7718e2068c7b540258036030c0f3819702760c2200dc0c3000a018c085805f003600940a981e700a2051c36986df0a66011c099401b80360934061810b0096018c01e800501660544045803f1976435c36f8cc104fe331a025c06300961894034404b8186042c03c8063007a1b7c02590111b0e006c03e815e80d3030c034404b8186042c049806100f2012c0f380f50189024e03180c3000a093402586df024d01e608481c301262fda00dc0c3021604dc00a801a80c7031c0cb403d807a034c0618079016201c41269172807b030c031826b00f2001401e407981a6038c119800900f1035e061810a81a7038c025408d81860232049c0d301ae030c04940d78082093489340d3830204246eb824d00c2034c08481eb19c5034e0848dc10186094a031c0e300c601f406981091b35034e0618d9e80fb012c12680c3000a4c1486b406380c6030c6f6406380fa07146fd806301c6012c0618625049a034c6d0404b8186012a03ec06301c6030c0028e9f02a601f40028ee101ae19e47a640d7849a001486b8db1007e04aa031c0c30162035c74f86272226018a06bc0ed0186009412680b1031e035c75340ed8186009412680b11d62035e31380d3a1ae444c01f83fc8167332c666818f199d028606180908047051c09d84df0045020e10582151f0a072c7a84023804603f203dc0ed1ea2020c638405d87fe40c2014c07b00b900560148015023a07ea00ac015005206ec20c817d0057005c0514029805204cc8b4802b1686009a015c029026645a40dd834b01d203dc08a802b0312080c03080b321b100ae5938a85006e))) (q (q (ReplayFast.packedGroup 5 0x6c4da83cb098a2be40a4876b0ede3ea4396902d23b21a544e28fe90432055c4d78017000218d4371867d0d5e089a00dc005003600ac4d784c50722045c01c81070b2200d409e8081024a0484043811b033900ae1c881172182061c013c6a7269a1ba200dc005003613e44ce401b81ba17440818c8a802f0004374400d800a00e403380608003003400080170111000e00a8056800300340008003000a041c03081c1039a37ea001c0050002000c0b2800d003641fc21685cf0f62027a00dc01b0002000c1c8800d013e0014800849b093a18cc01381db04a201f40248207037605e2013c1250e7e001409f401b801a000400b8091004d005e00180508003000400b86d5001a0014074834b083200ac214842b093a126c00a809f008e43fc0c483b500fa00ca00bc005083200ac0bb800d1bde37b40c68bfa800300340a380170002077456d40018a92000200bc005083200ac04f400d801a000c36f86dd000207dc0ba901302d9004e09d849904210036028804080130f9c0664005818604f40b7800d000a01143aa40058036002406180050026054496680be8027003400481bb0ba20b4400d8005011e140c0184009827a030c00685d10196459c00d80070ad2159c11d810b02de001404780130db21b7c00486390b8a1914232815501360b4416980d1264a2c7a006c01b000e15a42b380c3027a08ec02f810b047e004c0b78005011e005c016800d02a6055405c83f901f2041436986d90dbe026c92c8b39174e037c1f788cc801b00dc004800c806f030c00d80070b8a11940064031800a40ca016c0c3047e006c09e816f008a4034016845f0332090c0828784805b030c022801b027a05bc80685ff000a054c0168838802f0884061823f1fd60024952800d818600140a040018036003400080a2801b003401e81bd002e00c401b8f7b038631d201bc18d030231a2018c03d037a005c0f88c70802f039410f9012801b005c0068083006e00fc6388f8500623e140dc8f6b17920d2c03486e0806331c40dc8f6b1792006c1a5849d0c5e018c6688061201618cc216849b1cd23b0c7c580310c2e0bbc01d403f801a00fc02581f9031a06d47b7404b8096020c1a58063201618cc29c404b955a06345e8403f801a020c00d8017007e14740838047828e421c4038056807f31ec0c68f96806f0034041801b0696005c0328507009e00dc0e081e3020e07e455680630dc100de0418c711f0a06e47b5820700ad0036006841900f6006c01b8047020e00fc9b38f8e808f17fc0a38078806f003420c801b002e146c01b8106801b006c0068037020e4d9c04a4037894a14d2006c0ef006e) (ReplayFast.packedGroup 4 0xc0028085045e06b45fe805d1a6d002e056822d0015006e0178bfc801706fc0184003800a000c030800b020e007449d801b02220154096801500ae00947a7401b827a001400581070036001c08d823102c6108c0b385630216195c071852f034e1b4c06782e7068a245200ec13d000a002c08380030276078400380150aa2015a005c0050016242406d8005000601840e08027027a026407e80151bf9002e00280208007001400d8003001600744844003800a041c002801b003e245400180731211009e4848021803600768d588191f462a6449b401b800a250408b8217000a242401c893d022e08f449d801b125a476440f82450f8a008200dc005047a24ec48483d1005a00e449e8937022e006c48a801d0b220a8447d8391004e0ec45ab8033044a074c3714033800a0e44016802707622d5c01c893d022e1abc17a81a50066206437c86950dd2062c5a140338b2213643e38525048a06fa013c1172446009c03f402d800a00cc115802d01ba174464a8229066900ce002822924f100260048106806301546ea4023824a060a009c013252500860df80528023008c0c9400f801e0042001c00500de02640038003004206540d5402d800a040c062402b865601aa00bc017133a006e1f680e11052128411f4017800a26ec01c8107022e)) (q (ReplayFast.packedGroup 3 0x1a0a000c00703ae002c000813d01fa00540088013800604f44e589af06ee0c6c7ce8749133a269c05a80e300463ec2000c13d000e03f400a800103ae3fac00889cb133a372c00189bb152e1fe401540119186000a007c6af0c6a1a54372400b800e000c08680510016003c001810d00c202b40e0808517f9003e0028003021a0d2c10781e103260044021801309261b4c044400b827a0014001810d0016001c11680fd01d6006c00788a3013a01b4052401b827a000c00380eb021a0184042822d0696083c00081d5022a2fd401490d88017002c0038003000a043403080ad010a070400e801b13d5002e003800a803b) (q (ReplayFast.packedGroup 2 0x46c06c4007800a000c000800900c2131404c8019034e00444ce8af10ed61dcc7d492a9136a0e4419580068013000c262800f1fd600440028001027602644e2899d0016044429f8008801f000c26286fb000202640088013135e4a943308e1701d237ca005ce0301d237b2003c833104a200455486f1001e) (ReplayFast.packedGroup 1 0xc262800500020264003823f0016046c00688c3002d001e04c8011139500160018005000204ec262800900c2002c0038feb0176052c00f8107037e)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok29388 : (runProg 6 (evenMask 217) (s29388,get4 s29388 0) p29388).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H3_R1_H3_R1_H1_R1_H2_R1_H3_R1_H2_R1.H1 := by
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
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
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
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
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
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z251 := (m.upC 5 0 [4, 7, 37] (by decide))
  have Z260 := (m.upC 5 0 [7, 1, 37] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z265 := (m.upC 5 0 [1, 13, 37] (by decide))
  have Z266 := (m.upC 5 0 [1, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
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
  have Z302 := (m.upC 6 0 [7, 4, 14] (by decide))
  have Z306 := (m.upC 6 0 [7, 2, 22] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z325 := (m.lowC 6 0 [7, 2, 14, 22, 38] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z330 := (m.upC 6 1 [7, 4, 38] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z342 := (m.upC 6 1 [4, 22, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z345 := (m.upC 6 1 [2, 22, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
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
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z389 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z395 := (m.upC 7 1 [5, 23, 39] (by decide))
  have Z398 := (m.upC 7 1 [3, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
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
  have Z463 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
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
  have Z516 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z529 := (m.upC 10 0 [14, 2, 26] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z534 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z536 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z538 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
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
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z637 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z741 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z745 := (m.lowC 14 0 [15, 12, 10, 6, 30] (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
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
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z928 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z981 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z984 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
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
  have Z1042 := (m.sepC 20 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1076 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1082 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1083 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1107 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1117 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1118 := (m.lowC 21 0 [20, 23, 17, 5, 53] (by decide))
  have Z1119 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1120 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1121 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1122 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1124 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1132 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1133 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1134 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1135 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1136 := (m.upC 21 1 [23, 29, 53] (by decide))
  have Z1137 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1141 := (m.upC 21 1 [29, 5, 53] (by decide))
  have Z1142 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1143 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1144 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1145 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1146 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1151 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1154 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1155 := (m.upC 22 0 [23, 18, 54] (by decide))
  have Z1158 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1161 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1164 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1169 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1170 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1172 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1175 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1178 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1179 := (m.upC 22 1 [23, 18, 30] (by decide))
  have Z1180 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1181 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1182 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1183 := (m.upC 22 1 [23, 30, 54] (by decide))
  have Z1184 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1187 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1192 := (m.upC 22 1 [18, 30, 54] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1197 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1200 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
  have Z1204 := (m.upC 23 0 [22, 21, 7] (by decide))
  have Z1205 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1207 := (m.upC 23 0 [22, 19, 7] (by decide))
  have Z1208 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1211 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1213 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1214 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1217 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1220 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1230 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1248 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1249 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1250 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1251 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1252 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1253 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1286 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1287 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1299 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1316 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1322 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1323 := (m.upC 25 0 [27, 9, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1335 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1336 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1341 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1342 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1344 := (m.upC 25 1 [27, 29, 17] (by decide))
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
  have Z1368 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1369 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1370 := (m.upC 26 0 [27, 10, 58] (by decide))
  have Z1375 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1381 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1382 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1384 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1385 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1386 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1413 := (m.sepC 27 (by decide))
  have Z1415 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1416 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1421 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1427 := (m.upC 27 0 [25, 19, 11] (by decide))
  have Z1455 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1460 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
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
  have Z1491 := (m.upC 28 1 [30, 12] (by decide))
  have Z1492 := (m.upC 28 1 [30, 60] (by decide))
  have Z1493 := (m.upC 28 1 [24, 20] (by decide))
  have Z1494 := (m.upC 28 1 [24, 12] (by decide))
  have Z1495 := (m.upC 28 1 [24, 60] (by decide))
  have Z1496 := (m.upC 28 1 [20, 12] (by decide))
  have Z1497 := (m.upC 28 1 [20, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [29, 30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1505 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1508 := (m.upC 29 0 [28, 21, 13] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1531 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1567 := (m.upC 30 0 [28, 22, 14] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1593 := (m.upC 30 1 [28, 22, 14] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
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
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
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
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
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
  have Z1871 := (m.sepC 36 (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1880 := (m.upC 36 0 [37, 44, 4] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1912 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2006 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2008 := (m.upC 38 1 [39, 34, 46] (by decide))
  have Z2009 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2011 := (m.upC 38 1 [39, 46, 54] (by decide))
  have Z2013 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2015 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2020 := (m.upC 38 1 [34, 46, 54] (by decide))
  have Z2021 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2026 := (m.lowC 38 1 [39, 36, 34, 54, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2043 := (m.upC 39 0 [37, 35, 7] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2045 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2046 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2048 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2049 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2061 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2063 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2065 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2074 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2090 := (m.upC 40 0 [41, 44, 8] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2150 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2152 := (m.upC 41 0 [43, 57, 9] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2158 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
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
  have Z2193 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2197 := (m.upC 42 0 [43, 34, 58] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2199 := (m.upC 42 0 [43, 58, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2211 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2231 := (m.upC 42 1 [40, 58, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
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
  have Z2263 := (m.lowC 43 0 [42, 41, 47, 35, 59] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2268 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2302 := (m.upC 44 0 [46, 40] (by decide))
  have Z2303 := (m.upC 44 0 [46, 36] (by decide))
  have Z2305 := (m.upC 44 0 [46, 12] (by decide))
  have Z2306 := (m.upC 44 0 [40, 36] (by decide))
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
  have Z2337 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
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
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2419 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2422 := (m.upC 46 1 [44, 38, 62] (by decide))
  have Z2423 := (m.upC 46 1 [44, 38, 14] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2440 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2469 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2492 := (m.upC 48 0 [49, 56] (by decide))
  have Z2496 := (m.upC 48 0 [50, 56] (by decide))
  have Z2498 := (m.upC 48 0 [50, 16] (by decide))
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
  have Z2524 := (m.upC 49 0 [48, 51, 57] (by decide))
  have Z2525 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2526 := (m.upC 49 0 [48, 51, 17] (by decide))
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
  have Z2577 := (m.upC 50 0 [51, 48, 58] (by decide))
  have Z2578 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2579 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2587 := (m.upC 50 0 [48, 54, 34] (by decide))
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
  have Z2628 := (m.sepC 51 (by decide))
  have Z2647 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2662 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2668 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2677 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2681 := (m.sepC 52 (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2713 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2714 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2719 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2781 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2782 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2783 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2784 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2785 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2786 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2789 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2791 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2792 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2794 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2796 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2827 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2828 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2829 := (m.upC 54 1 [52, 38, 22] (by decide))
  have Z2830 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2831 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2832 := (m.upC 54 1 [50, 38, 22] (by decide))
  have Z2833 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2835 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2840 := (m.sepC 55 (by decide))
  have Z2846 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2847 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2850 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2859 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2862 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2863 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2864 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2865 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2866 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2895 := (m.upC 56 0 [57, 58, 48] (by decide))
  have Z2908 := (m.upC 56 0 [58, 48, 24] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2927 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2933 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2939 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2952 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2963 := (m.upC 57 0 [61, 49, 41] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2975 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2982 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z2986 := (m.upC 57 1 [59, 49, 41] (by decide))
  have Z2987 := (m.upC 57 1 [59, 49, 25] (by decide))
  have Z2988 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [49, 41, 25] (by decide))
  have Z2997 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3019 := (m.upC 58 0 [50, 42, 26] (by decide))
  have Z3020 := (m.lowC 58 0 [59, 56, 62, 50, 42] (by decide))
  have Z3022 := (m.lowC 58 0 [59, 56, 62, 42, 26] (by decide))
  have Z3023 := (m.lowC 58 0 [59, 56, 50, 42, 26] (by decide))
  have Z3024 := (m.lowC 58 0 [59, 62, 50, 42, 26] (by decide))
  have Z3026 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3028 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3030 := (m.upC 58 1 [59, 62, 50] (by decide))
  have Z3031 := (m.upC 58 1 [59, 62, 42] (by decide))
  have Z3033 := (m.upC 58 1 [59, 50, 42] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3042 := (m.upC 58 1 [62, 50, 42] (by decide))
  have Z3051 := (m.lowC 58 1 [56, 62, 50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3079 := (m.upC 59 1 [58, 57, 63] (by decide))
  have Z3080 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3082 := (m.upC 59 1 [58, 57, 27] (by decide))
  have Z3083 := (m.upC 59 1 [58, 63, 51] (by decide))
  have Z3085 := (m.upC 59 1 [58, 63, 27] (by decide))
  have Z3087 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3089 := (m.upC 59 1 [57, 63, 51] (by decide))
  have Z3091 := (m.upC 59 1 [57, 63, 27] (by decide))
  have Z3093 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3096 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3147 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3151 := (m.upC 60 1 [52, 44, 28] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3242 := (m.upC 62 1 [63, 58, 54] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3403 := (m.bitC 8 1 (by decide))
  have Z3405 := (m.bitC 8 2 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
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
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3679 := (m.bitC 37 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3730 := (m.bitC 43 4 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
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
  have Z3771 := (m.bitC 48 3 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3843 := (m.bitC 57 1 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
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
  have Z3975 := (m.poolC true [7, 11] [32] 0 0 (by decide))
  have Z3979 := (m.poolC true [7, 13] [32] 0 0 (by decide))
  have Z3980 := (m.poolC true [7, 13] [32] 0 1 (by decide))
  have Z4006 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4007 := (m.poolC true [7, 31] [32] 0 0 (by decide))
  have Z4008 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4012 := (m.poolC true [7, 35] [32] 0 1 (by decide))
  have Z4023 := (m.poolC true [7, 41] [32] 0 0 (by decide))
  have Z4024 := (m.poolC true [7, 41] [32] 0 1 (by decide))
  have Z4027 := (m.poolC true [7, 42] [32] 0 0 (by decide))
  have Z4028 := (m.poolC true [7, 42] [32] 0 1 (by decide))
  have Z4032 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4047 := (m.poolC true [7, 62] [32] 0 0 (by decide))
  have Z4048 := (m.poolC true [7, 62] [32] 0 1 (by decide))
  have Z4050 := (m.poolC true [11, 13] [16] 1 0 (by decide))
  have Z4055 := (m.poolC true [11, 14] [32] 0 0 (by decide))
  have Z4063 := (m.poolC true [11, 21] [32] 0 0 (by decide))
  have Z4070 := (m.poolC true [11, 25] [16] 1 0 (by decide))
  have Z4071 := (m.poolC true [11, 25] [32] 0 0 (by decide))
  have Z4075 := (m.poolC true [11, 26] [32] 0 0 (by decide))
  have Z4077 := (m.poolC true [11, 31] [16] 0 0 (by decide))
  have Z4078 := (m.poolC true [11, 31] [16] 1 0 (by decide))
  have Z4079 := (m.poolC true [11, 31] [32] 0 0 (by decide))
  have Z4080 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4083 := (m.poolC true [11, 35] [32] 0 0 (by decide))
  have Z4094 := (m.poolC true [11, 41] [16] 1 0 (by decide))
  have Z4095 := (m.poolC true [11, 41] [32] 0 0 (by decide))
  have Z4096 := (m.poolC true [11, 41] [32] 0 1 (by decide))
  have Z4099 := (m.poolC true [11, 42] [32] 0 0 (by decide))
  have Z4100 := (m.poolC true [11, 42] [32] 0 1 (by decide))
  have Z4104 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4136 := (m.poolC true [13, 22] [32] 0 1 (by decide))
  have Z4138 := (m.poolC true [13, 25] [16] 1 0 (by decide))
  have Z4146 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4147 := (m.poolC true [13, 31] [32] 0 0 (by decide))
  have Z4148 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4152 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4162 := (m.poolC true [13, 41] [16] 1 0 (by decide))
  have Z4165 := (m.poolC true [13, 42] [16] 0 0 (by decide))
  have Z4172 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4195 := (m.poolC true [14, 21] [32] 0 0 (by decide))
  have Z4203 := (m.poolC true [14, 25] [32] 0 0 (by decide))
  have Z4209 := (m.poolC true [14, 31] [16] 0 0 (by decide))
  have Z4210 := (m.poolC true [14, 31] [16] 1 0 (by decide))
  have Z4211 := (m.poolC true [14, 31] [32] 0 0 (by decide))
  have Z4212 := (m.poolC true [14, 31] [32] 0 1 (by decide))
  have Z4215 := (m.poolC true [14, 35] [32] 0 0 (by decide))
  have Z4216 := (m.poolC true [14, 35] [32] 0 1 (by decide))
  have Z4227 := (m.poolC true [14, 41] [32] 0 0 (by decide))
  have Z4229 := (m.poolC true [14, 42] [16] 0 0 (by decide))
  have Z4231 := (m.poolC true [14, 42] [32] 0 0 (by decide))
  have Z4232 := (m.poolC true [14, 42] [32] 0 1 (by decide))
  have Z4252 := (m.poolC true [14, 62] [32] 0 1 (by decide))
  have Z4326 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4327 := (m.poolC true [21, 31] [32] 0 0 (by decide))
  have Z4328 := (m.poolC true [21, 31] [32] 0 1 (by decide))
  have Z4345 := (m.poolC true [21, 42] [16] 0 0 (by decide))
  have Z4379 := (m.poolC true [22, 31] [32] 0 0 (by decide))
  have Z4380 := (m.poolC true [22, 31] [32] 0 1 (by decide))
  have Z4425 := (m.poolC true [25, 31] [16] 0 0 (by decide))
  have Z4426 := (m.poolC true [25, 31] [16] 1 0 (by decide))
  have Z4427 := (m.poolC true [25, 31] [32] 0 0 (by decide))
  have Z4428 := (m.poolC true [25, 31] [32] 0 1 (by decide))
  have Z4431 := (m.poolC true [25, 35] [32] 0 0 (by decide))
  have Z4442 := (m.poolC true [25, 41] [16] 1 0 (by decide))
  have Z4452 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4469 := (m.poolC true [26, 31] [16] 0 0 (by decide))
  have Z4470 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4471 := (m.poolC true [26, 31] [32] 0 0 (by decide))
  have Z4472 := (m.poolC true [26, 31] [32] 0 1 (by decide))
  have Z4490 := (m.poolC true [26, 42] [16] 1 0 (by decide))
  have Z4492 := (m.poolC true [26, 42] [32] 0 1 (by decide))
  have Z4514 := (m.poolC true [31, 35] [16] 1 0 (by decide))
  have Z4515 := (m.poolC true [31, 35] [32] 0 0 (by decide))
  have Z4516 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4526 := (m.poolC true [31, 41] [16] 1 0 (by decide))
  have Z4527 := (m.poolC true [31, 41] [32] 0 0 (by decide))
  have Z4528 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4531 := (m.poolC true [31, 42] [32] 0 0 (by decide))
  have Z4532 := (m.poolC true [31, 42] [32] 0 1 (by decide))
  have Z4534 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4535 := (m.poolC true [31, 47] [32] 0 0 (by decide))
  have Z4536 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4549 := (m.poolC true [31, 62] [16] 0 0 (by decide))
  have Z4550 := (m.poolC true [31, 62] [16] 1 0 (by decide))
  have Z4551 := (m.poolC true [31, 62] [32] 0 0 (by decide))
  have Z4552 := (m.poolC true [31, 62] [32] 0 1 (by decide))
  have Z4563 := (m.poolC true [35, 41] [32] 0 0 (by decide))
  have Z4564 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4568 := (m.poolC true [35, 42] [32] 0 1 (by decide))
  have Z4572 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4587 := (m.poolC true [35, 62] [32] 0 0 (by decide))
  have Z4588 := (m.poolC true [35, 62] [32] 0 1 (by decide))
  have Z4649 := (m.poolC true [41, 42] [16] 0 0 (by decide))
  have Z4652 := (m.poolC true [41, 42] [32] 0 1 (by decide))
  have Z4656 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4691 := (m.poolC true [42, 62] [32] 0 0 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [7, 11, 25] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [7, 11, 35] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [7, 11, 41] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [7, 11, 42] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 62] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 14, 21] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [7, 14, 22] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 31] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 14, 35] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 14, 41] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 14, 47] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 14, 62] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 21, 41] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 21, 62] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [7, 22, 41] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [7, 22, 62] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [7, 25, 35] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 25, 41] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [7, 25, 47] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [7, 25, 62] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [7, 31, 42] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 62] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 35, 41] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [7, 35, 42] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [7, 41, 47] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 41, 62] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [7, 47, 62] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [11, 14, 22] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 14, 25] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 14, 31] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [11, 14, 35] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [11, 14, 41] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [11, 14, 42] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 14, 47] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [11, 22, 26] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [11, 22, 31] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [11, 22, 35] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [11, 22, 41] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [11, 22, 42] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [11, 22, 47] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [11, 25, 62] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [11, 26, 42] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [11, 42, 62] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 14, 26] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 14, 31] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [13, 14, 35] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 14, 42] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [13, 22, 26] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [13, 22, 41] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 22, 62] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 31] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [14, 22, 31] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [14, 25, 31] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 47] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 26, 31] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [14, 26, 35] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 47] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [14, 31, 35] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [14, 31, 41] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [14, 31, 42] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [14, 31, 62] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [14, 35, 42] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [14, 35, 47] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [14, 41, 42] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 42, 47] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [14, 42, 62] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [21, 22, 26] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [21, 22, 35] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [21, 22, 41] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [21, 22, 42] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [22, 25, 31] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [22, 31, 35] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [22, 31, 42] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [22, 31, 62] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [22, 35, 41] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [22, 35, 42] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [22, 35, 47] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [22, 41, 42] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [22, 41, 62] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [22, 42, 62] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [31, 42, 62] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [12] 1 0 (by decide))
  have Z5958 := (m.poolC false [3, 6] [12] 1 0 (by decide))
  have Z5962 := (m.poolC false [3, 9] [12] 1 0 (by decide))
  have Z5966 := (m.poolC false [3, 10] [12] 1 0 (by decide))
  have Z5970 := (m.poolC false [3, 15] [12] 1 0 (by decide))
  have Z5972 := (m.poolC false [3, 15] [60] 0 1 (by decide))
  have Z5974 := (m.poolC false [3, 17] [12] 1 0 (by decide))
  have Z5976 := (m.poolC false [3, 17] [60] 0 1 (by decide))
  have Z5978 := (m.poolC false [3, 18] [12] 1 0 (by decide))
  have Z5980 := (m.poolC false [3, 18] [60] 0 1 (by decide))
  have Z5982 := (m.poolC false [3, 23] [12] 1 0 (by decide))
  have Z5986 := (m.poolC false [3, 27] [12] 1 0 (by decide))
  have Z5988 := (m.poolC false [3, 27] [60] 0 1 (by decide))
  have Z5990 := (m.poolC false [3, 33] [12] 1 0 (by decide))
  have Z5994 := (m.poolC false [3, 34] [12] 1 0 (by decide))
  have Z5996 := (m.poolC false [3, 34] [60] 0 1 (by decide))
  have Z5998 := (m.poolC false [3, 39] [12] 1 0 (by decide))
  have Z6002 := (m.poolC false [3, 43] [12] 1 0 (by decide))
  have Z6004 := (m.poolC false [3, 43] [60] 0 1 (by decide))
  have Z6006 := (m.poolC false [3, 51] [12] 1 0 (by decide))
  have Z6012 := (m.poolC false [3, 53] [60] 0 1 (by decide))
  have Z6014 := (m.poolC false [3, 54] [12] 1 0 (by decide))
  have Z6018 := (m.poolC false [3, 57] [12] 1 0 (by decide))
  have Z6022 := (m.poolC false [3, 58] [12] 1 0 (by decide))
  have Z6026 := (m.poolC false [3, 63] [12] 1 0 (by decide))
  have Z6028 := (m.poolC false [3, 63] [60] 0 1 (by decide))
  have Z6034 := (m.poolC false [5, 9] [12] 1 0 (by decide))
  have Z6042 := (m.poolC false [5, 15] [12] 1 0 (by decide))
  have Z6046 := (m.poolC false [5, 17] [12] 1 0 (by decide))
  have Z6050 := (m.poolC false [5, 18] [12] 1 0 (by decide))
  have Z6054 := (m.poolC false [5, 23] [12] 1 0 (by decide))
  have Z6058 := (m.poolC false [5, 27] [12] 1 0 (by decide))
  have Z6062 := (m.poolC false [5, 33] [12] 1 0 (by decide))
  have Z6066 := (m.poolC false [5, 34] [12] 1 0 (by decide))
  have Z6074 := (m.poolC false [5, 43] [12] 1 0 (by decide))
  have Z6078 := (m.poolC false [5, 51] [12] 1 0 (by decide))
  have Z6086 := (m.poolC false [5, 54] [12] 1 0 (by decide))
  have Z6090 := (m.poolC false [5, 57] [12] 1 0 (by decide))
  have Z6094 := (m.poolC false [5, 58] [12] 1 0 (by decide))
  have Z6102 := (m.poolC false [6, 9] [12] 1 0 (by decide))
  have Z6110 := (m.poolC false [6, 15] [12] 1 0 (by decide))
  have Z6114 := (m.poolC false [6, 17] [12] 1 0 (by decide))
  have Z6122 := (m.poolC false [6, 23] [12] 1 0 (by decide))
  have Z6126 := (m.poolC false [6, 27] [12] 1 0 (by decide))
  have Z6130 := (m.poolC false [6, 33] [12] 1 0 (by decide))
  have Z6134 := (m.poolC false [6, 34] [12] 1 0 (by decide))
  have Z6142 := (m.poolC false [6, 43] [12] 1 0 (by decide))
  have Z6146 := (m.poolC false [6, 51] [12] 1 0 (by decide))
  have Z6154 := (m.poolC false [6, 54] [12] 1 0 (by decide))
  have Z6156 := (m.poolC false [6, 54] [60] 0 1 (by decide))
  have Z6158 := (m.poolC false [6, 57] [12] 1 0 (by decide))
  have Z6170 := (m.poolC false [9, 10] [12] 1 0 (by decide))
  have Z6174 := (m.poolC false [9, 15] [12] 1 0 (by decide))
  have Z6176 := (m.poolC false [9, 15] [60] 0 1 (by decide))
  have Z6178 := (m.poolC false [9, 17] [12] 1 0 (by decide))
  have Z6182 := (m.poolC false [9, 18] [12] 1 0 (by decide))
  have Z6186 := (m.poolC false [9, 23] [12] 1 0 (by decide))
  have Z6190 := (m.poolC false [9, 27] [12] 1 0 (by decide))
  have Z6194 := (m.poolC false [9, 33] [12] 1 0 (by decide))
  have Z6198 := (m.poolC false [9, 34] [12] 1 0 (by decide))
  have Z6206 := (m.poolC false [9, 43] [12] 1 0 (by decide))
  have Z6210 := (m.poolC false [9, 51] [12] 1 0 (by decide))
  have Z6222 := (m.poolC false [9, 57] [12] 1 0 (by decide))
  have Z6226 := (m.poolC false [9, 58] [12] 1 0 (by decide))
  have Z6234 := (m.poolC false [10, 15] [12] 1 0 (by decide))
  have Z6238 := (m.poolC false [10, 17] [12] 1 0 (by decide))
  have Z6246 := (m.poolC false [10, 23] [12] 1 0 (by decide))
  have Z6254 := (m.poolC false [10, 33] [12] 1 0 (by decide))
  have Z6266 := (m.poolC false [10, 43] [12] 1 0 (by decide))
  have Z6270 := (m.poolC false [10, 51] [12] 1 0 (by decide))
  have Z6278 := (m.poolC false [10, 54] [12] 1 0 (by decide))
  have Z6282 := (m.poolC false [10, 57] [12] 1 0 (by decide))
  have Z6286 := (m.poolC false [10, 58] [12] 1 0 (by decide))
  have Z6290 := (m.poolC false [10, 63] [12] 1 0 (by decide))
  have Z6292 := (m.poolC false [10, 63] [60] 0 1 (by decide))
  have Z6293 := (m.poolC false [15, 17] [12] 0 0 (by decide))
  have Z6294 := (m.poolC false [15, 17] [12] 1 0 (by decide))
  have Z6296 := (m.poolC false [15, 17] [60] 0 1 (by decide))
  have Z6298 := (m.poolC false [15, 18] [12] 1 0 (by decide))
  have Z6300 := (m.poolC false [15, 18] [60] 0 1 (by decide))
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
  have Z6317 := (m.poolC false [15, 39] [12] 0 0 (by decide))
  have Z6318 := (m.poolC false [15, 39] [12] 1 0 (by decide))
  have Z6321 := (m.poolC false [15, 43] [12] 0 0 (by decide))
  have Z6322 := (m.poolC false [15, 43] [12] 1 0 (by decide))
  have Z6324 := (m.poolC false [15, 43] [60] 0 1 (by decide))
  have Z6326 := (m.poolC false [15, 51] [12] 1 0 (by decide))
  have Z6328 := (m.poolC false [15, 51] [60] 0 1 (by decide))
  have Z6330 := (m.poolC false [15, 53] [12] 1 0 (by decide))
  have Z6332 := (m.poolC false [15, 53] [60] 0 1 (by decide))
  have Z6334 := (m.poolC false [15, 54] [12] 1 0 (by decide))
  have Z6338 := (m.poolC false [15, 57] [12] 1 0 (by decide))
  have Z6340 := (m.poolC false [15, 57] [60] 0 1 (by decide))
  have Z6342 := (m.poolC false [15, 58] [12] 1 0 (by decide))
  have Z6344 := (m.poolC false [15, 58] [60] 0 1 (by decide))
  have Z6346 := (m.poolC false [15, 63] [12] 1 0 (by decide))
  have Z6348 := (m.poolC false [15, 63] [60] 0 1 (by decide))
  have Z6350 := (m.poolC false [17, 18] [12] 1 0 (by decide))
  have Z6354 := (m.poolC false [17, 23] [12] 1 0 (by decide))
  have Z6358 := (m.poolC false [17, 27] [12] 1 0 (by decide))
  have Z6362 := (m.poolC false [17, 33] [12] 1 0 (by decide))
  have Z6364 := (m.poolC false [17, 33] [60] 0 1 (by decide))
  have Z6366 := (m.poolC false [17, 34] [12] 1 0 (by decide))
  have Z6374 := (m.poolC false [17, 43] [12] 1 0 (by decide))
  have Z6376 := (m.poolC false [17, 43] [60] 0 1 (by decide))
  have Z6378 := (m.poolC false [17, 51] [12] 1 0 (by decide))
  have Z6384 := (m.poolC false [17, 53] [60] 0 1 (by decide))
  have Z6386 := (m.poolC false [17, 54] [12] 1 0 (by decide))
  have Z6392 := (m.poolC false [17, 57] [60] 0 1 (by decide))
  have Z6398 := (m.poolC false [17, 63] [12] 1 0 (by decide))
  have Z6402 := (m.poolC false [18, 23] [12] 1 0 (by decide))
  have Z6406 := (m.poolC false [18, 27] [12] 1 0 (by decide))
  have Z6410 := (m.poolC false [18, 33] [12] 1 0 (by decide))
  have Z6412 := (m.poolC false [18, 33] [60] 0 1 (by decide))
  have Z6414 := (m.poolC false [18, 34] [12] 1 0 (by decide))
  have Z6416 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6418 := (m.poolC false [18, 39] [12] 1 0 (by decide))
  have Z6422 := (m.poolC false [18, 43] [12] 1 0 (by decide))
  have Z6424 := (m.poolC false [18, 43] [60] 0 1 (by decide))
  have Z6426 := (m.poolC false [18, 51] [12] 1 0 (by decide))
  have Z6432 := (m.poolC false [18, 53] [60] 0 1 (by decide))
  have Z6440 := (m.poolC false [18, 57] [60] 0 1 (by decide))
  have Z6446 := (m.poolC false [18, 63] [12] 1 0 (by decide))
  have Z6450 := (m.poolC false [23, 27] [12] 1 0 (by decide))
  have Z6454 := (m.poolC false [23, 33] [12] 1 0 (by decide))
  have Z6458 := (m.poolC false [23, 34] [12] 1 0 (by decide))
  have Z6466 := (m.poolC false [23, 43] [12] 1 0 (by decide))
  have Z6470 := (m.poolC false [23, 51] [12] 1 0 (by decide))
  have Z6490 := (m.poolC false [23, 63] [12] 1 0 (by decide))
  have Z6494 := (m.poolC false [27, 33] [12] 1 0 (by decide))
  have Z6496 := (m.poolC false [27, 33] [60] 0 1 (by decide))
  have Z6506 := (m.poolC false [27, 43] [12] 1 0 (by decide))
  have Z6508 := (m.poolC false [27, 43] [60] 0 1 (by decide))
  have Z6510 := (m.poolC false [27, 51] [12] 1 0 (by decide))
  have Z6516 := (m.poolC false [27, 53] [60] 0 1 (by decide))
  have Z6518 := (m.poolC false [27, 54] [12] 1 0 (by decide))
  have Z6524 := (m.poolC false [27, 57] [60] 0 1 (by decide))
  have Z6534 := (m.poolC false [33, 34] [12] 1 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [60] 0 1 (by decide))
  have Z6538 := (m.poolC false [33, 39] [12] 1 0 (by decide))
  have Z6542 := (m.poolC false [33, 43] [12] 1 0 (by decide))
  have Z6544 := (m.poolC false [33, 43] [60] 0 1 (by decide))
  have Z6546 := (m.poolC false [33, 51] [12] 1 0 (by decide))
  have Z6552 := (m.poolC false [33, 53] [60] 0 1 (by decide))
  have Z6554 := (m.poolC false [33, 54] [12] 1 0 (by decide))
  have Z6558 := (m.poolC false [33, 57] [12] 1 0 (by decide))
  have Z6562 := (m.poolC false [33, 58] [12] 1 0 (by decide))
  have Z6576 := (m.poolC false [34, 43] [60] 0 1 (by decide))
  have Z6578 := (m.poolC false [34, 51] [12] 1 0 (by decide))
  have Z6586 := (m.poolC false [34, 54] [12] 1 0 (by decide))
  have Z6606 := (m.poolC false [39, 51] [12] 1 0 (by decide))
  have Z6614 := (m.poolC false [39, 54] [12] 1 0 (by decide))
  have Z6630 := (m.poolC false [43, 51] [12] 1 0 (by decide))
  have Z6632 := (m.poolC false [43, 51] [60] 0 1 (by decide))
  have Z6633 := (m.poolC false [43, 53] [12] 0 0 (by decide))
  have Z6638 := (m.poolC false [43, 54] [12] 1 0 (by decide))
  have Z6642 := (m.poolC false [43, 57] [12] 1 0 (by decide))
  have Z6650 := (m.poolC false [43, 63] [12] 1 0 (by decide))
  have Z6656 := (m.poolC false [51, 53] [60] 0 1 (by decide))
  have Z6658 := (m.poolC false [51, 54] [12] 1 0 (by decide))
  have Z6666 := (m.poolC false [51, 58] [12] 1 0 (by decide))
  have Z6670 := (m.poolC false [51, 63] [12] 1 0 (by decide))
  have Z6694 := (m.poolC false [54, 58] [12] 1 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 6, 15] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 9, 58] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 9, 63] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 10, 63] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 53] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 58] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 15, 63] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 63] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 57] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 58] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 63] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 23, 57] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 23, 58] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 23, 63] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 27, 54] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 27, 57] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 27, 58] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 27, 63] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 63] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 63] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 39, 63] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 43, 53] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 43, 58] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 43, 63] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 51, 63] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 53, 63] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 57, 58] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 58, 63] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 10, 17] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 10, 27] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 15, 53] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 15, 58] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 15, 63] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [5, 18, 34] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 27, 57] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 43, 53] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 43, 63] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 53, 63] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 57, 58] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [6, 10, 27] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [6, 15, 17] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [6, 15, 18] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [6, 15, 27] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [6, 15, 34] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [6, 15, 53] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [6, 15, 58] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [6, 15, 63] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [6, 17, 43] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [6, 18, 27] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [6, 18, 39] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [6, 18, 43] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [6, 23, 53] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [6, 27, 39] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [6, 27, 43] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [6, 27, 57] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [6, 33, 43] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [6, 34, 43] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [6, 39, 43] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [6, 43, 63] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [6, 51, 53] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [6, 57, 58] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [9, 10, 63] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [9, 15, 53] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [9, 15, 57] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [9, 15, 58] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [9, 15, 63] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7213 := (m.poolC false [9, 17, 58] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [9, 18, 23] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [9, 18, 33] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [9, 18, 34] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [9, 18, 43] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [9, 18, 57] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [9, 18, 58] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [9, 27, 53] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [9, 27, 54] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [9, 27, 58] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [9, 33, 58] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [9, 43, 53] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [9, 43, 63] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [9, 51, 53] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [9, 57, 58] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [10, 15, 17] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [10, 15, 18] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [10, 15, 23] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [10, 15, 33] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [10, 15, 53] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [10, 15, 54] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [10, 15, 58] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [10, 15, 63] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [10, 17, 27] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [10, 17, 33] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [10, 17, 54] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [10, 17, 58] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [10, 18, 23] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7324 := (m.poolC false [10, 18, 39] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [10, 18, 43] [] 0 0 (by decide))
  have Z7328 := (m.poolC false [10, 18, 54] [] 0 0 (by decide))
  have Z7330 := (m.poolC false [10, 18, 58] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [10, 23, 27] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [10, 23, 58] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [10, 23, 63] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [10, 27, 54] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [10, 27, 58] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [10, 27, 63] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [10, 33, 63] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [10, 34, 63] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [10, 39, 63] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [10, 43, 53] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [10, 43, 63] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [10, 51, 53] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [10, 51, 63] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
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
  have Z7411 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 33] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [15, 18, 34] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [15, 18, 43] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [15, 18, 53] [] 0 0 (by decide))
  have Z7420 := (m.poolC false [15, 18, 57] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 18, 58] [] 0 0 (by decide))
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
  have Z7434 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 27, 53] [] 0 0 (by decide))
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
  have Z7471 := (m.poolC false [15, 43, 57] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 43, 58] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [15, 43, 63] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 51, 53] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [15, 51, 54] [] 0 0 (by decide))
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
  have Z7489 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [17, 18, 57] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 58] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 63] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [17, 23, 57] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 23, 58] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 27, 58] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 27, 63] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [17, 34, 57] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [17, 34, 58] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 43, 53] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [17, 43, 54] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [17, 43, 58] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [17, 43, 63] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [17, 51, 63] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [17, 53, 63] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [17, 54, 57] [] 0 0 (by decide))
  have Z7564 := (m.poolC false [17, 57, 58] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 23, 33] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [18, 23, 34] [] 0 0 (by decide))
  have Z7570 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [18, 23, 53] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [18, 23, 57] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 23, 58] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 23, 63] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7580 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [18, 27, 53] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [18, 27, 57] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 27, 58] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 27, 63] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 33, 53] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7600 := (m.poolC false [18, 34, 53] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 34, 54] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [18, 34, 57] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [18, 34, 58] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7606 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [18, 39, 53] [] 0 0 (by decide))
  have Z7610 := (m.poolC false [18, 39, 58] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [18, 39, 63] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 43, 53] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 43, 57] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [18, 43, 58] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [18, 43, 63] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [18, 51, 53] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 51, 63] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [18, 53, 63] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [18, 54, 58] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [18, 57, 58] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [23, 27, 57] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 27, 58] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [23, 27, 63] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [23, 33, 53] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [23, 34, 53] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [23, 34, 58] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [23, 39, 53] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [23, 43, 53] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [23, 43, 63] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [23, 51, 53] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [23, 51, 63] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [23, 53, 54] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [23, 53, 63] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [23, 54, 57] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [27, 33, 53] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [27, 33, 57] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [27, 33, 58] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [27, 33, 63] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [27, 34, 53] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [27, 34, 54] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [27, 34, 57] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [27, 34, 58] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [27, 34, 63] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [27, 39, 53] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [27, 39, 57] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [27, 39, 58] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [27, 43, 53] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [27, 43, 54] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [27, 43, 57] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [27, 43, 58] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [27, 51, 63] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [27, 53, 57] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [27, 53, 63] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [27, 54, 57] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [27, 54, 58] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [27, 57, 58] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 63] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [33, 43, 53] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 43, 63] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 51, 63] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [33, 53, 54] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [33, 53, 63] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [33, 54, 57] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [33, 58, 63] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [34, 39, 53] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 39, 63] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [34, 43, 53] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [34, 43, 63] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [34, 51, 53] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [34, 51, 63] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [34, 58, 63] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [39, 43, 53] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [39, 43, 63] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [39, 51, 63] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [39, 53, 54] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [39, 53, 57] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [39, 53, 63] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [43, 51, 53] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [43, 51, 63] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [43, 53, 54] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [43, 53, 63] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [43, 54, 63] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [43, 57, 58] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [43, 58, 63] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [51, 53, 54] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [51, 53, 57] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [51, 53, 63] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [51, 58, 63] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [54, 57, 58] [] 0 0 (by decide))
  intro h16 h20 h32 h38 h56 h62 h64 h80 h84 h91 h96 h102 h103 h108 h124 h126
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u20 := posOk (f:=f) (i:=20) ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mpr h20)
  have u32 := negOk (f:=f) (i:=32) (fun eq => h32 ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mp eq))
  have u38 := posOk (f:=f) (i:=38) ((cell (p:=z) (x:=37) (s:=0) (by decide) (by decide)).mpr h38)
  have u56 := posOk (f:=f) (i:=56) ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mpr h56)
  have u62 := posOk (f:=f) (i:=62) ((cell (p:=z) (x:=61) (s:=0) (by decide) (by decide)).mpr h62)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u91 := negOk (f:=f) (i:=91) (fun eq => h91 ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := negOk (f:=f) (i:=102) (fun eq => h102 ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := posOk (f:=f) (i:=103) ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mpr h103)
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := posOk (f:=f) (i:=124) ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mpr h124)
  have u126 := negOk (f:=f) (i:=126) (fun eq => h126 ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u29 := Z1466
  have u93 := Z1467
  have u39 := (R u103 Z1977 103)
  have u45 := Z2295
  have u109 := Z2296
  have u46 := (R u62 (R u45 (R u38 Z2337 38) 45) 62)
  have u49 := Z2488
  have u113 := Z2489
  have u54 := (R u62 (R u56 (R u38 Z2748 38) 56) 62)
  have u120 := (R u56 Z2840 56)
  have u60 := (R u124 Z3052 124)
  have u61 := (R u62 (R u45 (R u29 Z3115 29) 45) 62)
  have good : Claims4 f s29388 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3832,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨(R Z615 u108 108),Z5421,(R Z615 u108 108),(R Z615 u108 108)⟩,⟨Z1712,(R (R (R Z6788 u16 16) u54 54) u80 80),Z1712,Z1712⟩,⟨(R u113 Z2552 113),(R (R (R Z7472 u16 16) u80 80) u108 108),(R u113 Z2552 113),(R u113 Z2552 113)⟩⟩,⟨⟨Z141,Z4165,Z141,Z141⟩,⟨(R u20 Z992 20),Z5962,(R u20 Z992 20),(R u20 Z992 20)⟩,⟨(R u109 (R u103 Z1912 103) 109),Z6921,(R u109 (R u103 Z1912 103) 109),(R u109 (R u103 Z1912 103) 109)⟩,⟨(R (R u56 Z2865 56) u64 64),(R Z7573 u54 54),(R (R u56 Z2865 56) u64 64),(R (R u56 Z2865 56) u64 64)⟩⟩,⟨⟨Z334,Z4745,Z334,Z334⟩,⟨Z1182,Z6246,Z1182,Z1182⟩,⟨Z2171,Z7217,Z2171,Z2171⟩,⟨(R (R Z3235 u61 61) u64 64),Z7682,(R (R Z3235 u61 61) u64 64),(R (R Z3235 u61 61) u64 64)⟩⟩,⟨⟨Z491,(R Z4996 u91 91),Z491,Z491⟩,⟨Z1384,Z6440,Z1384,Z1384⟩,⟨(R u109 Z2359 109),(R (R Z7400 u16 16) u80 80),(R u109 Z2359 109),(R u109 Z2359 109)⟩,⟨Z3533,(R (R Z7811 u54 54) u64 64),Z3533,Z3533⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3877,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨Z714,Z5502,Z714,Z714⟩,⟨Z1789,Z6812,Z1789,Z1789⟩,⟨(R u113 Z2602 113),Z7490,(R u113 Z2602 113),(R u113 Z2602 113)⟩⟩,⟨⟨(R Z191 u84 84),(R (R Z4327 u32 32) u96 96),(R Z191 u84 84),(R Z191 u84 84)⟩,⟨(R u20 Z1008 20),(R Z6004 u108 108),(R u20 Z1008 20),(R u20 Z1008 20)⟩,⟨(R u103 Z2013 103),(R Z7022 u54 54),(R u103 Z2013 103),(R u103 Z2013 103)⟩,⟨(R u124 Z2976 124),Z7591,(R u124 Z2976 124),(R u124 Z2976 124)⟩⟩,⟨⟨Z360,(R (R Z4802 u32 32) u96 96),Z360,Z360⟩,⟨(R u56 (R u20 Z1208 20) 56),(R (R Z6306 u16 16) u80 80),(R u56 (R u20 Z1208 20) 56),(R u56 (R u20 Z1208 20) 56)⟩,⟨Z2210,(R (R Z7273 u54 54) u108 108),Z2210,Z2210⟩,⟨Z3324,(R Z7707 u54 54),Z3324,Z3324⟩⟩,⟨⟨Z509,Z5067,Z509,Z509⟩,⟨(R u29 Z1475 29),Z6534,(R u29 Z1475 29),(R u29 Z1475 29)⟩,⟨(R u109 Z2421 109),(R (R (R Z7416 u16 16) u80 80) u108 108),(R u109 Z2421 109),(R u109 Z2421 109)⟩,Z3633⟩⟩,⟨⟨⟨(R u65 Z63 65),Z4012,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R Z773 u80 80),(R (R Z5598 u32 32) u96 96),(R Z773 u80 80),(R Z773 u80 80)⟩,⟨Z1827,Z6833,Z1827,Z1827⟩,⟨(R u113 Z2708 113),Z7512,(R u113 Z2708 113),(R u113 Z2708 113)⟩⟩,⟨⟨(R u38 Z265 38),(R Z4490 u91 91),(R u38 Z265 38),(R u38 Z265 38)⟩,⟨Z1122,(R Z6074 u108 108),Z1122,Z1122⟩,⟨(R u56 (R u38 Z2044 38) 56),(R Z7100 u108 108),(R u56 (R u38 Z2044 38) 56),(R u56 (R u38 Z2044 38) 56)⟩,⟨(R u124 Z3030 124),(R Z7616 u108 108),(R u124 Z3030 124),(R u124 Z3030 124)⟩⟩,⟨⟨Z389,(R (R Z4858 u32 32) u96 96),Z389,Z389⟩,⟨(R u93 Z1287 93),(R (R (R Z6332 u16 16) u54 54) u80 80),(R u93 Z1287 93),(R u93 Z1287 93)⟩,⟨Z2247,(R (R (R Z7306 u16 16) u64 64) u80 80),Z2247,Z2247⟩,⟨Z3384,(R Z7736 u54 54),Z3384,Z3384⟩⟩,⟨⟨Z542,(R Z5137 u91 91),Z542,Z542⟩,⟨(R u93 Z1497 93),(R Z6632 u108 108),(R u93 Z1497 93),(R u93 Z1497 93)⟩,⟨(R Z2485 u80 80),(R (R Z7434 u16 16) u80 80),(R Z2485 u80 80),(R Z2485 u80 80)⟩,Z3679⟩⟩,⟨⟨⟨(R u1 Z100 1),(R (R Z4079 u32 32) u96 96),(R u1 Z100 1),(R u1 Z100 1)⟩,⟨Z928,(R Z5701 u91 91),Z928,Z928⟩,⟨Z1850,(R Z6855 u64 64),Z1850,Z1850⟩,⟨(R u56 Z2796 56),(R Z7546 u108 108),(R u56 Z2796 56),(R u56 Z2796 56)⟩⟩,⟨⟨(R Z299 u102 102),(R (R Z4552 u32 32) u96 96),(R Z299 u102 102),(R Z299 u102 102)⟩,⟨Z1148,Z6158,Z1148,Z1148⟩,⟨(R u109 Z2115 109),(R (R Z7191 u16 16) u80 80),(R u109 Z2115 109),(R u109 Z2115 109)⟩,⟨(R u124 (R Z3099 u108 108) 124),(R Z7645 u108 108),(R u124 (R Z3099 u108 108) 124),(R u124 (R Z3099 u108 108) 124)⟩⟩,⟨⟨(R u65 Z441 65),Z4953,(R u65 Z441 65),(R u65 Z441 65)⟩,⟨Z1349,Z6378,Z1349,Z1349⟩,⟨(R u109 Z2313 109),Z7344,(R u109 Z2313 109),(R u109 Z2313 109)⟩,⟨Z3454,Z7770,Z3454,Z3454⟩⟩,⟨⟨Z573,Z5242,Z573,Z573⟩,⟨(R u29 Z1566 29),Z6754,(R u29 Z1566 29),(R u29 Z1566 29)⟩,⟨(R u113 Z2515 113),(R (R Z7453 u16 16) u80 80),(R u113 Z2515 113),(R u113 Z2515 113)⟩,Z3759⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3852,(R u1 Z12 1),(R u1 Z12 1)⟩,⟨(R u45 (R u29 Z628 29) 45),(R (R (R Z5443 u32 32) u91 91) u96 96),(R u45 (R u29 Z628 29) 45),(R u45 (R u29 Z628 29) 45)⟩,⟨Z1736,Z6794,Z1736,Z1736⟩,⟨(R u113 Z2556 113),(R (R Z7477 u16 16) u80 80),(R u113 Z2556 113),(R u113 Z2556 113)⟩⟩,⟨⟨(R u20 Z161 20),(R (R Z4209 u32 32) u96 96),(R u20 Z161 20),(R u20 Z161 20)⟩,⟨(R u20 Z996 20),Z5974,(R u20 Z996 20),(R u20 Z996 20)⟩,⟨(R (R (R u38 Z1945 38) u46 46) u54 54),(R (R Z6940 u16 16) u80 80),(R (R (R u38 Z1945 38) u46 46) u54 54),(R (R (R u38 Z1945 38) u46 46) u54 54)⟩,⟨(R u113 Z2921 113),Z7578,(R u113 Z2921 113),(R u113 Z2921 113)⟩⟩,⟨⟨(R u103 Z341 103),(R (R Z4757 u32 32) u96 96),(R u103 Z341 103),(R u103 Z341 103)⟩,⟨Z1192,Z6278,Z1192,Z1192⟩,⟨(R Z2183 u108 108),Z7225,(R Z2183 u108 108),(R Z2183 u108 108)⟩,⟨Z3258,Z7694,Z3258,Z3258⟩⟩,⟨⟨Z497,(R (R Z5006 u32 32) u96 96),Z497,Z497⟩,⟨(R u20 Z1415 20),Z6458,(R u20 Z1415 20),(R u20 Z1415 20)⟩,⟨(R u45 Z2383 45),(R (R (R Z7404 u16 16) u80 80) u108 108),(R u45 Z2383 45),(R u45 Z2383 45)⟩,⟨Z3572,(R (R (R Z7826 u54 54) u64 64) u108 108),Z3572,Z3572⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3881,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R Z720 u80 80),(R (R Z5532 u32 32) u96 96),(R Z720 u80 80),(R Z720 u80 80)⟩,⟨(R u103 Z1808 103),(R Z6817 u64 64),(R u103 Z1808 103),(R u103 Z1808 103)⟩,⟨(R u113 Z2612 113),Z7495,(R u113 Z2612 113),(R u113 Z2612 113)⟩⟩,⟨⟨(R u1 Z207 1),(R (R Z4380 u32 32) u96 96),(R u1 Z207 1),(R u1 Z207 1)⟩,⟨(R u93 Z1070 93),Z6018,(R u93 Z1070 93),(R u93 Z1070 93)⟩,⟨(R u103 Z2021 103),(R (R Z7068 u16 16) u80 80),(R u103 Z2021 103),(R u103 Z2021 103)⟩,⟨(R u124 Z2988 124),(R Z7600 u54 54),(R u124 Z2988 124),(R u124 Z2988 124)⟩⟩,⟨⟨Z369,Z4819,Z369,Z369⟩,⟨(R u56 Z1217 56),(R (R Z6312 u16 16) u80 80),(R u56 Z1217 56),(R u56 Z1217 56)⟩,⟨Z2230,(R (R Z7293 u16 16) u80 80),Z2230,Z2230⟩,⟨Z3331,(R Z7714 u108 108),Z3331,Z3331⟩⟩,⟨⟨Z516,Z5097,Z516,Z516⟩,⟨(R u93 Z1485 93),(R Z6544 u108 108),(R u93 Z1485 93),(R u93 Z1485 93)⟩,⟨Z2435,(R (R Z7421 u16 16) u80 80),Z2435,Z2435⟩,Z3642⟩⟩,⟨⟨⟨(R u65 Z67 65),Z4028,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R u49 (R u1 Z846 1) 49),(R (R Z5607 u32 32) u96 96),(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨Z1831,Z6837,Z1831,Z1831⟩,⟨Z2731,(R Z7517 u54 54),Z2731,Z2731⟩⟩,⟨⟨Z275,(R (R Z4516 u32 32) u96 96),Z275,Z275⟩,⟨Z1134,Z6094,Z1134,Z1134⟩,⟨Z2048,Z7125,Z2048,Z2048⟩,⟨Z3042,(R (R Z7626 u54 54) u64 64),Z3042,Z3042⟩⟩,⟨⟨Z398,Z4884,Z398,Z398⟩,⟨Z1316,(R (R Z6342 u16 16) u80 80),Z1316,Z1316⟩,⟨Z2255,Z7318,Z2255,Z2255⟩,⟨Z3393,(R Z7743 u54 54),Z3393,Z3393⟩⟩,⟨⟨Z551,(R (R Z5143 u32 32) u96 96),Z551,Z551⟩,⟨(R u29 Z1506 29),(R (R Z6650 u64 64) u108 108),(R u29 Z1506 29),(R u29 Z1506 29)⟩,⟨(R u49 Z2496 49),(R (R Z7438 u16 16) u80 80),(R u49 Z2496 49),(R u49 Z2496 49)⟩,Z3719⟩⟩,⟨⟨⟨(R u1 Z104 1),Z4095,(R u1 Z104 1),(R u1 Z104 1)⟩,⟨(R Z933 u84 84),(R (R Z5716 u32 32) u96 96),(R Z933 u84 84),(R Z933 u84 84)⟩,⟨Z1857,(R Z6862 u64 64),Z1857,Z1857⟩,⟨(R u103 Z2830 103),(R (R Z7551 u64 64) u108 108),(R u103 Z2830 103),(R u103 Z2830 103)⟩⟩,⟨⟨Z308,Z4572,Z308,Z308⟩,⟨Z1158,Z6178,Z1158,Z1158⟩,⟨(R u109 Z2128 109),(R (R Z7196 u16 16) u80 80),(R u109 Z2128 109),(R u109 Z2128 109)⟩,⟨(R u124 (R Z3104 u108 108) 124),(R Z7655 u54 54),(R u124 (R Z3104 u108 108) 124),(R u124 (R Z3104 u108 108) 124)⟩⟩,⟨⟨Z459,(R (R Z4968 u32 32) u96 96),Z459,Z459⟩,⟨Z1356,(R Z6398 u64 64),Z1356,Z1356⟩,⟨(R u109 Z2317 109),Z7351,(R u109 Z2317 109),(R u109 Z2317 109)⟩,⟨Z3460,(R (R Z7777 u54 54) u108 108),Z3460,Z3460⟩⟩,⟨⟨Z580,(R (R Z5258 u32 32) u96 96),Z580,Z580⟩,⟨(R u93 Z1593 93),Z6768,(R u93 Z1593 93),(R u93 Z1593 93)⟩,⟨(R u113 Z2519 113),(R (R Z7459 u16 16) u80 80),(R u113 Z2519 113),(R u113 Z2519 113)⟩,Z3763⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3857,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u109 (R u93 Z660 93) 109),(R (R Z5454 u32 32) u96 96),(R u109 (R u93 Z660 93) 109),(R u109 (R u93 Z660 93) 109)⟩,⟨(R Z1760 u102 102),(R Z6801 u54 54),(R Z1760 u102 102),(R Z1760 u102 102)⟩,⟨Z2575,(R (R (R Z7481 u16 16) u54 54) u80 80),Z2575,Z2575⟩⟩,⟨⟨Z176,Z4215,Z176,Z176⟩,⟨(R u20 Z1000 20),Z5982,(R u20 Z1000 20),(R u20 Z1000 20)⟩,⟨(R (R (R u38 Z1950 38) u46 46) u54 54),(R Z6952 u108 108),(R (R (R u38 Z1950 38) u46 46) u54 54),(R (R (R u38 Z1950 38) u46 46) u54 54)⟩,⟨(R u113 Z2939 113),Z7582,(R u113 Z2939 113),(R u113 Z2939 113)⟩⟩,⟨⟨(R u103 Z345 103),Z4769,(R u103 Z345 103),(R u103 Z345 103)⟩,⟨Z1197,(R Z6292 u64 64),Z1197,Z1197⟩,⟨Z2187,(R Z7241 u108 108),Z2187,Z2187⟩,⟨(R u124 Z3296 124),(R Z7698 u108 108),(R u124 Z3296 124),(R u124 Z3296 124)⟩⟩,⟨⟨Z501,Z5015,Z501,Z501⟩,⟨(R u124 Z1455 124),Z6494,(R u124 Z1455 124),(R u124 Z1455 124)⟩,⟨(R u45 Z2395 45),(R (R Z7408 u16 16) u80 80),(R u45 Z2395 45),(R u45 Z2395 45)⟩,⟨Z3578,(R Z7833 u54 54),Z3578,Z3578⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3885,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z741,(R (R Z5541 u32 32) u96 96),Z741,Z741⟩,⟨Z1819,Z6821,Z1819,Z1819⟩,⟨(R u113 Z2616 113),(R Z7500 u64 64),(R u113 Z2616 113),(R u113 Z2616 113)⟩⟩,⟨⟨(R u65 Z233 65),(R (R Z4428 u32 32) u96 96),(R u65 Z233 65),(R u65 Z233 65)⟩,⟨(R u93 Z1083 93),Z6034,(R u93 Z1083 93),(R u93 Z1083 93)⟩,⟨(R u103 Z2026 103),(R (R Z7073 u16 16) u80 80),(R u103 Z2026 103),(R u103 Z2026 103)⟩,⟨Z3018,(R Z7605 u108 108),Z3018,Z3018⟩⟩,⟨⟨(R Z377 u16 16),Z4831,(R Z377 u16 16),(R Z377 u16 16)⟩,⟨(R (R (R Z1249 u84 84) u96 96) u120 120),(R (R Z6317 u16 16) u80 80),(R (R (R Z1249 u84 84) u96 96) u120 120),(R (R (R Z1249 u84 84) u96 96) u120 120)⟩,⟨(R Z2237 u108 108),(R (R Z7297 u16 16) u80 80),(R Z2237 u108 108),(R Z2237 u108 108)⟩,⟨Z3339,(R Z7722 u64 64),Z3339,Z3339⟩⟩,⟨⟨Z524,Z5108,Z524,Z524⟩,⟨(R u93 Z1489 93),Z6558,(R u93 Z1489 93),(R u93 Z1489 93)⟩,⟨(R (R (R Z2458 u16 16) u46 46) u64 64),(R (R Z7425 u16 16) u80 80),(R (R (R Z2458 u16 16) u46 46) u64 64),(R (R (R Z2458 u16 16) u46 46) u64 64)⟩,Z3649⟩⟩,⟨⟨⟨(R u65 Z71 65),Z4050,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R u113 (R u65 Z872 65) 113),(R (R (R Z5656 u32 32) u91 91) u96 96),(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨Z1835,(R Z6841 u108 108),Z1835,Z1835⟩,⟨(R (R (R Z2784 u102 102) u120 120) u126 126),Z7522,(R (R (R Z2784 u102 102) u120 120) u126 126),(R (R (R Z2784 u102 102) u120 120) u126 126)⟩⟩,⟨⟨Z285,(R (R Z4531 u32 32) u96 96),Z285,Z285⟩,⟨Z1140,Z6122,Z1140,Z1140⟩,⟨(R u103 Z2063 103),(R (R Z7157 u64 64) u108 108),(R u103 Z2063 103),(R u103 Z2063 103)⟩,⟨(R u124 Z3082 124),Z7634,(R u124 Z3082 124),(R u124 Z3082 124)⟩⟩,⟨⟨(R Z403 u80 80),Z4911,(R Z403 u80 80),(R Z403 u80 80)⟩,⟨Z1330,Z6350,Z1330,Z1330⟩,⟨(R Z2266 u60 60),Z7324,(R Z2266 u60 60),(R Z2266 u60 60)⟩,⟨Z3405,(R (R Z7753 u64 64) u108 108),Z3405,Z3405⟩⟩,⟨⟨(R Z561 u91 91),Z5173,(R Z561 u91 91),(R Z561 u91 91)⟩,⟨(R u62 (R u29 Z1510 29) 62),(R Z6670 u64 64),(R u62 (R u29 Z1510 29) 62),(R u62 (R u29 Z1510 29) 62)⟩,⟨(R u113 Z2507 113),(R (R Z7444 u16 16) u80 80),(R u113 Z2507 113),(R u113 Z2507 113)⟩,Z3730⟩⟩,⟨⟨⟨(R u65 Z118 65),Z4104,(R u65 Z118 65),(R u65 Z118 65)⟩,⟨Z981,(R (R Z5738 u32 32) u96 96),Z981,Z981⟩,⟨(R Z1866 u108 108),(R (R Z6868 u64 64) u108 108),(R Z1866 u108 108),(R Z1866 u108 108)⟩,⟨(R Z2835 u120 120),Z7561,(R Z2835 u120 120),(R Z2835 u120 120)⟩⟩,⟨⟨(R Z323 u39 39),Z4652,(R Z323 u39 39),(R Z323 u39 39)⟩,⟨Z1169,Z6194,Z1169,Z1169⟩,⟨Z2151,(R (R (R Z7201 u16 16) u64 64) u80 80),Z2151,Z2151⟩,⟨(R (R u62 (R (R (R Z3179 u46 46) u54 54) u61 61) 62) u64 64),(R Z7662 u54 54),(R (R u62 (R (R (R Z3179 u46 46) u54 54) u61 61) 62) u64 64),(R (R u62 (R (R (R Z3179 u46 46) u54 54) u61 61) 62) u64 64)⟩⟩,⟨⟨Z475,Z4974,Z475,Z475⟩,⟨Z1368,Z6412,Z1368,Z1368⟩,⟨(R u109 Z2321 109),(R Z7370 u108 108),(R u109 Z2321 109),(R u109 Z2321 109)⟩,⟨Z3465,(R Z7796 u64 64),Z3465,Z3465⟩⟩,⟨⟨(R Z588 u16 16),(R (R Z5267 u32 32) u96 96),(R Z588 u16 16),(R Z588 u16 16)⟩,⟨(R u49 (R u1 Z1669 1) 49),(R (R Z6780 u16 16) u80 80),(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u49 Z2525 49),(R (R (R Z7463 u16 16) u54 54) u80 80),(R u49 Z2525 49),(R u49 Z2525 49)⟩,Z3771⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3873,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R Z692 u16 16),(R (R Z5463 u32 32) u96 96),(R Z692 u16 16),(R Z692 u16 16)⟩,⟨Z1765,Z6807,Z1765,Z1765⟩,⟨(R u49 Z2587 49),(R (R Z7486 u16 16) u80 80),(R u49 Z2587 49),(R u49 Z2587 49)⟩⟩,⟨⟨Z185,Z4231,Z185,Z185⟩,⟨(R u20 Z1004 20),Z5994,(R u20 Z1004 20),(R u20 Z1004 20)⟩,⟨(R u103 Z2008 103),Z6989,(R u103 Z2008 103),(R u103 Z2008 103)⟩,⟨(R u62 Z2963 62),Z7586,(R u62 Z2963 62),(R u62 Z2963 62)⟩⟩,⟨⟨Z354,Z4777,Z354,Z354⟩,⟨Z1201,(R (R Z6298 u16 16) u80 80),Z1201,Z1201⟩,⟨Z2197,Z7245,Z2197,Z2197⟩,⟨Z3319,Z7702,Z3319,Z3319⟩⟩,⟨⟨Z505,Z5046,Z505,Z505⟩,⟨(R u29 Z1470 29),Z6510,(R u29 Z1470 29),(R u29 Z1470 29)⟩,⟨(R u109 Z2411 109),(R (R Z7412 u16 16) u80 80),(R u109 Z2411 109),(R u109 Z2411 109)⟩,⟨Z3596,Z7849,Z3596,Z3596⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3980,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨(R Z748 u16 16),Z5566,(R Z748 u16 16),(R Z748 u16 16)⟩,⟨Z1823,(R Z6828 u64 64),Z1823,Z1823⟩,⟨(R u124 Z2662 124),(R Z7507 u54 54),(R u124 Z2662 124),(R u124 Z2662 124)⟩⟩,⟨⟨(R u38 Z260 38),(R (R (R Z4469 u32 32) u91 91) u96 96),(R u38 Z260 38),(R u38 Z260 38)⟩,⟨(R Z1118 u54 54),Z6054,(R Z1118 u54 54),(R Z1118 u54 54)⟩,⟨Z2030,(R (R (R Z7081 u16 16) u64 64) u80 80),Z2030,Z2030⟩,⟨(R Z3023 u60 60),(R Z7611 u64 64),(R Z3023 u60 60),(R Z3023 u60 60)⟩⟩,⟨⟨Z382,(R (R Z4849 u32 32) u96 96),Z382,Z382⟩,⟨(R (R (R Z1253 u84 84) u96 96) u120 120),(R (R (R Z6324 u16 16) u80 80) u108 108),(R (R (R Z1253 u84 84) u96 96) u120 120),(R (R (R Z1253 u84 84) u96 96) u120 120)⟩,⟨Z2241,(R (R Z7301 u16 16) u80 80),Z2241,Z2241⟩,⟨Z3355,Z7728,Z3355,Z3355⟩⟩,⟨⟨Z534,Z5122,Z534,Z534⟩,⟨(R u93 Z1493 93),Z6586,(R u93 Z1493 93),(R u93 Z1493 93)⟩,⟨Z2475,(R (R (R Z7429 u16 16) u54 54) u80 80),Z2475,Z2475⟩,Z3672⟩⟩,⟨⟨⟨(R u1 Z90 1),Z4071,(R u1 Z90 1),(R u1 Z90 1)⟩,⟨(R u20 Z894 20),(R Z5666 u91 91),(R u20 Z894 20),(R u20 Z894 20)⟩,⟨Z1840,Z6848,Z1840,Z1840⟩,⟨(R u56 Z2789 56),(R Z7532 u108 108),(R u56 Z2789 56),(R u56 Z2789 56)⟩⟩,⟨⟨(R Z295 u102 102),(R (R Z4536 u32 32) u96 96),(R Z295 u102 102),(R Z295 u102 102)⟩,⟨Z1144,(R Z6142 u108 108),Z1144,Z1144⟩,⟨(R u45 Z2084 45),(R Z7187 u64 64),(R u45 Z2084 45),(R u45 Z2084 45)⟩,⟨(R u124 Z3089 124),Z7640,(R u124 Z3089 124),(R u124 Z3089 124)⟩⟩,⟨⟨(R u1 Z408 1),Z4927,(R u1 Z408 1),(R u1 Z408 1)⟩,⟨Z1342,Z6364,Z1342,Z1342⟩,⟨(R u45 Z2303 45),Z7332,(R u45 Z2303 45),(R u45 Z2303 45)⟩,⟨Z3427,(R (R Z7762 u54 54) u64 64),Z3427,Z3427⟩⟩,⟨⟨Z565,Z5217,Z565,Z565⟩,⟨(R (R Z1552 u96 96) u126 126),(R (R Z6733 u16 16) u80 80),(R (R Z1552 u96 96) u126 126),(R (R Z1552 u96 96) u126 126)⟩,⟨(R u113 Z2511 113),(R (R (R Z7448 u16 16) u54 54) u80 80),(R u113 Z2511 113),(R u113 Z2511 113)⟩,Z3739⟩⟩,⟨⟨⟨(R u65 Z128 65),(R (R Z4147 u32 32) u96 96),(R u65 Z128 65),(R u65 Z128 65)⟩,⟨(R (R Z986 u84 84) u91 91),Z5774,(R (R Z986 u84 84) u91 91),(R (R Z986 u84 84) u91 91)⟩,⟨Z1871,Z6881,Z1871,Z1871⟩,⟨(R u56 Z2859 56),Z7569,(R u56 Z2859 56),(R u56 Z2859 56)⟩⟩,⟨⟨(R u103 Z330 103),Z4738,(R u103 Z330 103),(R u103 Z330 103)⟩,⟨Z1178,Z6222,Z1178,Z1178⟩,⟨(R Z2158 u46 46),(R Z7208 u108 108),(R Z2158 u46 46),(R Z2158 u46 46)⟩,⟨(R u62 (R (R (R Z3183 u46 46) u54 54) u61 61) 62),(R Z7673 u54 54),(R u62 (R (R (R Z3183 u46 46) u54 54) u61 61) 62),(R u62 (R (R (R Z3183 u46 46) u54 54) u61 61) 62)⟩⟩,⟨⟨Z483,Z4985,Z483,Z483⟩,⟨Z1380,(R Z6422 u108 108),Z1380,Z1380⟩,⟨(R u109 Z2325 109),(R Z7383 u54 54),(R u109 Z2325 109),(R u109 Z2325 109)⟩,⟨Z3506,(R Z7803 u54 54),Z3506,Z3506⟩⟩,⟨⟨Z599,Z5298,Z599,Z599⟩,⟨(R u113 (R u65 Z1695 65) 113),(R (R Z6784 u16 16) u80 80),(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u49 Z2532 49),(R (R (R Z7467 u16 16) u64 64) u80 80),(R u49 Z2532 49),(R u49 Z2532 49)⟩,Z3826⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3843,(R u1 Z4 1),(R u1 Z4 1)⟩,⟨(R (R Z616 u80 80) u108 108),Z5424,(R (R Z616 u80 80) u108 108),(R (R Z616 u80 80) u108 108)⟩,⟨(R u38 Z1723 38),(R (R Z6791 u16 16) u80 80),(R u38 Z1723 38),(R u38 Z1723 38)⟩,⟨(R u113 Z2553 113),(R (R (R (R Z7473 u16 16) u64 64) u80 80) u108 108),(R u113 Z2553 113),(R u113 Z2553 113)⟩⟩,⟨⟨(R u20 Z158 20),Z4172,(R u20 Z158 20),(R u20 Z158 20)⟩,⟨(R u20 Z993 20),Z5966,(R u20 Z993 20),(R u20 Z993 20)⟩,⟨(R u38 Z1925 38),(R (R Z6932 u16 16) u80 80),(R u38 Z1925 38),(R u38 Z1925 38)⟩,⟨(R (R u56 (R Z2866 u54 54) 56) u64 64),Z7575,(R (R u56 (R Z2866 u54 54) 56) u64 64),(R (R u56 (R Z2866 u54 54) 56) u64 64)⟩⟩,⟨⟨(R u103 Z335 103),Z4753,(R u103 Z335 103),(R u103 Z335 103)⟩,⟨Z1183,Z6254,Z1183,Z1183⟩,⟨Z2179,Z7218,Z2179,Z2179⟩,⟨(R Z3237 u61 61),Z7688,(R Z3237 u61 61),(R Z3237 u61 61)⟩⟩,⟨⟨Z492,(R Z4997 u91 91),Z492,Z492⟩,⟨Z1385,(R Z6446 u64 64),Z1385,Z1385⟩,⟨(R u109 Z2362 109),(R (R Z7401 u16 16) u80 80),(R u109 Z2362 109),(R u109 Z2362 109)⟩,⟨Z3536,(R (R Z7818 u54 54) u108 108),Z3536,Z3536⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3878,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z715,(R (R Z5510 u32 32) u96 96),Z715,Z715⟩,⟨(R u103 Z1796 103),(R Z6813 u54 54),(R u103 Z1796 103),(R u103 Z1796 103)⟩,⟨(R u113 Z2603 113),Z7491,(R u113 Z2603 113),(R u113 Z2603 113)⟩⟩,⟨⟨(R Z192 u84 84),(R (R Z4328 u32 32) u96 96),(R Z192 u84 84),(R Z192 u84 84)⟩,⟨(R u20 Z1009 20),Z6006,(R u20 Z1009 20),(R u20 Z1009 20)⟩,⟨(R u103 Z2015 103),(R (R Z7030 u54 54) u64 64),(R u103 Z2015 103),(R u103 Z2015 103)⟩,⟨Z2982,(R Z7592 u54 54),Z2982,Z2982⟩⟩,⟨⟨Z363,Z4806,Z363,Z363⟩,⟨(R u56 Z1211 56),(R (R Z6308 u16 16) u80 80),(R u56 Z1211 56),(R u56 Z1211 56)⟩,⟨Z2211,(R (R Z7277 u64 64) u108 108),Z2211,Z2211⟩,⟨Z3325,Z7709,Z3325,Z3325⟩⟩,⟨⟨Z510,Z5068,Z510,Z510⟩,⟨(R u29 Z1477 29),Z6536,(R u29 Z1477 29),(R u29 Z1477 29)⟩,⟨(R u109 (R u103 Z2422 103) 109),(R (R Z7417 u16 16) u80 80),(R u109 (R u103 Z2422 103) 109),(R u109 (R u103 Z2422 103) 109)⟩,Z3637⟩⟩,⟨⟨⟨(R u65 Z64 65),Z4023,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨(R Z774 u80 80),(R (R Z5601 u32 32) u96 96),(R Z774 u80 80),(R Z774 u80 80)⟩,⟨Z1828,(R Z6834 u54 54),Z1828,Z1828⟩,⟨(R u113 Z2713 113),Z7513,(R u113 Z2713 113),(R u113 Z2713 113)⟩⟩,⟨⟨(R u38 Z266 38),(R Z4492 u91 91),(R u38 Z266 38),(R u38 Z266 38)⟩,⟨Z1124,Z6078,Z1124,Z1124⟩,⟨(R u38 Z2045 38),(R Z7113 u54 54),(R u38 Z2045 38),(R u38 Z2045 38)⟩,⟨(R u124 Z3031 124),(R (R Z7617 u64 64) u108 108),(R u124 Z3031 124),(R u124 Z3031 124)⟩⟩,⟨⟨Z391,Z4861,Z391,Z391⟩,⟨(R u93 Z1299 93),(R (R Z6334 u16 16) u80 80),(R u93 Z1299 93),(R u93 Z1299 93)⟩,⟨Z2249,Z7309,Z2249,Z2249⟩,⟨Z3385,(R Z7740 u64 64),Z3385,Z3385⟩⟩,⟨⟨Z543,(R (R Z5138 u32 32) u96 96),Z543,Z543⟩,⟨(R u93 Z1499 93),(R (R Z6633 u54 54) u108 108),(R u93 Z1499 93),(R u93 Z1499 93)⟩,⟨(R (R Z2486 u80 80) u108 108),(R (R Z7435 u16 16) u80 80),(R (R Z2486 u80 80) u108 108),(R (R Z2486 u80 80) u108 108)⟩,Z3708⟩⟩,⟨⟨⟨(R u1 Z101 1),(R (R Z4080 u32 32) u96 96),(R u1 Z101 1),(R u1 Z101 1)⟩,⟨(R Z930 u84 84),(R (R Z5710 u32 32) u96 96),(R Z930 u84 84),(R Z930 u84 84)⟩,⟨Z1851,(R Z6856 u108 108),Z1851,Z1851⟩,⟨(R u103 Z2827 103),(R (R Z7547 u54 54) u108 108),(R u103 Z2827 103),(R u103 Z2827 103)⟩⟩,⟨⟨Z300,Z4563,Z300,Z300⟩,⟨Z1151,Z6170,Z1151,Z1151⟩,⟨(R u109 Z2116 109),(R (R Z7192 u16 16) u80 80),(R u109 Z2116 109),(R u109 Z2116 109)⟩,⟨(R u124 (R Z3101 u108 108) 124),Z7646,(R u124 (R Z3101 u108 108) 124),(R u124 (R Z3101 u108 108) 124)⟩⟩,⟨⟨(R u65 Z446 65),(R (R Z4955 u32 32) u96 96),(R u65 Z446 65),(R u65 Z446 65)⟩,⟨Z1353,(R Z6384 u54 54),Z1353,Z1353⟩,⟨(R u109 Z2314 109),Z7345,(R u109 Z2314 109),(R u109 Z2314 109)⟩,⟨Z3455,(R Z7771 u54 54),Z3455,Z3455⟩⟩,⟨⟨Z574,(R (R (R Z5247 u32 32) u91 91) u96 96),Z574,Z574⟩,⟨(R u29 Z1567 29),Z6762,(R u29 Z1567 29),(R u29 Z1567 29)⟩,⟨(R u113 Z2516 113),(R (R (R Z7454 u16 16) u80 80) u108 108),(R u113 Z2516 113),(R u113 Z2516 113)⟩,Z3760⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3854,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R u45 (R u29 Z634 29) 45),(R Z5448 u91 91),(R u45 (R u29 Z634 29) 45),(R u45 (R u29 Z634 29) 45)⟩,⟨Z1753,Z6795,Z1753,Z1753⟩,⟨(R u113 Z2557 113),(R (R (R Z7478 u16 16) u64 64) u80 80),(R u113 Z2557 113),(R u113 Z2557 113)⟩⟩,⟨⟨Z163,(R (R Z4210 u32 32) u96 96),Z163,Z163⟩,⟨(R u20 Z997 20),Z5976,(R u20 Z997 20),(R u20 Z997 20)⟩,⟨(R (R u38 Z1946 38) u46 46),(R (R (R Z6941 u16 16) u54 54) u80 80),(R (R u38 Z1946 38) u46 46),(R (R u38 Z1946 38) u46 46)⟩,⟨(R u113 Z2927 113),Z7579,(R u113 Z2927 113),(R u113 Z2927 113)⟩⟩,⟨⟨(R u103 Z342 103),Z4758,(R u103 Z342 103),(R u103 Z342 103)⟩,⟨Z1193,Z6282,Z1193,Z1193⟩,⟨(R Z2184 u108 108),Z7227,(R Z2184 u108 108),(R Z2184 u108 108)⟩,⟨Z3260,Z7695,Z3260,Z3260⟩⟩,⟨⟨Z498,(R (R Z5007 u32 32) u96 96),Z498,Z498⟩,⟨Z1416,(R Z6466 u108 108),Z1416,Z1416⟩,⟨(R u45 Z2385 45),(R (R Z7405 u16 16) u80 80),(R u45 Z2385 45),(R u45 Z2385 45)⟩,⟨Z3574,(R (R Z7829 u64 64) u108 108),Z3574,Z3574⟩⟩⟩,⟨⟨⟨Z35,Z3882,Z35,Z35⟩,⟨(R Z721 u80 80),(R (R Z5535 u32 32) u96 96),(R Z721 u80 80),(R Z721 u80 80)⟩,⟨(R u103 Z1809 103),Z6818,(R u103 Z1809 103),(R u103 Z1809 103)⟩,⟨(R u113 Z2613 113),(R Z7496 u54 54),(R u113 Z2613 113),(R u113 Z2613 113)⟩⟩,⟨⟨(R u65 Z221 65),(R (R Z4425 u32 32) u96 96),(R u65 Z221 65),(R u65 Z221 65)⟩,⟨(R u93 Z1076 93),Z6022,(R u93 Z1076 93),(R u93 Z1076 93)⟩,⟨(R u103 Z2022 103),(R (R Z7069 u16 16) u80 80),(R u103 Z2022 103),(R u103 Z2022 103)⟩,⟨Z2992,Z7601,Z2992,Z2992⟩⟩,⟨⟨Z372,Z4825,Z372,Z372⟩,⟨(R u56 (R u20 Z1220 20) 56),(R (R Z6313 u16 16) u80 80),(R u56 (R u20 Z1220 20) 56),(R u56 (R u20 Z1220 20) 56)⟩,⟨Z2231,(R (R Z7294 u16 16) u80 80),Z2231,Z2231⟩,⟨Z3333,(R Z7715 u108 108),Z3333,Z3333⟩⟩,⟨⟨Z518,Z5101,Z518,Z518⟩,⟨(R u93 Z1486 93),Z6546,(R u93 Z1486 93),(R u93 Z1486 93)⟩,⟨Z2440,(R (R (R Z7422 u16 16) u64 64) u80 80),Z2440,Z2440⟩,Z3644⟩⟩,⟨⟨⟨(R u65 Z68 65),Z4032,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R u49 (R u1 Z849 1) 49),Z5610,(R u49 (R u1 Z849 1) 49),(R u49 (R u1 Z849 1) 49)⟩,⟨Z1832,(R Z6838 u64 64),Z1832,Z1832⟩,⟨(R (R (R Z2781 u102 102) u120 120) u126 126),Z7519,(R (R (R Z2781 u102 102) u120 120) u126 126),(R (R (R Z2781 u102 102) u120 120) u126 126)⟩⟩,⟨⟨Z276,(R (R Z4526 u32 32) u96 96),Z276,Z276⟩,⟨Z1135,Z6102,Z1135,Z1135⟩,⟨(R u56 Z2049 56),(R Z7130 u108 108),(R u56 Z2049 56),(R u56 Z2049 56)⟩,⟨(R Z3051 u91 91),Z7628,(R Z3051 u91 91),(R Z3051 u91 91)⟩⟩,⟨⟨(R Z400 u80 80),Z4888,(R Z400 u80 80),(R Z400 u80 80)⟩,⟨Z1322,(R (R Z6344 u16 16) u80 80),Z1322,Z1322⟩,⟨Z2257,Z7320,Z2257,Z2257⟩,⟨Z3395,(R Z7747 u64 64),Z3395,Z3395⟩⟩,⟨⟨Z556,(R (R Z5147 u32 32) u96 96),Z556,Z556⟩,⟨(R u62 (R u29 Z1507 29) 62),(R Z6656 u54 54),(R u62 (R u29 Z1507 29) 62),(R u62 (R u29 Z1507 29) 62)⟩,⟨(R u49 Z2498 49),(R (R (R Z7439 u16 16) u54 54) u80 80),(R u49 Z2498 49),(R u49 Z2498 49)⟩,Z3722⟩⟩,⟨⟨⟨(R u65 Z115 65),Z4096,(R u65 Z115 65),(R u65 Z115 65)⟩,⟨Z936,(R (R Z5732 u32 32) u96 96),Z936,Z936⟩,⟨Z1860,(R Z6863 u108 108),Z1860,Z1860⟩,⟨Z2831,(R Z7552 u54 54),Z2831,Z2831⟩⟩,⟨⟨Z314,Z4587,Z314,Z314⟩,⟨Z1161,Z6182,Z1161,Z1161⟩,⟨Z2133,(R (R (R Z7197 u16 16) u54 54) u80 80),Z2133,Z2133⟩,⟨(R u109 (R u93 Z3147 93) 109),Z7658,(R u109 (R u93 Z3147 93) 109),(R u109 (R u93 Z3147 93) 109)⟩⟩,⟨⟨Z463,Z4969,Z463,Z463⟩,⟨Z1357,Z6402,Z1357,Z1357⟩,⟨(R u109 Z2318 109),(R Z7352 u64 64),(R u109 Z2318 109),(R u109 Z2318 109)⟩,⟨Z3462,(R (R Z7781 u64 64) u108 108),Z3462,Z3462⟩⟩,⟨⟨Z581,(R (R Z5261 u32 32) u96 96),Z581,Z581⟩,⟨(R u93 Z1594 93),Z6771,(R u93 Z1594 93),(R u93 Z1594 93)⟩,⟨(R u113 Z2520 113),(R (R (R Z7460 u16 16) u64 64) u80 80),(R u113 Z2520 113),(R u113 Z2520 113)⟩,Z3764⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3861,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R u109 (R u93 Z663 93) 109),(R (R Z5457 u32 32) u96 96),(R u109 (R u93 Z663 93) 109),(R u109 (R u93 Z663 93) 109)⟩,⟨(R Z1761 u102 102),Z6803,(R Z1761 u102 102),(R Z1761 u102 102)⟩,⟨(R u49 Z2577 49),(R (R (R (R Z7482 u16 16) u54 54) u64 64) u80 80),(R u49 Z2577 49),(R u49 Z2577 49)⟩⟩,⟨⟨Z178,Z4216,Z178,Z178⟩,⟨(R u20 Z1001 20),Z5986,(R u20 Z1001 20),(R u20 Z1001 20)⟩,⟨(R u103 Z2004 103),Z6962,(R u103 Z2004 103),(R u103 Z2004 103)⟩,⟨Z2942,(R Z7583 u54 54),Z2942,Z2942⟩⟩,⟨⟨(R u103 Z346 103),Z4770,(R u103 Z346 103),(R u103 Z346 103)⟩,⟨Z1198,(R (R Z6293 u16 16) u80 80),Z1198,Z1198⟩,⟨(R Z2188 u108 108),Z7242,(R Z2188 u108 108),(R Z2188 u108 108)⟩,⟨(R (R (R Z3314 u96 96) u120 120) u126 126),Z7699,(R (R (R Z3314 u96 96) u120 120) u126 126),(R (R (R Z3314 u96 96) u120 120) u126 126)⟩⟩,⟨⟨Z502,Z5036,Z502,Z502⟩,⟨(R (R (R Z1460 u84 84) u91 91) u96 96),Z6496,(R (R (R Z1460 u84 84) u91 91) u96 96),(R (R (R Z1460 u84 84) u91 91) u96 96)⟩,⟨(R u45 Z2398 45),(R (R Z7409 u16 16) u80 80),(R u45 Z2398 45),(R u45 Z2398 45)⟩,⟨Z3589,(R Z7834 u54 54),Z3589,Z3589⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3886,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R Z745 u16 16),Z5544,(R Z745 u16 16),(R Z745 u16 16)⟩,⟨Z1820,Z6823,Z1820,Z1820⟩,⟨(R u113 Z2617 113),Z7501,(R u113 Z2617 113),(R u113 Z2617 113)⟩⟩,⟨⟨Z244,Z4431,Z244,Z244⟩,⟨Z1095,(R (R Z6042 u16 16) u80 80),Z1095,Z1095⟩,⟨(R u103 Z2027 103),(R (R Z7074 u16 16) u80 80),(R u103 Z2027 103),(R u103 Z2027 103)⟩,⟨Z3019,Z7606,Z3019,Z3019⟩⟩,⟨⟨(R Z378 u16 16),Z4833,(R Z378 u16 16),(R Z378 u16 16)⟩,⟨(R (R Z1250 u84 84) u120 120),(R (R Z6318 u16 16) u80 80),(R (R Z1250 u84 84) u120 120),(R (R Z1250 u84 84) u120 120)⟩,⟨(R Z2238 u108 108),(R (R Z7298 u16 16) u80 80),(R Z2238 u108 108),(R Z2238 u108 108)⟩,⟨Z3351,(R Z7724 u54 54),Z3351,Z3351⟩⟩,⟨⟨Z528,Z5114,Z528,Z528⟩,⟨(R u93 Z1490 93),Z6562,(R u93 Z1490 93),(R u93 Z1490 93)⟩,⟨(R (R (R Z2459 u16 16) u46 46) u64 64),(R (R Z7426 u16 16) u80 80),(R (R (R Z2459 u16 16) u46 46) u64 64),(R (R (R Z2459 u16 16) u46 46) u64 64)⟩,Z3651⟩⟩,⟨⟨⟨Z87,Z4055,Z87,Z87⟩,⟨(R u113 (R u65 Z875 65) 113),(R (R (R Z5657 u32 32) u91 91) u96 96),(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨Z1836,Z6842,Z1836,Z1836⟩,⟨(R (R Z2785 u102 102) u126 126),(R Z7524 u108 108),(R (R Z2785 u102 102) u126 126),(R (R Z2785 u102 102) u126 126)⟩⟩,⟨⟨Z287,(R (R Z4532 u32 32) u96 96),Z287,Z287⟩,⟨Z1141,Z6126,Z1141,Z1141⟩,⟨(R u103 Z2065 103),(R Z7158 u54 54),(R u103 Z2065 103),(R u103 Z2065 103)⟩,⟨(R u124 Z3083 124),Z7635,(R u124 Z3083 124),(R u124 Z3083 124)⟩⟩,⟨⟨(R Z404 u80 80),Z4923,(R Z404 u80 80),(R Z404 u80 80)⟩,⟨Z1335,Z6354,Z1335,Z1335⟩,⟨(R Z2267 u60 60),(R Z7325 u108 108),(R Z2267 u60 60),(R Z2267 u60 60)⟩,⟨Z3412,(R Z7754 u54 54),Z3412,Z3412⟩⟩,⟨⟨(R Z562 u91 91),Z5178,(R Z562 u91 91),(R Z562 u91 91)⟩,⟨(R u93 Z1531 93),Z6694,(R u93 Z1531 93),(R u93 Z1531 93)⟩,⟨(R u113 Z2508 113),(R (R Z7445 u16 16) u80 80),(R u113 Z2508 113),(R u113 Z2508 113)⟩,Z3733⟩⟩,⟨⟨⟨(R u65 Z125 65),Z4136,(R u65 Z125 65),(R u65 Z125 65)⟩,⟨(R (R Z983 u84 84) u91 91),(R (R Z5742 u32 32) u96 96),(R (R Z983 u84 84) u91 91),(R (R Z983 u84 84) u91 91)⟩,⟨(R Z1868 u108 108),(R Z6869 u54 54),(R Z1868 u108 108),(R Z1868 u108 108)⟩,⟨(R u56 Z2846 56),Z7564,(R u56 Z2846 56),(R u56 Z2846 56)⟩⟩,⟨⟨(R Z325 u39 39),Z4656,(R Z325 u39 39),(R Z325 u39 39)⟩,⟨Z1170,Z6198,Z1170,Z1170⟩,⟨Z2152,Z7202,Z2152,Z2152⟩,⟨(R (R u62 (R (R Z3180 u54 54) u61 61) 62) u64 64),(R Z7667 u108 108),(R (R u62 (R (R Z3180 u54 54) u61 61) 62) u64 64),(R (R u62 (R (R Z3180 u54 54) u61 61) 62) u64 64)⟩⟩,⟨⟨Z478,(R Z4979 u91 91),Z478,Z478⟩,⟨Z1369,Z6414,Z1369,Z1369⟩,⟨(R u109 Z2322 109),(R Z7376 u64 64),(R u109 Z2322 109),(R u109 Z2322 109)⟩,⟨Z3467,(R Z7797 u108 108),Z3467,Z3467⟩⟩,⟨⟨(R Z590 u16 16),Z5271,(R Z590 u16 16),(R Z590 u16 16)⟩,⟨(R u49 (R u1 Z1675 1) 49),(R (R Z6781 u16 16) u80 80),(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u49 Z2526 49),(R (R Z7464 u16 16) u80 80),(R u49 Z2526 49),(R u49 Z2526 49)⟩,Z3773⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3874,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R (R Z693 u16 16) u46 46),Z5493,(R (R Z693 u16 16) u46 46),(R (R Z693 u16 16) u46 46)⟩,⟨(R Z1786 u39 39),Z6808,(R Z1786 u39 39),(R Z1786 u39 39)⟩,⟨(R u49 Z2589 49),(R (R (R Z7487 u16 16) u64 64) u80 80),(R u49 Z2589 49),(R u49 Z2589 49)⟩⟩,⟨⟨(R Z188 u84 84),Z4232,(R Z188 u84 84),(R Z188 u84 84)⟩,⟨(R u20 Z1005 20),Z5996,(R u20 Z1005 20),(R u20 Z1005 20)⟩,⟨(R u103 Z2009 103),(R Z6996 u54 54),(R u103 Z2009 103),(R u103 Z2009 103)⟩,⟨(R u62 Z2965 62),(R Z7587 u64 64),(R u62 Z2965 62),(R u62 Z2965 62)⟩⟩,⟨⟨Z356,Z4779,Z356,Z356⟩,⟨Z1204,(R (R Z6300 u16 16) u80 80),Z1204,Z1204⟩,⟨Z2198,Z7246,Z2198,Z2198⟩,⟨Z3320,Z7703,Z3320,Z3320⟩⟩,⟨⟨Z506,(R Z5061 u91 91),Z506,Z506⟩,⟨(R u29 Z1471 29),(R Z6516 u54 54),(R u29 Z1471 29),(R u29 Z1471 29)⟩,⟨(R u109 Z2412 109),(R (R Z7413 u16 16) u80 80),(R u109 Z2412 109),(R u109 Z2412 109)⟩,Z3613⟩⟩,⟨⟨⟨(R u1 Z44 1),(R (R Z4006 u32 32) u96 96),(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z750,Z5571,Z750,Z750⟩,⟨Z1824,Z6829,Z1824,Z1824⟩,⟨(R u124 Z2668 124),Z7509,(R u124 Z2668 124),(R u124 Z2668 124)⟩⟩,⟨⟨Z261,(R (R (R Z4470 u32 32) u91 91) u96 96),Z261,Z261⟩,⟨(R Z1119 u54 54),Z6058,(R Z1119 u54 54),(R Z1119 u54 54)⟩,⟨(R u38 Z2041 38),(R Z7088 u108 108),(R u38 Z2041 38),(R u38 Z2041 38)⟩,⟨(R Z3024 u60 60),(R Z7612 u108 108),(R Z3024 u60 60),(R Z3024 u60 60)⟩⟩,⟨⟨Z383,(R (R Z4852 u32 32) u96 96),Z383,Z383⟩,⟨Z1254,(R (R Z6326 u16 16) u80 80),Z1254,Z1254⟩,⟨Z2243,(R (R (R Z7302 u16 16) u54 54) u80 80),Z2243,Z2243⟩,⟨Z3359,Z7730,Z3359,Z3359⟩⟩,⟨⟨Z536,(R (R (R Z5127 u32 32) u91 91) u96 96),Z536,Z536⟩,⟨(R u93 Z1494 93),Z6606,(R u93 Z1494 93),(R u93 Z1494 93)⟩,⟨(R Z2482 u108 108),(R (R Z7430 u16 16) u80 80),(R Z2482 u108 108),(R Z2482 u108 108)⟩,Z3674⟩⟩,⟨⟨⟨(R u1 Z91 1),(R Z4075 u91 91),(R u1 Z91 1),(R u1 Z91 1)⟩,⟨Z908,(R Z5667 u91 91),Z908,Z908⟩,⟨Z1845,(R Z6849 u108 108),Z1845,Z1845⟩,⟨(R u56 Z2791 56),Z7533,(R u56 Z2791 56),(R u56 Z2791 56)⟩⟩,⟨⟨(R Z296 u102 102),(R (R Z4549 u32 32) u96 96),(R Z296 u102 102),(R Z296 u102 102)⟩,⟨Z1145,Z6146,Z1145,Z1145⟩,⟨(R u45 Z2090 45),(R (R Z7188 u16 16) u80 80),(R u45 Z2090 45),(R u45 Z2090 45)⟩,⟨(R u124 Z3091 124),Z7641,(R u124 Z3091 124),(R u124 Z3091 124)⟩⟩,⟨⟨Z429,Z4930,Z429,Z429⟩,⟨Z1344,Z6366,Z1344,Z1344⟩,⟨(R u45 Z2305 45),(R Z7336 u108 108),(R u45 Z2305 45),(R u45 Z2305 45)⟩,⟨Z3434,Z7763,Z3434,Z3434⟩⟩,⟨⟨Z567,Z5221,Z567,Z567⟩,⟨Z1553,(R (R Z6749 u16 16) u80 80),Z1553,Z1553⟩,⟨(R u113 Z2512 113),(R (R Z7450 u16 16) u80 80),(R u113 Z2512 113),(R u113 Z2512 113)⟩,Z3741⟩⟩,⟨⟨⟨(R u65 Z129 65),(R (R Z4148 u32 32) u96 96),(R u65 Z129 65),(R u65 Z129 65)⟩,⟨(R Z988 u91 91),Z5856,(R Z988 u91 91),(R Z988 u91 91)⟩,⟨(R u45 (R u38 Z1879 38) 45),(R Z6883 u64 64),(R u45 (R u38 Z1879 38) 45),(R u45 (R u38 Z1879 38) 45)⟩,⟨(R (R u56 (R Z2862 u54 54) 56) u64 64),Z7570,(R (R u56 (R Z2862 u54 54) 56) u64 64),(R (R u56 (R Z2862 u54 54) 56) u64 64)⟩⟩,⟨⟨Z331,(R (R Z4740 u32 32) u96 96),Z331,Z331⟩,⟨Z1179,Z6226,Z1179,Z1179⟩,⟨(R Z2159 u46 46),Z7213,(R Z2159 u46 46),(R Z2159 u46 46)⟩,⟨Z3211,(R Z7677 u64 64),Z3211,Z3211⟩⟩,⟨⟨Z486,Z4990,Z486,Z486⟩,⟨Z1381,(R Z6424 u108 108),Z1381,Z1381⟩,⟨(R u109 Z2326 109),(R Z7387 u64 64),(R u109 Z2326 109),(R u109 Z2326 109)⟩,⟨Z3527,(R Z7807 u64 64),Z3527,Z3527⟩⟩,⟨⟨Z605,Z5302,Z605,Z605⟩,⟨(R u113 (R u65 Z1701 65) 113),(R (R Z6785 u16 16) u80 80),(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u113 Z2549 113),(R (R (R Z7468 u16 16) u80 80) u108 108),(R u113 Z2549 113),(R u113 Z2549 113)⟩,Z3827⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z3847,(R u1 Z9 1),(R u1 Z9 1)⟩,⟨(R (R Z617 u80 80) u108 108),Z5425,(R (R Z617 u80 80) u108 108),(R (R Z617 u80 80) u108 108)⟩,⟨(R u38 Z1729 38),(R (R (R Z6792 u16 16) u64 64) u80 80),(R u38 Z1729 38),(R u38 Z1729 38)⟩,⟨(R u113 Z2554 113),(R (R (R Z7474 u16 16) u54 54) u80 80),(R u113 Z2554 113),(R u113 Z2554 113)⟩⟩,⟨⟨Z159,Z4195,Z159,Z159⟩,⟨(R u20 Z994 20),(R (R Z5970 u16 16) u80 80),(R u20 Z994 20),(R u20 Z994 20)⟩,⟨(R u38 Z1931 38),(R (R Z6934 u16 16) u80 80),(R u38 Z1931 38),(R u38 Z1931 38)⟩,⟨(R u49 Z2895 49),Z7576,(R u49 Z2895 49),(R u49 Z2895 49)⟩⟩,⟨⟨(R u103 Z336 103),Z4754,(R u103 Z336 103),(R u103 Z336 103)⟩,⟨Z1184,(R Z6266 u108 108),Z1184,Z1184⟩,⟨Z2180,(R Z7220 u108 108),Z2180,Z2180⟩,⟨Z3242,(R Z7690 u108 108),Z3242,Z3242⟩⟩,⟨⟨Z495,(R (R Z5002 u32 32) u96 96),Z495,Z495⟩,⟨Z1386,Z6450,Z1386,Z1386⟩,⟨(R (R Z2381 u102 102) u126 126),(R (R Z7402 u16 16) u80 80),(R (R Z2381 u102 102) u126 126),(R (R Z2381 u102 102) u126 126)⟩,⟨Z3540,(R (R Z7822 u64 64) u108 108),Z3540,Z3540⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3879,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R Z718 u80 80),(R (R (R Z5521 u32 32) u91 91) u96 96),(R Z718 u80 80),(R Z718 u80 80)⟩,⟨(R u103 Z1798 103),Z6815,(R u103 Z1798 103),(R u103 Z1798 103)⟩,⟨(R u113 Z2604 113),Z7492,(R u113 Z2604 113),(R u113 Z2604 113)⟩⟩,⟨⟨(R Z193 u84 84),Z4345,(R Z193 u84 84),(R Z193 u84 84)⟩,⟨Z1042,(R Z6012 u54 54),Z1042,Z1042⟩,⟨(R u103 Z2016 103),Z7034,(R u103 Z2016 103),(R u103 Z2016 103)⟩,⟨(R u124 Z2986 124),Z7597,(R u124 Z2986 124),(R u124 Z2986 124)⟩⟩,⟨⟨Z365,Z4812,Z365,Z365⟩,⟨(R u20 Z1213 20),(R (R Z6309 u16 16) u80 80),(R u20 Z1213 20),(R u20 Z1213 20)⟩,⟨Z2212,(R Z7278 u54 54),Z2212,Z2212⟩,⟨Z3326,Z7710,Z3326,Z3326⟩⟩,⟨⟨Z511,Z5088,Z511,Z511⟩,⟨(R (R u29 Z1483 29) u61 61),Z6538,(R (R u29 Z1483 29) u61 61),(R (R u29 Z1483 29) u61 61)⟩,⟨(R u109 (R u103 Z2423 103) 109),(R (R (R Z7418 u16 16) u54 54) u80 80),(R u109 (R u103 Z2423 103) 109),(R u109 (R u103 Z2423 103) 109)⟩,Z3639⟩⟩,⟨⟨⟨(R u65 Z65 65),Z4024,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z776,(R (R Z5602 u32 32) u96 96),Z776,Z776⟩,⟨Z1829,Z6835,Z1829,Z1829⟩,⟨(R u113 Z2714 113),(R Z7515 u108 108),(R u113 Z2714 113),(R u113 Z2714 113)⟩⟩,⟨⟨(R u38 Z267 38),(R (R Z4514 u32 32) u96 96),(R u38 Z267 38),(R u38 Z267 38)⟩,⟨Z1132,Z6086,Z1132,Z1132⟩,⟨(R u56 (R u38 Z2046 38) 56),Z7120,(R u56 (R u38 Z2046 38) 56),(R u56 (R u38 Z2046 38) 56)⟩,⟨(R u124 Z3033 124),(R Z7618 u54 54),(R u124 Z3033 124),(R u124 Z3033 124)⟩⟩,⟨⟨Z392,Z4862,Z392,Z392⟩,⟨(R Z1304 u91 91),(R (R Z6338 u16 16) u80 80),(R Z1304 u91 91),(R Z1304 u91 91)⟩,⟨Z2251,Z7310,Z2251,Z2251⟩,⟨Z3388,(R Z7741 u108 108),Z3388,Z3388⟩⟩,⟨⟨Z545,(R (R Z5141 u32 32) u96 96),Z545,Z545⟩,⟨Z1500,(R Z6638 u108 108),Z1500,Z1500⟩,⟨(R (R Z2487 u80 80) u108 108),(R (R Z7436 u16 16) u80 80),(R (R Z2487 u80 80) u108 108),(R (R Z2487 u80 80) u108 108)⟩,Z3710⟩⟩,⟨⟨⟨(R u1 Z102 1),Z4083,(R u1 Z102 1),(R u1 Z102 1)⟩,⟨(R Z931 u84 84),(R (R Z5711 u32 32) u96 96),(R Z931 u84 84),(R Z931 u84 84)⟩,⟨Z1854,Z6857,Z1854,Z1854⟩,⟨Z2828,(R Z7548 u108 108),Z2828,Z2828⟩⟩,⟨⟨Z302,Z4564,Z302,Z302⟩,⟨Z1154,(R (R Z6174 u16 16) u80 80),Z1154,Z1154⟩,⟨(R u109 Z2121 109),(R (R Z7194 u16 16) u80 80),(R u109 Z2121 109),(R u109 Z2121 109)⟩,⟨(R u124 (R Z3102 u108 108) 124),(R Z7647 u54 54),(R u124 (R Z3102 u108 108) 124),(R u124 (R Z3102 u108 108) 124)⟩⟩,⟨⟨(R u65 Z447 65),Z4960,(R u65 Z447 65),(R u65 Z447 65)⟩,⟨Z1354,Z6386,Z1354,Z1354⟩,⟨(R u109 Z2315 109),(R Z7346 u108 108),(R u109 Z2315 109),(R u109 Z2315 109)⟩,⟨Z3456,(R Z7775 u64 64),Z3456,Z3456⟩⟩,⟨⟨Z575,(R Z5248 u91 91),Z575,Z575⟩,⟨(R u29 Z1568 29),(R Z6763 u64 64),(R u29 Z1568 29),(R u29 Z1568 29)⟩,⟨(R u113 Z2517 113),(R (R Z7455 u16 16) u80 80),(R u113 Z2517 113),(R u113 Z2517 113)⟩,Z3761⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3855,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R u45 (R u29 Z637 29) 45),(R Z5449 u91 91),(R u45 (R u29 Z637 29) 45),(R u45 (R u29 Z637 29) 45)⟩,⟨Z1754,(R Z6799 u108 108),Z1754,Z1754⟩,⟨(R u113 Z2558 113),(R (R (R Z7479 u16 16) u54 54) u80 80),(R u113 Z2558 113),(R u113 Z2558 113)⟩⟩,⟨⟨Z172,(R (R Z4211 u32 32) u96 96),Z172,Z172⟩,⟨(R u20 Z998 20),Z5978,(R u20 Z998 20),(R u20 Z998 20)⟩,⟨(R (R (R u38 Z1948 38) u46 46) u54 54),(R (R Z6944 u16 16) u80 80),(R (R (R u38 Z1948 38) u46 46) u54 54),(R (R (R u38 Z1948 38) u46 46) u54 54)⟩,⟨(R u113 Z2933 113),Z7580,(R u113 Z2933 113),(R u113 Z2933 113)⟩⟩,⟨⟨Z343,Z4761,Z343,Z343⟩,⟨Z1195,Z6286,Z1195,Z1195⟩,⟨(R Z2185 u108 108),Z7238,(R Z2185 u108 108),(R Z2185 u108 108)⟩,⟨Z3261,(R Z7696 u64 64),Z3261,Z3261⟩⟩,⟨⟨Z499,(R (R Z5011 u32 32) u96 96),Z499,Z499⟩,⟨(R u20 Z1421 20),Z6470,(R u20 Z1421 20),(R u20 Z1421 20)⟩,⟨(R u45 Z2386 45),(R (R (R Z7406 u16 16) u54 54) u80 80),(R u45 Z2386 45),(R u45 Z2386 45)⟩,⟨Z3575,(R Z7830 u108 108),Z3575,Z3575⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3883,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z722,(R (R Z5536 u32 32) u96 96),Z722,Z722⟩,⟨Z1815,Z6819,Z1815,Z1815⟩,⟨(R u113 Z2614 113),Z7498,(R u113 Z2614 113),(R u113 Z2614 113)⟩⟩,⟨⟨(R u65 Z227 65),(R (R Z4426 u32 32) u96 96),(R u65 Z227 65),(R u65 Z227 65)⟩,⟨(R u93 Z1077 93),(R Z6026 u64 64),(R u93 Z1077 93),(R u93 Z1077 93)⟩,⟨(R u103 Z2024 103),(R (R Z7070 u16 16) u80 80),(R u103 Z2024 103),(R u103 Z2024 103)⟩,⟨(R Z2997 u126 126),Z7602,(R Z2997 u126 126),(R Z2997 u126 126)⟩⟩,⟨⟨(R Z374 u16 16),(R (R Z4827 u32 32) u96 96),(R Z374 u16 16),(R Z374 u16 16)⟩,⟨Z1230,(R (R Z6314 u16 16) u80 80),Z1230,Z1230⟩,⟨Z2235,(R (R Z7295 u16 16) u80 80),Z2235,Z2235⟩,⟨Z3335,(R Z7716 u108 108),Z3335,Z3335⟩⟩,⟨⟨Z519,(R Z5103 u91 91),Z519,Z519⟩,⟨(R u93 Z1487 93),(R Z6552 u54 54),(R u93 Z1487 93),(R u93 Z1487 93)⟩,⟨(R (R Z2456 u46 46) u64 64),(R (R Z7423 u16 16) u80 80),(R (R Z2456 u46 46) u64 64),(R (R Z2456 u46 46) u64 64)⟩,Z3645⟩⟩,⟨⟨⟨(R u65 Z69 65),Z4047,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R u49 (R u1 Z850 1) 49),Z5633,(R u49 (R u1 Z850 1) 49),(R u49 (R u1 Z850 1) 49)⟩,⟨Z1833,Z6839,Z1833,Z1833⟩,⟨(R (R Z2782 u120 120) u126 126),Z7520,(R (R Z2782 u120 120) u126 126),(R (R Z2782 u120 120) u126 126)⟩⟩,⟨⟨Z281,(R (R Z4527 u32 32) u96 96),Z281,Z281⟩,⟨Z1136,(R (R Z6110 u16 16) u80 80),Z1136,Z1136⟩,⟨(R u56 Z2050 56),(R Z7138 u108 108),(R u56 Z2050 56),(R u56 Z2050 56)⟩,⟨(R u124 Z3079 124),Z7630,(R u124 Z3079 124),(R u124 Z3079 124)⟩⟩,⟨⟨(R Z401 u80 80),Z4897,(R Z401 u80 80),(R Z401 u80 80)⟩,⟨Z1323,(R (R (R Z6346 u16 16) u64 64) u80 80),Z1323,Z1323⟩,⟨Z2260,Z7321,Z2260,Z2260⟩,⟨Z3399,(R Z7748 u108 108),Z3399,Z3399⟩⟩,⟨⟨(R Z559 u91 91),Z5150,(R Z559 u91 91),(R Z559 u91 91)⟩,⟨(R u29 Z1508 29),Z6658,(R u29 Z1508 29),(R u29 Z1508 29)⟩,⟨(R u49 Z2505 49),(R (R Z7442 u16 16) u80 80),(R u49 Z2505 49),(R u49 Z2505 49)⟩,Z3726⟩⟩,⟨⟨⟨(R u65 Z116 65),Z4099,(R u65 Z116 65),(R u65 Z116 65)⟩,⟨(R u20 Z941 20),(R (R Z5733 u32 32) u96 96),(R u20 Z941 20),(R u20 Z941 20)⟩,⟨Z1863,(R (R Z6864 u54 54) u108 108),Z1863,Z1863⟩,⟨(R u103 Z2832 103),(R Z7556 u64 64),(R u103 Z2832 103),(R u103 Z2832 103)⟩⟩,⟨⟨Z317,Z4588,Z317,Z317⟩,⟨Z1164,Z6186,Z1164,Z1164⟩,⟨Z2136,(R (R Z7199 u16 16) u80 80),Z2136,Z2136⟩,⟨(R u109 (R u93 Z3150 93) 109),(R Z7660 u108 108),(R u109 (R u93 Z3150 93) 109),(R u109 (R u93 Z3150 93) 109)⟩⟩,⟨⟨Z471,Z4972,Z471,Z471⟩,⟨Z1358,Z6406,Z1358,Z1358⟩,⟨(R u109 Z2319 109),(R Z7361 u64 64),(R u109 Z2319 109),(R u109 Z2319 109)⟩,⟨Z3463,(R Z7782 u54 54),Z3463,Z3463⟩⟩,⟨⟨Z585,(R (R Z5262 u32 32) u96 96),Z585,Z585⟩,⟨(R u93 Z1595 93),(R Z6778 u64 64),(R u93 Z1595 93),(R u93 Z1595 93)⟩,⟨(R u113 Z2521 113),(R (R (R Z7461 u16 16) u80 80) u108 108),(R u113 Z2521 113),(R u113 Z2521 113)⟩,Z3765⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3866,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R u109 (R u93 Z664 93) 109),(R (R Z5458 u32 32) u96 96),(R u109 (R u93 Z664 93) 109),(R u109 (R u93 Z664 93) 109)⟩,⟨Z1762,(R Z6805 u64 64),Z1762,Z1762⟩,⟨(R u49 Z2578 49),(R (R Z7484 u16 16) u80 80),(R u49 Z2578 49),(R u49 Z2578 49)⟩⟩,⟨⟨Z180,Z4227,Z180,Z180⟩,⟨(R u20 Z1002 20),Z5988,(R u20 Z1002 20),(R u20 Z1002 20)⟩,⟨(R u103 Z2006 103),(R Z6977 u54 54),(R u103 Z2006 103),(R u103 Z2006 103)⟩,⟨Z2946,Z7584,Z2946,Z2946⟩⟩,⟨⟨Z347,(R (R Z4773 u32 32) u96 96),Z347,Z347⟩,⟨Z1199,(R (R Z6294 u16 16) u80 80),Z1199,Z1199⟩,⟨Z2189,(R Z7243 u54 54),Z2189,Z2189⟩,⟨Z3317,(R Z7700 u54 54),Z3317,Z3317⟩⟩,⟨⟨Z503,Z5041,Z503,Z503⟩,⟨(R u29 Z1468 29),(R Z6506 u108 108),(R u29 Z1468 29),(R u29 Z1468 29)⟩,⟨(R u109 Z2409 109),(R (R (R Z7410 u16 16) u64 64) u80 80),(R u109 Z2409 109),(R u109 Z2409 109)⟩,⟨Z3591,(R (R Z7836 u54 54) u64 64),Z3591,Z3591⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3975,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R Z746 u16 16),Z5545,(R Z746 u16 16),(R Z746 u16 16)⟩,⟨Z1821,Z6826,Z1821,Z1821⟩,⟨Z2628,(R Z7505 u108 108),Z2628,Z2628⟩⟩,⟨⟨Z247,Z4442,Z247,Z247⟩,⟨Z1107,Z6046,Z1107,Z1107⟩,⟨(R u103 Z2028 103),(R (R (R Z7077 u16 16) u54 54) u80 80),(R u103 Z2028 103),(R u103 Z2028 103)⟩,⟨(R Z3020 u60 60),(R Z7607 u54 54),(R Z3020 u60 60),(R Z3020 u60 60)⟩⟩,⟨⟨(R Z379 u16 16),Z4837,(R Z379 u16 16),(R Z379 u16 16)⟩,⟨(R (R Z1251 u96 96) u120 120),(R (R (R Z6321 u16 16) u80 80) u108 108),(R (R Z1251 u96 96) u120 120),(R (R Z1251 u96 96) u120 120)⟩,⟨(R Z2239 u108 108),(R (R Z7299 u16 16) u80 80),(R Z2239 u108 108),(R Z2239 u108 108)⟩,⟨Z3352,(R (R Z7726 u54 54) u64 64),Z3352,Z3352⟩⟩,⟨⟨Z529,(R (R Z5116 u32 32) u96 96),Z529,Z529⟩,⟨(R u93 Z1491 93),(R Z6576 u108 108),(R u93 Z1491 93),(R u93 Z1491 93)⟩,⟨(R (R (R Z2461 u16 16) u46 46) u64 64),(R (R (R Z7427 u16 16) u80 80) u108 108),(R (R (R Z2461 u16 16) u46 46) u64 64),(R (R (R Z2461 u16 16) u46 46) u64 64)⟩,Z3656⟩⟩,⟨⟨⟨Z88,Z4063,Z88,Z88⟩,⟨(R u113 (R u65 Z876 65) 113),(R (R (R Z5658 u32 32) u91 91) u96 96),(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨Z1837,(R Z6843 u54 54),Z1837,Z1837⟩,⟨(R (R (R Z2786 u102 102) u120 120) u126 126),Z7525,(R (R (R Z2786 u102 102) u120 120) u126 126),(R (R (R Z2786 u102 102) u120 120) u126 126)⟩⟩,⟨⟨Z290,(R (R Z4534 u32 32) u96 96),Z290,Z290⟩,⟨Z1142,Z6130,Z1142,Z1142⟩,⟨Z2074,Z7170,Z2074,Z2074⟩,⟨(R u124 Z3085 124),(R Z7636 u108 108),(R u124 Z3085 124),(R u124 Z3085 124)⟩⟩,⟨⟨(R Z405 u80 80),Z4924,(R Z405 u80 80),(R Z405 u80 80)⟩,⟨Z1336,Z6358,Z1336,Z1336⟩,⟨(R Z2268 u60 60),Z7328,(R Z2268 u60 60),(R Z2268 u60 60)⟩,⟨Z3413,(R Z7758 u64 64),Z3413,Z3413⟩⟩,⟨⟨(R Z563 u91 91),Z5186,(R Z563 u91 91),(R Z563 u91 91)⟩,⟨(R u93 Z1532 93),(R (R Z6716 u16 16) u80 80),(R u93 Z1532 93),(R u93 Z1532 93)⟩,⟨(R u113 Z2509 113),(R (R (R Z7446 u16 16) u80 80) u108 108),(R u113 Z2509 113),(R u113 Z2509 113)⟩,Z3735⟩⟩,⟨⟨⟨(R u65 Z126 65),Z4138,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨(R (R Z984 u84 84) u91 91),(R (R Z5746 u32 32) u96 96),(R (R Z984 u84 84) u91 91),(R (R Z984 u84 84) u91 91)⟩,⟨(R Z1869 u108 108),(R Z6873 u64 64),(R Z1869 u108 108),(R Z1869 u108 108)⟩,⟨(R u56 Z2847 56),Z7567,(R u56 Z2847 56),(R u56 Z2847 56)⟩⟩,⟨⟨Z328,Z4691,Z328,Z328⟩,⟨Z1172,(R Z6206 u108 108),Z1172,Z1172⟩,⟨Z2156,Z7204,Z2156,Z2156⟩,⟨(R (R u62 (R (R Z3181 u46 46) u61 61) 62) u64 64),(R (R Z7668 u54 54) u108 108),(R (R u62 (R (R Z3181 u46 46) u61 61) 62) u64 64),(R (R u62 (R (R Z3181 u46 46) u61 61) 62) u64 64)⟩⟩,⟨⟨Z480,(R (R Z4980 u32 32) u96 96),Z480,Z480⟩,⟨Z1370,Z6416,Z1370,Z1370⟩,⟨(R u109 Z2323 109),(R (R Z7378 u54 54) u108 108),(R u109 Z2323 109),(R u109 Z2323 109)⟩,⟨Z3489,(R (R Z7798 u54 54) u108 108),Z3489,Z3489⟩⟩,⟨⟨Z593,Z5272,Z593,Z593⟩,⟨(R u49 (R u1 Z1678 1) 49),(R (R Z6782 u16 16) u80 80),(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u49 Z2530 49),(R (R Z7465 u16 16) u80 80),(R u49 Z2530 49),(R u49 Z2530 49)⟩,Z3774⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3875,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R (R Z694 u16 16) u46 46),Z5494,(R (R Z694 u16 16) u46 46),(R (R Z694 u16 16) u46 46)⟩,⟨(R Z1787 u39 39),Z6810,(R Z1787 u39 39),(R Z1787 u39 39)⟩,⟨(R u49 Z2590 49),(R (R (R Z7488 u16 16) u64 64) u80 80),(R u49 Z2590 49),(R u49 Z2590 49)⟩⟩,⟨⟨Z189,Z4252,Z189,Z189⟩,⟨(R u20 Z1006 20),Z5998,(R u20 Z1006 20),(R u20 Z1006 20)⟩,⟨(R u103 Z2010 103),(R (R Z7017 u54 54) u108 108),(R u103 Z2010 103),(R u103 Z2010 103)⟩,⟨(R Z2970 u60 60),Z7588,(R Z2970 u60 60),(R Z2970 u60 60)⟩⟩,⟨⟨Z357,Z4783,Z357,Z357⟩,⟨(R u56 Z1205 56),(R (R Z6302 u16 16) u80 80),(R u56 Z1205 56),(R u56 Z1205 56)⟩,⟨Z2199,Z7255,Z2199,Z2199⟩,⟨Z3321,(R Z7704 u64 64),Z3321,Z3321⟩⟩,⟨⟨Z507,(R (R Z5062 u32 32) u96 96),Z507,Z507⟩,⟨(R u29 Z1473 29),Z6518,(R u29 Z1473 29),(R u29 Z1473 29)⟩,⟨(R u109 (R u103 Z2419 103) 109),(R (R Z7414 u16 16) u80 80),(R u109 (R u103 Z2419 103) 109),(R u109 (R u103 Z2419 103) 109)⟩,Z3620⟩⟩,⟨⟨⟨(R u1 Z45 1),(R (R Z4007 u32 32) u96 96),(R u1 Z45 1),(R u1 Z45 1)⟩,⟨(R Z771 u80 80),Z5576,(R Z771 u80 80),(R Z771 u80 80)⟩,⟨Z1825,Z6831,Z1825,Z1825⟩,⟨(R (R Z2677 u84 84) u120 120),Z7510,(R (R Z2677 u84 84) u120 120),(R (R Z2677 u84 84) u120 120)⟩⟩,⟨⟨(R u38 Z262 38),(R (R (R Z4471 u32 32) u91 91) u96 96),(R u38 Z262 38),(R u38 Z262 38)⟩,⟨(R Z1120 u54 54),Z6062,(R Z1120 u54 54),(R Z1120 u54 54)⟩,⟨(R u56 (R u38 Z2042 38) 56),Z7096,(R u56 (R u38 Z2042 38) 56),(R u56 (R u38 Z2042 38) 56)⟩,⟨(R u124 Z3026 124),(R (R Z7613 u54 54) u108 108),(R u124 Z3026 124),(R u124 Z3026 124)⟩⟩,⟨⟨Z385,(R (R Z4853 u32 32) u96 96),Z385,Z385⟩,⟨(R u29 Z1255 29),(R (R Z6328 u16 16) u80 80),(R u29 Z1255 29),(R u29 Z1255 29)⟩,⟨Z2244,(R (R Z7303 u16 16) u80 80),Z2244,Z2244⟩,⟨Z3372,Z7733,Z3372,Z3372⟩⟩,⟨⟨Z538,(R Z5132 u91 91),Z538,Z538⟩,⟨(R u93 Z1495 93),Z6614,(R u93 Z1495 93),(R u93 Z1495 93)⟩,⟨(R (R Z2483 u80 80) u108 108),(R (R Z7432 u16 16) u80 80),(R (R Z2483 u80 80) u108 108),(R (R Z2483 u80 80) u108 108)⟩,Z3675⟩⟩,⟨⟨⟨(R u1 Z92 1),(R (R Z4077 u32 32) u96 96),(R u1 Z92 1),(R u1 Z92 1)⟩,⟨Z926,(R Z5693 u91 91),Z926,Z926⟩,⟨Z1847,Z6850,Z1847,Z1847⟩,⟨(R u56 Z2792 56),Z7536,(R u56 Z2792 56),(R u56 Z2792 56)⟩⟩,⟨⟨(R Z297 u102 102),(R (R Z4550 u32 32) u96 96),(R Z297 u102 102),(R Z297 u102 102)⟩,⟨Z1146,Z6154,Z1146,Z1146⟩,⟨(R u45 Z2095 45),(R (R Z7189 u16 16) u80 80),(R u45 Z2095 45),(R u45 Z2095 45)⟩,⟨(R u124 Z3093 124),(R Z7642 u64 64),(R u124 Z3093 124),(R u124 Z3093 124)⟩⟩,⟨⟨(R u65 Z434 65),Z4931,(R u65 Z434 65),(R u65 Z434 65)⟩,⟨Z1347,(R Z6374 u108 108),Z1347,Z1347⟩,⟨(R u45 Z2306 45),Z7341,(R u45 Z2306 45),(R u45 Z2306 45)⟩,⟨Z3451,(R Z7768 u64 64),Z3451,Z3451⟩⟩,⟨⟨Z568,(R (R Z5224 u32 32) u96 96),Z568,Z568⟩,⟨(R u29 Z1564 29),Z6751,(R u29 Z1564 29),(R u29 Z1564 29)⟩,⟨(R u113 Z2513 113),(R (R Z7451 u16 16) u80 80),(R u113 Z2513 113),(R u113 Z2513 113)⟩,Z3756⟩⟩,⟨⟨⟨(R u65 Z130 65),Z4152,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨(R u20 Z990 20),Z5954,(R u20 Z990 20),(R u20 Z990 20)⟩,⟨(R u45 (R u38 Z1880 38) 45),(R (R Z6886 u16 16) u80 80),(R u45 (R u38 Z1880 38) 45),(R u45 (R u38 Z1880 38) 45)⟩,⟨(R u56 (R Z2863 u54 54) 56),(R Z7571 u108 108),(R u56 (R Z2863 u54 54) 56),(R u56 (R Z2863 u54 54) 56)⟩⟩,⟨⟨Z332,Z4741,Z332,Z332⟩,⟨Z1180,(R (R Z6234 u16 16) u80 80),Z1180,Z1180⟩,⟨(R Z2161 u46 46),Z7215,(R Z2161 u46 46),(R Z2161 u46 46)⟩,⟨(R (R Z3233 u61 61) u64 64),(R Z7678 u54 54),(R (R Z3233 u61 61) u64 64),(R (R Z3233 u61 61) u64 64)⟩⟩,⟨⟨Z488,(R (R (R Z4991 u32 32) u91 91) u96 96),Z488,Z488⟩,⟨Z1382,Z6426,Z1382,Z1382⟩,⟨(R u109 Z2328 109),(R (R Z7398 u16 16) u80 80),(R u109 Z2328 109),(R u109 Z2328 109)⟩,⟨Z3528,(R Z7808 u54 54),Z3528,Z3528⟩⟩,⟨⟨(R (R Z613 u80 80) u108 108),(R Z5419 u91 91),(R (R Z613 u80 80) u108 108),(R (R Z613 u80 80) u108 108)⟩,⟨(R u113 (R u65 Z1704 65) 113),(R (R (R Z6786 u16 16) u80 80) u108 108),(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u113 Z2550 113),(R (R (R (R Z7469 u16 16) u54 54) u80 80) u108 108),(R u113 Z2550 113),(R u113 Z2550 113)⟩,Z3829⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z11 1),Z3848,(R u1 Z11 1),(R u1 Z11 1)⟩,⟨Z618,(R (R Z5432 u32 32) u96 96),Z618,Z618⟩,⟨(R u38 Z1730 38),Z6793,(R u38 Z1730 38),(R u38 Z1730 38)⟩,⟨(R u113 Z2555 113),(R (R Z7475 u16 16) u80 80),(R u113 Z2555 113),(R u113 Z2555 113)⟩⟩,⟨⟨(R u20 Z160 20),Z4203,(R u20 Z160 20),(R u20 Z160 20)⟩,⟨(R u20 Z995 20),(R (R Z5972 u16 16) u80 80),(R u20 Z995 20),(R u20 Z995 20)⟩,⟨(R u38 Z1937 38),(R (R Z6938 u16 16) u80 80),(R u38 Z1937 38),(R u38 Z1937 38)⟩,⟨(R u49 Z2908 49),(R Z7577 u64 64),(R u49 Z2908 49),(R u49 Z2908 49)⟩⟩,⟨⟨Z340,Z4755,Z340,Z340⟩,⟨Z1187,Z6270,Z1187,Z1187⟩,⟨Z2182,Z7224,Z2182,Z2182⟩,⟨Z3246,(R Z7692 u54 54),Z3246,Z3246⟩⟩,⟨⟨Z496,(R (R Z5005 u32 32) u96 96),Z496,Z496⟩,⟨Z1413,Z6454,Z1413,Z1413⟩,⟨Z2382,(R (R Z7403 u16 16) u80 80),Z2382,Z2382⟩,⟨Z3566,(R (R Z7823 u54 54) u108 108),Z3566,Z3566⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3880,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R Z719 u80 80),(R Z5526 u91 91),(R Z719 u80 80),(R Z719 u80 80)⟩,⟨Z1800,Z6816,Z1800,Z1800⟩,⟨(R u113 Z2605 113),(R Z7494 u108 108),(R u113 Z2605 113),(R u113 Z2605 113)⟩⟩,⟨⟨(R u1 Z195 1),(R (R Z4379 u32 32) u96 96),(R u1 Z195 1),(R u1 Z195 1)⟩,⟨(R u29 Z1044 29),Z6014,(R u29 Z1044 29),(R u29 Z1044 29)⟩,⟨(R u103 Z2020 103),Z7057,(R u103 Z2020 103),(R u103 Z2020 103)⟩,⟨(R u124 Z2987 124),(R Z7598 u108 108),(R u124 Z2987 124),(R u124 Z2987 124)⟩⟩,⟨⟨Z366,(R (R Z4815 u32 32) u96 96),Z366,Z366⟩,⟨(R u56 (R u20 Z1214 20) 56),(R (R Z6310 u16 16) u80 80),(R u56 (R u20 Z1214 20) 56),(R u56 (R u20 Z1214 20) 56)⟩,⟨Z2229,Z7290,Z2229,Z2229⟩,⟨Z3327,(R (R Z7713 u54 54) u108 108),Z3327,Z3327⟩⟩,⟨⟨Z512,(R (R Z5091 u32 32) u96 96),Z512,Z512⟩,⟨(R u93 Z1484 93),(R Z6542 u108 108),(R u93 Z1484 93),(R u93 Z1484 93)⟩,⟨(R u109 Z2424 109),(R (R Z7420 u16 16) u80 80),(R u109 Z2424 109),(R u109 Z2424 109)⟩,Z3641⟩⟩,⟨⟨⟨(R u65 Z66 65),Z4027,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R u49 (R u1 Z840 1) 49),(R (R Z5603 u32 32) u96 96),(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨Z1830,Z6836,Z1830,Z1830⟩,⟨(R u113 Z2719 113),Z7516,(R u113 Z2719 113),(R u113 Z2719 113)⟩⟩,⟨⟨Z268,(R (R Z4515 u32 32) u96 96),Z268,Z268⟩,⟨Z1133,Z6090,Z1133,Z1133⟩,⟨(R u56 Z2047 56),(R Z7121 u108 108),(R u56 Z2047 56),(R u56 Z2047 56)⟩,⟨Z3037,(R Z7622 u64 64),Z3037,Z3037⟩⟩,⟨⟨Z395,Z4863,Z395,Z395⟩,⟨Z1307,(R (R Z6340 u16 16) u80 80),Z1307,Z1307⟩,⟨Z2253,Z7316,Z2253,Z2253⟩,⟨Z3392,Z7742,Z3392,Z3392⟩⟩,⟨⟨Z547,(R (R Z5142 u32 32) u96 96),Z547,Z547⟩,⟨(R u29 Z1505 29),(R Z6642 u108 108),(R u29 Z1505 29),(R u29 Z1505 29)⟩,⟨(R u49 Z2492 49),(R (R (R Z7437 u16 16) u80 80) u108 108),(R u49 Z2492 49),(R u49 Z2492 49)⟩,Z3716⟩⟩,⟨⟨⟨(R u1 Z103 1),Z4094,(R u1 Z103 1),(R u1 Z103 1)⟩,⟨(R Z932 u84 84),(R (R Z5712 u32 32) u96 96),(R Z932 u84 84),(R Z932 u84 84)⟩,⟨Z1856,(R Z6858 u54 54),Z1856,Z1856⟩,⟨(R u103 Z2829 103),(R Z7550 u108 108),(R u103 Z2829 103),(R u103 Z2829 103)⟩⟩,⟨⟨Z306,Z4568,Z306,Z306⟩,⟨Z1155,(R (R Z6176 u16 16) u80 80),Z1155,Z1155⟩,⟨(R u109 Z2122 109),(R (R (R Z7195 u16 16) u80 80) u108 108),(R u109 Z2122 109),(R u109 Z2122 109)⟩,⟨(R u124 (R Z3103 u108 108) 124),Z7654,(R u124 (R Z3103 u108 108) 124),(R u124 (R Z3103 u108 108) 124)⟩⟩,⟨⟨Z455,(R Z4967 u91 91),Z455,Z455⟩,⟨Z1355,Z6392,Z1355,Z1355⟩,⟨(R u109 Z2316 109),Z7349,(R u109 Z2316 109),(R u109 Z2316 109)⟩,⟨Z3458,(R Z7776 u108 108),Z3458,Z3458⟩⟩,⟨⟨Z579,(R Z5253 u91 91),Z579,Z579⟩,⟨(R u29 Z1569 29),(R (R Z6764 u16 16) u80 80),(R u29 Z1569 29),(R u29 Z1569 29)⟩,⟨(R u113 Z2518 113),(R (R (R Z7456 u16 16) u54 54) u80 80),(R u113 Z2518 113),(R u113 Z2518 113)⟩,Z3762⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3856,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R u109 (R u93 Z654 93) 109),(R Z5453 u91 91),(R u109 (R u93 Z654 93) 109),(R u109 (R u93 Z654 93) 109)⟩,⟨(R Z1759 u102 102),Z6800,(R Z1759 u102 102),(R Z1759 u102 102)⟩,⟨Z2574,(R (R (R Z7480 u16 16) u54 54) u80 80),Z2574,Z2574⟩⟩,⟨⟨Z174,(R (R Z4212 u32 32) u96 96),Z174,Z174⟩,⟨(R u20 Z999 20),Z5980,(R u20 Z999 20),(R u20 Z999 20)⟩,⟨(R (R (R u38 Z1949 38) u46 46) u54 54),(R (R (R Z6945 u16 16) u64 64) u80 80),(R (R (R u38 Z1949 38) u46 46) u54 54),(R (R (R u38 Z1949 38) u46 46) u54 54)⟩,⟨(R u113 Z2934 113),(R Z7581 u108 108),(R u113 Z2934 113),(R u113 Z2934 113)⟩⟩,⟨⟨(R u103 Z344 103),Z4767,(R u103 Z344 103),(R u103 Z344 103)⟩,⟨Z1196,(R Z6290 u64 64),Z1196,Z1196⟩,⟨(R Z2186 u108 108),Z7239,(R Z2186 u108 108),(R Z2186 u108 108)⟩,⟨Z3263,Z7697,Z3263,Z3263⟩⟩,⟨⟨Z500,Z5014,Z500,Z500⟩,⟨(R u20 Z1427 20),(R Z6490 u64 64),(R u20 Z1427 20),(R u20 Z1427 20)⟩,⟨(R u45 Z2394 45),(R (R Z7407 u16 16) u80 80),(R u45 Z2394 45),(R u45 Z2394 45)⟩,⟨Z3577,(R (R Z7832 u64 64) u108 108),Z3577,Z3577⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3884,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z724,(R (R Z5537 u32 32) u96 96),Z724,Z724⟩,⟨Z1818,Z6820,Z1818,Z1818⟩,⟨(R u113 Z2615 113),Z7499,(R u113 Z2615 113),(R u113 Z2615 113)⟩⟩,⟨⟨(R u65 Z232 65),(R (R Z4427 u32 32) u96 96),(R u65 Z232 65),(R u65 Z232 65)⟩,⟨(R u93 Z1082 93),(R Z6028 u64 64),(R u93 Z1082 93),(R u93 Z1082 93)⟩,⟨(R u103 Z2025 103),(R (R Z7071 u16 16) u80 80),(R u103 Z2025 103),(R u103 Z2025 103)⟩,⟨Z2999,Z7603,Z2999,Z2999⟩⟩,⟨⟨(R Z375 u16 16),Z4828,(R Z375 u16 16),(R Z375 u16 16)⟩,⟨(R (R Z1248 u84 84) u96 96),(R (R Z6316 u16 16) u80 80),(R (R Z1248 u84 84) u96 96),(R (R Z1248 u84 84) u96 96)⟩,⟨(R Z2236 u108 108),(R (R Z7296 u16 16) u80 80),(R Z2236 u108 108),(R Z2236 u108 108)⟩,⟨Z3337,(R Z7718 u54 54),Z3337,Z3337⟩⟩,⟨⟨Z522,(R (R Z5104 u32 32) u96 96),Z522,Z522⟩,⟨(R u93 Z1488 93),Z6554,(R u93 Z1488 93),(R u93 Z1488 93)⟩,⟨(R (R Z2457 u16 16) u46 46),(R (R Z7424 u16 16) u80 80),(R (R Z2457 u16 16) u46 46),(R (R Z2457 u16 16) u46 46)⟩,Z3647⟩⟩,⟨⟨⟨(R u65 Z70 65),Z4048,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R u113 (R u65 Z866 65) 113),(R (R (R Z5653 u32 32) u91 91) u96 96),(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨Z1834,Z6840,Z1834,Z1834⟩,⟨(R (R Z2783 u102 102) u120 120),(R Z7521 u64 64),(R (R Z2783 u102 102) u120 120),(R (R Z2783 u102 102) u120 120)⟩⟩,⟨⟨Z284,(R (R Z4528 u32 32) u96 96),Z284,Z284⟩,⟨Z1137,Z6114,Z1137,Z1137⟩,⟨(R u103 Z2061 103),(R Z7145 u108 108),(R u103 Z2061 103),(R u103 Z2061 103)⟩,⟨(R u124 Z3080 124),Z7633,(R u124 Z3080 124),(R u124 Z3080 124)⟩⟩,⟨⟨Z402,(R (R Z4910 u32 32) u96 96),Z402,Z402⟩,⟨Z1327,(R (R (R Z6348 u16 16) u64 64) u80 80),Z1327,Z1327⟩,⟨(R Z2263 u60 60),Z7323,(R Z2263 u60 60),(R Z2263 u60 60)⟩,⟨Z3403,(R (R Z7749 u54 54) u108 108),Z3403,Z3403⟩⟩,⟨⟨Z560,Z5152,Z560,Z560⟩,⟨(R u62 (R u29 Z1509 29) 62),Z6666,(R u62 (R u29 Z1509 29) 62),(R u62 (R u29 Z1509 29) 62)⟩,⟨(R u113 Z2506 113),(R (R (R Z7443 u16 16) u64 64) u80 80),(R u113 Z2506 113),(R u113 Z2506 113)⟩,Z3729⟩⟩,⟨⟨⟨(R u65 Z117 65),Z4100,(R u65 Z117 65),(R u65 Z117 65)⟩,⟨Z962,(R (R Z5737 u32 32) u96 96),Z962,Z962⟩,⟨(R Z1865 u108 108),(R Z6867 u108 108),(R Z1865 u108 108),(R Z1865 u108 108)⟩,⟨(R u103 Z2833 103),(R (R Z7560 u54 54) u64 64),(R u103 Z2833 103),(R u103 Z2833 103)⟩⟩,⟨⟨(R Z322 u39 39),Z4649,(R Z322 u39 39),(R Z322 u39 39)⟩,⟨Z1167,Z6190,Z1167,Z1167⟩,⟨Z2150,(R (R Z7200 u16 16) u80 80),Z2150,Z2150⟩,⟨(R u109 (R u93 Z3151 93) 109),Z7661,(R u109 (R u93 Z3151 93) 109),(R u109 (R u93 Z3151 93) 109)⟩⟩,⟨⟨Z472,Z4973,Z472,Z472⟩,⟨Z1359,Z6410,Z1359,Z1359⟩,⟨(R u109 Z2320 109),(R Z7369 u64 64),(R u109 Z2320 109),(R u109 Z2320 109)⟩,⟨Z3464,(R Z7786 u64 64),Z3464,Z3464⟩⟩,⟨⟨(R Z587 u16 16),(R (R Z5263 u32 32) u96 96),(R Z587 u16 16),(R Z587 u16 16)⟩,⟨(R (R Z1604 u91 91) u96 96),(R (R Z6779 u16 16) u80 80),(R (R Z1604 u91 91) u96 96),(R (R Z1604 u91 91) u96 96)⟩,⟨(R u49 Z2524 49),(R (R Z7462 u16 16) u80 80),(R u49 Z2524 49),(R u49 Z2524 49)⟩,Z3767⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3868,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨Z671,(R (R Z5459 u32 32) u96 96),Z671,Z671⟩,⟨(R Z1763 u102 102),Z6806,(R Z1763 u102 102),(R Z1763 u102 102)⟩,⟨(R u49 Z2579 49),(R (R (R Z7485 u16 16) u64 64) u80 80),(R u49 Z2579 49),(R u49 Z2579 49)⟩⟩,⟨⟨Z182,Z4229,Z182,Z182⟩,⟨(R u20 Z1003 20),Z5990,(R u20 Z1003 20),(R u20 Z1003 20)⟩,⟨(R u103 Z2007 103),Z6983,(R u103 Z2007 103),(R u103 Z2007 103)⟩,⟨(R u62 Z2952 62),Z7585,(R u62 Z2952 62),(R u62 Z2952 62)⟩⟩,⟨⟨Z353,Z4774,Z353,Z353⟩,⟨Z1200,(R (R Z6296 u16 16) u80 80),Z1200,Z1200⟩,⟨Z2193,Z7244,Z2193,Z2193⟩,⟨Z3318,Z7701,Z3318,Z3318⟩⟩,⟨⟨Z504,Z5042,Z504,Z504⟩,⟨(R u29 Z1469 29),(R Z6508 u108 108),(R u29 Z1469 29),(R u29 Z1469 29)⟩,⟨(R u109 (R u103 Z2410 103) 109),(R (R Z7411 u16 16) u80 80),(R u109 (R u103 Z2410 103) 109),(R u109 (R u103 Z2410 103) 109)⟩,⟨Z3595,(R Z7842 u64 64),Z3595,Z3595⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3979,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R Z747 u16 16),Z5546,(R Z747 u16 16),(R Z747 u16 16)⟩,⟨Z1822,Z6827,Z1822,Z1822⟩,⟨(R u56 (R u20 Z2647 20) 56),Z7506,(R u56 (R u20 Z2647 20) 56),(R u56 (R u20 Z2647 20) 56)⟩⟩,⟨⟨(R u38 Z251 38),Z4452,(R u38 Z251 38),(R u38 Z251 38)⟩,⟨(R Z1117 u54 54),Z6050,(R Z1117 u54 54),(R Z1117 u54 54)⟩,⟨(R u103 Z2029 103),(R (R Z7080 u16 16) u80 80),(R u103 Z2029 103),(R u103 Z2029 103)⟩,⟨(R Z3022 u60 60),Z7610,(R Z3022 u60 60),(R Z3022 u60 60)⟩⟩,⟨⟨Z380,(R (R (R Z4838 u32 32) u91 91) u96 96),Z380,Z380⟩,⟨(R (R (R Z1252 u84 84) u96 96) u120 120),(R (R (R Z6322 u16 16) u80 80) u108 108),(R (R (R Z1252 u84 84) u96 96) u120 120),(R (R (R Z1252 u84 84) u96 96) u120 120)⟩,⟨(R Z2240 u108 108),(R (R (R Z7300 u16 16) u80 80) u108 108),(R Z2240 u108 108),(R Z2240 u108 108)⟩,⟨Z3353,Z7727,Z3353,Z3353⟩⟩,⟨⟨Z531,Z5117,Z531,Z531⟩,⟨(R u93 Z1492 93),Z6578,(R u93 Z1492 93),(R u93 Z1492 93)⟩,⟨Z2469,(R (R Z7428 u16 16) u80 80),Z2469,Z2469⟩,Z3671⟩⟩,⟨⟨⟨(R u1 Z89 1),Z4070,(R u1 Z89 1),(R u1 Z89 1)⟩,⟨Z883,(R (R (R Z5662 u32 32) u91 91) u96 96),Z883,Z883⟩,⟨Z1838,(R Z6847 u64 64),Z1838,Z1838⟩,⟨Z2787,(R Z7526 u54 54),Z2787,Z2787⟩⟩,⟨⟨Z294,(R (R Z4535 u32 32) u96 96),Z294,Z294⟩,⟨Z1143,Z6134,Z1143,Z1143⟩,⟨(R (R Z2082 u102 102) u120 120),(R (R Z7173 u16 16) u80 80),(R (R Z2082 u102 102) u120 120),(R (R Z2082 u102 102) u120 120)⟩,⟨(R u124 Z3087 124),Z7637,(R u124 Z3087 124),(R u124 Z3087 124)⟩⟩,⟨⟨Z406,(R (R Z4926 u32 32) u96 96),Z406,Z406⟩,⟨Z1341,Z6362,Z1341,Z1341⟩,⟨(R u45 Z2302 45),Z7330,(R u45 Z2302 45),(R u45 Z2302 45)⟩,⟨Z3417,(R Z7759 u54 54),Z3417,Z3417⟩⟩,⟨⟨(R Z564 u91 91),(R (R Z5211 u32 32) u96 96),(R Z564 u91 91),(R Z564 u91 91)⟩,⟨(R u93 Z1534 93),Z6718,(R u93 Z1534 93),(R u93 Z1534 93)⟩,⟨(R u113 Z2510 113),(R (R Z7447 u16 16) u80 80),(R u113 Z2510 113),(R u113 Z2510 113)⟩,Z3738⟩⟩,⟨⟨⟨(R u65 Z127 65),(R (R Z4146 u32 32) u96 96),(R u65 Z127 65),(R u65 Z127 65)⟩,⟨(R Z985 u84 84),Z5768,(R Z985 u84 84),(R Z985 u84 84)⟩,⟨(R Z1870 u108 108),(R (R Z6877 u54 54) u64 64),(R Z1870 u108 108),(R Z1870 u108 108)⟩,⟨(R u56 Z2850 56),Z7568,(R u56 Z2850 56),(R u56 Z2850 56)⟩⟩,⟨⟨Z329,Z4733,Z329,Z329⟩,⟨Z1175,Z6210,Z1175,Z1175⟩,⟨(R Z2157 u46 46),Z7206,(R Z2157 u46 46),(R Z2157 u46 46)⟩,⟨(R (R u62 (R (R (R Z3182 u46 46) u54 54) u61 61) 62) u64 64),(R (R Z7672 u64 64) u108 108),(R (R u62 (R (R (R Z3182 u46 46) u54 54) u61 61) 62) u64 64),(R (R u62 (R (R (R Z3182 u46 46) u54 54) u61 61) 62) u64 64)⟩⟩,⟨⟨Z481,Z4981,Z481,Z481⟩,⟨Z1375,Z6418,Z1375,Z1375⟩,⟨(R u109 Z2324 109),(R (R Z7382 u64 64) u108 108),(R u109 Z2324 109),(R u109 Z2324 109)⟩,⟨Z3505,(R (R Z7802 u64 64) u108 108),Z3505,Z3505⟩⟩,⟨⟨Z594,Z5292,Z594,Z594⟩,⟨(R u49 (R u1 Z1679 1) 49),(R (R Z6783 u16 16) u80 80),(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u49 Z2531 49),(R (R Z7466 u16 16) u80 80),(R u49 Z2531 49),(R u49 Z2531 49)⟩,Z3823⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3876,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R (R Z695 u16 16) u46 46),Z5498,(R (R Z695 u16 16) u46 46),(R (R Z695 u16 16) u46 46)⟩,⟨(R Z1788 u39 39),(R Z6811 u108 108),(R Z1788 u39 39),(R Z1788 u39 39)⟩,⟨(R u49 Z2591 49),Z7489,(R u49 Z2591 49),(R u49 Z2591 49)⟩⟩,⟨⟨(R Z190 u84 84),(R (R Z4326 u32 32) u96 96),(R Z190 u84 84),(R Z190 u84 84)⟩,⟨(R u20 Z1007 20),(R Z6002 u108 108),(R u20 Z1007 20),(R u20 Z1007 20)⟩,⟨(R u103 Z2011 103),(R (R Z7021 u64 64) u108 108),(R u103 Z2011 103),(R u103 Z2011 103)⟩,⟨(R u124 Z2975 124),(R Z7590 u108 108),(R u124 Z2975 124),(R u124 Z2975 124)⟩⟩,⟨⟨Z359,Z4799,Z359,Z359⟩,⟨(R u20 Z1207 20),(R (R Z6304 u16 16) u80 80),(R u20 Z1207 20),(R u20 Z1207 20)⟩,⟨Z2209,(R Z7265 u108 108),Z2209,Z2209⟩,⟨Z3323,(R Z7705 u108 108),Z3323,Z3323⟩⟩,⟨⟨Z508,Z5063,Z508,Z508⟩,⟨(R u29 Z1474 29),Z6524,(R u29 Z1474 29),(R u29 Z1474 29)⟩,⟨(R u109 Z2420 109),(R (R Z7415 u16 16) u80 80),(R u109 Z2420 109),(R u109 Z2420 109)⟩,Z3632⟩⟩,⟨⟨⟨(R u65 Z62 65),(R (R Z4008 u32 32) u96 96),(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R Z772 u80 80),(R (R (R Z5587 u32 32) u91 91) u96 96),(R Z772 u80 80),(R Z772 u80 80)⟩,⟨Z1826,(R Z6832 u108 108),Z1826,Z1826⟩,⟨Z2681,(R Z7511 u64 64),Z2681,Z2681⟩⟩,⟨⟨(R u38 Z263 38),(R (R (R Z4472 u32 32) u91 91) u96 96),(R u38 Z263 38),(R u38 Z263 38)⟩,⟨(R Z1121 u54 54),Z6066,(R Z1121 u54 54),(R Z1121 u54 54)⟩,⟨(R u38 Z2043 38),Z7099,(R u38 Z2043 38),(R u38 Z2043 38)⟩,⟨(R u124 Z3028 124),(R Z7615 u108 108),(R u124 Z3028 124),(R u124 Z3028 124)⟩⟩,⟨⟨Z386,(R (R Z4854 u32 32) u96 96),Z386,Z386⟩,⟨(R u93 Z1286 93),(R (R (R Z6330 u16 16) u54 54) u80 80),(R u93 Z1286 93),(R u93 Z1286 93)⟩,⟨Z2246,(R (R Z7305 u16 16) u80 80),Z2246,Z2246⟩,⟨Z3382,(R Z7734 u108 108),Z3382,Z3382⟩⟩,⟨⟨Z539,(R Z5133 u91 91),Z539,Z539⟩,⟨(R u93 Z1496 93),(R Z6630 u108 108),(R u93 Z1496 93),(R u93 Z1496 93)⟩,⟨(R (R Z2484 u80 80) u108 108),(R (R (R Z7433 u16 16) u64 64) u80 80),(R (R Z2484 u80 80) u108 108),(R (R Z2484 u80 80) u108 108)⟩,Z3677⟩⟩,⟨⟨⟨(R u1 Z99 1),(R (R Z4078 u32 32) u96 96),(R u1 Z99 1),(R u1 Z99 1)⟩,⟨Z927,(R Z5697 u91 91),Z927,Z927⟩,⟨Z1848,(R Z6851 u54 54),Z1848,Z1848⟩,⟨(R u56 Z2794 56),Z7537,(R u56 Z2794 56),(R u56 Z2794 56)⟩⟩,⟨⟨(R Z298 u102 102),(R (R Z4551 u32 32) u96 96),(R Z298 u102 102),(R Z298 u102 102)⟩,⟨Z1147,Z6156,Z1147,Z1147⟩,⟨(R u109 Z2110 109),(R (R Z7190 u16 16) u80 80),(R u109 Z2110 109),(R u109 Z2110 109)⟩,⟨(R u124 Z3096 124),Z7643,(R u124 Z3096 124),(R u124 Z3096 124)⟩⟩,⟨⟨(R u65 Z440 65),Z4932,(R u65 Z440 65),(R u65 Z440 65)⟩,⟨Z1348,(R Z6376 u108 108),Z1348,Z1348⟩,⟨(R (R (R u45 Z2312 45) u46 46) u61 61),(R Z7342 u64 64),(R (R (R u45 Z2312 45) u46 46) u61 61),(R (R (R u45 Z2312 45) u46 46) u61 61)⟩,⟨Z3452,(R Z7769 u108 108),Z3452,Z3452⟩⟩,⟨⟨Z569,(R (R Z5236 u32 32) u96 96),Z569,Z569⟩,⟨(R u29 Z1565 29),Z6753,(R u29 Z1565 29),(R u29 Z1565 29)⟩,⟨(R u113 Z2514 113),(R (R (R Z7452 u16 16) u64 64) u80 80),(R u113 Z2514 113),(R u113 Z2514 113)⟩,Z3758⟩⟩,⟨⟨⟨Z139,Z4162,Z139,Z139⟩,⟨(R u20 Z991 20),Z5958,(R u20 Z991 20),(R u20 Z991 20)⟩,⟨(R u109 (R u103 Z1911 103) 109),Z6918,(R u109 (R u103 Z1911 103) 109),(R u109 (R u103 Z1911 103) 109)⟩,⟨(R (R u56 (R Z2864 u54 54) 56) u64 64),Z7572,(R (R u56 (R Z2864 u54 54) 56) u64 64),(R (R u56 (R Z2864 u54 54) 56) u64 64)⟩⟩,⟨⟨(R u103 Z333 103),Z4744,(R u103 Z333 103),(R u103 Z333 103)⟩,⟨Z1181,Z6238,Z1181,Z1181⟩,⟨Z2170,Z7216,Z2170,Z2170⟩,⟨(R (R Z3234 u61 61) u64 64),(R (R Z7681 u54 54) u64 64),(R (R Z3234 u61 61) u64 64),(R (R Z3234 u61 61) u64 64)⟩⟩,⟨⟨Z489,(R Z4995 u91 91),Z489,Z489⟩,⟨Z1383,(R Z6432 u54 54),Z1383,Z1383⟩,⟨(R u109 Z2356 109),(R (R Z7399 u16 16) u80 80),(R u109 Z2356 109),(R u109 Z2356 109)⟩,⟨Z3531,(R Z7809 u54 54),Z3531,Z3531⟩⟩,⟨⟨(R (R Z614 u80 80) u108 108),(R (R Z5420 u32 32) u96 96),(R (R Z614 u80 80) u108 108),(R (R Z614 u80 80) u108 108)⟩,⟨(R u113 (R u65 Z1705 65) 113),(R (R Z6787 u16 16) u80 80),(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u113 Z2551 113),(R (R (R Z7471 u16 16) u80 80) u108 108),(R u113 Z2551 113),(R u113 Z2551 113)⟩,Z3830⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p29388 ok29388)
