import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H3_R1_H1_R1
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
private def s38412 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3522827) (lf 1107963581577822222) (lf 57349)) (node (lf 86441664369572064459407374) (lf 918841538044854318) (lf 86441664369572064459407374) (lf 86441664369572064459407374)) (node (lf 12953526425) (lf 105563585773596) (lf 12953526425) (lf 12953526425)) (node (lf 1728667) (lf 698139315498287116) (lf 1728667) (lf 1728667))) (node (node (lf 2885804043) (lf 3473723) (lf 91264028819488) (lf 2885804043)) (node (lf 15637815461) (lf 138549404860494) (lf 15637815461) (lf 15637815461)) (node (lf 141300197728441) (lf 14362001438) (lf 141300197728441) (lf 141300197728441)) (node (lf 1892515) (lf 91269867290656) (lf 1892515) (lf 1892515))) (node (node (lf 5570207763) (lf 3424627) (lf 1098968476817063972) (lf 5570207763)) (node (lf 131403519221903) (lf 918829991159496750) (lf 131403519221903) (lf 131403519221903)) (node (lf 15772262603) (lf 7379517383576880857140) (lf 15772262603) (lf 15772262603)) (node (lf 13429720636300764741676) (lf 114359611818052) (lf 13429720636300764741676) (lf 13429720636300764741676))) (node (node (lf 118209782145159) (lf 878297595318222876) (lf 1098992666072973380) (lf 118209782145159)) (node (lf 134702859493557) (lf 783709903281045528) (lf 134702859493557) (lf 134702859493557)) (node (lf 1744981) (lf 9298113881832055013440) (lf 1744981) (lf 1744981)) (node (lf 7986913385) (lf 1062939679260966920) (lf 7986913385) (lf 7986913385)))) (node (node (node (lf 1204359) (lf 3490077) (lf 675621310113693716) (lf 1204359)) (node (lf 303139) (lf 954862087988478004) (lf 303139) (lf 303139)) (node (lf 1466523) (lf 900814488306286622) (lf 1466523) (lf 1466523)) (node (lf 16980386013) (lf 140747891376140) (lf 16980386013) (lf 16980386013))) (node (node (lf 95117487743115) (lf 3211591) (lf 140749836845088) (lf 95117487743115)) (node (lf 15771984011) (lf 15033720928) (lf 15771984011) (lf 15771984011)) (node (lf 42336097181701) (lf 8264961094718503436332) (lf 42336097181701) (lf 42336097181701)) (node (lf 7852564517) (lf 134148203479067) (lf 7852564517) (lf 7852564517))) (node (node (lf 15944596496389) (lf 83572547936280) (lf 891803990382641190) (lf 15944596496389)) (node (lf 167129056133164) (lf 12214992950) (lf 167129056133164) (lf 167129056133164)) (node (lf 100344237589254090412032012) (lf 7822338320538517733428) (lf 100344237589254090412032012) (lf 100344237589254090412032012)) (node (lf 1648378493627318318) (lf 1071971070926241872) (lf 1648378493627318318) (lf 1648378493627318318))) (node (node (lf 18143619751945) (lf 13087506460) (lf 9003074066341757288518) (lf 18143619751945)) (node (lf 34638441930791) (lf 7896071238244798824472) (lf 34638441930791) (lf 34638441930791)) (node (lf 134155184283796) (lf 9298122893429356281928) (lf 134155184283796) (lf 134155184283796)) (node (lf 114852565098911132447113276) (lf 101159633616904) (lf 114852565098911132447113276) (lf 114852565098911132447113276)))) (node (node (node (lf 4630683653) (lf 3227943) (lf 9003074038853966594068) (lf 4630683653)) (node (lf 11611185285) (lf 105558351306816) (lf 11611185285) (lf 11611185285)) (node (lf 12953559197) (lf 98961281417246) (lf 12953559197) (lf 12953559197)) (node (lf 1827031) (lf 140747891392526) (lf 1827031) (lf 1827031))) (node (node (lf 7526974222789667537028) (lf 3490133) (lf 1071971067906097184) (lf 7526974222789667537028)) (node (lf 90673421238059478307651596) (lf 1008889889079164952) (lf 90673421238059478307651596) (lf 90673421238059478307651596)) (node (lf 1035937878814244998) (lf 1008900880974069804) (lf 1035937878814244998) (lf 1035937878814244998)) (node (lf 7986798631) (lf 1098968479434702884) (lf 7986798631) (lf 7986798631))) (node (node (lf 117108525703317) (lf 1597584) (lf 140749300072496) (lf 117108525703317)) (node (lf 3557187603) (lf 1179726) (lf 3557187603) (lf 3557187603)) (node (lf 44535523106831) (lf 105565330604086) (lf 44535523106831) (lf 44535523106831)) (node (lf 16309182643) (lf 140753864188020) (lf 16309182643) (lf 16309182643))) (node (node (lf 1269787) (lf 116559171977246) (lf 1269787) (lf 1269787)) (node (lf 135801968418983) (lf 8265096191712208519192) (lf 135801968418983) (lf 135801968418983)) (node (lf 1108007568553853078) (lf 117661971955796) (lf 1108007568553853078) (lf 1108007568553853078)) (node (lf 17248805055) (lf 1071965570347876360) (lf 17248805055) (lf 17248805055)))) (node (node (node (lf 4765048839) (lf 3244337) (lf 7674584207470803320854) (lf 4765048839)) (node (lf 11745419399) (lf 13423370312) (lf 11745419399) (lf 11745419399)) (node (lf 12953575607) (lf 954873077803057182) (lf 12953575607) (lf 12953575607)) (node (lf 140752589652176) (lf 82471626735638) (lf 140752589652176) (lf 140752589652176))) (node (node (lf 783705509597364358) (lf 3195235) (lf 8707610890496253411364) (lf 783705509597364358)) (node (lf 1433647) (lf 112159850332190) (lf 1433647) (lf 1433647)) (node (lf 44535120437257) (lf 9298023799943902789678) (lf 44535120437257) (lf 44535120437257)) (node (lf 128108541542600) (lf 891809493645049904) (lf 128108541542600) (lf 128108541542600))) (node (node (lf 47830836387863) (lf 954852741401444376) (lf 1098979471933341752) (lf 47830836387863)) (node (lf 31339638464533) (lf 8264843990133075312664) (lf 31339638464533) (lf 31339638464533)) (node (lf 114912724066449) (lf 7896107289032050409536) (lf 114912724066449) (lf 114912724066449)) (node (lf 134705544077493) (lf 1098960780235292680) (lf 134705544077493) (lf 134705544077493))) (node (node (lf 103914386137229) (lf 864785697394393132) (lf 103914386137229) (lf 103914386137229)) (node (lf 4362543159) (lf 6420241642551826022428) (lf 4362543159) (lf 4362543159)) (node (lf 794649) (lf 85222217662472) (lf 794649) (lf 794649)) (node (lf 3260675) (lf 1107962482066194444) (lf 3260675) (lf 3260675))))) (node (node (node (node (lf 90119) (lf 3162383) (lf 7674584203072756809742) (lf 90119)) (node (lf 35736342749209) (lf 1008901984982138926) (lf 35736342749209) (lf 35736342749209)) (node (lf 516139) (lf 109961632350236) (lf 516139) (lf 516139)) (node (lf 6510321749) (lf 738675560435449868) (lf 6510321749) (lf 6510321749))) (node (node (lf 13624254603) (lf 3375425) (lf 140748628738080) (lf 13624254603)) (node (lf 127555161342116) (lf 14227767331) (lf 127555161342116) (lf 127555161342116)) (node (lf 1153027620231151800) (lf 6641611587432091074604) (lf 1153027620231151800) (lf 1153027620231151800)) (node (lf 1990851) (lf 4563664923) (lf 1990851) (lf 1990851))) (node (node (lf 10134659219) (lf 3449251) (lf 8560226089090658467876) (lf 10134659219)) (node (lf 131404458746023) (lf 864790094165835828) (lf 131404458746023) (lf 131404458746023)) (node (lf 1679437) (lf 7527136372163099492404) (lf 1679437) (lf 1679437)) (node (lf 139104127590605) (lf 134150821412932) (lf 139104127590605) (lf 139104127590605))) (node (node (lf 7896026202252887867526) (lf 878301993364799516) (lf 140753058463812) (lf 7896026202252887867526)) (node (lf 103915996881045) (lf 7379508360984463310872) (lf 103915996881045) (lf 103915996881045)) (node (lf 6241820741) (lf 138551351017536) (lf 6241820741) (lf 6241820741)) (node (lf 7986815033) (lf 91264028819464) (lf 7986815033) (lf 7986815033)))) (node (node (node (lf 1335435) (lf 3440927) (lf 828743699054985236) (lf 1335435)) (node (lf 1351843) (lf 12080144436) (lf 1351843) (lf 1351843)) (node (lf 4362575925) (lf 11543085086) (lf 4362575925) (lf 4362575925)) (node (lf 14832803997) (lf 738675560569667598) (lf 14832803997) (lf 14832803997))) (node (node (lf 112711552835723) (lf 3342663) (lf 129749620391968) (lf 112711552835723)) (node (lf 26941055131661) (lf 16912769148) (lf 26941055131661) (lf 26941055131661)) (node (lf 97926681079912863791333380) (lf 7822284272944942678060) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 15638241445) (lf 17181138976) (lf 15638241445) (lf 15638241445))) (node (node (lf 46731190509573) (lf 95668451541038) (lf 8560181054193896308774) (lf 46731190509573)) (node (lf 106114751783085) (lf 954868683783176256) (lf 106114751783085) (lf 106114751783085)) (node (lf 100344827939109294114897932) (lf 12080234548) (lf 100344827939109294114897932) (lf 100344827939109294114897932)) (node (lf 16040943791) (lf 1108013062084804712) (lf 16040943791) (lf 16040943791))) (node (node (lf 3825410069) (lf 94562496643102) (lf 9076861048134287851600) (lf 3825410069)) (node (lf 34638307581975) (lf 7896107267041817853976) (lf 34638307581975) (lf 34638307581975)) (node (lf 7986667543) (lf 116561923440716) (lf 7986667543) (lf 7986667543)) (node (lf 141304224653533) (lf 1098979471933243400) (lf 141304224653533) (lf 141304224653533)))) (node (node (node (lf 11074183301) (lf 3162411) (lf 747680004065984534) (lf 11074183301)) (node (lf 99517413499013) (lf 963875879145463872) (lf 99517413499013) (lf 99517413499013)) (node (lf 16980091061) (lf 1135006070465789982) (lf 16980091061) (lf 16980091061)) (node (lf 53332689952801) (lf 747682760227078164) (lf 53332689952801) (lf 53332689952801))) (node (node (lf 7527046286980976582788) (lf 3391835) (lf 1108013059601661984) (lf 7527046286980976582788)) (node (lf 130303739125901) (lf 774704907478728732) (lf 130303739125901) (lf 130303739125901)) (node (lf 44535120453701) (lf 116559775957036) (lf 44535120453701) (lf 44535120453701)) (node (lf 15638257863) (lf 828753601303609382) (lf 15638257863) (lf 15638257863))) (node (node (lf 99516339626117) (lf 89620398456856) (lf 8707800048277673082928) (lf 99516339626117)) (node (lf 12148170899) (lf 1008923973939626070) (lf 12148170899) (lf 12148170899)) (node (lf 61028197523471) (lf 8265060179407863906358) (lf 61028197523471) (lf 61028197523471)) (node (lf 7852679221) (lf 78069889089544) (lf 7852679221) (lf 7852679221))) (node (node (lf 221195) (lf 117660831105054) (lf 221195) (lf 221195)) (node (lf 135801968320663) (lf 9298122867041077215256) (lf 135801968320663) (lf 135801968320663)) (node (lf 5839167513) (lf 123159664394326) (lf 5839167513) (lf 5839167513)) (node (lf 140753462083774) (lf 1062963868517138440) (lf 140753462083774) (lf 140753462083774)))) (node (node (node (lf 11208417415) (lf 3391797) (lf 9076734915458884042774) (lf 11208417415)) (node (lf 15503515783) (lf 1008918477656555596) (lf 15503515783) (lf 15503515783)) (node (lf 1564855) (lf 1008918473160097822) (lf 1564855) (lf 1564855)) (node (lf 827427) (lf 828747553654112278) (lf 827427) (lf 827427))) (node (node (lf 97316511015053) (lf 3211625) (lf 7674638258362913259556) (lf 97316511015053)) (node (lf 26941189316623) (lf 123154966773790) (lf 26941189316623) (lf 26941189316623)) (node (lf 7047094345) (lf 112161863598126) (lf 7047094345) (lf 7047094345)) (node (lf 7181262891) (lf 1071953478740197424) (lf 7181262891) (lf 7181262891))) (node (node (lf 30238650327047) (lf 1008895936929988632) (lf 9003074058645175894072) (lf 30238650327047)) (node (lf 93089501971846011145191444) (lf 819738698689265688) (lf 93089501971846011145191444) (lf 93089501971846011145191444)) (node (lf 114912656949392) (lf 918839882334961728) (lf 114912656949392) (lf 114912656949392)) (node (lf 1103514964915290292) (lf 4563664904) (lf 1103514964915290292) (lf 1103514964915290292))) (node (node (lf 990895282651873428) (lf 107213927071788) (lf 990895282651873428) (lf 990895282651873428)) (node (lf 3825639449) (lf 7084333436405832597532) (lf 3825639449) (lf 3825639449)) (node (lf 761931) (lf 96767425511432) (lf 761931) (lf 761931)) (node (lf 3482023) (lf 792710504794947596) (lf 3482023) (lf 3482023))))) (node (node (node (node (lf 548883) (lf 3522835) (lf 891790796243107854) (lf 548883)) (node (lf 53328528777241) (lf 13087653934) (lf 53328528777241) (lf 53328528777241)) (node (lf 1564861) (lf 8265096193911231774748) (lf 1564861) (lf 1564861)) (node (lf 6241820749) (lf 85221546950668) (lf 6241820749) (lf 6241820749))) (node (node (lf 1155085) (lf 3522881) (lf 1071953475719790624) (lf 1155085)) (node (lf 1400875) (lf 1135023665269669972) (lf 1400875) (lf 1400875)) (node (lf 565315) (lf 7379508371979579588652) (lf 565315) (lf 565315)) (node (lf 7315726437) (lf 108859906113568) (lf 7315726437) (lf 7315726437))) (node (node (lf 14161207443) (lf 3391869) (lf 9076734923155465437220) (lf 14161207443)) (node (lf 8781505959783715651750) (lf 954862086713409588) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 59928551710733) (lf 8265006135112823734324) (lf 59928551710733) (lf 59928551710733)) (node (lf 1135037413930598604) (lf 1044943975603830854) (lf 1135037413930598604) (lf 1135037413930598604))) (node (node (lf 18143619768341) (lf 900827138327379996) (lf 140753326932036) (lf 18143619768341)) (node (lf 6936804533563976614036) (lf 7084369463003828371480) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 64327135043605) (lf 963880277192065096) (lf 64327135043605) (lf 64327135043605)) (node (lf 860217) (lf 96761587040264) (lf 860217) (lf 860217)))) (node (node (node (lf 872488965) (lf 3244321) (lf 1098959680723746836) (lf 872488965)) (node (lf 1351717) (lf 900827140072210486) (lf 1351717) (lf 1351717)) (node (lf 4094074925) (lf 963865983540641822) (lf 4094074925) (lf 4094074925)) (node (lf 6510338135) (lf 85221681168398) (lf 6510338135) (lf 6510338135))) (node (node (lf 95118293082253) (lf 3490125) (lf 17180426272) (lf 95118293082253)) (node (lf 59926403964941) (lf 83572547633176) (lf 59926403964941) (lf 59926403964941)) (node (lf 98530627489893313900199942) (lf 7822320301741961707564) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 1892455) (lf 90170355908644) (lf 1892455) (lf 1892455))) (node (node (lf 86321931657363) (lf 112159850332195) (lf 9076861025044543668262) (lf 86321931657363)) (node (lf 106114751783057) (lf 1008916277358231624) (lf 106114751783057) (lf 106114751783057)) (node (lf 1062970472298815690) (lf 117659824472116) (lf 1062970472298815690) (lf 1062970472298815690)) (node (lf 7986913395) (lf 1108015258624950299) (lf 7986913395) (lf 7986913395))) (node (node (lf 3825410057) (lf 100066497314846) (lf 1153056760107286632) (lf 3825410057)) (node (lf 93696104703966975552176150) (lf 7822338305145354944536) (lf 93696104703966975552176150) (lf 93696104703966975552176150)) (node (lf 118211661586583) (lf 123158993305676) (lf 118211661586583) (lf 118211661586583)) (node (lf 1153060609204256956) (lf 129749620391944) (lf 1153060609204256956) (lf 1153060609204256956)))) (node (node (node (lf 1543577607) (lf 3440941) (lf 891795194289324054) (lf 1543577607)) (node (lf 1368103) (lf 12885450816) (lf 1368103) (lf 1368103)) (node (lf 9298023808193998979228) (lf 12214255646) (lf 9298023808193998979228) (lf 9298023808193998979228)) (node (lf 12986944728738600452128) (lf 891797948303196180) (lf 12986944728738600452128) (lf 12986944728738600452128))) (node (node (lf 43433863536651) (lf 3539291) (lf 140753326932000) (lf 43433863536651)) (node (lf 130304812884133) (lf 954848892573876252) (lf 130304812884133) (lf 130304812884133)) (node (lf 5436416071) (lf 138550008840236) (lf 5436416071) (lf 5436416071)) (node (lf 16040911015) (lf 1044926383417786406) (lf 16040911015) (lf 16040911015))) (node (node (lf 6641530511650192507012) (lf 810737553325326360) (lf 9003074054247129382960) (lf 6641530511650192507012)) (node (lf 16308920467) (lf 702645106767003672) (lf 16308920467) (lf 16308920467)) (node (lf 44535523156041) (lf 116560447045686) (lf 44535523156041) (lf 44535523156041)) (node (lf 7852564533) (lf 1098956382188716040) (lf 7852564533) (lf 7852564533))) (node (node (lf 1286173) (lf 548894) (lf 1286173) (lf 1286173)) (node (lf 9076626847213796245654) (lf 819740897712521244) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 712729) (lf 90170356359204) (lf 712729) (lf 712729)) (node (lf 17248821441) (lf 140751447654408) (lf 17248821441) (lf 17248821441)))) (node (node (node (lf 1188963496369373188) (lf 3359031) (lf 792723697592205344) (lf 1188963496369373188)) (node (lf 8486322024707295297670) (lf 13691805772) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 35737953509409) (lf 117653516173342) (lf 35737953509409) (lf 35737953509409)) (node (lf 1892581) (lf 1044920335768289302) (lf 1892581) (lf 1892581))) (node (node (lf 96766755192972) (lf 3195245) (lf 9002803831672416895012) (lf 96766755192972)) (node (lf 34637770711055) (lf 864785696119324716) (lf 34637770711055) (lf 34637770711055)) (node (lf 128107132035271) (lf 11677581358) (lf 128107132035271) (lf 128107132035271)) (node (lf 16040943819) (lf 101165472186424) (lf 16040943819) (lf 16040943819))) (node (node (lf 84023517546404981246148614) (lf 13087473688) (lf 1044943972181000260) (lf 84023517546404981246148614)) (node (lf 101716973740197) (lf 963853888912605208) (lf 101716973740197) (lf 101716973740197)) (node (lf 5839167571) (lf 112163071557696) (lf 5839167571) (lf 5839167571)) (node (lf 7986667575) (lf 129749620097032) (lf 7986667575) (lf 7986667575))) (node (node (lf 34636831121423) (lf 11543085091) (lf 34636831121423) (lf 34636831121423)) (node (lf 12416639157) (lf 9297969746852769595420) (lf 12416639157) (lf 12416639157)) (node (lf 1827037) (lf 114359611817992) (lf 1827037) (lf 1827037)) (node (lf 3211529) (lf 9076861010750892507148) (lf 3211529) (lf 3211529))))) (node (node (node (node (lf 1204357) (lf 3375389) (lf 8781587005880947834894) (lf 1204357)) (node (lf 10625756950164884652056) (lf 864790095440904244) (lf 10625756950164884652056) (lf 10625756950164884652056)) (node (lf 1564851) (lf 117658213859356) (lf 1564851) (lf 1564851)) (node (lf 6241755165) (lf 1062934733606715404) (lf 6241755165) (lf 6241755165))) (node (node (lf 42333143932933) (lf 3227973) (lf 101159633616928) (lf 42333143932933)) (node (lf 11611234443) (lf 14362001475) (lf 11611234443) (lf 11611234443)) (node (lf 1630403) (lf 98967589650476) (lf 1630403) (lf 1630403)) (node (lf 7852630117) (lf 127553751547936) (lf 7852630117) (lf 7852630117))) (node (node (lf 15944596496403) (lf 3506557) (lf 1153055656032239652) (lf 15944596496403)) (node (lf 8781505959233624260750) (lf 864791193677463606) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 59928820162573) (lf 7822320306140008218676) (lf 59928820162573) (lf 59928820162573)) (node (lf 1135037413527748780) (lf 1107994370387132486) (lf 1135037413527748780) (lf 1135037413527748780))) (node (node (lf 2214797335) (lf 1008895937198424092) (lf 8781587036667273412678) (lf 2214797335)) (node (lf 9002857884217955877012) (lf 7379562404179991855128) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 120960574963860) (lf 8265096218100487585864) (lf 120960574963860) (lf 120960574963860)) (node (lf 2072701) (lf 1071953475719790600) (lf 2072701) (lf 2072701)))) (node (node (node (lf 1409392645) (lf 3309861) (lf 7674584206371291693076) (lf 1409392645)) (node (lf 10773348923200854310916) (lf 12215148598) (lf 10773348923200854310916) (lf 10773348923200854310916)) (node (lf 8389107757) (lf 819754091852234782) (lf 8389107757) (lf 8389107757)) (node (lf 6376054815) (lf 1062934733740933134) (lf 6376054815) (lf 6376054815))) (node (node (lf 112710479093893) (lf 3178833) (lf 1107994367903711264) (lf 112710479093893)) (node (lf 59926672416781) (lf 900803498022076440) (lf 59926672416781) (lf 59926672416781)) (node (lf 118210990497927) (lf 7822338316140471222316) (lf 118210990497927) (lf 118210990497927)) (node (lf 7047274535) (lf 936838890701586468) (lf 7047274535) (lf 7047274535))) (node (node (lf 117108525670547) (lf 123156242235488) (lf 1062946276330995760) (lf 117108525670547)) (node (lf 12953460881) (lf 954875280852942924) (lf 12953460881) (lf 12953460881)) (node (lf 1062970472097464460) (lf 138550545711156) (lf 1062970472097464460) (lf 1062970472097464460)) (node (lf 16443662547) (lf 1099009161364930670) (lf 16443662547) (lf 16443662547))) (node (node (lf 101165338640532) (lf 112155286855710) (lf 1153055660864077932) (lf 101165338640532)) (node (lf 101717107859607) (lf 963853888912998424) (lf 101717107859607) (lf 101717107859607)) (node (lf 1108007568553951430) (lf 14362001486) (lf 1108007568553951430) (lf 1108007568553951430)) (node (lf 17249001711) (lf 17180426248) (lf 17249001711) (lf 17249001711)))) (node (node (node (lf 2617368583) (lf 3457327) (lf 1098960780235374614) (lf 2617368583)) (node (lf 10847144912193109418018) (lf 918844280247222307) (lf 10847144912193109418018) (lf 10847144912193109418018)) (node (lf 4362592287) (lf 963875879145439262) (lf 4362592287) (lf 4362592287)) (node (lf 123709958095056) (lf 1071941933398343700) (lf 123709958095056) (lf 123709958095056))) (node (node (lf 96216999387275) (lf 3490145) (lf 140753863868448) (lf 96216999387275)) (node (lf 8707655931444491223180) (lf 98965710602270) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 4899528713) (lf 8264961095818015064110) (lf 4899528713) (lf 4899528713)) (node (lf 1908841) (lf 1107976778201088038) (lf 1908841) (lf 1908841))) (node (node (lf 7822230220957683957892) (lf 864780748853870616) (lf 1153055656837546032) (lf 7822230220957683957892)) (node (lf 64325255864371) (lf 7379400274593406222360) (lf 64325255864371) (lf 64325255864371)) (node (lf 1513254010252525640) (lf 123157516910646) (lf 1513254010252525640) (lf 1513254010252525640)) (node (lf 139104664576181) (lf 82465519747080) (lf 139104664576181) (lf 139104664576181))) (node (node (lf 85837127537679366701088780) (lf 783720904101576748) (lf 85837127537679366701088780) (lf 85837127537679366701088780)) (node (lf 35737953558581) (lf 963856087935860764) (lf 35737953558581) (lf 35737953558581)) (node (lf 696393) (lf 130852286586990) (lf 696393) (lf 696393)) (node (lf 3187075) (lf 1099008059235991560) (lf 3187075) (lf 3187075)))) (node (node (node (lf 1188989885655097350) (lf 3277113) (lf 1098968476816801824) (lf 1188989885655097350)) (node (lf 12416589991) (lf 123156241842254) (lf 12416589991) (lf 12416589991)) (node (lf 11806208975238779502624) (lf 1008922871206674462) (lf 11806208975238779502624) (lf 11806208975238779502624)) (node (lf 1876131) (lf 1107970730551590934) (lf 1876131) (lf 1876131))) (node (node (lf 114361021636748) (lf 3244399) (lf 8707691955289546227748) (lf 114361021636748)) (node (lf 91277957943850287122169870) (lf 11543904300) (lf 91277957943850287122169870) (lf 91277957943850287122169870)) (node (lf 127557309112518) (lf 117659421818926) (lf 127557309112518) (lf 127557309112518)) (node (lf 1941613) (lf 1062950677531951160) (lf 1941613) (lf 1941613))) (node (node (lf 100615582834823) (lf 89620666892316) (lf 140750776483908) (lf 100615582834823)) (node (lf 134702322573477) (lf 7379472332187444281368) (lf 134702322573477) (lf 134702322573477)) (node (lf 16309199059) (lf 1135012667535769664) (lf 16309199059) (lf 16309199059)) (node (lf 16577781975) (lf 792723697592205320) (lf 16577781975) (lf 16577781975))) (node (node (lf 86440483642843358226989070) (lf 1135001675037114412) (lf 86440483642843358226989070) (lf 86440483642843358226989070)) (node (lf 12416639129) (lf 864776895597117468) (lf 12416639129) (lf 12416639129)) (node (lf 1827027) (lf 134150821412872) (lf 1827027) (lf 1827027)) (node (lf 3326217) (lf 792711602964267022) (lf 3326217) (lf 3326217)))))) (node (node (node (node (node (lf 155653) (lf 3178765) (lf 140747018076174) (lf 155653)) (node (lf 18144022470681) (lf 107214061289518) (lf 18144022470681) (lf 18144022470681)) (node (lf 864792845495992472) (lf 9298023790048298139676) (lf 864792845495992472) (lf 864792845495992472)) (node (lf 1663131) (lf 698140415009931276) (lf 1663131) (lf 1663131))) (node (node (lf 80396297311661228071944203) (lf 3506491) (lf 936839987327189024) (lf 80396297311661228071944203)) (node (lf 15637880997) (lf 138546787237955) (lf 15637880997) (lf 15637880997)) (node (lf 141300197695665) (lf 1135024762163740702) (lf 141300197695665) (lf 141300197695665)) (node (lf 1990891) (lf 96767425511456) (lf 1990891) (lf 1990891))) (node (node (lf 3422740499) (lf 3539315) (lf 140748494766116) (lf 3422740499)) (node (lf 96218744414351) (lf 95667175931950) (lf 96218744414351) (lf 96218744414351)) (node (lf 13758980235) (lf 8264961099116549947444) (lf 13758980235) (lf 13758980235)) (node (lf 139104127639757) (lf 127553751547972) (lf 139104127639757) (lf 139104127639757))) (node (node (lf 819738705199775878) (lf 810737553593761820) (lf 1107999865461932100) (lf 819738705199775878)) (node (lf 101716973625493) (lf 95667712540696) (lf 101716973625493) (lf 101716973625493)) (node (lf 5704933445) (lf 117660629778496) (lf 5704933445) (lf 5704933445)) (node (lf 974965) (lf 1098968476816801800) (lf 974965) (lf 974965)))) (node (node (node (lf 1335431) (lf 3522845) (lf 9002686729286012026900) (lf 1335431)) (node (lf 319523) (lf 954862082686738484) (lf 319523) (lf 319523)) (node (lf 1400987) (lf 918828887084204062) (lf 1400987) (lf 1400987)) (node (lf 15101304989) (lf 698139315632504846) (lf 15101304989) (lf 15101304989))) (node (node (lf 112709673787531) (lf 3227975) (lf 108856349327392) (lf 112709673787531)) (node (lf 8633859947400709554314) (lf 15033172035) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 55531042086981) (lf 100067101294636) (lf 55531042086981) (lf 55531042086981)) (node (lf 6778560549) (lf 135247849324571) (lf 6778560549) (lf 6778560549))) (node (node (lf 29139004497941) (lf 89620667826204) (lf 936839987327434790) (lf 29139004497941)) (node (lf 167130062790702) (lf 900825488254632000) (lf 167130062790702) (lf 167130062790702)) (node (lf 100344827885064449117683724) (lf 7896125296833490157620) (lf 100344827885064449117683724) (lf 100344827885064449117683724)) (node (lf 13503516619794991923246) (lf 1062977065811017832) (lf 13503516619794991923246) (lf 13503516619794991923246))) (node (node (lf 2214797333) (lf 1134996726765027356) (lf 9076861042636729712710) (lf 2214797333)) (node (lf 31339772698647) (lf 8265006119719660945432) (lf 31339772698647) (lf 31339772698647)) (node (lf 1761367) (lf 123158724870216) (lf 1761367) (lf 1761367)) (node (lf 141304224719085) (lf 891813885987192840) (lf 141304224719085) (lf 141304224719085)))) (node (node (node (lf 4630814725) (lf 3260711) (lf 9076861015148939018260) (lf 4630814725)) (node (lf 15369347237) (lf 954868685058244672) (lf 15369347237) (lf 15369347237)) (node (lf 16980123837) (lf 954862082686615582) (lf 16980123837) (lf 16980123837)) (node (lf 1843297) (lf 698140415546802196) (lf 1843297) (lf 1843297))) (node (node (lf 7527046280383705464964) (lf 3211609) (lf 1098992666072973344) (lf 7527046280383705464964)) (node (lf 90673421238057828838834188) (lf 10201727000) (lf 90673421238057828838834188) (lf 90673421238057828838834188)) (node (lf 8486466154191170060422) (lf 11543363628) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 6912794663) (lf 1107975678689460260) (lf 6912794663) (lf 6912794663))) (node (node (lf 99516071190661) (lf 138549405024380) (lf 7674737344151785357360) (lf 99516071190661)) (node (lf 7717969971) (lf 1008922874427998292) (lf 7717969971) (lf 7717969971)) (node (lf 61028331806735) (lf 900819986267308086) (lf 61028331806735) (lf 61028331806735)) (node (lf 1108019665060905138) (lf 140753998405750) (lf 1108019665060905138) (lf 1108019665060905138))) (node (node (lf 237595) (lf 116553870237726) (lf 237595) (lf 237595)) (node (lf 135801968418967) (lf 116558433779736) (lf 135801968418967) (lf 135801968418967)) (node (lf 9076798001593970114710) (lf 123159530176596) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 140753999085790) (lf 1098987168514752520) (lf 140753999085790) (lf 140753999085790)))) (node (node (node (lf 10134610055) (lf 3309873) (lf 9002803823975835500566) (lf 10134610055)) (node (lf 15503581351) (lf 1135017070347386952) (lf 15503581351) (lf 15503581351)) (node (lf 12953575599) (lf 13422362654) (lf 12953575599) (lf 12953575599)) (node (lf 843877) (lf 738675561106538518) (lf 843877) (lf 843877))) (node (node (lf 95667176464522) (lf 3309923) (lf 6789194542823244169252) (lf 95667176464522)) (node (lf 26941189349415) (lf 9664315422) (lf 26941189349415) (lf 26941189349415)) (node (lf 7047028805) (lf 900815588220796974) (lf 7047028805) (lf 7047028805)) (node (lf 1925227) (lf 936845489918836784) (lf 1925227) (lf 1925227))) (node (node (lf 47832447000599) (lf 954846689523949592) (lf 7674737348549831868472) (lf 47832447000599)) (node (lf 64325255864357) (lf 85772107743256) (lf 64325255864357) (lf 64325255864357)) (node (lf 123709085556881) (lf 8265042170506912530496) (lf 123709085556881) (lf 123709085556881)) (node (lf 1135041812513980628) (lf 90162369658888) (lf 1135041812513980628) (lf 1135041812513980628))) (node (node (lf 121506572181645) (lf 918828892922937388) (lf 121506572181645) (lf 121506572181645)) (node (lf 3825655833) (lf 7527046286976412385308) (lf 3825655833) (lf 3825655833)) (node (lf 598041) (lf 10402136072) (lf 598041) (lf 598041)) (node (lf 3293443) (lf 140746883858444) (lf 3293443) (lf 3293443))))) (node (node (node (node (lf 548871) (lf 3244303) (lf 747675608032788494) (lf 548871)) (node (lf 53328528793625) (lf 11677319203) (lf 53328528793625) (lf 53328528793625)) (node (lf 1007679) (lf 9298059818845317169180) (lf 1007679) (lf 1007679)) (node (lf 6510321741) (lf 747682759690207244) (lf 6510321741) (lf 6510321741))) (node (node (lf 13624270987) (lf 3408193) (lf 96761587040288) (lf 13624270987)) (node (lf 127555698213028) (lf 14228414548) (lf 127555698213028) (lf 127555698213028)) (node (lf 1153027620231151792) (lf 7527055302971760164908) (lf 1153027620231151792) (lf 1153027620231151792)) (node (lf 1990819) (lf 10402431008) (lf 1990819) (lf 1990819))) (node (node (lf 12013707411) (lf 3187075) (lf 8707800041680603316260) (lf 12013707411)) (node (lf 131403384938639) (lf 900818891184865332) (lf 131403384938639) (lf 131403384938639)) (node (lf 44535388921925) (lf 864790089736650804) (lf 44535388921925) (lf 44535388921925)) (node (lf 139104127590573) (lf 135250333057092) (lf 139104127590573) (lf 139104127590573))) (node (node (lf 963870386017198214) (lf 864780749122306076) (lf 1071986461069115460) (lf 963870386017198214)) (node (lf 134702859460773) (lf 8264952076524132401176) (lf 134702859460773) (lf 134702859460773)) (node (lf 7852433477) (lf 7822338331533634011208) (lf 7852433477) (lf 7852433477)) (node (lf 974905) (lf 936839987327189000) (lf 974905) (lf 974905)))) (node (node (node (lf 1335443) (lf 3473695) (lf 81368424120340) (lf 1335443)) (node (lf 1368227) (lf 1135006073083625524) (lf 1368227) (lf 1368227)) (node (lf 4362575917) (lf 864786790262095902) (lf 4362575917) (lf 4362575917)) (node (lf 16980353229) (lf 747682759824424974) (lf 16980353229) (lf 16980353229))) (node (node (lf 86321394720901) (lf 3375437) (lf 130849266237472) (lf 86321394720901)) (node (lf 59926672416811) (lf 16912449603) (lf 59926672416811) (lf 59926672416811)) (node (lf 97926681115941660810297348) (lf 7896071249239915102252) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 16443613413) (lf 747687708499165220) (lf 16443613413) (lf 16443613413))) (node (node (lf 46732801187861) (lf 107214061830190) (lf 9002947947960004640806) (lf 46732801187861)) (node (lf 97318524526737) (lf 12886081600) (lf 97318524526737) (lf 97318524526737)) (node (lf 114912724082829) (lf 1135006070466002996) (lf 114912724082829) (lf 114912724082829)) (node (lf 16040911023) (lf 140753058881640) (lf 16040911023) (lf 16040911023))) (node (node (lf 31338296188937) (lf 107213926793246) (lf 9003074085033454960744) (lf 31338296188937)) (node (lf 65424633159703) (lf 8265042148516679974936) (lf 65424633159703) (lf 65424633159703)) (node (lf 47834326425623) (lf 9298113888429124780108) (lf 47834326425623) (lf 47834326425623)) (node (lf 141304224653501) (lf 108856349327368) (lf 141304224653501) (lf 141304224653501)))) (node (node (node (lf 90169886736517) (lf 3244331) (lf 792716001010778134) (lf 90169886736517)) (node (lf 125906229502117) (lf 1008911880586788928) (lf 125906229502117) (lf 125906229502117)) (node (lf 12684992669) (lf 954863182198259742) (lf 12684992669) (lf 12684992669)) (node (lf 6510321745) (lf 792718756500865044) (lf 6510321745) (lf 6510321745))) (node (node (lf 1171471) (lf 3440987) (lf 140753058463776) (lf 1171471)) (node (lf 97318390243469) (lf 810733704497758236) (lf 97318390243469) (lf 97318390243469)) (node (lf 4899528773) (lf 9298113870836938735660) (lf 4899528773) (lf 4899528773)) (node (lf 15638257831) (lf 91269867536422) (lf 15638257831) (lf 15638257831))) (node (node (lf 117108525670533) (lf 83567380250648) (lf 8707908134668730171440) (lf 117108525670533)) (node (lf 16308936883) (lf 14362476630) (lf 16308936883) (lf 16308936883)) (node (lf 100948774286038799349235726) (lf 112162400469046) (lf 100948774286038799349235726) (lf 100948774286038799349235726)) (node (lf 68727329415253) (lf 891790796242665480) (lf 68727329415253) (lf 68727329415253))) (node (node (lf 1286299) (lf 123156241842206) (lf 1286299) (lf 1286299)) (node (lf 7010591510958326464662) (lf 123155503644696) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 794711) (lf 138552827412566) (lf 794711) (lf 794711)) (node (lf 135255903944894) (lf 1071971067906097160) (lf 135255903944894) (lf 135255903944894)))) (node (node (node (lf 13355901063) (lf 3424565) (lf 9003074039953478221846) (lf 13355901063)) (node (lf 100617059360903) (lf 1008918479804039244) (lf 100617059360903) (lf 100617059360903)) (node (lf 1564847) (lf 13690830878) (lf 1564847) (lf 1564847)) (node (lf 876647) (lf 85222218039318) (lf 876647) (lf 876647))) (node (node (lf 114908697059469) (lf 3309929) (lf 8560081973902582349860) (lf 114908697059469)) (node (lf 61026184060967) (lf 1179678) (lf 61026184060967) (lf 61026184060967)) (node (lf 5436416009) (lf 954858784151945262) (lf 5436416009) (lf 5436416009)) (node (lf 16040960235) (lf 1098975076504469552) (lf 16040960235) (lf 16040960235))) (node (node (lf 47830836371463) (lf 10200834072) (lf 9076861034940148318264) (lf 47830836371463)) (node (lf 93091568025198314593337380) (lf 864774695634059288) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 123159329734800) (lf 7822338327135587500096) (lf 123159329734800) (lf 123159329734800)) (node (lf 9298262528114529304756) (lf 108856349032456) (lf 9298262528114529304756) (lf 9298262528114529304756))) (node (node (lf 990895282651873420) (lf 954857684640227372) (lf 990895282651873420) (lf 990895282651873420)) (node (lf 4362543129) (lf 95667980976156) (lf 4362543129) (lf 4362543129)) (node (lf 1007709) (lf 101165472088072) (lf 1007709) (lf 1007709)) (node (lf 3514795) (lf 7674638245168773726220) (lf 3514795) (lf 3514795))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3277077) (lf 936826793187901454) (lf 77978150488493595035746308)) (node (lf 53330676293661) (lf 1135002774548742190) (lf 53330676293661) (lf 53330676293661)) (node (lf 1548467) (lf 116558702215196) (lf 1548467) (lf 1548467)) (node (lf 8389369941) (lf 891797947766325260) (lf 8389369941) (lf 8389369941))) (node (node (lf 24740957888523) (lf 3547567) (lf 1098975073886666784) (lf 24740957888523)) (node (lf 3154485291) (lf 1135023667417153620) (lf 3154485291) (lf 3154485291)) (node (lf 581699) (lf 7527082324569524437036) (lf 581699) (lf 581699)) (node (lf 7852597349) (lf 114354578259995) (lf 7852597349) (lf 7852597349))) (node (node (lf 14161436819) (lf 3416479) (lf 1153035864822644772) (lf 14161436819)) (node (lf 8781442908838841073806) (lf 1008905282241953844) (lf 8781442908838841073806) (lf 8781442908838841073806)) (node (lf 51132727140421) (lf 105565196386356) (lf 51132727140421) (lf 51132727140421)) (node (lf 1135037413930598572) (lf 1062958374113345606) (lf 1135037413930598572) (lf 1135037413930598572))) (node (node (lf 13745439023113) (lf 954852741669879836) (lf 140753461166148) (lf 13745439023113)) (node (lf 9002857885867424759972) (lf 8264961083723387158552) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 102762974726246480931749908) (lf 13422411848) (lf 102762974726246480931749908) (lf 102762974726246480931749908)) (node (lf 1024123) (lf 891809487940616200) (lf 1024123) (lf 1024123)))) (node (node (node (lf 1409359877) (lf 3178789) (lf 1107966880112705556) (lf 1409359877)) (node (lf 55528894341157) (lf 918834390481076278) (lf 55528894341157) (lf 55528894341157)) (node (lf 4094074909) (lf 1008901980485435422) (lf 4094074909) (lf 4094074909)) (node (lf 6510338127) (lf 891797947900542990) (lf 6510338127) (lf 6510338127))) (node (node (lf 112710479126669) (lf 3359055) (lf 936857579513495584) (lf 112710479126669)) (node (lf 33538393350181) (lf 783709907710230552) (lf 33538393350181) (lf 33538393350181)) (node (lf 98531217785703672605851654) (lf 109962706092076) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 7449944167) (lf 891802896575283236) (lf 7449944167) (lf 7449944167))) (node (node (lf 99516071190675) (lf 13087408206) (lf 1153022671488221232) (lf 99516071190675)) (node (lf 12953460909) (lf 13422952520) (lf 12953460909) (lf 12953460909)) (node (lf 990906280989769868) (lf 9298122882434240004148) (lf 990906280989769868) (lf 990906280989769868)) (node (lf 7852679219) (lf 1108015261108060268) (lf 7852679219) (lf 7852679219))) (node (node (lf 101715094462613) (lf 107214597963806) (lf 9003083094431732973676) (lf 101715094462613)) (node (lf 93696104730989123407757334) (lf 7896125281440327368728) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 135804116164759) (lf 138552156323916) (lf 135804116164759) (lf 135804116164759)) (node (lf 1153060609204125884) (lf 130849266237448) (lf 1153060609204125884) (lf 1153060609204125884)))) (node (node (node (lf 2617319431) (lf 3457325) (lf 936831191234117654) (lf 2617319431)) (node (lf 30239724199943) (lf 13087801408) (lf 30239724199943) (lf 30239724199943)) (node (lf 1564735) (lf 900825483422728222) (lf 1564735) (lf 1564735)) (node (lf 141302345490641) (lf 936833944576983060) (lf 141302345490641) (lf 141302345490641))) (node (node (lf 43433863667727) (lf 3318163) (lf 1108016358136594464) (lf 43433863667727)) (node (lf 130303739076749) (lf 10470162460) (lf 130303739076749) (lf 130303739076749)) (node (lf 57729796874311) (lf 7822230230848925761582) (lf 57729796874311) (lf 57729796874311)) (node (lf 16577781959) (lf 1062940781927301158) (lf 16577781959) (lf 16577781959))) (node (node (lf 7822122132367603810436) (lf 810731500307120152) (lf 9076861030542101807152) (lf 7822122132367603810436)) (node (lf 8929043885775664726162) (lf 6641530511643681980440) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 53331750412365) (lf 9298113876334496874550) (lf 53331750412365) (lf 53331750412365)) (node (lf 7852433461) (lf 675621309442588680) (lf 7852433461) (lf 7852433461))) (node (node (lf 18143888187405) (lf 1597470) (lf 18143888187405) (lf 18143888187405)) (node (lf 9076653869361651826838) (lf 864776894657314844) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 6510256201) (lf 10402881604) (lf 6510256201) (lf 6510256201)) (node (lf 141304224555201) (lf 1062977062656868360) (lf 141304224555201) (lf 141304224555201)))) (node (node (node (lf 9740205143286557491204) (lf 3408183) (lf 90164517175328) (lf 9740205143286557491204)) (node (lf 11879637157) (lf 1135019267223158860) (lf 11879637157) (lf 11879637157)) (node (lf 96716463925156082222497824) (lf 639006) (lf 96716463925156082222497824) (lf 96716463925156082222497824)) (node (lf 1925349) (lf 1062934734277804054) (lf 1925349) (lf 1925349))) (node (node (lf 114358941237388) (lf 3244397) (lf 9076590807967389319204) (lf 114358941237388)) (node (lf 61026049777679) (lf 918828891647868972) (lf 61026049777679) (lf 61026049777679)) (node (lf 13960290502) (lf 8265096203806836424750) (lf 13960290502) (lf 13960290502)) (node (lf 16040943787) (lf 891813891691561016) (lf 16040943787) (lf 16040943787))) (node (node (lf 84023517546408279848181766) (lf 1134996726496591896) (lf 1062958370958917700) (lf 84023517546408279848181766)) (node (lf 101716973740181) (lf 1008889885857398808) (lf 101716973740181) (lf 101716973740181)) (node (lf 5704933395) (lf 9298077853035035983936) (lf 5704933395) (lf 5704933395)) (node (lf 13798700558169410289718) (lf 134148203479048) (lf 13798700558169410289718) (lf 13798700558169410289718))) (node (node (lf 52229017165839) (lf 11544059948) (lf 52229017165839) (lf 52229017165839)) (node (lf 101717107974297) (lf 8264961085922410414108) (lf 101717107974297) (lf 101717107974297)) (node (lf 1810643) (lf 127553751547912) (lf 1810643) (lf 1810643)) (node (lf 3227913) (lf 675618013994729486) (lf 3227913) (lf 3227913))))) (node (node (node (node (lf 1335429) (lf 3391773) (lf 9002947934765865107470) (lf 1335429)) (node (lf 10625756967207516225560) (lf 864790088998453300) (lf 10625756967207516225560) (lf 10625756967207516225560)) (node (lf 1564843) (lf 123155772080156) (lf 1564843) (lf 1564843)) (node (lf 8389369885) (lf 1071941932861472780) (lf 8389369885) (lf 8389369885))) (node (node (lf 42334217805837) (lf 3293509) (lf 936849882931986464) (lf 42334217805837)) (node (lf 15772000427) (lf 1135024762163740739) (lf 15772000427) (lf 15772000427)) (node (lf 1663171) (lf 9297969755648862617644) (lf 1663171) (lf 1663171)) (node (lf 7315693637) (lf 129752774836256) (lf 7315693637) (lf 7315693637))) (node (node (lf 29139004465171) (lf 3539325) (lf 792724798446108710) (lf 29139004465171)) (node (lf 1450033) (lf 918834389206007862) (lf 1450033) (lf 1450033)) (node (lf 59929625468997) (lf 8265042163909842763828) (lf 59929625468997) (lf 59929625468997)) (node (lf 1957999) (lf 140750777180230) (lf 1957999) (lf 1957999))) (node (node (lf 31337759301641) (lf 1008913529384468508) (lf 9002947965552190685254) (lf 31337759301641)) (node (lf 9002857885867424645268) (lf 7527136356769936703512) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 1098999269653364884) (lf 116561655005256) (lf 1098999269653364884) (lf 1098999269653364884)) (node (lf 14020088513050675347516) (lf 1098975073886666760) (lf 14020088513050675347516) (lf 14020088513050675347516)))) (node (node (node (lf 2483134469) (lf 3326245) (lf 1153011674492731412) (lf 2483134469)) (node (lf 10773348927598900822020) (lf 12214362166) (lf 10773348927598900822020) (lf 10773348927598900822020)) (node (lf 8389107741) (lf 864790088797028382) (lf 8389107741) (lf 8389107741)) (node (lf 6375989279) (lf 1071941932995690510) (lf 6375989279) (lf 6375989279))) (node (node (lf 112711552835717) (lf 3211601) (lf 140750776483872) (lf 112711552835717)) (node (lf 33538124849165) (lf 918817896531591192) (lf 33538124849165) (lf 33538124849165)) (node (lf 127008023044231) (lf 8265060173910305767468) (lf 127008023044231) (lf 127008023044231)) (node (lf 7449927751) (lf 1044925283906158628) (lf 7449927751) (lf 7449927751))) (node (node (lf 117110136283283) (lf 1179683) (lf 1071953475719954480) (lf 117110136283283)) (node (lf 864788446912544912) (lf 13691387980) (lf 864788446912544912) (lf 864788446912544912)) (node (lf 1062970472298815628) (lf 7379562420672666271798) (lf 1062970472298815628) (lf 1062970472298815628)) (node (lf 16443662515) (lf 1108016360619688046) (lf 16443662515) (lf 16443662515))) (node (node (lf 101165338640532) (lf 112163272884254) (lf 1153056760375722092) (lf 101165338640532)) (node (lf 135802102669479) (lf 10201186328) (lf 135802102669479) (lf 135802102669479)) (node (lf 999917328870719638) (lf 15033172046) (lf 999917328870719638) (lf 999917328870719638)) (node (lf 17249001663) (lf 936857579513495560) (lf 17249001663) (lf 17249001663)))) (node (node (node (lf 4764852231) (lf 3506479) (lf 1107967979624333334) (lf 4764852231)) (node (lf 10847144907794593103878) (lf 918844288233209928) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 4228309039) (lf 1008911876090232862) (lf 4228309039) (lf 4228309039)) (node (lf 140752589668572) (lf 1098963531162615828) (lf 140752589668572) (lf 140752589668572))) (node (node (lf 96216999387271) (lf 3514795) (lf 140753998102560) (lf 96216999387271)) (node (lf 8707709976289488486540) (lf 100065222246430) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 57729259986953) (lf 7379562416274619760686) (lf 57729259986953) (lf 57729259986953)) (node (lf 1621353597059760200) (lf 140748629696550) (lf 1621353597059760200) (lf 1621353597059760200))) (node (node (lf 7822230220957885309060) (lf 864774695835664408) (lf 891813885987291192) (lf 7822230220957885309060)) (node (lf 29140480991253) (lf 7526974227183351070744) (lf 29140480991253) (lf 29140480991253)) (node (lf 1513262256791076936) (lf 138550679928886) (lf 1513262256791076936) (lf 1513262256791076936)) (node (lf 139104664461525) (lf 738672804676943880) (lf 139104664461525) (lf 139104664461525))) (node (node (lf 85837127663781805736280084) (lf 878297596391964716) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (node (lf 31339772813337) (lf 1008892084880654364) (lf 31339772813337) (lf 31339772813337)) (node (lf 5704851481) (lf 85221546491912) (lf 5704851481) (lf 5704851481)) (node (lf 3195139) (lf 1108015258624950280) (lf 3195139) (lf 3195139)))) (node (node (node (lf 1188989885655097348) (lf 3359035) (lf 1107975676205760544) (lf 1188989885655097348)) (node (lf 15637815463) (lf 1335374) (lf 15637815463) (lf 15637815463)) (node (lf 11806208975238511067168) (lf 14227767326) (lf 11806208975238511067168) (lf 11806208975238511067168)) (node (lf 1925351) (lf 140747891458070) (lf 1925351) (lf 1925351))) (node (node (lf 1204243) (lf 3285391) (lf 891802890871013412) (lf 1204243)) (node (lf 97318524477583) (lf 1135001673762045996) (lf 97318524477583) (lf 97318524477583)) (node (lf 15570960585) (lf 123156980039726) (lf 15570960585) (lf 15570960585)) (node (lf 68726792478765) (lf 1071957876786708536) (lf 68726792478765) (lf 68726792478765))) (node (node (lf 118207768879239) (lf 107212852936732) (lf 1044949469739221060) (lf 118207768879239)) (node (lf 134702322573461) (lf 7527046284777389129752) (lf 134702322573461) (lf 134702322573461)) (node (lf 14295916691) (lf 7896161332227578953792) (lf 14295916691) (lf 14295916691)) (node (lf 16577781943) (lf 90164517175304) (lf 16577781943) (lf 16577781943))) (node (node (lf 86441664234464075638292494) (lf 819750800632234030) (lf 86441664234464075638292494) (lf 86441664234464075638292494)) (node (lf 12953526453) (lf 7822284264148849655836) (lf 12953526453) (lf 12953526453)) (node (lf 1827019) (lf 135250333057032) (lf 1827019) (lf 1827019)) (node (lf 3358987) (lf 78069889237006) (lf 3358987) (lf 3358987)))))) (node (node (node (node (node (lf 286725) (lf 3195149) (lf 6493992582353198022670) (lf 286725)) (node (lf 35736342749213) (lf 954858789453594670) (lf 35736342749213) (lf 35736342749213)) (node (lf 516157) (lf 7527172387765978988572) (lf 516157) (lf 516157)) (node (lf 999920077649821850) (lf 85221546655756) (lf 999920077649821850) (lf 999920077649821850))) (node (node (lf 9597722763) (lf 3522875) (lf 1071947978161569824) (lf 9597722763)) (node (lf 15637881009) (lf 963886881576763476) (lf 15637881009) (lf 15637881009)) (node (lf 869299194305118384) (lf 15033171998) (lf 869299194305118384) (lf 869299194305118384)) (node (lf 1925315) (lf 101165472088096) (lf 1925315) (lf 1925315))) (node (node (lf 5570224147) (lf 3252619) (lf 7674737337554715590692) (lf 5570224147)) (node (lf 131403384971431) (lf 11678122030) (lf 131403384971431) (lf 131403384971431)) (node (lf 15772246155) (lf 100067638165556) (lf 15772246155) (lf 15772246155)) (node (lf 139104127639725) (lf 129752774836292) (lf 139104127639725) (lf 139104127639725))) (node (node (lf 963853893275631750) (lf 878300893853155356) (lf 140751447654468) (lf 963853893275631750)) (node (lf 134702591025317) (lf 6715425574329711493144) (lf 134702591025317) (lf 134702591025317)) (node (lf 5704933397) (lf 9298122889031309770816) (lf 5704933397) (lf 5704933397)) (node (lf 7986913337) (lf 140748494503944) (lf 7986913337) (lf 7986913337)))) (node (node (node (lf 1597575) (lf 3359007) (lf 738671705165398036) (lf 1597575)) (node (lf 352291) (lf 1008905283517022260) (lf 352291) (lf 352291)) (node (lf 855787295240175770) (lf 954857684640038942) (lf 855787295240175770) (lf 855787295240175770)) (node (lf 14832804045) (lf 698140415144149006) (lf 14832804045) (lf 14832804045))) (node (node (lf 95118293049483) (lf 3260743) (lf 114354578554912) (lf 95118293049483)) (node (lf 1417261) (lf 15033983072) (lf 1417261) (lf 1417261)) (node (lf 46734412128261) (lf 7527136367765052981292) (lf 46734412128261) (lf 46734412128261)) (node (lf 15906709733) (lf 135250333057056) (lf 15906709733) (lf 15906709733))) (node (node (lf 46731190542357) (lf 10939924510) (lf 1062940778772856870) (lf 46731190542357)) (node (lf 167130062790700) (lf 918839886764146752) (lf 167130062790700) (lf 167130062790700)) (node (lf 100344827939109294114947084) (lf 112162266251316) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 1648378493627121710) (lf 1071984265065775208) (lf 1648378493627121710) (lf 1648378493627121710))) (node (node (lf 31337759285257) (lf 1135014318951071772) (lf 1153051260267364422) (lf 31337759285257)) (node (lf 65424767508519) (lf 105563317338136) (lf 65424767508519) (lf 65424767508519)) (node (lf 7986667591) (lf 138551887888456) (lf 7986667591) (lf 7986667591)) (node (lf 141304224719069) (lf 936849882931986440) (lf 141304224719069) (lf 141304224719069)))) (node (node (node (lf 10000375941) (lf 3309863) (lf 1153051256911921172) (lf 10000375941)) (node (lf 12148056197) (lf 954868679756505152) (lf 12148056197) (lf 12148056197)) (node (lf 12685058221) (lf 963869282075574302) (lf 12685058221) (lf 12685058221)) (node (lf 6510338129) (lf 85222083526676) (lf 6510338129) (lf 6510338129))) (node (node (lf 7527046286980976582794) (lf 3277145) (lf 1107999865461932064) (lf 7527046286980976582794)) (node (lf 95119232770189) (lf 1134990678645768216) (lf 95119232770189) (lf 95119232770189)) (node (lf 1035945575395639430) (lf 1135001672419491884) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 16040927463) (lf 140748495478820) (lf 16040927463) (lf 16040927463))) (node (node (lf 117108257235077) (lf 734172511369134104) (lf 8707755012281399296048) (lf 117108257235077)) (node (lf 92487031301390908245950482) (lf 14228258900) (lf 92487031301390908245950482) (lf 92487031301390908245950482)) (node (lf 61028197556295) (lf 8265042165009354391606) (lf 61028197556295) (lf 61028197556295)) (node (lf 2007157) (lf 738668406630367240) (lf 2007157) (lf 2007157))) (node (node (lf 253979) (lf 116561319460894) (lf 253979) (lf 253979)) (node (lf 105015642742935) (lf 8265105198911463276568) (lf 105015642742935) (lf 105015642742935)) (node (lf 6510272597) (lf 9298167936022699835476) (lf 6510272597) (lf 6510272597)) (node (lf 140753999085758) (lf 140750776483848) (lf 140753999085758) (lf 140753999085758)))) (node (node (node (lf 11208351879) (lf 3309875) (lf 7674674279463350894614) (lf 11208351879)) (node (lf 12282290311) (lf 954875276826345539) (lf 12282290311) (lf 12282290311)) (node (lf 1581247) (lf 1135017065582231582) (lf 1581247) (lf 1581247)) (node (lf 876645) (lf 747682760361295894) (lf 876645) (lf 876645))) (node (node (lf 95667176464518) (lf 3342691) (lf 792723698934480932) (lf 95667176464518)) (node (lf 26941189349391) (lf 116557896908830) (lf 26941189349391) (lf 26941189349391)) (node (lf 4899512329) (lf 109962840309806) (lf 4899512329) (lf 4899512329)) (node (lf 7449976939) (lf 1044931880975925296) (lf 7449976939) (lf 7449976939))) (node (node (lf 30238650327059) (lf 963859940656201752) (lf 9002947957855609290808) (lf 30238650327059)) (node (lf 64325255864341) (lf 9297861658262689251352) (lf 64325255864341) (lf 64325255864341)) (node (lf 123709085524113) (lf 109964048269376) (lf 123709085524113) (lf 123709085524113)) (node (lf 1135041812513980596) (lf 96760244731912) (lf 1135041812513980596) (lf 1135041812513980596))) (node (node (lf 846763051944411276) (lf 918841537910636588) (lf 846763051944411276) (lf 846763051944411276)) (node (lf 35737953542169) (lf 94568469331996) (lf 35737953542169) (lf 35737953542169)) (node (lf 12691792315561036808216) (lf 90170355646472) (lf 12691792315561036808216) (lf 12691792315561036808216)) (node (lf 3318163) (lf 6493992581253686394892) (lf 3318163) (lf 3318163))))) (node (node (node (node (lf 155659) (lf 3293455) (lf 792711604306575374) (lf 155659)) (node (lf 53330676293663) (lf 11678277678) (lf 53330676293663) (lf 53330676293663)) (node (lf 417835) (lf 112160655638556) (lf 417835) (lf 417835)) (node (lf 8389402717) (lf 792718755963994124) (lf 8389402717) (lf 8389402717))) (node (node (lf 13624500363) (lf 3440961) (lf 936845484885409824) (lf 13624500363)) (node (lf 127555698294950) (lf 14227767363) (lf 127555698294950) (lf 127555698294950)) (node (lf 1153027620231119024) (lf 95669054717996) (lf 1153027620231119024) (lf 1153027620231119024)) (node (lf 8929278100447367282850) (lf 8254947360) (lf 8929278100447367282850) (lf 8929278100447367282850))) (node (node (lf 14161191059) (lf 3219847) (lf 8781587017975575740452) (lf 14161191059)) (node (lf 131404458745999) (lf 918833289694380084) (lf 131404458745999) (lf 131404458745999)) (node (lf 59928551710789) (lf 7822284277342989189172) (lf 59928551710789) (lf 59928551710789)) (node (lf 130307497500845) (lf 17181139012) (lf 130307497500845) (lf 130307497500845))) (node (node (lf 963870385950048390) (lf 864776894858919964) (lf 1099008059235991620) (lf 963870385950048390)) (node (lf 134702859460757) (lf 98966247473176) (lf 134702859460757) (lf 134702859460757)) (node (lf 5704818709) (lf 112163608428616) (lf 5704818709) (lf 5704818709)) (node (lf 958569) (lf 1062940778772611080) (lf 958569) (lf 958569)))) (node (node (node (lf 7158066364012550996100) (lf 3490079) (lf 936830091722489876) (lf 7158066364012550996100)) (node (lf 1400995) (lf 1135006070465912884) (lf 1400995) (lf 1400995)) (node (lf 4362575901) (lf 95662746484766) (lf 4362575901) (lf 4362575901)) (node (lf 14832738461) (lf 792718756098211854) (lf 14832738461) (lf 14832738461))) (node (node (lf 95117487743109) (lf 3391821) (lf 134148203773984) (lf 95117487743109)) (node (lf 24741897609229) (lf 16913031292) (lf 24741897609229) (lf 24741897609229)) (node (lf 97926681115943859833552900) (lf 105564659515436) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (node (lf 15906676901) (lf 792723704772952100) (lf 15906676901) (lf 15906676901))) (node (node (lf 83418980732527781374738436) (lf 105564056191040) (lf 9076734924254977064998) (lf 83418980732527781374738436)) (node (lf 12953460911) (lf 1135012668878323776) (lf 12953460911) (lf 12953460911)) (node (lf 130305886871693) (lf 8265096207105371308084) (lf 130305886871693) (lf 130305886871693)) (node (lf 131407344877742) (lf 1071986464089030764) (lf 131407344877742) (lf 131407344877742))) (node (node (lf 2214797321) (lf 95668450738206) (lf 9076861061328427384936) (lf 2214797321)) (node (lf 93694038668630720082395158) (lf 109961363914776) (lf 93694038668630720082395158) (lf 93694038668630720082395158)) (node (lf 65426780905495) (lf 117661435084876) (lf 65426780905495) (lf 65426780905495)) (node (lf 139104664527037) (lf 114354578554888) (lf 139104664527037) (lf 139104664527037)))) (node (node (node (lf 1105927) (lf 3375405) (lf 828744798566613014) (lf 1105927)) (node (lf 125905692565637) (lf 1008913531800387648) (lf 125905692565637) (lf 125905692565637)) (node (lf 16980091053) (lf 963870381587218462) (lf 16980091053) (lf 16980091053)) (node (lf 53332555735073) (lf 828747553519894548) (lf 53332555735073) (lf 53332555735073))) (node (node (lf 25840603750411) (lf 3473755) (lf 1099008059235991584) (lf 25840603750411)) (node (lf 130304007577741) (lf 864776900026302492) (lf 130304007577741) (lf 130304007577741)) (node (lf 57729259987013) (lf 117659287601196) (lf 57729259987013) (lf 57729259987013)) (node (lf 16577847527) (lf 891803996086911014) (lf 16577847527) (lf 16577847527))) (node (node (lf 117110136348821) (lf 107212584501272) (lf 9003056039848619868208) (lf 117110136348821)) (node (lf 12282388627) (lf 15033565280) (lf 12282388627) (lf 12282388627)) (node (lf 100949364644900102929465358) (lf 12214452278) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 8389566549) (lf 936826793187459080) (lf 8389566549) (lf 8389566549))) (node (node (lf 1269907) (lf 123158389325854) (lf 1269907) (lf 1269907)) (node (lf 9076653869361651925158) (lf 138548666662936) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 6510272537) (lf 138553498501216) (lf 6510272537) (lf 6510272537)) (node (lf 17249050849) (lf 1098992666072973320) (lf 17249050849) (lf 17249050849)))) (node (node (node (lf 13356032135) (lf 3473717) (lf 9076861016248450646038) (lf 13356032135)) (node (lf 127005875364007) (lf 13691543628) (lf 127005875364007) (lf 127005875364007)) (node (lf 1581121) (lf 1135019264605519902) (lf 1581121) (lf 1581121)) (node (lf 843843) (lf 891797948437413910) (lf 843843) (lf 843843))) (node (node (lf 114910844559503) (lf 3342697) (lf 8707655926492527198244) (lf 114910844559503)) (node (lf 61026184060943) (lf 138548129792030) (lf 61026184060943) (lf 61026184060943)) (node (lf 57729796874249) (lf 963865983540903982) (lf 57729796874249) (lf 57729796874249)) (node (lf 15906726091) (lf 1107982275759226928) (lf 15906726091) (lf 15906726091))) (node (node (lf 47832447049751) (lf 10939990040) (lf 1153051259327840312) (lf 47832447049751)) (node (lf 93091568025198314593337364) (lf 900803493189894168) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 123159329702032) (lf 7896125303430559924288) (lf 123159329702032) (lf 123159329702032)) (node (lf 1135041811574325428) (lf 114354578259976) (lf 1135041811574325428) (lf 1135041811574325428))) (node (node (lf 8117414155484147122316) (lf 963864889196724268) (lf 8117414155484147122316) (lf 8117414155484147122316)) (node (lf 11511056563710617616408) (lf 7822230220953321111580) (lf 11511056563710617616408) (lf 11511056563710617616408)) (node (lf 1007699) (lf 10402430984) (lf 1007699) (lf 1007699)) (node (lf 3547567) (lf 8707800028486463782924) (lf 3547567) (lf 3547567))))) (node (node (node (node (lf 1106053) (lf 3293461) (lf 1062927584633323534) (lf 1106053)) (node (lf 53330676293657) (lf 819754099167117364) (lf 53330676293657) (lf 53330676293657)) (node (lf 1548459) (lf 9298113862040845713436) (lf 1548459) (lf 1548459)) (node (lf 6241820701) (lf 936833944040112140) (lf 6241820701) (lf 6241820701))) (node (node (lf 42333143932939) (lf 3178821) (lf 1107982273275625504) (lf 42333143932939)) (node (lf 90068884478223274941366282) (lf 14362001443) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 614467) (lf 810742496161595436) (lf 614467) (lf 614467)) (node (lf 7047258181) (lf 114359611818016) (lf 7047258181) (lf 7047258181))) (node (node (lf 7748434236364146507923) (lf 3441021) (lf 9003074047650059616292) (lf 7748434236364146507923)) (node (lf 8781505959783715651726) (lf 12080775220) (lf 8781505959783715651726) (lf 8781505959783715651726)) (node (lf 59928820162629) (lf 9298023803242437673012) (lf 59928820162629) (lf 59928820162629)) (node (lf 1067481769849749676) (lf 1071965573368102982) (lf 1067481769849749676) (lf 1067481769849749676))) (node (node (lf 1677910037) (lf 954870333855924252) (lf 8560226107782356140102) (lf 1677910037)) (node (lf 9002857885867424759956) (lf 100065759117336) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 134705007206549) (lf 1135017065582280776) (lf 134705007206549) (lf 134705007206549)) (node (lf 1007731) (lf 936845484885409800) (lf 1007731) (lf 1007731)))) (node (node (node (lf 2483101701) (lf 3195173) (lf 140747420729364) (lf 2483101701)) (node (lf 10773132750418740527108) (lf 1008906383028650038) (lf 10773132750418740527108) (lf 10773132750418740527108)) (node (lf 8389107765) (lf 11677319198) (lf 8389107765) (lf 8389107765)) (node (lf 6510338079) (lf 936833944174329870) (lf 6510338079) (lf 6510338079))) (node (node (lf 112711552868493) (lf 3457359) (lf 1044943972181000224) (lf 112711552868493)) (node (lf 26941055082509) (lf 810731505474502680) (lf 26941055082509) (lf 26941055082509)) (node (lf 98531217821732469624815622) (lf 9298059827641410191404) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 7986815079) (lf 936838887815544859) (lf 7986815079) (lf 7986815079))) (node (node (lf 117108257235091) (lf 116557896908867) (lf 891809487940780080) (lf 117108257235091)) (node (lf 11879686289) (lf 1135017066924834888) (lf 11879686289) (lf 11879686289)) (node (lf 1062963875027697804) (lf 123157382692916) (lf 1062963875027697804) (lf 1062963875027697804)) (node (lf 111830139851395719213236274) (lf 1108015258960576620) (lf 111830139851395719213236274) (lf 111830139851395719213236274))) (node (node (lf 101165338640532) (lf 105564055535646) (lf 9076870070726705397868) (lf 101165338640532)) (node (lf 135802102669491) (lf 112160387203096) (lf 135802102669491) (lf 135802102669491)) (node (lf 135804653068487) (lf 14227767374) (lf 135804653068487) (lf 135804653068487)) (node (lf 1153060608667254972) (lf 134148203773960) (lf 1153060608667254972) (lf 1153060608667254972)))) (node (node (node (lf 4764803079) (lf 3506477) (lf 1062931982679539734) (lf 4764803079)) (node (lf 56628540203047) (lf 1135012670153392192) (lf 56628540203047) (lf 56628540203047)) (node (lf 4362592311) (lf 918839882200645662) (lf 4362592311) (lf 4362592311)) (node (lf 141302345474257) (lf 1044920335634071572) (lf 141302345474257) (lf 141302345474257))) (node (node (lf 9961448981879698046982) (lf 3375457) (lf 140753461166112) (lf 9961448981879698046982)) (node (lf 6936768500368374268044) (lf 94567664025630) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 44535120453641) (lf 98967723868206) (lf 44535120453641) (lf 44535120453641)) (node (lf 16577781927) (lf 1071947981182058534) (lf 16577781927) (lf 16577781927))) (node (node (lf 7822230220957885309074) (lf 819744752580083736) (lf 1153051258790969392) (lf 7822230220957885309074)) (node (lf 1482805) (lf 6715317487938654404632) (lf 1482805) (lf 1482805)) (node (lf 53331750412361) (lf 8265105215404137693238) (lf 53331750412361) (lf 53331750412361)) (node (lf 68727329169461) (lf 81366008102920) (lf 68727329169461) (lf 68727329169461))) (node (node (lf 51129237020685) (lf 138549404860446) (lf 51129237020685) (lf 51129237020685)) (node (lf 9076653868811560468630) (lf 900805692213149724) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 794709) (lf 114359612170320) (lf 794709) (lf 794709)) (node (lf 141304157438144) (lf 140753058463752) (lf 141304157438144) (lf 141304157438144)))) (node (node (node (lf 1188989884648439812) (lf 3424567) (lf 936838887815544864) (lf 1188989884648439812)) (node (lf 12416508069) (lf 1135019264605519939) (lf 12416508069) (lf 12416508069)) (node (lf 11806208975238779568176) (lf 138546787237918) (lf 11806208975238779568176) (lf 11806208975238779568176)) (node (lf 1990885) (lf 1071941933532561430) (lf 1990885) (lf 1990885))) (node (node (lf 936845489248256140) (lf 3309933) (lf 1153018272636338212) (lf 936845489248256140)) (node (lf 91276186993368266130636814) (lf 94567664304172) (lf 91276186993368266130636814) (lf 91276186993368266130636814)) (node (lf 127557309112518) (lf 116559910174766) (lf 127557309112518) (lf 127557309112518)) (node (lf 15772246187) (lf 936849887965347896) (lf 15772246187) (lf 15772246187))) (node (node (lf 100615582834835) (lf 1134990677303123992) (lf 1071965570347876420) (lf 100615582834835)) (node (lf 134702591025331) (lf 10200793112) (lf 134702591025331) (lf 134702591025331)) (node (lf 102158438002440724053245970) (lf 963875879145553984) (lf 102158438002440724053245970) (lf 102158438002440724053245970)) (node (lf 16577880279) (lf 135247849324552) (lf 16577880279) (lf 16577880279))) (node (node (lf 34636696838159) (lf 11543273516) (lf 34636696838159) (lf 34636696838159)) (node (lf 12953526455) (lf 100066027552796) (lf 12953526455) (lf 12953526455)) (node (lf 1810635) (lf 129752774836232) (lf 1810635) (lf 1810635)) (node (lf 3260681) (lf 7674521152677973508110) (lf 3260681) (lf 3260681))))) (node (node (node (node (lf 1597573) (lf 3440925) (lf 9003074035555431710734) (lf 1597573)) (node (lf 10625756967207516209176) (lf 900827139937992756) (lf 10625756967207516209176) (lf 10625756967207516209176)) (node (lf 1564827) (lf 138548935098396) (lf 1564827) (lf 1564827)) (node (lf 15101305045) (lf 1098963530625744908) (lf 15101305045) (lf 15101305045))) (node (node (lf 9887797121270128132100) (lf 3342661) (lf 1098979471933243424) (lf 9887797121270128132100)) (node (lf 11745452171) (lf 1135024766928781398) (lf 11745452171) (lf 11745452171)) (node (lf 1728707) (lf 7084369473998944649260) (lf 1728707) (lf 1728707)) (node (lf 7315693605) (lf 129750627352608) (lf 7315693605) (lf 7315693605))) (node (node (lf 46731190509587) (lf 3383707) (lf 9002803832771928522790) (lf 46731190509587)) (node (lf 35737416622125) (lf 954863186225037366) (lf 35737416622125) (lf 35737416622125)) (node (lf 59928551661581) (lf 109963242962996) (lf 59928551661581) (lf 59928551661581)) (node (lf 61029808201775) (lf 1044949473161969744) (lf 61029808201775) (lf 61029808201775))) (node (node (lf 1677910025) (lf 10940022812) (lf 9076734941847163109446) (lf 1677910025)) (node (lf 1499191) (lf 864774696573861912) (lf 1499191) (lf 1499191)) (node (lf 134154714497172) (lf 9298113886230101524552) (lf 134154714497172) (lf 134154714497172)) (node (lf 14020088513050675216444) (lf 1107982273275625480) (lf 14020088513050675216444) (lf 14020088513050675216444)))) (node (node (node (lf 4630618117) (lf 3162407) (lf 1153018271562596372) (lf 4630618117)) (node (lf 88255274414894044026257412) (lf 1135007172595253302) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (node (lf 12953559221) (lf 900818886352863262) (lf 12953559221) (lf 12953559221)) (node (lf 15101321431) (lf 1098963530759962638) (lf 15101321431) (lf 15101321431))) (node (node (lf 112711552966797) (lf 3244369) (lf 1044949469739221024) (lf 112711552966797)) (node (lf 59926403915789) (lf 83572548026392) (lf 59926403915789) (lf 59926403915789)) (node (lf 1035945575462789314) (lf 112161729380396) (lf 1035945575462789314) (lf 1035945575462789314)) (node (lf 7449927719) (lf 1062939682415673380) (lf 7449927719) (lf 7449927719))) (node (node (lf 86321931657349) (lf 1335440) (lf 1098975073886830640) (lf 86321931657349)) (node (lf 1466419) (lf 1135019265948090444) (lf 1466419) (lf 1466419)) (node (lf 52232238784583) (lf 864791189248278582) (lf 52232238784583) (lf 52232238784583)) (node (lf 16577880275) (lf 140753461534830) (lf 16577880275) (lf 16577880275))) (node (node (lf 12349284502) (lf 10939383838) (lf 1153056760912593012) (lf 12349284502)) (node (lf 135802102669463) (lf 1134990677303214104) (lf 135802102669463) (lf 135802102669463)) (node (lf 1108007568553951382) (lf 16912449614) (lf 1108007568553951382) (lf 1108007568553951382)) (node (lf 17248936159) (lf 1044943972181000200) (lf 17248936159) (lf 17248936159)))) (node (node (node (lf 2617434119) (lf 3178801) (lf 6493992586751244533782) (lf 2617434119)) (node (lf 10847144912192639614982) (lf 954873085252239432) (lf 10847144912192639614982) (lf 10847144912192639614982)) (node (lf 4228309023) (lf 12885426206) (lf 4228309023) (lf 4228309023)) (node (lf 1153045214564942032) (lf 1107970730417373204) (lf 1153045214564942032) (lf 1153045214564942032))) (node (node (lf 783705509597364358) (lf 3539297) (lf 6494001601647080685604) (lf 783705509597364358)) (node (lf 8707709974640019669132) (lf 105562780467230) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 5436416069) (lf 7822284274044454305838) (lf 5436416069) (lf 5436416069)) (node (lf 15638257865) (lf 828759098861748272) (lf 15638257865) (lf 15638257865))) (node (node (lf 1237015) (lf 878307490654584856) (lf 936849882932084792) (lf 1237015)) (node (lf 64324987412517) (lf 7822122132363240767512) (lf 64324987412517) (lf 64324987412517)) (node (lf 1513262256791060552) (lf 900825483825446976) (lf 1513262256791060552) (lf 1513262256791060552)) (node (lf 139104664461493) (lf 82467935666184) (lf 139104664461493) (lf 139104664461493))) (node (node (lf 85837127663781805736280076) (lf 810742501865848876) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (node (lf 3825655861) (lf 10469228572) (lf 3825655861) (lf 3825655861)) (node (lf 696345) (lf 85221680726024) (lf 696345) (lf 696345)) (node (lf 3219847) (lf 140753326931976) (lf 3219847) (lf 3219847)))) (node (node (node (lf 1138699) (lf 3391803) (lf 140748494503968) (lf 1138699)) (node (lf 15637880999) (lf 639043) (lf 15637880999) (lf 15637880999)) (node (lf 11806208974138999439392) (lf 1135023662652096542) (lf 11806208974138999439392) (lf 11806208974138999439392)) (node (lf 1990887) (lf 90170355646496) (lf 1990887) (lf 1990887))) (node (node (lf 1543675923) (lf 3342703) (lf 936838887815807012) (lf 1543675923)) (node (lf 131403519221927) (lf 819750799357165614) (lf 131403519221927) (lf 131403519221927)) (node (lf 5302231115) (lf 138550143057966) (lf 5302231115) (lf 5302231115)) (node (lf 59930564993069) (lf 140749837656120) (lf 59930564993069) (lf 59930564993069))) (node (node (lf 118209782161559) (lf 774708756574732316) (lf 1062963868517138500) (lf 118209782161559)) (node (lf 103916265447589) (lf 7822194189957278826520) (lf 103916265447589) (lf 103916265447589)) (node (lf 16309215443) (lf 8265096213702441074752) (lf 16309215443) (lf 16309215443)) (node (lf 16577650871) (lf 891802890870751240) (lf 16577650871) (lf 16577650871))) (node (node (lf 86441664369572614550798358) (lf 864786796906020910) (lf 86441664369572614550798358) (lf 86441664369572614550798358)) (node (lf 106115288703129) (lf 7896071240443822080028) (lf 106115288703129) (lf 106115288703129)) (node (lf 1826971) (lf 17181138952) (lf 1826971) (lf 1826971)) (node (lf 3457291) (lf 936826793187606542) (lf 3457291) (lf 3457291)))))) (node (node (node (node (node (lf 548869) (lf 3244301) (lf 738668408778031118) (lf 548869)) (node (lf 53328528793629) (lf 1008901980485435427) (lf 53328528793629) (lf 53328528793629)) (node (lf 516147) (lf 7822320292945868685340) (lf 516147) (lf 516147)) (node (lf 1810525) (lf 76974068596748) (lf 1810525) (lf 1810525))) (node (node (lf 11476770955) (lf 3350935) (lf 1107976775717404704) (lf 11476770955)) (node (lf 101166882275492) (lf 1008922875703066708) (lf 101166882275492) (lf 101166882275492)) (node (lf 9445602264933595545776) (lf 16912449566) (lf 9445602264933595545776) (lf 9445602264933595545776)) (node (lf 1925283) (lf 101163324604448) (lf 1925283) (lf 1925283))) (node (node (lf 82814444134824463330082835) (lf 3277175) (lf 9002902910864219226148) (lf 82814444134824463330082835)) (node (lf 105015105872015) (lf 819754097892048948) (lf 105015105872015) (lf 105015105872015)) (node (lf 1053954476615417994) (lf 7379562419573154644020) (lf 1053954476615417994) (lf 1053954476615417994)) (node (lf 130307900154029) (lf 130852286480452) (lf 130307900154029) (lf 130307900154029))) (node (node (lf 963870386017198226) (lf 819744752848519196) (lf 1062977062656868420) (lf 963870386017198226)) (node (lf 134702591025301) (lf 7084360455804573614104) (lf 134702591025301) (lf 134702591025301)) (node (lf 46734814781461) (lf 123158187999296) (lf 46734814781461) (lf 46734814781461)) (node (lf 974953) (lf 792724797103849480) (lf 974953) (lf 974953)))) (node (node (node (lf 1204363) (lf 3408159) (lf 792714901499150356) (lf 1204363)) (node (lf 417827) (lf 12080930868) (lf 417827) (lf 417827)) (node (lf 1548349) (lf 963864884028997662) (lf 1548349) (lf 1548349)) (node (lf 16980353237) (lf 85221680873486) (lf 16980353237) (lf 16980353237))) (node (node (lf 112710479093899) (lf 3293511) (lf 127550328700960) (lf 112710479093899)) (node (lf 26941055131685) (lf 1135030262339436640) (lf 26941055131685) (lf 26941055131685)) (node (lf 97926090784102505085681668) (lf 864785691690139692) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 16443580645) (lf 135248185573408) (lf 16443580645) (lf 16443580645))) (node (node (lf 46732801155093) (lf 9664225310) (lf 7674737338654227218470) (lf 46732801155093)) (node (lf 11879702701) (lf 105562780581952) (lf 11879702701) (lf 11879702701)) (node (lf 100344827939107644646129676) (lf 9298077846437966217268) (lf 100344827939107644646129676) (lf 100344827939107644646129676)) (node (lf 1648378493358686254) (lf 1099005862830047336) (lf 1648378493358686254) (lf 1648378493358686254))) (node (node (lf 1677893641) (lf 94568939094046) (lf 9003074071839315427408) (lf 1677893641)) (node (lf 30239992635415) (lf 9298023787849274884120) (lf 30239992635415) (lf 30239992635415)) (node (lf 5839052823) (lf 13690847308) (lf 5839052823) (lf 5839052823)) (node (lf 141304224719037) (lf 1062950674377408520) (lf 141304224719037) (lf 141304224719037)))) (node (node (node (lf 11074117765) (lf 3326247) (lf 1153055654958497812) (lf 11074117765)) (node (lf 15369412773) (lf 963875884313002048) (lf 15369412773) (lf 15369412773)) (node (lf 12685058205) (lf 12080021534) (lf 12685058205) (lf 12685058205)) (node (lf 6510338081) (lf 738675560972320788) (lf 6510338081) (lf 6510338081))) (node (node (lf 7527046286980775231620) (lf 3359067) (lf 140751447654432) (lf 7527046286980775231620)) (node (lf 130303739125925) (lf 85771570888732) (lf 130303739125925) (lf 130303739125925)) (node (lf 1646665) (lf 7896161321232462676012) (lf 1646665) (lf 1646665)) (node (lf 16577798375) (lf 792724804284579878) (lf 16577798375) (lf 16577798375))) (node (node (lf 117110136316053) (lf 878287699444989976) (lf 9002902917461288992816) (lf 117110136316053)) (node (lf 12282405043) (lf 1135023663994601556) (lf 12282405043) (lf 12282405043)) (node (lf 61029271330887) (lf 109963377180726) (lf 61029271330887) (lf 61029271330887)) (node (lf 8389566579) (lf 792711602964119560) (lf 8389566579) (lf 8389566579))) (node (node (lf 221203) (lf 117653516083230) (lf 221203) (lf 221203)) (node (lf 135802505322663) (lf 117657945423896) (lf 135802505322663) (lf 135802505322663)) (node (lf 712789) (lf 138552693194836) (lf 712789) (lf 712789)) (node (lf 140753998954686) (lf 1044949469739221000) (lf 140753998954686) (lf 140753998954686)))) (node (node (node (lf 13355835527) (lf 3375413) (lf 936831191234412566) (lf 13355835527)) (node (lf 15503646887) (lf 954875284275494988) (lf 15503646887) (lf 15503646887)) (node (lf 12819292335) (lf 963882476215304222) (lf 12819292335) (lf 12819292335)) (node (lf 827459) (lf 792718756635082774) (lf 827459) (lf 827459))) (node (node (lf 95667109314694) (lf 3178857) (lf 7305703376888051138596) (lf 95667109314694)) (node (lf 34637904994343) (lf 117657408552990) (lf 34637904994343) (lf 34637904994343)) (node (lf 57729259970569) (lf 9298059828740921819182) (lf 57729259970569) (lf 57729259970569)) (node (lf 7315742763) (lf 1062946279485440048) (lf 7315742763) (lf 7315742763))) (node (node (lf 47832446984211) (lf 963853888912908312) (lf 9076734934150581715000) (lf 47832446984211)) (node (lf 64324987297813) (lf 810731499300306968) (lf 64324987297813) (lf 64324987297813)) (node (lf 123159329734856) (lf 9298059838636526469184) (lf 123159329734856) (lf 123159329734856)) (node (lf 1135041812513849524) (lf 101158828113928) (lf 1135041812513849524) (lf 1135041812513849524))) (node (node (lf 990878240020267148) (lf 94563235029036) (lf 990878240020267148) (lf 990878240020267148)) (node (lf 4362543157) (lf 9297933718055750565916) (lf 4362543157) (lf 4362543157)) (node (lf 778333) (lf 91269867290632) (lf 778333) (lf 778333)) (node (lf 3350935) (lf 7674584201973245181964) (lf 3350935) (lf 3350935))))) (node (node (node (node (lf 286739) (lf 3424531) (lf 7674674275065304383502) (lf 286739)) (node (lf 35736342732825) (lf 11677491246) (lf 35736342732825) (lf 35736342732825)) (node (lf 94905178124558540946620442) (lf 10469621788) (lf 94905178124558540946620442) (lf 94905178124558540946620442)) (node (lf 6510321693) (lf 828747552983023628) (lf 6510321693) (lf 6510321693))) (node (node (lf 7453250302387237781643) (lf 3506497) (lf 1062946276330831904) (lf 7453250302387237781643)) (node (lf 127555698294948) (lf 14228676692) (lf 127555698294948) (lf 127555698294948)) (node (lf 1153027620096901296) (lf 7084360466799689891884) (lf 1153027620096901296) (lf 1153027620096901296)) (node (lf 1876069) (lf 108862053597216) (lf 1876069) (lf 1876069))) (node (node (lf 12013723795) (lf 3375485) (lf 9002947946860493013028) (lf 12013723795)) (node (lf 7010555477762724118670) (lf 98965710815284) (lf 7010555477762724118670) (lf 7010555477762724118670)) (node (lf 42336231399437) (lf 7896071253637961613364) (lf 42336231399437) (lf 42336231399437)) (node (lf 139104127393965) (lf 936857584546742342) (lf 139104127393965) (lf 139104127393965))) (node (node (lf 1253401) (lf 878307490923020316) (lf 1108015258624950340) (lf 1253401)) (node (lf 134702322458773) (lf 9297969744653746339864) (lf 134702322458773) (lf 134702322458773)) (node (lf 7852433429) (lf 954873077803106376) (lf 7852433429) (lf 7852433429)) (node (lf 958521) (lf 1098969576328445960) (lf 958521) (lf 958521)))) (node (node (node (lf 1089541) (lf 3522847) (lf 1062930883167911956) (lf 1089541)) (node (lf 1466531) (lf 864791194952532022) (lf 1466531) (lf 1466531)) (node (lf 8389140541) (lf 954858784151683102) (lf 8389140541) (lf 8389140541)) (node (lf 16980353181) (lf 828747553117241358) (lf 16980353181) (lf 16980353181))) (node (node (lf 112709673787525) (lf 3457357) (lf 135247849619488) (lf 112709673787525)) (node (lf 59926403964965) (lf 702645114417414168) (lf 59926403964965) (lf 59926403964965)) (node (lf 1630279) (lf 7527172396562072010796) (lf 1630279) (lf 1630279)) (node (lf 16443547813) (lf 828752501791981604) (lf 16443547813) (lf 16443547813))) (node (node (lf 83418980840614172431630340) (lf 105562780491840) (lf 9003074048749571244070) (lf 83418980840614172431630340)) (node (lf 11879702673) (lf 954873081829687368) (lf 11879702673) (lf 11879702673)) (node (lf 130306155323533) (lf 116560312827956) (lf 130306155323533) (lf 130306155323533)) (node (lf 1990771) (lf 1099008061853302892) (lf 1990771) (lf 1990771))) (node (node (lf 3825475609) (lf 98966985670686) (lf 1153055660595642472) (lf 3825475609)) (node (lf 93696104730989123407855638) (lf 9298059816646293913624) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 135804116164807) (lf 9298122895628379537484) (lf 135804116164807) (lf 135804116164807)) (node (lf 1153060609204256988) (lf 127550328700936) (lf 1153060609204256988) (lf 1153060609204256988)))) (node (node (node (lf 1006706695) (lf 3391789) (lf 82467935748118) (lf 1006706695)) (node (lf 8412526040113556504708) (lf 12886237248) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 16980091037) (lf 1008906378532012062) (lf 16980091037) (lf 16980091037)) (node (lf 6510223393) (lf 85222083821588) (lf 6510223393) (lf 6510223393))) (node (node (lf 43432789794827) (lf 3490139) (lf 1108015258624950304) (lf 43432789794827)) (node (lf 103915460010125) (lf 85771571281948) (lf 103915460010125) (lf 103915460010125)) (node (lf 40136939708425) (lf 123156845821996) (lf 40136939708425) (lf 40136939708425)) (node (lf 16040911047) (lf 936839992360697894) (lf 16040911047) (lf 16040911047))) (node (node (lf 117110136283269) (lf 774708756306296856) (lf 8781713125362212110384) (lf 117110136283269)) (node (lf 16308953267) (lf 16912613500) (lf 16308953267) (lf 16308953267)) (node (lf 1712209) (lf 8265096208204882935862) (lf 1712209) (lf 1712209)) (node (lf 8389566517) (lf 1062927584632881160) (lf 8389566517) (lf 8389566517))) (node (node (lf 1269899) (lf 1335326) (lf 1269899) (lf 1269899)) (node (lf 9076653869361651925142) (lf 783712100156686364) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 712777) (lf 10402881544) (lf 712777) (lf 712777)) (node (lf 17249050817) (lf 1107999865461932040) (lf 17249050817) (lf 17249050817)))) (node (node (node (lf 891803995751956615) (lf 3506485) (lf 747687700647411744) (lf 891803995751956615)) (node (lf 127005875298439) (lf 13690830915) (lf 127005875298439) (lf 127005875298439)) (node (lf 35738221944865) (lf 116553870327838) (lf 35738221944865) (lf 35738221944865)) (node (lf 106994141370981130044981282) (lf 936833944711200790) (lf 106994141370981130044981282) (lf 106994141370981130044981282))) (node (node (lf 114910844559501) (lf 3178861) (lf 8781442902787499622436) (lf 114910844559501)) (node (lf 25841409253391) (lf 810742500590780460) (lf 25841409253391) (lf 25841409253391)) (node (lf 7047028745) (lf 1008901980485697582) (lf 7047028745) (lf 7047028745)) (node (lf 15906726059) (lf 140749300785200) (lf 15906726059) (lf 15906726059))) (node (node (lf 84023517438318590189256710) (lf 10201096216) (lf 936857579513495620) (lf 84023517438318590189256710)) (node (lf 93091568025198314593222676) (lf 954846689523646488) (lf 93091568025198314593222676) (lf 93091568025198314593222676)) (node (lf 1728595) (lf 8265060184905422045248) (lf 1728595) (lf 1728595)) (node (lf 2023543) (lf 127550328406024) (lf 2023543) (lf 2023543))) (node (node (lf 18144022421519) (lf 963864884029186092) (lf 18144022421519) (lf 18144022421519)) (node (lf 106115288719541) (lf 98966515908636) (lf 106115288719541) (lf 106115288719541)) (node (lf 104576584825608356753915930) (lf 108862053597192) (lf 104576584825608356753915930) (lf 104576584825608356753915930)) (node (lf 3178761) (lf 9003074034455920082956) (lf 3178761) (lf 3178761))))) (node (node (node (node (lf 1138821) (lf 3162391) (lf 140747018371086) (lf 1138821)) (node (lf 10625612834976808796184) (lf 819754092724666420) (lf 10625612834976808796184) (lf 10625612834976808796184)) (node (lf 1548443) (lf 8265105201110486532124) (lf 1548443) (lf 1548443)) (node (lf 8389369933) (lf 1044920335097200652) (lf 8389369933) (lf 8389369933))) (node (node (lf 42334217674763) (lf 3195205) (lf 140749299908640) (lf 42334217674763)) (node (lf 11745468587) (lf 14362632278) (lf 11745468587) (lf 11745468587)) (node (lf 680003) (lf 7822230229749414133804) (lf 680003) (lf 680003)) (node (lf 7047258149) (lf 114357464334368) (lf 7047258149) (lf 7047258149))) (node (node (lf 1220629) (lf 3473789) (lf 9076861023945032040484) (lf 1220629)) (node (lf 8781505959783715618958) (lf 1135006071808557108) (lf 8781505959783715618958) (lf 8781505959783715618958)) (node (lf 44535388872717) (lf 7527172400960118521908) (lf 44535388872717) (lf 44535388872717)) (node (lf 1135037413930401964) (lf 1098987171132375110) (lf 1135037413930401964) (lf 1135037413930401964))) (node (node (lf 18143619768329) (lf 963877533110681628) (lf 8707800060372300988486) (lf 18143619768329)) (node (lf 9002839869819446395028) (lf 9297978751853001097240) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 134155184283858) (lf 7896161336625625464904) (lf 134155184283858) (lf 134155184283858)) (node (lf 1007723) (lf 1062946276330831880) (lf 1007723) (lf 1007723)))) (node (node (node (lf 4630585349) (lf 3227941) (lf 6493992585651732906004) (lf 4630585349)) (node (lf 10773348927599370608674) (lf 12214255651) (lf 10773348927599370608674) (lf 10773348927599370608674)) (node (lf 4094009373) (lf 1135002771930857502) (lf 4094009373) (lf 4094009373)) (node (lf 6376054863) (lf 1044920335231418382) (lf 6376054863) (lf 6376054863))) (node (node (lf 95118293049477) (lf 3539279) (lf 1062958370958917664) (lf 95118293049477)) (node (lf 59926672416805) (lf 864774701003046936) (lf 59926672416805) (lf 59926672416805)) (node (lf 127008023060679) (lf 918828887218683948) (lf 127008023060679) (lf 127008023060679)) (node (lf 7047274567) (lf 936838892849070116) (lf 7047274567) (lf 7047274567))) (node (node (lf 99516339626131) (lf 117657408553027) (lf 936845484885573680) (lf 99516339626131)) (node (lf 106114751766673) (lf 112159850348620) (lf 106114751766673) (lf 106114751766673)) (node (lf 8707854109071898132620) (lf 9298167918430513791028) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 16577896691) (lf 140753327317100) (lf 16577896691) (lf 16577896691))) (node (node (lf 10268885140) (lf 107215269134366) (lf 9076897092324469669996) (lf 10268885140)) (node (lf 135802505339063) (lf 954846689524039704) (lf 135802505339063) (lf 135802505339063)) (node (lf 135804116066455) (lf 1008923970718318670) (lf 135804116066455) (lf 135804116066455)) (node (lf 1139544861982818492) (lf 135247849619464) (lf 1139544861982818492) (lf 1139544861982818492)))) (node (node (node (lf 1543626759) (lf 3359023) (lf 1071939182068498454) (lf 1543626759)) (node (lf 10846928735012479320070) (lf 1135014321366990912) (lf 10846928735012479320070) (lf 10846928735012479320070)) (node (lf 4362592303) (lf 105558351282206) (lf 4362592303) (lf 4362592303)) (node (lf 1153045214564942032) (lf 1062934734143586324) (lf 1153045214564942032) (lf 1153045214564942032))) (node (node (lf 9961593105863866925062) (lf 3408225) (lf 1108019656671526944) (lf 9961593105863866925062)) (node (lf 8707709976289488486564) (lf 95667175669790) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 7047028807) (lf 819750794927980590) (lf 7047028807) (lf 7047028807)) (node (lf 15503777959) (lf 1098969578946330662) (lf 15503777959) (lf 15503777959))) (node (node (lf 7822230218758660702340) (lf 819738699561877528) (lf 9076897059339120836656) (lf 7822230218758660702340)) (node (lf 31339638579237) (lf 7084252369413516525592) (lf 31339638579237) (lf 31339638579237)) (node (lf 53331750395977) (lf 117659958689846) (lf 53331750395977) (lf 53331750395977)) (node (lf 139104664576213) (lf 828743699054886920) (lf 139104664576213) (lf 139104664576213))) (node (node (lf 85835946946058649289785356) (lf 138551552344094) (lf 85835946946058649289785356) (lf 85835946946058649289785356)) (node (lf 1515577) (lf 954848888546902044) (lf 1515577) (lf 1515577)) (node (lf 6510256153) (lf 129752774959212) (lf 6510256153) (lf 6510256153)) (node (lf 3162371) (lf 1071986461069115400) (lf 3162371) (lf 3162371)))) (node (node (node (lf 9740205143286557491204) (lf 3506487) (lf 1062939679260966944) (lf 9740205143286557491204)) (node (lf 15637733541) (lf 116553870327875) (lf 15637733541) (lf 15637733541)) (node (lf 11806208975238779568160) (lf 963886874261880862) (lf 11806208975238779568160) (lf 11806208975238779568160)) (node (lf 1876163) (lf 1098963531296833558) (lf 1876163) (lf 1876163))) (node (node (lf 114361021636750) (lf 3162479) (lf 7674674287159932289060) (lf 114361021636750)) (node (lf 91277957943850287122169894) (lf 954857688666898476) (lf 91277957943850287122169894) (lf 91277957943850287122169894)) (node (lf 15570903238) (lf 8265105211006091182126) (lf 15570903238) (lf 15570903238)) (node (lf 1071986469458493610) (lf 1044936279022436408) (lf 1071986469458493610) (lf 1071986469458493610))) (node (node (lf 118207768879251) (lf 1135014318682636312) (lf 1098987168514752580) (lf 118207768879251)) (node (lf 99517816152213) (lf 1134990677302820888) (lf 99517816152213) (lf 99517816152213)) (node (lf 14430150867) (lf 12885540928) (lf 14430150867) (lf 14430150867)) (node (lf 16577880247) (lf 17180131336) (lf 16577880247) (lf 16577880247))) (node (node (lf 52228882882575) (lf 13087637548) (lf 52228882882575) (lf 52228882882575)) (node (lf 106115288719513) (lf 7379562406379015110684) (lf 106115288719513) (lf 106115288719513)) (node (lf 1810587) (lf 130852286480392) (lf 1810587) (lf 1810587)) (node (lf 3293449) (lf 747675606019473422) (lf 3293449) (lf 3293449))))) (node (node (node (node (lf 1138823) (lf 3473693) (lf 9076861011850404134926) (lf 1138823)) (node (lf 1335331) (lf 918841538447507508) (lf 1335331) (lf 1335331)) (node (lf 1466539) (lf 783720896249823262) (lf 1466539) (lf 1466539)) (node (lf 15101305037) (lf 1107970729880502284) (lf 15101305037) (lf 15101305037))) (node (node (lf 86321394720907) (lf 3162439) (lf 1107986671322202144) (lf 86321394720907)) (node (lf 15772016811) (lf 15033172003) (lf 15772016811) (lf 15772016811)) (node (lf 46734412161093) (lf 7527091331768779194412) (lf 46734412161093) (lf 46734412161093)) (node (lf 7852564549) (lf 130852286480416) (lf 7852564549) (lf 7852564549))) (node (node (lf 46732801122323) (lf 98966985793588) (lf 7674674288259443916838) (lf 46732801122323)) (node (lf 1369129474381430828) (lf 1008906381753581622) (lf 1369129474381430828) (lf 1369129474381430828)) (node (lf 100344827939109294114947140) (lf 9298059832039456702516) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (node (lf 1648378493627318350) (lf 1062963871671484496) (lf 1648378493627318350) (lf 1648378493627318350))) (node (node (lf 3825410071) (lf 10469531676) (lf 8707908146763358076998) (lf 3825410071)) (node (lf 31339772796967) (lf 7822284261949826400280) (lf 31339772796967) (lf 31339772796967)) (node (lf 1098999269653364884) (lf 117661166649416) (lf 1098999269653364884) (lf 1098999269653364884)) (node (lf 14020088513050138345532) (lf 140749299908616) (lf 14020088513050138345532) (lf 14020088513050138345532)))) (node (node (node (lf 2483200005) (lf 3211559) (lf 9002839851673342902292) (lf 2483200005)) (node (lf 12148121765) (lf 1135014320695902262) (lf 12148121765) (lf 12148121765)) (node (lf 12953559213) (lf 918833285130780702) (lf 12953559213) (lf 12953559213)) (node (lf 1843423) (lf 1107970730014720014) (lf 1843423) (lf 1843423))) (node (node (lf 6346382602072256233604) (lf 3277139) (lf 1062963868517138464) (lf 6346382602072256233604)) (node (lf 90673421238059478307651620) (lf 954846693550620696) (lf 90673421238059478307651620) (lf 90673421238059478307651620)) (node (lf 963880284776317062) (lf 9298077842039919706156) (lf 963880284776317062) (lf 963880284776317062)) (node (lf 7986798663) (lf 1071946881670430756) (lf 7986798663) (lf 7986798663))) (node (node (lf 99516339658901) (lf 1179715) (lf 1107982273275789360) (lf 99516339658901)) (node (lf 3691421747) (lf 116557896908878) (lf 3691421747) (lf 3691421747)) (node (lf 61028331806791) (lf 8265006136212335362102) (lf 61028331806791) (lf 61028331806791)) (node (lf 16577880243) (lf 1108019659154571380) (lf 16577880243) (lf 16577880243))) (node (node (lf 12349284500) (lf 13086867486) (lf 12349284500) (lf 12349284500)) (node (lf 100617327796375) (lf 7896161310237346398232) (lf 100617327796375) (lf 100617327796375)) (node (lf 1108003719927611542) (lf 8265105231896812109908) (lf 1108003719927611542) (lf 1108003719927611542)) (node (lf 17248936127) (lf 1062958370958917640) (lf 17248936127) (lf 17248936127)))) (node (node (node (lf 4764917767) (lf 3211569) (lf 738672806824542230) (lf 4764917767)) (node (lf 12282355879) (lf 13422362691) (lf 12282355879) (lf 12282355879)) (node (lf 4228243487) (lf 1135012667535654942) (lf 4228243487) (lf 4228243487)) (node (lf 140752589668560) (lf 85222217744406) (lf 140752589668560) (lf 140752589668560))) (node (node (lf 79174434898054) (lf 3162467) (lf 7674593222366639472676) (lf 79174434898054)) (node (lf 8707709976289488437388) (lf 109960827043870) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 57729796874309) (lf 105564793733166) (lf 57729796874309) (lf 57729796874309)) (node (lf 15638241481) (lf 96767425675312) (lf 15638241481) (lf 15638241481))) (node (node (lf 30238650343447) (lf 900803493190197272) (lf 1062950674377506872) (lf 30238650343447)) (node (lf 33538930286629) (lf 7895909108658213191704) (lf 33538930286629) (lf 33538930286629)) (node (lf 123709085556937) (lf 7822320312737077985344) (lf 123709085556937) (lf 123709085556937)) (node (lf 139104664330421) (lf 1062931982679457800) (lf 139104664330421) (lf 139104664330421))) (node (node (lf 85837127663780156267462668) (lf 819749701120606252) (lf 85837127663780156267462668) (lf 85837127663780156267462668)) (node (lf 35737953558553) (lf 1134992876326076444) (lf 35737953558553) (lf 35737953558553)) (node (lf 794697) (lf 85222083428360) (lf 794697) (lf 794697)) (node (lf 3227907) (lf 1098955282677235724) (lf 3227907) (lf 3227907)))) (node (node (node (lf 1006739467) (lf 3440955) (lf 792724797103849504) (lf 1006739467)) (node (lf 12416589989) (lf 1597518) (lf 12416589989) (lf 12416589989)) (node (lf 141300197744825) (lf 1008923970718318622) (lf 141300197744825) (lf 141300197744825)) (node (lf 1892547) (lf 90168208162848) (lf 1892547) (lf 1892547))) (node (node (lf 3422724115) (lf 3482023) (lf 1062939679261229092) (lf 3422724115)) (node (lf 131404458762415) (lf 900815592649981998) (lf 131404458762415) (lf 131404458762415)) (node (lf 5302214667) (lf 7084369478396991160372) (lf 5302214667) (lf 5302214667)) (node (lf 68726792233005) (lf 108862053597252) (lf 68726792233005) (lf 68726792233005))) (node (node (lf 118209782145171) (lf 783715955829489692) (lf 1071971067906097220) (lf 118209782145171)) (node (lf 103916265447573) (lf 94568200896536) (lf 103916265447573) (lf 103916265447573)) (node (lf 14430134419) (lf 116561118134336) (lf 14430134419) (lf 14430134419)) (node (lf 1112522164304265398) (lf 936838887815544840) (lf 1112522164304265398) (lf 1112522164304265398))) (node (node (lf 86441664369572614550798350) (lf 918829992434565166) (lf 86441664369572614550798350) (lf 86441664369572614550798350)) (node (lf 12416622745) (lf 8265006121918684200988) (lf 12416622745) (lf 12416622745)) (node (lf 1728715) (lf 698136016963354636) (lf 1728715) (lf 1728715)) (node (lf 3490059) (lf 1071934784021987342) (lf 3490059) (lf 3490059)))))))
set_option maxRecDepth 524288 in
private def p38412 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x17412e44bd893212f21cdc06709810e5e1cd8413072d4cc630e932f8c7a1962996c1410c52166a995d0291a2a10e46475029885e10a42158c9a831706c40d39028830f062c0108186a653436483e836720691db608481508ecf187432c47198eda19d43b347178e3219cc38b5327922e214e47f8852a64b1d3c3a98d80876f1cdc3b243b5876e0ed421253238c464c8631f8658a63f119c1e5531d8d1600b298dc10903094c6644388ec8473088401d82bd04714c5e0848156a62b02140615313810a00b2988c7370ed104e609c9308a61f08ac986c6d504e114a62318528a6170ccc330c43f08ca122a32fc6610be2197a442c40f1126221243ac90910e94c26314847a83d7072c0f55307839e072c06045798af21d0a982c08501bd4c0e116829900592b065588aaf040e2b02980c4b325ff4b7c03c52e380aa4b8a957d1cb255d4bf61d2825ca5f7118c24252f985c21cb297bc0230d194bd636184b3892612ca979c49300c212d2978c41708460b52977c22b0da21a32894c05300aa44a2976c25d25d703943f752d389aa4b4a58bd2eb162e1d3458852eb8e9e1d4c5a352e980ea20d641a92e7921a1fc2430c90510c14b9636d825b25bb0394473485d92162172969d2d325ba01d2971c49309664b8603a92df913e4b7648587eea5b7008401380dea5b30a5c18752d7852e1cb296acb2b15a60814575473d8d1a1cf430252d38926088c41e889f04ba1dc425a52d1969a4b3e569820715d54b36752878b1d094b2e22b8474a59310b423b52c7892212a2962c90b113d4b0e2fb86030a654b066b28c6304122eb295fc22104714af65fb8bd504122d6295dc8e90db51e6e3c9879aa5730c3c39652b784c21cb20c8d2b71bc206446ef52b78342065c72152b58f2610d43cd52b38d8a1b82958c2e916094abe2008150a55b124434a84df09514aae4038836a5531ce4302403f86c21a5c01f823aa54f1d7c3d952a58212054a064c4fd0c161482062c0c5002e0322951c6250a654a86320877d0f8d4a7e0e2845d02be07f294ec1c508be034c0ff527b88ae49ea94dc75b0eae1a3294cc4390dfe1e7a94bc65108f24a5646c88db111d4a4e232863f0fa21f1c36684430c421ed4375815a8bd318fc9494529852e0ca418a45238a4617a429452938fa24a4623287c88b1f070c2c781da891f18ac3da415b8f661ed439b86ab0d1905560aa801902b51236247841109191f763f887db80261f743ed528f8de2141a946c0890a56030a262c06b09894a2e1949218898b12642db86d309894a0e2db9282a51311ac3e55287918a1fd2942c6970471205623487c48fcb1f9440a5283879249c2940c6d30e6e0ef43bf527f869e109293ec347079949ee2178478a4f304240c4487991f621e293bc5770c0923de48588f6a4eb38ec302489b91a6226a939c90d106949c639b877ea4df0d54201526d89e220ee364926a8fcf1f9c41d408f839e023a462c8fb118948e604580de904b48e441244bf893212fa935c499098149a636b8310a4c712649315267848200b23f6c82f0ca21fb446e4cc18c6a18ec6605257a4ae20923f4c7e91055499613886d10daa1f2a931c6d7098149861158270a4bf043c0c1525d8212060a92dc55f0cb120863118820a4b3112c0f45257923a23520a5c14b027200b292ac135028a00b20f4c62903d1494e3128598a4a31b4c927c4990989493691d8650a497100421f83330909492624c92478dae131291bc1cb246d491611586d704e1490e44c8807920a201a920cdb10f9a36ca459c91d1165204e47d881291e72414479523f8e6e1d8a91ec90d112d002e00580010d361c0425488f3120a226245ac81b11ad1fa63f488b4909f244c427523b9222235a91cc91d121d48b60e5922ca46f18b422081ea890f0cb424352359136234c41c5233887e4842461c897121a230a05ec62d017948c64358909103948b6317922ca45f073c06f522d889e07aa915c74f086a1e72914c32d242d489e43589091229489614b8310a4471b1c3705221852e1c3412182d6a43f1fac48c521d81221be4908521b9222482a90cc43f0909482e219920aa42f1004242521587fa4722909c22d045e1092908c29705b5483e0658318a41b113438787b6a3c71e4c8f1520b8f26186c3a7879ca41311548f35207a3d611da902c88b1037244c40d4849a3d611d23ecc7d910920a52901c23f088a0b52900c5dd1b3547fe4458869922621a28fec49b093a18128fdc0bb04920b728fcc37123e147de08b87450b3547d61a391f0a3e710bc2168c0aa3e30a5c2228424a3df070c30d81daa3db1e4c1f3874f08ea1e6c8f5c91111152e261f583e7171147a6223813f08f5479e19f83aea3cb0fe40de51e38c361e728f0c147037d477e35386e0a3bb20cc072c90b1079038e071801f01c9476e2b1855f16654766444847491231fb444848df8fb2237c33751d787f205e40de485991fe216242bc91d10ad4756084802ca3a715dc2cd4911922624428e8c889239f2474412482d91b620b28e6c09105b5472e1fd91c9887a12128e3c44505ad02f60e580bd1043112c0f547eb8fd6208223ec6830ce6113c317847b03d21edc09f876883d3072c0a081e888f7072c0f4440588fa101423d51c58386183c216821303b5470e0e2863508b207f28e0c5010a6146fe37b84230c09) (ReplayFast.packedGroup 6 0x1b0c7bf937b000a4cce14290e8800b018c804804d000a4ccc9a1c22326fd4bfe7bf906126864e24830910521be1b0c7bf804d0b4e124c97f489f913e242c3f78078a6db063c8828f7f26f601349c580630366402481c803300e61fe444388a926d24db29c5d1052712437c3618f7f0926013483085a7096a227c48587ef031e01e29c4c27d26f744147bf937b21ed4db69c2936d22214e1e35292e6a70b1aec2a484b2a7071a0c39645a1874641d2001c0031efd16762ce85f30b41165603085949147035c40588a2a6fb18a40f353738ce61cb242ec5ff0bf616e241ec85d10794dbe20a830ea6b7169c25a53578082163407e84ab02e2225440bc90b102d19a63348663074609722cad3690b2a4bf611192fca6a31b94380534d870e0552988c04523a9442e33f868100593ade17080e08f5b124c1d585ad20ea16569ad88a6895316bc30242718c821f22001d10904e2000a1e3c05526d109c63348663221612a41389111078e437c02993570fee234c422825d04b60e949a690f6878f09c4888827d0f1643da1e0c73b084909c6331910b095219a413890df00a64d5c3f887f7121a234c44b884504ba096c1ce934d0b2a43dc2db92ed20c109c613d90e904e206c403c87f711a6218c3f8890d112e08ac347910b09521b2424c8eb721fa00dc34f910f0e6e1a3437586ed0dde1eb41e092450b2a0b842d785b508d60c8c3e4860508da1e943d1861d0fa90f061e083c708491eb634786670f5a1d943b184450b021c5c28484a689534c449b9910521fa015401b869f00ea12a4887510ba2161a6c87e53118d8e4dca254c7370cce198c3fc87f7110e234c4548845096a4de42d185a70952437a7f3c08501d20382465c027018d000e884800311963f9c888931121ee09f486f822300a61b049ab87f711a6211412d934d85c21b2414290e905d63ad488653178446014c97ec6c125f94c467f3878b22214b9e375871480f711ac212407980f2000403d4fe7a5ce437c02993570fe2243444b8fe721ee003e00790fca5cf09c40d892e70002014403d90610fe216dc1e4890d112e1652973d3570fe2243444b8fe78d4a1e3c889910f0f4a160487e8eb9892200dc2554eb58dd61cb2480c1b324f1232e465910891c34d443d1829724061c62465d10500aa4dec87b827d21be088c36188e104b64dcc88987b91195238602a8493108e20f4443890b11521fbc25a85d100f11e9e9a687108f4b1cdc3d1876289531dfc1e4906080074424885936f0006437c02987a521ee4d5c3f8890d112e1e9c87e8491006e12ac254934b0b1a003c2c0851d221e40e48888fe7070e0eac022906103664c5a465d10d050a0bac874400f8922003a3d3c05304461fc43fb890d11a6225c422825d0cda1b0488890fd001f00dc255934b0b1a003c887838720711e9602981b100f21fc448688970fee234c42280530f16444c888871f073a0e8c2ca85b720c11c7e111825d0d7a4df2001c00304e309f487b4003a216000c13d90e9036243f401b807b0fee234c43182708deb206c41345958d921dfc39b90fd02e6443a2c4d2e7112d14360f0815882e700dc9a5400f806e12ac9a58581221e1a9c9884003873a06c411586c909321e2c3c791132222443c1e483c1078e1a9c39b90610d1a014403c87f10ff21fbc48688871216238444b88fd102e000c336800f02e24e0c082c03721f9003e39b8eb701fa40e42c4924f0b5e16d430286f5084a0e343d3876480071b8c888910f0e6e1a9c88986c91d6e493c2d185af0b6a05cc0b8800f000603f408281032072162430286f1221a004475c866f0e6a240448488cb0a1a1c7a2c4c5950f4a1d8a286ceb91d6a18ec87e84ab0952162428685eea707171c25590fca703088c36083ab04b94dbe9b79108a6ef11c4191507584461b0c12e4271a0ea1b2c115827b21d209c41708322a0eb11c483a52ed8446066c1d192ed00f14dbe882910b26f643dc9b7827d21bd4dbe882805509261b0c9b9937726f643dc1de86c700aa4d549b78078a6ff0ba412d537b80aa124c0d8878b0f1e01e48899111221e1fe43fb86c70e6e221c46988a9108a4de486f937b079241842d384b50d764df63dc910ca6f7124c3bf87b90b46443435d84b4a6f3124c11186c304ba12d41ce85a30efd4dde83085a7033a4bfe97f84b4a6eb0b84073536f8d86088c24987f10ff21fdc486888711a623844548845096a096c2d182e126dd4dce882805522224da444f890b0fde4d5a9b8c8a726b6096a9b7c77f0d061cbc396866f0dca44329b6d10d0f72444a9b5c04525494da624986bf0b4a12d29b3c8e70db54d9635c819d00ee4d8e3fc888711da1b6a9b0d23d11414d7e1c38156a6bb1dfc36685e8a6b7234c4225359a58a239a002c06921be01ac88286c300c640240008005000e0ba412d8847110e22a425a85a30b4a061c1de9110a6af01e49aac1ad20e94d4e175825aa6a31e8c9a7c713269b1a0c3b1534b89221a7c2c584aa8b830d543b445bf8b7e17e42e0534980da498a9a3c5770b794d162c684aaa687065c83a53418756130299fc19d0b4e2ea22d6c6bf0b5a12d299ec07707a7234c3fb43d187a210641e9416f80ae07bc0b7403f844200fa260c22309814cee2329214a6732104405c90510154cde00c801503054cd6111825b26674bac03b44c18d72)) (q (ReplayFast.packedGroup 6 0x4d86174890aa6bf07bc5b452798b1a49e266bcced02da335a9accb2102da2d2a587cb0f07ce2c9a9abc663258d4d3e40587dea68b4d8425a53398b3217fc29953358bf6196297ac88311314b76281808ea5a73acc3025299883e0f52949c517258d4a1696e930ca4f34c3434a804111d248f42554ba98b9617845d4526580b24e7a915c6b904b5488635286e0a413145c95650df8072163428b84a6921324249404b6188ce0f3248ec09f0059244e95086c305d22422486c62303cd242e06b933904b52426454884704b5204e4098012920f2e8c5b9820516c1130e36b84c2920b1b24261490380c24de2470c6ab11c123fe0ca935691f71b04969458f8c1e163a472c05326691fde35c87f691c71aec93c48db8456499246cc04f273d234e02993428cd3017433447ad80c21eb22d6c4930b59168603085a091a3088494248cf8f264a62466d2930bd103262a980c883b7070c0ed41f9838a07e20ffc1c503fd1e863c987a0846f088411b423d844208f211ac221046908ee110823a83bb070c0ee41df8386077a0ebc1c303ad07660e181d8894f124425344ad892212b2464c3d9241108060e2820083fb07140fe41fb838a07ea12bc22304ad12d624984b484b7088c12d425984460962463c327244123063c9922a8f3b1e4c3ce44b1892612c23cfc7930f3d224e27190de820f224c08347ff91261ffa417c893105d208e449882290cb236c43247fd91b61ff245fc8db11b122c646d88c0910f236c45847f9910e1fe23f1c8d30fc5229e46988a6901b234c40647e191fe1f82457c8ff115d1fee48487fa90d72424435484b9226212a400c913100122b648988ac90fb247443e4083923a020a438c91d10e115d647d8574917b23ec4834295920a0a52441c905117920c64828830900b243440247d792161f5a39ac9030e6919be472866e9103238c33745ef91a217ba43fc8cd0bdd21f646385ee90cb233c2f7484b919217ba2bac8bf0ae9103e441840e902321fc207480f9102103a400c87d081d0d164328344852b212c14a41079022041a3fdc80f020d020e3fd80828fff200404147fd8ffe020a3f0c7fd0105004e3f080128fbf1f7c00947d78fae004a3f1c7e300254b963d186ab269d4a8636180610a8212ca94ec1cb26f94a3e36784bca517016c9c2507580c241d21e3c4d9078d0e6e24c839a84731a7411c528180c24bd224dc49b251d491631d929ca41b118c94548218396208208ac1cd02290a8e11682a28a0f126c28351c3841a470a0f2c1cb03c9079e0e581e683db072c0f6424f8452093a261c49909850d4e1178352a3c710ec8f151f58da64dfa889c469254144460369244a21f18ac906510d883e106c1e651058aee16e287ec6650e4543de2db928085bf04249af42d985b2105416f50e98d2a1ae436d4f7f8bde103c7bf88ce913f138c44f50df8082227a830c6cf24d540e63758710a013119c8fa4f7f91b6220a480c35502ad211e44388468fef088c17592e48e434d6436d40039efe000c27781059efe1c8486f80530e42437c3fb81051efe000c3c391110b6e418487e8695006e4d92390d0f70e4209e487448ed8d221b6a44fc4910d2a4d123fbc1050b463dfc001889f22090ef69028472820b43dc7bf80030f0e1e34888910f22264e4c86f86b900a6041483083bd24e21ee4369910d220a49e48048063120240e499f87f9110e23b436d869521f90416001878722221e34887939321be014c0ce87f7020a01da3fbc0032726437c35c87f90fee221c46988a9108a13041ce92710da644149adc49326b54e4e36a83bb24e149260369248a6e3088c179825aa6ab1aac9c944ab892212aa12ec22304b94c3634a86daa4f3088c9c282f326e1491e3668eb491fb01a411583c926191e9635587a48e4343dc7bf92470b464d54882800306361b64144872120c216dc93c80028e43000c277819d00f2000c93c85a326aa4414036800309de1fe44439397248a0b8447e88ed0006444c3dc910d0d661c8433286daa72f4e5c0015355800613bc44fc4930d6e015425a9355113d4e5e1dd92798f0e4442923d2790932000c18d86d9051201b4923533f8066069c03b527980063dfc18d86d9220a13e487b828900aa000c35b84ef24f240e401981a700ee227c3fc9369110e44444769396a4f3000c27793a1267e418403483b924f14e8602a80030d6e124c277818f0366227c9ad9060a1ef000c3c890f6a6a7088c9a9539f8d724d0a9cec067249d4e6e34a93998d661b6a9cbc6d5077649c488786930db54e5637593938f461c4298cd3190ff1227e00184db113d4e462c480768007000c7bf538fa5d601c2254c5b509514e36364938b898e49aa001c00309ca43f29c4c6c90dc14dfe24c806b0b6e130a9bdc6250b3523c648688f09013242c40448f9920a23e29a8c2b90d3614749a85333907a0c82884c02701cd225e3918847110e23f243dc4c70dc11c7e31f865c801f1b2c3704005923a21ec2074003a212000c002871f00ce40247bf806b20c201b486f804d266606749b6807907561fc43fb9111121a234c44b88452686198c007471f80d601b47bf804d21be43dc830819b07464bb4360911121fa00dc03b87f711a6211438f9112a6db088c174807925d6095a002d10900063dfc9aa8004a5ff1bcc3964005a5fe4db4882938921be) (q (ReplayFast.packedGroup 6 0x1d43f8923d095651a4935924f0b46227c82187ef1012205c18386d11fb6013c2ee87910baa45aca3581b307f241b4867926102de07bc170800d01a951ae5618565179551a618386d110fe468c03686d909f649aaa33cbbb0aa62f2a43fc6b71fb6136c80f804f10fe1fc43f7923d258a12d48c780370d2a171c255487f9fb601d403c8035036221fc88b54658d2e502aa31c08909355186400945f911611daa2ec8610641516e35b84db006a516634b944aa89f1bcc1515449a73209ec8d65427806e01da9ccc279279d46d634186730ed10c1e8da8307235a5124a279117284e1a5c9cc5427a8923f6c47583d3284d4aee34b86b32576502aa2bc03128ab013c03a544fa8aa1fbc07291b5060e46b47ed94572262014c9a9944f22a5515e1838fe79fce46b2a2ad44928a73f6ca13d42700f151460188074a89f1e4413f916aa823504403b544d80621acca25d36300e951267ed830709de46b2a18c8eb07a601e29f8c509258d4c4602991311fcf1e4443fc27522d51c860d880788a8b1acc29f8720860f3f6c18391a309b2463c8da830723461aec7ed80551fce454c7988f35006e4b8c03a85450a8e14fc3f887ef247a49cc07292c526a612d48988277222e1a8ca05866b89564b1c30885710a4a22bc43f43078cd63f6ca1b91a9060e0004028805320da44c4a0a84eb00f21fc491e918f27f650dc8d48fdb09d608ac0338499252650c47f89043010a4c42183c66b00ce4e348da8fe722a63f6c183904300664fc403887ef01ca4d4c89887f1247a463c9fd94319fb600cca16c6a327cd0c1e335943723523f6ca1693e3060d50b62758fda860f3f9c8a991b50cd650dc8d4806709323f6c03a87f10fde1fcc91e80e510c2220c9a99131045650b47f88085008a0c1c016810920d950b68c7929327f709dc88b430782ba19ac0338085060e039a9a9c6bd26a50c1e0228fe722a646d43358f3305c20c8419182a508da4fec867847122d650c4183942ca8630784022808500ce1264909802d021604c409b842506060f5420153fb810a50dc8d480c70a124fec2ae466b9fce454c8da8fdb203e19ac8b5943101ca1c9c13e9130a86319ac8b594311fb6013c3f78075287f463c2728fdaa8633f6c01a8283222d19ae7ed866b27c700dc8c7466b9fb646d402794410fde4b149f1866b23454f8e9f1928a8e4f1af4469472586c650fa335cfdb009e3f9c8a994410fde46d4176943111ee1c943358726a86346d42a1943109e246a2a20cfdb036201c2a18cfdb1fce454c02791b50a9250c48d1906d1076066c036807122621fbc35e80e511a550c62a4944723453f9e8da8fdb285e3f9c7f88031050a09ec8b591310d7a50c42639441203e01fc179825b1082211440583d301ae01c42a4819b234641b4a23c06b107551067ed93e3234650dc27591a8a86346d413d91311fb63f9c7f88031285e50c48d49421203e03b4a2054458a12510e35192c6a88346d435e8fdb00ea1fbc072825b28770b8407154378d925062a10c6bd00625082a18d1b504f644c435e8281222e3f6c7f38ff1006250eca119437286150fe350823aa87b509c03b543b898e3f6c7f38ff1006250bc03a87f1247a463c949c6a3252550e635d9437806214fc97154358a021bdaa19c347079d50c68d1901f0d920e6aa17cfdb00a609ec898542da26250ae35e825aa8534b7c02f5427835a433a7f3c28522d650948da827b22621af47ed80530502445c142916b284e096ca0382e105e641b47f3901ea84f3f6c01a938e9fcf018c7f3542583623f6a484c2e11211508e35e805328430bcca0fc075283b4bac12d541b8fe248f49f3541989e20e6aa0bd26d21be46a2a0acfdb04fa06c48b554138062503e027940ea823065c867540fa5164b7c039540d89a61b6a401c8030139502e01d82b5257d502602083610475501e02e83a304b950162f885bca80711149085401816a14d29ffc14723a54ff60bb8114a7f7193c86753f98bf219629fbc54f231e08c48a98ff105b214d415a851716f54fd602186a327ce0d849f9c89d0fce08ea9f8c1a3219d4fbe15a93e0a7db1a8c8c753eba7ce463a9f4c0610d864d4a9f3c58d09554f9627193e0a7c7132c8c753e18d464afc91a84aaa7bf4aec46853dd88360b6a241c48323754f6e11d9116a57749cc95d53d9808608ea9ebd27304754f563c891aca7a704fc223862d08f54f461808fe6a79f1e448b54901808612ac11d858112014a1635c9284a79b1fc43f7927301ca08ec95f825b04ba10c41ad829308b6200443983ae8a77014c99f45358a6a17d429d53cb8d860184175853f12114eb602093ac9d6f1b0c03080e51d6e096a9e4c30b0da249829adc58106aa055202fc05f26b54f1e1fb8484a7730b2437793b89147016c94582ed11454f161a78578a78748f496353c1853e1a329dfc2ed16054ef633d8710a7771bcc9dcc08705454ede2f093b58b962f1a9d9c6c51d69490e34d807f007a0ae404e9243258d4ec63b393af8bf216622adc64f0ab54eb62c684a6a75711a421253a98c421eba9d3c41503d54e961c38596a74721f440c53a18d9e493a9cfc61d0b31244e02c8912a50b4a1493247218e4212ca9c2d2c527094e5e30f8530a70b239c986537f82760452904c03d24114df634f84aaa6f316a487953658d2a1fda9a7d34f01ad) (ReplayFast.packedGroup 6 0x9c01080c324da03da10bd43f1fb6407c027918f006e01d43f780e50fe249cc91e84910a76045c1e2913104463cc47998f3522d6085c58f821d073a0f441e6834d04ba41d412b935f02ba0cf41a386630d72468c17082e905de0bc425591ad093201ac8a985810e76055c28680490b063fc488b807f04760d7c3fd421d96921db45a4916b031e433c9af943f1fb6407c027918f006e01d43f988310fe248f49a591b726b612ac29d810927f60fb443c85d507c208729afc53b287e3f6c80f804f231e00dc03a87f1247a4d2c8db935b27f60fb40c78109163e085c8b587ef01ca49cc1e291311e6641d412b936d0f22468c1709153235a1264035873b0a1a49b4079450d808a14340ac921312392d260de916b078a44c483683a31fb6066c80f935f219d21e629d81d110f2056258fc3070f7e46ea10bc465042d1db629d8109287e3f6c80f804f231e00dc03a87ef258a0f148988183030e01ac2d191a30d8612d21f6d35b287e3f6c80f804f231e00dc03a87f124e62c7c29d42179fb645ac86781ab08da50fc80f804f231e00dc03a87f310621fc4939923d0a760fb43b682170212190c10e81d1269646dc9ad93fb10f2056458fc355163d21e67ed918f006e50fc80f804f00ea1fc491e92c724e614ec0248045222e3fc404d92be87db45aca1f8fdb203e013c8c7803700ea1fbc07283c522620ce48a980f705d249949e691ac842f3f6c8b590cf035611b4a1f901f009e463c01b80750fe620c443c83ed03a2110410b8485065a2acc0698abc90f31db47ed916b287e407c027918f006e01d43f8923d26b612ac5a48878a6b750fc7ed901f009e463c01b80750fde03941e291310cc61a8c34a9343222e46b414091528ff720443fd87da96933f6c8c78037287e407c02780750fe248f49a591b724e614ec2ea83dd16262c7e11d838f222d21e62ea85c7163e05f45a4476da19e45ac1e29131203e41b41e883a303de2b6a1f6d43f1fb6407c027918f006e01d43f89273247a14ec1f68049222e1a8c255935b04750fb6a1f8fdb203e013c8c7803700ea1fd443c87f124e648f429d83c522621db41aa83ed20da042495289010b02445c255838f0d3e46da1f6c19b07460fb23b6d43f1fb6407c027918f006e01d43f780e50fe248f429d83c5226205543b6858120da19a4255544182ca1f6a9f6c697006a1ae402787f10fde49cc07288d104762364915825d067e10c417782f127d7001442682c0a5f34be412d53d58cfa4e0a97fc54125c521fe01984e527cd14ee8218fdb0a7645ac0d283c5226200cc80f804f00e21fbc072887f2686454c9f68fdb0066013c0d280710fe249cc14092ff222d21fe80f8fdb009e410c019853b22d6069443f91a900e21fc491e866309d64faa43fc87f22a6410c7ed853b22d60694019901f009e01c4a20911705024f52a20c7f124e63f6c01992ff86c24bfa11ac36104694fb68d6853b279d4f361e291311fb6407c02793cd04b521fe8218fdb0a7645ac0d283c5226200cc80f804f05d221fc03891ad0fde03949a193cd84ae1b0c1d191a320da13c4a23473b86760a0415292bf222d14ee7ed904300661cec8d6887f22a60f1489884ef0a761fc4939901f009e1fbc07286b904ba0e741eb8f311e6a4fb413f91170d2e08ec9e6835502ba06dc20153ed8e7646b443f848322a521fe1e291311fb600cc80f804f24ca21141e981a700e11cee7ed81a71fb600cc80f804f00e20f148988fdb0506445c18386c50066407c02787f10fde48f4072828522a64d0c4658663236e1a9c43d8fdb00664faa1e2c87f235a0f1439d48cb8d420d9c038883504750f161e28fdb203e51248a9804f28de445c01a94410fe21fcc91e883127da41b40cd946b231e0d541b086a320864fec4658154a7db3f6c0d8887f235a3f6ca24915328de445c01a901f009e51043f892730e4a46dc353923d078a0c1c368946b06c2410c08486e1098e51c47f893ed281551c6022918f12031a8c480546f90fe09dc8d643c5a31e063c7ed901f009e00dc1e291b728db01c43f8923d09ca4d2a1e2c18f10fe46b480f8277222e51ac7ed8037203e013ca249153031e0c1c368887f235a51bc03987f124e609dc88b86a328160f147f848cb83a2433c0f78471042d0f1643f91ad28da0d547ed8037203e013c0c783070da221fc8d6946f00e61fcc41887f124e648f425592c70b0214249f39043008a09dc88b92bf054a0f144658158a8df1a9c43d53fb9fb600dc2c084e509550f16a24915310fe46b41e2906d031e407c0e890cf03de085c238873b84fa45aa1e2c18f10fe46b47ed901f2892454c18386d1009e3ccc034827d22d60f14930827705c20c241829117006a01c43f887f3247a49cc4308725236e51ac1aa8361208604248678471063e08cc15a8ff1231e139425585810a1a109439d8352878b21fc8d6818f203e0f149fd946b9fb6013c01a80710fe249cc97fd3ed04750f161df83c5060e1b44799946b084a0c1497f546b9fb621fc8d6818f203e013ca35918f006e01c43f8923d1fb600dc27284ab28db1a8c9fd546b90fe46b47ed901f2892454c027918f0b020d540ba8fdb04fa45ac0c7803700e21fc49398277222e0d84351904328163fc4286c0450a1951a635b805e90ff463c34a83070da221fc8d1806d27163f6c01b901f009e)))) (q (q (ReplayFast.packedGroup 6 0x18fc32d861d163d3f6e28386049e6b1bfc467809b1e63245c45785249d6f02c40f54b4985aa0a6c3884b1f963e2eb42ec8bc2963f178c9004abd8d561d943418710956711841f791c891ff30a404d8bdc916f097c187480f8f26185c460890f122e21f4457856f0a4214942cb86ff1966127c66447e19986369c04d8c0e8f7b080c604476d8c4607aa2e0c06b097d13fe02984d90d8601dc96f84b487531a8ca054307957a2acc0698ab08577013c03842b3834a502441a807883c701140ac81cb03c6181210bc307042e0aec070853b23460acc361913104f609f48a985c116910ace58f943f11fe22dc183821701c214ec8d187bd0576032c7ed8f311e6a1db483680fb22a61ce45a4827d2262504411084930fe21fbc93980e5258a4afc83a84b3096a0acc15383a9074e059c40787db09fe1f825a4c2171fb61ef4a1f88b7163e23fc83680fb22a61ce47f8808504620c1c1438065203d03ee183821701c214ec8d182bb04f60a1407d913122d61fbc07285a08edb2c7c47f88b7060e085c070853b23461ef415d80cb0e363cc479a806316921fc43f7927301ca4afc11d85c10862454c13d828527a244c48b58ff120ea096c1ab82ad07421db22e0c307042e038429d91a316921fbc07285c100c62c7ca1f88ff116e1ef47ed87391fe202140734b49a87e514a07dd43f116e0aec14280fb22d52c7e070830705761b1434786e091ff445c18380e105761aa495948b7a7c63f6a3fec06323a917063de8217060e0b84185913102e31b0c12d40e185761b7c26383070d8a085c7ed918f006e03848a98301050a0a048b591170d461cb434180fb0fe248f493984ab0e4a08ec2c085c1236d03ee3de8fdb284a01da070cfdb231e00dc263821701f6468c070806500c644c483686c32852131c58f40e19fb61ef4263918f006e05c488b86a30e7203847f84739a5d2502a070d18f01f6468c7ed8037098e1ef410b8307010a13cc5a480eb0fde3adc070830b226105c68c780fb23463f6c01b82bb098e1ef410b827705062d24898916b0fde1b0c07292c5280e096c12e84b520da0b841ce85a3221103ee7ed80370576131c3de83070d8a085c24c806709e22d2492791a90fe21fbc2d1923d24e6039440b934b236e1ce488b828322d6509407d906d02e23fc428b9417094e410c2c08049071e042438c922d02b105c615d8277226208a47ed80370f7a085c0238085005a042482180e727ce0b84331825a81f70aec141916b04ee44c41148fdb006e12443de82170cd20e8c47f92c702e2410c28b80fb00924c4c7f847399fb600dc263934b236e0aec36f82170d464a4c11d93e709563fc41aa90430b0202143b480450d161ce40168641021216f23dec30705761b1410b8fdb009a01440298055285e41b489891a3282a0c2c13b91110a7613c488b924f203e46a40be808527ed0aee7ed91ad0576445c98891ad0ffa468c3de9043060e1b3c10b806727164d6c7ed47bda35a4f3c3de82bb222e46b43fe91a304ea0e0c89886b91fce239c07288b69fcf46b415d911704ea44c435c87fd234646b418386cf042e019c9c5930d231d22de915825d05c20e7420183070d9e3ccc39691bb0f7e1a0c3798481084a1ffe08583528f7b46b43fe91a3060e1b3c10b80672716493c15d91171fb6063c8c780370d2a01dc3f8923d269612ac8db85810d5e0e3c3c8876922d646ec39c81b30f7a16f23fecfdb27c63f6c8d684db0d6e2d243f792c500be3f9a326d44f084911be03293c8843713fc3ff87fd116e17bc207854d0c9a11bc10d4fe7842e46b435b8fdb09b62d243f792c5096a168c83680e51fce44c483a839d24560b84884535b8906463a884c063221206327f3c2bb1fce445a3fdc697006a1fc43f7927301ca234411d922b08620a4c3fd50cf806a4ba4a3242bb9fb60aec8d1805528b646b215dc231042e0c1c03382bb1fe202149e88289203f0c2c0734b49a87a3f6a58fcfdb00a2504215dd1ad060e1b3c10b806727163f6c01a823105760c6ca32828f051220e49e483d3077201d4028906c85770c1c367821700ce4e2c7ed803522a60aec41c83d300f250948b5827922622406029807485770c1c10b9153235a1b3c033938b05764e6489842bba35a3f6c01a88d1055a0aec34b823b060e085c065871b1e623cd402987fb10f321141e980748ff71ae4029922b04ba0cfc22d876d85f22164407473ba7861fc229dc06720c1120e019933f0b12227a1e2c04701f108762c8937c842f085ca1f8fdb203e013c8c7803700ea1fbc07283c52262087488b828304fe46b446c9152843b3f6c8c78037287e407c02780750fe248f410b853b043a4d2c9ad92c70956433c0d9906d03de063c1eb9273022e0f148988f311e6a4afc11d8431090646b41429153054e4db41d383a9000a219c1b644838fe620c49f685d50136086210ec217287e3f6c80f804f231e00dc03a87ef01ca0f14898821d268609748a9839d0e7646b434a876d0906100a3b6c217287e3f6c80f804f231e00dc03a87f124e614ec1aa838327b51cee1e291311fb6407c027943f231e00dc03a87ef01ca08749a19153050a085a1f6c3550475087610b943f1fb6407c027918f006e01d43f89273247a14ec1e291310cc61b0c35c92c7234646b42848283222e4afc152828522a6502c7f880451202) (ReplayFast.packedGroup 6 0x53de27d84f30d92493aa7ac8b50ca153ce2ff85fb0b7953b6566820715b94fee8f682b506dd4b0619780f69e63113c3d9480f8c2e3cc4a5147bd8f7a4b043de8c63101e4feaa50c62f2941536e31794daa7f74fec6b24ff188560c747f854eb8d5e093aa6fc62f29bd538e1308286a97f0fe41328286862f19043e34313862e106c18953db82824a728b0c447297d203e3de8c6329c6203a7f8c29305813ea60e2863b09fa21f42c38526973313f47f8480f8f7a203c6b24b3184be0f42407cc09264653ac2b18c631b2618ec2a794e10c464f6c0c781c5166253c43e681bf0e2e050438c94ed1b4a2e648b491611f52347434d803700f21fc491e92c709fa147440754eda9c253b21e7c77d079d34061f383e11a0153c631f94ef8c46196aa76c3e71a3953ae8ed8568a9d305042cc510d84be443418854e78b0621f2a72c17b0379536623587c8a7b71ef463194d929c24f6aa71c2051ac9538631191e8a9bf04fca6d54d9a8a65362a6ec0b32459536e227847aa9b30fe45988c630f7a4f6c6b2902908b2188c1eb81c5166632cc68e8da51a8e1e4c19f94d31b1a535e2b19320a9ab02cc0f34319862a09e418c53dba7b63592a69c74f0dfe528c8f6890f122a0014435949ca98f11943e894c6a9831f4498954bd8c4252f23decc6329821ef2a68c60d1181533e22184650f9e122aa60d4c10fa2445c59954cb8eaa0db2a60cda329961004a608b32a99b04c42bf8114a997081c2208c08a453118c91454c98c461f44a6254c7887a0ff424443cf82fa0f3aa62c63f0cb5530e23287cf0911530619c9480a97f04fc0f2535b822e4d6aa52c46329493cd621b8f350eaa208c48d94a2a97b1f4c3da54bb870e1d92a5cc3b900d24972a5bc73f0ffd52c621e84888f7b318ca5887bd175952c663194b1166652d631183f70e3f1f4438f54b381a65092a58cda304162eb2a57c35b03bd489e913836aa95b1874408530988824c22a55c4150822104c12f83110f720f32a54c33f07ba0daa42ac8550fd6077aa53c6af0d5a1eda91bc0b3246d52961989214a9471bfc30b87a0a943113c3da48cf8c2e233aa46c44f03d12146215948d111611d4204840705820db44358850a91b213c434948ca93f0fe4143549d881a0a9c1b5549b88ea101c1b65499915e525e27e8524a92b0ffc0df54938c7a1972a48c6ab291f1da43418714a91b0b04206836ca91709ac98f54898fc622029e3c461278d521e48d85e8a85f1d3ca174b319662318aa42c3f50909520e11f8349072152062328484a7ef1884226863f0f9a11a43da87c70f921c149fb547f8ac6187c32c5479815a51e2a3ec297065611ac18a547b847e0e42a3cc0a1005951de19a823f050d51d64328918a8e70cfca38c755279151be23a946ba3d61e7aa29c62128a5221e443851ea87b188ca1e54538c7e513e3e6865aa893045ca1fc15d036d50f6410847b008a0294098802ca85f0cfc9e4c4352791509622e863902da1dc410083af282f21d441454158c7e41b2a08c46b061d2cc65998b311aca08149fd8c09242f112c90b53fb841a368a9fbc6cd02b54f8e3e6865ea7b7081460453d181d64c829e7c9110f39485e3118eb6966310fc5988b33066e119490b53cd8c76034c10053c986da21ac48a879ca78710040de53998876186c37c879ea70708fc9b6937d8f460b5a9b6c23f0725410e21f832920854d7e2bb85baa6bb02c4916535b8e8a0e52989c3f70cbd4c4699a8536a377051c1ca4c5380ca00b25ccc74d0e9e3462598cb3117592c7e21f8b1e9663063c104820b18a62cc48dd8b98a5bf02d416d52bd8c2623028ddd1bb1b452e665cc92bd0c46358a598c20916460ccc1058b31031e314c1048b1f16451fa63f4854ca57b314c5cc8eb716462b7c1048ab898a710fc2258b99a57a2e64107820516d92e665cc820318a5480699382bea263110c89851d58da612f21fbc3f7239310fc8ddc337163d46de09181daa35b19ec37051a9a44e0db28d1c399083e0b5a8c7c5770b2d2c7e23287d109150fde3e883f68fc3184c3a6879c8bd31d348f143f78fc210f41fb9131163e17a430e881108ca18fc3e3935d0d9a4e0a8b5c14d08f52c7e58f87e0a2a71bfc60e4b1f887a15948a983fd163d454e23284888fc3158c3f086210fa6110c3d987b50d561c543428687119944c6198904388c6122a408c63d0cb51f8682185630aca153c31f87d1226220446c98da7181e1f846948dbd0dfe454c8368db4a2a7127c79a8fe70a453cd62188611013604ac0ef4811a2621f4431f904307ee158c79a8d4b181a34946d9833f038610dc30d83dd0f261d3c8a9886f10d61fac48a87a122d6077c158881108ba31aa8b5c12b20da36a28a9c43706da048c5da911788020ce42464f35a262410c1fb854f09fa3cd421891171ab62fd430b86ff0e9e026c29288870f413cd627e8bef1a72186479a511789fa44c431f87d1208615942a78431222e369460e861901360ce42468401179a048c0ef881f115e148424f906d1b8d44c63e884650c4611040f580ef0915445e37f861708620cfc31f87d107ba1d3c3d08915122e21ac457836d0a4a147c08b809101362434604849f182641b630e865aa08715943e88cb30c7e196c30e85d919913fc62928fe7915e207a1fbc3390aca1f441fb4887910e24621fbc48d07ee)) (q (ReplayFast.packedGroup 6 0x17dc300812b0b3232e25bdc5f70c0614e420b81cb0c021edc2cf8b7b19262f8c65f8cb90eaa04ac72d4b7b8a3a3bc47848e4f06ca3262431c2b9005e105c21182db0bee3aac0298b7b0f6e3b0443186030bee14e465f874f0e9a012c649814f19712dee35388630d8a1b8475884c70d3627de96388f18b1201d2261c00b04ee130c42fc1cf203d130e26182b90f1200bc714807f10be1fc4402809d10c71474758485f805e27da261c27704fa3aba066c51d2485002e06682e1001637dc6ed82b90642217c47893511bd9002e06682e10f1200bc005951509861a7495f872fa8ba20da005c423083a033418883150f12105c16d86030bee14e402482e1005e002c3978c8b16f60ae4190885f10c623c41e9935100e2393c0c78193034a39ac7788c9f87724cda5bdce11099e2dea645cc8b00e91cbe70d8f0705721474122825f04ea324c64f83dd1df5002e397800b00f2322e3f887f3247a218419082b911e73844700869b10fd002e479827503621b947078ef10572147400548f39cb2069413a8efa8e5f01542638b7b11e61cbc78a4b7b898e1cbc70948f385720c8442f88f126a23bfc397c6d70735130ea8a8e091d7e0c8442f88f126a23ac20e9c1cd031e06940c98eaf1cc60ee40c140cd8f12105c21182db03a6545406688f31bca130c41e8eaa8987074c479872f1bca105c21182db0f120334a8a802f191649848df827d1d5e130c3f98861064a11c473e44c38e42545401786030bfa17dc30084c703620aec0388e2900aa01449698e63286e130c0be8537000614645bd51bf805e3794645828f1d760ee47318051237e01d42738eb0a37f1acc34886030bfa17dc30087f307a6218447589810db638a426384db07364b4a645c6b10dae1b2c7598ebb00aa1a4426d944a91e71cbc20b842305b61e240e980cd2a2a08e441b88f310c226049a881cf01ce38c2500d52301e11cbe20b842305b61e240e980cd2a2a17dc2fe86030c0246fc0178e091bb61a7495f883301ca1cbc70589ab80a64d4a397c6e51c121a7401792bf106e23cc380927311d220e41e988330442006c00e8417084226ac70b86cb04fa383c70889e90922280446f872f0d1a1a9c70e839306c63262500c6bb1c2650dc6ff89f783620aea4d5c6b309de1b6a4c0c2ed06410336a8a8ebf0d3a386c11c88371072201c44d80cc91eb039c93a40cd9c3600bc30185f70a723c1c28e8c8b18464b1c6fb86030bfa17dc30084cf09c2139c04e8f151e423c94066943724e9074e3c4841708460b6c30181cb0bee012429c88f51e0e386c72c851d05722f8c0e98e9e91eb17dc30185390f12105c21182db009200bc1228981057223d46f68e4f13563b2c41ec2eb0d7a014c190883d04b526ae13a82771de23c0c0d286b309de50c447648f58572072c28e869b26a2322c5f18c9311ea0bac44d92c7095a04ac7248ddf04ee139c72a4981809238446ed8e010d36260470582771c2e1acca89498185d61af4029825b107e48f443f4789882e108c16d81cd083a073c3c489ab045208c4a8c802d2a3e260415c95171c36382c18882eb1421260624c85f70c0614e421181cb083a38647968f051e2627dc1888ed305d6280404d898093ef1aec01e82771bea3c8c267805513c701d44edd319261926ae3c4841708460b6c0e6841d039e278ca94951513560c4411589f6935754540e681cf13b6549c4d58f2d1d7a0bac769822b2a3600b24d5c9db039e039c0e681cf2a4a08ac4d5802caa4f276c0e78e1b05da039c6ff5515aa4e545470c55298c0617dc29c5527856a0ae475e5525aa4a0bb41748ed4aa4b180c2fe85f70c0238ac1759274aa47073c07349e3882e108c16d86030bee3b9c4f18e0caa3b039c7164789882e108c16d86030bee1e247738e0d2a32278e29c8ead057a278c28e8edeaa33383477381cd039e08a40168edf0932147434d803d1dc25464963889d1bd21fe4a8e5519899e37a23c4d519082e108c16d8789039a073ca8f82b705723824114802d057212647098e111c16548c03086c31bb600dc2679520aa471a1433f8423083a4ae2a90c1cf01ce0b84a0f551f882e108c16d81cd039e27cc4fbc9f70059279622c847693c707340e789e313ca00b24f4c9e90a32145470849e99c2a147478049ab93d227944d580d31c6214746ff5519839a073c70c9519005a08a475e82b5082e108c16d89f2aa33105c21182db0f12386476984991e2601843618f05007a073c6fa84cf00ea1fbc072934326eb096c9ba8e388f1307340e7822b005a546470c951b1d7a09d413b8ef91e461e2479b87b91e65546e78286a3007a12647898df5099e546aa8ec05500e95466a8c9516aa37015439c5519856e27daa8bc4992a2e0ae44fb5517839a072c7088e131c121a6c13a82771c1e376c70b803709ce015435b86db11d223ac91e83d3095601dc2c0818f034a054c70049db839a073c4ed89d90059545615b8e08aa2738440248ddb1c02139c36d88eb07a601e40d282751c1d4a9e3138449254d544604d81dcaa1f097c1fc828caa1b17545a2550b8aa6182c04d81dd1fce525aa84c6ab0b2d541e30692070f3d223622a83ad08ee21d444646f18de21812a82c60f236d540e916804529b554062bb8598a9ff0e3ca7554fd853a0c52a4bc60b292d53ee3ac875d0d1953e633e86710ed1) (q (ReplayFast.packedGroup 6 0x3cfc3dc8f409dd71aac7758f3b272a3d0a775c6ab0e6e1e9479e8edb12bb1bac977494d9e323c6c3d28f16928f072c4a3894d040a25723c4c7891dca3bac7778e830f7a07340e793a526ea00b29d2c49909ed4dd63c49363845608a4144531d839a072c2fb860102a64e940a84eef89c63b7a775c7891dca00242fb86010f0e3bb43c68eeb1dde1aac39b87a30f4a1d9495dc14f0b31490e0ce8078a21719ec38a4e5b8f46108c20b92e50e32380612482d4913f07340e7868926391e2670681cf039a1e2444f802d1dbe00f424c8ee10d0a1a2441d80090d4a108c20b84cb1c020b5475687150d4614249638895113a039496287f91bd20f1c72d8eed1dba09f44818ec69cb7015465d4e0189323b8476f84cb007a1a246f48055050609dc76e8ec7197616543f78eed01ca4b144814cbb836201da65cc5330e29227e70682291d5a00ec20b842305aa1a1c3c4883b00121a9491087150a124b0c26382291d5a13c476f8ee10d46227c44a92c69917272c1028a4a913f08ac76380610d86073407292c500be12d473385a3031a0e7483a483b839a073c88547899bd21e2436280090d4a006c00e86eb0d1a3b7c272889f24da3b8441d8c0780aa13943f887ef247a4b140b993691dd61cdc776489f9dbe383477192c3113e1c54120804a8f133b7c7068de909ca1e247718517113e392c564c1a711cb27a49d6489f89ca00bc0248ead252622743fc807900ea063c0d8819d00a63b7473394b91d8d1e2676f8de909ca00bc00486a50846105c3c4804905aa3ab4351883b0fe248f49398173258e12ac11d8eeb0a1216041aa948e907701e40d68e828f13002476f8de909ca3ba401786a51c1a108c20e8e4b0096069c03c87f1247a21fc9d686630a1209dc1208ec706221c5447287890cf60bcc77094191c591e2603081cf099e5084a8e400b8f7a3a0a004c00900163b7a39dc83500e1002e0048e0d1dce1e2434d800b057a3ab40248de91c9613940d3832593d221fa005c5f70c0614e40048e0d1dce14743c4841708460b6c0058049064a392a005c5f70c0614e40048e0d1dce14743c4802f082e108c16d8ead1bd2012c39d800b029e0e1c65c87b719163baa39dcde91d5a147434d823910720a3c44d92c7098e133c41d8ee08017147434d800b031e06cc73384e500a21cea005c51d0d36072c0aa8581095a22743f38238801300240058df489871ef474d400b8012105c21182db0f123c1470c802f09863af40248e5700163c8c273889f180e2b247964c07aa460c2c72d8ed295931acc93c489f8012105c21182db0f123c140178e1909863af4024800b1e46139c72b8e39009e120a005cf050016131c267883b1e25002e78284c31d7a395c00587f10fde48f40728ac9180e3c4c44f8c23839e1b0c4699374980f395c78281cb0bee18042cc93ad0b1a145c78f84f11962026c6034ac980a6227e13b8ed289870ea441c83d3113e3c8c2618f1300aa133c03a489f875220e41e984e728ae01d495d8e3900a63cb4a91830b1da5130e1d4883911360f4c9c69457252638e4a1b8f1e832701440c980708017069c03c82bb09b213ac2778e391e263c7ca1b8f22801300246ed800b0a3a37b2005c0090016105c21182db1bb6130c8308def0572227c6f648f380fe027244fc6030bee132c29c8cae898700246ed86030bee37b428e85390012105c21182db1bb6130c15c889f01e22bca44fcc2303962f8c0e780df1bc615941038cba89870ae420b842305b6180c2fb85371be2146426143258bee18042cc858d197100260058789005e00244798e130d9e0c9470b8691113e54547049243107249ac1e984c700f238442ee93e0913f00bc0248e111c02139c44f81a713d322743fc8078864b002c00488f31c261b3c3c486030bee49b429b8325009238444f48e01249e54042c68da8864b00243c4802f082e108c16d81cb2a2a382434e9243106e20e443083d3064a0c8417095231bfe03d415d8ac9041e3812479c0090f121364017805500ea1fc491e927311e6382434e924291e701244795243aa2a4afc70451bf80aa073c073830b1c16033636195208013002c3c4802f082e108c16d8009237e015406692431c6e548c1858ed10d8654842678f02a487015434884db0d6e512a066d2431e06133c06652438d22136c35b936328ad46fe01791bf0572180c2fb853924863bfa9a8c51d09ce4b1a8dfc2b90c0617dc0e786cf24d6131c29c91bf26a2039c18592431e06396c7655351857238c4921c51d197946fe02780cd1e0646fc174922b25d6515a8dfc04f1e063b2c34887391d6209d43c88ef09cb7014c35c952096f7131c276853b1e21130e07c8af28013002c3c4802f09861a7472d800900aa1ce426784d51e01002630185f70a6e0ae4017841708460b6c00484c7237e03d429d8b7aa37f27a457940098d3a502c41b880705721ce400489e90139396e261869d281620e41e9800b0f1200bc0e7926d197e1ce4a2b805500a638cc80f8ecc997f13645bd4c8b8e9a32fa5bdc4e51dfd218e26c84eb1e1d130e00582b90f1200bc20b842305b6180c2fb86010986218c02486a9048a0a0c29c8b7b191614747788ecb1c9e069402980710fde039497e8f0b0e6e16643b44c8b8d8a324c8ef84c7191639247278e4d00a61a6c1f4873b8e7601c2645c1cb17c6) (ReplayFast.packedGroup 6 0x63c263874b1d623b0403c858902e51d2e278874b0e421fc493987251e120ea470e46e3839e073400486a50e2a1a14343802d005e1c5c04a85950f12108c20e87a3072a131c27886e32a460c4413b827d100e1d2a41bc6bb25c5201e26387211d8a38843f8927307523c323a5ce0f1de63bc475780550d461ce2371c0f10bfa002438b87a30bee196c2b5439580120d0e35291ad0e2902562ca8df71bb61e24211841d012a379c18886bd2a46377403f805926c202762a4926d1bdd02563c4859500121a946ed80950e2e1c4c37181cf039a1a1c342802d068637b404e81cf039a002435287130d0e1a14016868304ee012c6fe88e1029e1d9204ec509007a548c13b8ddd1bca01fc15a86a328164aac04e43439bda37dc211841d06861d2c6ee831505da0e523a5c509286e37bc35d827d0e951f662b0922e8e9709dc6f58df90d3e00f42488417084237941c98221056a0d8ca058c9b106620e446f889b0e9612b21cacdf9082e108413b827d1bca37ac1c982b506c632221a1cded1bf21a7c6fb8423082e10742fb84210c02379c18882eb2a46377402c834300920a0c6ef859f072a1e946f543439bce3794a0591dd26a502566f68df70846107404a827706220a0c13b8de705d637f43d18deb045237b42fb86011bf20d0c02482451bbe167c3d2c59106ca334a1a1c1cd039e284401640959bee1a946f288070f4a142438a86e3012a09f46fe8deb0f461e3c6fc40959bca1a8c15a8221092237dc6e784230382072c20e8de706220bac35e83a9183e2f844198837050e025407288df10c20f5c18f87d904b20d0c1028459085a5182403cde50d621b2c3648de71bde0bac03083a923ba096a3d2c3a90d4600f441c889b10f64b1a2cac78900121bac2ca87a50d4a4b9c284912904ee407c6ed8de51bda0ad41d4803b106e201c479885f1bb9407e00486eb0d4a4b9c89482770d8a382443d901e9c1300d40188e08a03f073c00486a525ce1bac894934d0ac2037c13b85090f12407c02a93751d62384415a80751c621fc440288f2a6eb407c02a80090d4a4b9c28480750fe21fbc91e92c5258e129c3318f438b8e3d0a9a6c00925671a9495951298d8a4d34370501f80121a9497385090dd649b43628eff1c26407c44e92c70d3e1a8c78b8eb304ee4d348ef501f8ff2407ca2b95231c651e96004859502361e2470b8df31e0600c43d28ebb07521a8c41c83d322521ce4a2b80531c6e217c7685129898e133c8308f108f4b37cc35687a526ea1ac436786d122523b4403a87ef2a42251a9bac6eb0d5a4b9c9ba9431009e217c71b54318d5a4b9c2848f0300ea1fc491e92c70d3e3c9c9ca93ad1ca94e5602494fea6eb4d349d2494781ca234c71b45958012046c211841705aa16544a38e170dd61ab43d2803104524dd49ca941989ee4e963de8e98a72b1b3424c924f0eea1a329bac1cf039a08a479492cd1e22126493352cd80aa4b841e34f1b8f723caa4a3c5950012105c21182d51e3649b430085fd0b721b140e781cd0d5a08a437581cb083a17dc21086e1050609dc120823f079a4d34016818d0e221f1c3d187cf0b2e05640dd92cd035a251a78dc5950236002420b842305aa1ab43d28277048208fc37586c50dc24d34388889f24da073420b81cb0bee18043dc87b30ed216640a8818f00f21fbc07292c51e36240c76d534d884610740e785610e5a037c18745958236002420b842305aa1ab43d28df324da165413b8de68b2b37bc1418deb0b2a3bbe7778dfa8f4b131c83087a5256637ca3d2c4c70f4a133c9598f108f4b131c9598f0282371e9408d8981898e4184277926889bf137c27384ed1e01137e6f884df1bd9046e3d284ef02361e9426387891bb637dc6f282b528ca20dc43089811bba283c934c4d71bdd046e3d2811b09c637b208dc1cf039a08a4263878909ce136c7088eff093200b408d8a0f884610740e780e724d20e6a08dc0491c9e00c478384230396107418a8e3100fe013c1768a0f17d6282c1228cd50236048c3ed87f100e1490e07380f0a03f00c4a2b80751c66014c1858ecc9e7f0b84a914f3d9dfe3ac4775c05528b525363de8de2914701fc2a488a28f4b25343d24e7b831e06c40d38ef11c9e012498e47a580121e443c687870bee18047788f091e1a1e94785494d80121e443c68787129a17dc3008deb1bf237f46fd87a58d561e9439b87a3297616624a6c0090f121e444a68f3f247a23a473d930c8dab1b5436886cd1db11b5679d86d51da939ee3c480090f22253479f923d11d24e6c3c386b70d7239ec78a8f190f723c6a4a6c0370f0e1e3434a87f107a648f447584ab2736171c79e86b70d7200dc34a84ab0b02253424c8eea9e7b0f4c475939b006e1a543f8923d0956160479e87ef258a3d0c80f894c9e7b3cec79e87a51e71407e24c83d311d64e6c3f780e50fe248f434a8eeb11b2014c12d82e12a46390672087b91c7d3d0e02a84b49cf7073c73d8ed91e76387c80f94571c7d39ee2628e7b0f72490c73a4e7ba48639ea79fc0370d2a224c255934b0b023cfc03c81ad1d093cfe03c8075031e3cfc02981cb1dae4d347244f3f80ea015403c819d031e07340e7822b04ea3d0c728804b1e7d3d0e0e594b902aa0e1c73b4f41871e056279fc49900593bbe3dc8dfc9dd700dc0b992c7095614242c08eeb1e72))))) (q (q (q (ReplayFast.packedGroup 6 0xe5470880750fe21fcc91e8883258e2f843318e1b25c6283e2a091bf1bfd20163c4811b001e165447280090c06108c20b85f700622014118883b05aa14cc77f88f3a70e50e478348058f12003c08d859511ca00243018423082e17f42fb8601100a0b549699439195d201650780310f12003c004811b0b2a239430185f70a66296413b82831d9a3bcc02980750fe21fbc3f9880501ca21844799353143d2966018805525c20154301800f0bee14cc50780310f12046c2ca88e50012296403a94390fe21fcc402886111e6287e13b8229039a073c47a86eb0d8a4e1c3968241047e0b840168a1f07ce0c7a52cc03114b123d630184230bfa10742fb8601039e0c4447a4c05834e39225f0c53f0ab1296602a827705063b2495086c32a4238ba507ca590fde03943f88789056a0a940078009023616544728a0f17c250e46028caf9d7e32269619386980b50e491e82a50062180c2fe85f70c0214cc9c38f07258e198c971854124ea548413b8ed497c30ad415286030bee3acc29993871e2a4d4c52dc2771d99283e3c4800f0236165450788e494b31e2415a800f023616544729451141f01540298ecd04ee3aca472c603039a072c2fb81cf1c2e37cc78e8f1100621354249805511ca283c15a8ebb045214cc27a8f03180a296452d8093005a012472a8be1183f1fc403a4be1a47a1f6c08e84a6941f385c6f98f1d1e22239402a84d50062180c0e681cb0bee073c5078ebb045214cc27a8f03180a32bc52d802d0092092472a8d17024604ac0398aff8b12129a507c8e500aa135401881cf287201d439c8f250fe2198c40288f31c6e5484073830b1da1239628b8f028b2b1e2408d800f141e37cc2ca8f03039e073424c822b005a00bc70b8f1d10763aec0248e550a2e138413a8ef7034a239241dc4e11075283e2ca827d271a283a564c4e509d63c02507c789159216545078e211dfa1c843f892731e1a0ea413b8ec4941f2b24301800f0bee14cc0e781cd09321654115802d005e00243008a0f1c1e384439087f1247a4d2c70e87a31cb64aec55e4a0f959216540078789141e3c0477a87210fe249cc1d482770005283e0078ac90c0617dc29981cf039a12642ca822b005a00bc0048aff1de2283c03c87f124e609dc211841705aa3ac438b87250f463c2257fc51700121e24211841704ee0b5465e8717056a1e8c757878f1d812b26301800f0bee14cc00485950846105c6f58dfd0f1e37e413b87a305aa1c5a507c1b11de124ae3de8e8a91c306c47264595801e165400486a50932180c0e685f7039e2384375892b045200b429982410e2924ae004859511c21bac00786a50c06108c20b85f705aa32e2470c8e11bce003c3c48423083a0c446fb82eb1be2376c30185f70a6637b428b8ce891c31e24007859500121a9424c86030846073420b85f7039e23847058053141e14cc1ca80750fde03949a9892b1c35284603a92eb26a5283e470800f1c2a138470848e18b2a4e344704a0180a64e3c9a948e18f12003c2ca80090d4a12643018423039a105c2fb81cf0a662384495c6eb0e2a0b54114926691c300c424c81cd039e1f64114802d0092238402980750fe21fbc91e80e526a63c8478390df1cb123863ec81cf039a1264114802d00923b3c7658e490a2e2b223ecc0310fb23b3c7658eab10770ea491a92928fb300c402980750fe21fbc93980e526a63afc1d48f068b2b003c08d87891c2e37cc78e8ed11e06014c018851709c201d43f887ef247a0394963866311a6096c79f8e36801f046c3c48595001e385c7928df300621f644708a011da2014c9a9883f108a49cc1e98075098e283c71b892b1076012478183a91d75280624c81cd039e08ac36b802d00923c0c75d83a910720f4c4958e37141e131c03c81ad1d3124ae9c5945691c3046c0078df30fb216544708a0f1c2e38dc7928f031256498c768492b809e1394a1048e19caa17dc30085990f12385c2638f030b1a238475d81a7006201e43f8923d043a3c9c0e781cd093208a401680091cb63caa470c03127dd1f6608d800f1e2237cc78184cf28311d2e36387ca812b382c76a8ecd114638aa007c4170846003c16a85950f12025413b9525083a0c5411481cd039e090401680f112551b8e1889522872b00c401b8e10812b105c211800f05aa16540e78423083a039c13b8310801f165400483950e961a94211841d012a003c18840958b2a002404a83950e961a943c487d91402548c20b841d0dc62bfc9c48cbe8fb3548c3c480f1100d1d2e3c48423083a15843ec83150e96201e5828b2b063a2be23a5c7890846107418a8417160a1b8ea92827d09090e5600486a50b2a1e2421181cd039610742fb8601039e1c5434286870cf600b437183950dc2165c13e82830622012ca9195250e960fec20081548e97002437c81cb191a337c61a8beb19e233a4582842b040a1594a858cfa872b002437181cf039a1a9438a86850d0e00b4017867b012a1654211841d072a09dc18886e1098e13c4a91874b100e1fc43f7923d258a23840b98e7a91c33c5c79c928b1c79201e03a872100aa3bca3a5c0790fe248f43a58e1102e638723a5c74b02e63c1c77f94131c611d2e78b8f39282638f21cac0090bee105c37181cf039a1a9438a86850d0e00b401780950f12072c210860100960e4c1ca859702aa) (ReplayFast.packedGroup 6 0x68419240fb8a62031a070c603039617dc29880c4819b035c70c81cd039e08a402380e11da603ec139802d1e0a126478980610d8603346fa80372a41033606b8e19039e011c0e5854f0bee180c0e682730a62031c1658ee7045200b424c8f1301c23b4c211841d1c720c3c066427384e6013407d80e101ae3864023854f0c06072c2fb81cf0a62031c1658ee705f637d474d88130f7a0a0c27a42fb84e63c4c07d80e11da6018c4898e3884e7013407d80e11da6035c70c80470a9e180c0e585f7039e019c0358df51c7239cc7828531006e031c1658ee705d24a1403a8f230fde039412b83a305063be2070cdf501c2138478240e181c20134032806d00d238e46fa8f131ce6150413a82771df23c8c0cd86b72601038606b8e19039e011c2a781cd045200b424c8e9b0f7a09dc27a40d78122035c71c80fb01c209cc76940e181c237d406b8e390a9e024417d8f2309820a0400444c180a6094403380630506204a17dcdf50062014c03a87f1247a482478240e19bea00c406b8dd703823af40708f2309da1a5c17d8ed300a6513403a90cf0ff50bee06b8e39012209ce032800905f6278a070cebd01c23c1207dc4eb1be903866fa803109c220ec9498ee7113a09ec3fc89011da5035e6fa80cb0a9e180c2fb80910a6e108c20b81cb01ae038400782db01ea01b45078f1281c3035c01884eb04e6515c75e87f1247a03ea06bc4eb28ae4bac03f804f1da619b479680d71ce600c4a2b87f10fde48f406a82e91dce03842608f2301f60a0475e40fba5263c12070c3ab01f61ee479b40d79da613aca2b87f31106035c2ad8e9a81af035c06580910a9e17f42fb80d301e63a6c32c864f15d1035e03f804f0cda3cb440480d70a823c4c03584c50d9e49ac07084c70d825074a2b4809809e203440588450fe6096ca2b86c30d82131c78991f51e6519b617986bd0a86242a06ac2231012039412d825701aa19b40b287d69c7b13b435c94589c3b0ba45804a0f8a82283a708c0672a452dee26a8b7a9bfb00540734ddba5ea4b1a4f1c1cf00ca039a26fc4df13c63c026e7cee31e424d4c7674d179e2a32e673a84ff1da932de30d843b0f3d3226771853f1dc12f868e8847695cf22e42a185411e292b3e4ac82031369296630d879e943f150c70d4a0f959e2bd404d8b36926710742fe87c89173180c2fe85f70c0238d493a853f1c65204e7698e731e263be478f86c309aa4bb2269c00f117237740328de700c637842698933050637ac1d18ddb1bd2204c6fa82b9082e108c16d8421083a0f2c6514933801e37a445c8ddd00ca204c0268df51bb60ae449980671bde379c0318de11bca08e441980e520ea0eac77749339bce37a445d8df691e71ee40ad481389a6003c45c8ddd00ce37bc0328de700c637846ed8de90bfa1074210860110260ad46f282831bd60f2c1d185bb0b4e355a409c4d3001e22e46ee80631bc201946f380671bde37a402685fd0c0222ec6fb86c50dd616ec2d38813169522ee175933326a5204e06d872c89a7003c45c8ddd00ce37bc0328de700c637846f48df310260bac6fb88bb1be2134c3d68eee9177003c45c8ddd00ca379c6f48ddb10260bac6fb82e11be6018c6f080671bde108c20b80e31bc622ec16d8df5057223cc26b87bc91e7072c2b28c2917ca081c66748bb9bde49a437587ad0e5a1b346fd48139bba01946f38df300ce37bc36180631bc2013412d8845114e49a402f412f902604ba45cc00f117237bc0358de11bd201b46f382e9083a032c211830f117523963678eb49177032c0788de303de2b5a45cc0cb001e03c46f188bb00d222e46f348bb895e17f43008de10b7607bc2d38ae69173003c6f486c31bb601fc026934326c221142a488a71bee22e49b48eee9173132c6f644ff833a169c27f480580861a8c1d49235258d1e2677f853f1e0d1b8e30185fd0bee180470982b525a5165675582e91c51046e211841d0dc503362a082e91405003e3c48423083a073c0078595100a3c3c0668f2102360c4476780e705d603d471a85491605046e00788051be216547878055072a1e2470a811b000622e42678f0091731ce43518f0082371e24007811b0b2a09dc47240cd9172002437587890236003c2ca88e50d8a1cb44028df11e1e01541ca8423083a22ec18780cd1d9d22ee00487890236003c2ca88e50846105c644827705a922e600785950f12046c4728009098e4aca402c8b9072a20143c4811b001e165447280091176154447b85171c26283c47948f79dfe015429f85411e0e38c437586c50e5a0c2c0668eca91e7296470948bb9172165445d8e1309aa1e2400788050a12002408d88e50d4a105c2fb92e30d621aec36186bf1c36382c70f86eb237e08ac3dc871101ea24cc0ad48bb9172201428487890236003c2ca88e50012145c77f84d511e6105c21182d5045207340e78a7f24cd22e64028ddb0a2e37b2402c0090f12046c007859511ca180c2fb88051bb6287c6f285331bda22e49c38229039a073c5389266917337bc264803d039e37dc29f86bb11462f846ee88bb1172039c91e88f705c243f49634a1f882e108c11882d5100a376c3c482b50012046c007859511ca322450f4caf87fe0a1a50fcdef1bee14fc9618cb690c737f43d18df8900b003c2ca88630b2a201450f8e1294b314fc70d4a1f80aa)) (q (ReplayFast.packedGroup 6 0x3b8427f8e668a27003c03280631a2d0866007804d1dca385c7688f250062284202fc5871012025400486eb001e018c0328587009a086402f8e131d9a39b401880750fde0394915934105c2020478c405f801e01342c3809500ca018c00486eb00be086435885130f723882358c0090dd617f420e803100ea1fbc07292c528d2399c73290cf2456398c17080e3010239e43e38e5f0f024bf43de8e771cd215843d183851579136e76c87b91db508667888e171da239c401886c30f5a01d479487ef0432020202fc0090dd6003c04a806300ca161c26d86b100be3c447688e710f5a0204794405f8b0e025426d800f00c6013402f884507a6229c03a80311c2651a4701405f8b0e025426d86b100121bac007806300ca3ad4040805f1d9a39b49a08f1880bf003c04a806300ca013402f46b1801e036c27c8b3289b72dec78e84db1e1d017e289803100be13647688e710f5a3ca202fc4db00ea1fbc962805f1cca39bc47d8e7880bf1ac402f45139c2e380c7058e1f09b61eb204ac5870dc6144c04a8f108dab23cc2fe841d084218043a187a30f8d02567198ee11c26002440594570fde03949328ecd001e01344268e131c663c5440594210daa0252405c4e71dfd1b5613a87911de5144e2c3800f009a202c26d86b70daa01a4289803100ea4b8c3f792c51146017c71248a3801e01a4004854928d239d4426c6eb0da24ada41dcf0b0f723c32289c6b709b637fc70194290a251b5635b84db001e01340048423083a0c3c36a80311c1a37fc70588d911c6211470d88a70dd612d404085a51c3d1b5600784db009a180c2fe85f70c0201d43f780e50daa38b4715935324ea4b3472046d589b6003c02680750fde4b14072841d08460c3c004928b0daa3ba43758081259a3bb236ac4db0012499404a86eb0e5a4b3436a48138d2a4b1a405c00f009a3b9470b8e370062136403a87ef01ca202c73880691da21b0c469480b9dca38dc70b800f09b2228c792804d006201d43f792c50b5a3c6c79446e38b0e003c0268423083a382440480750fe249cc371880b101b098418746e39e223b8437188d11d65202e007828904d201347048587101201d43f792c51016203477587fa901b3ad4004480b801e01347048587101201d43f892731dca3aec70b83a91e05202626c84ef1e211fee714928b1d7d1c9e2a492e28b871df42e1466d8d7a4d4c12d82f31c59161e20e800f00ce108c036830f00d6013400488e50b0e3ba476f8ec71c5a3b9470684e72841161e2c3866d1c7638dc71593651c6119b628987ef07a60394475864911b21c9c79246499da23b549cd8eca8b0f13bc2c1c4e51e0507c671a8e6f1c2a3b3c289803100fe0ba40f8451380f2515c289455ba49a1e7a29bc0951d8d144e70281971c05143e3688eb48a17498c6f344ed82fa06e21f6c3ed0987130c102820d1335130e4c7820714990fb60e58341936e25ec10989cc83ef392c2c68ede83eb14bc98341f399ae30b208fc1cb158103ee20b85f70e2e1c5435587b2812f07340e786850d0e00b2040c6cd0e5900266fa8f05023e3af4351804301f6131c04087f1247a12ac2c087ef258a49cc0048f1309ee05cc1e38f2f1e661a9c39b83ed0ed102060048f1300aa3c1408f8ebd008603ec263808080133c1408f8ebd008603ec26384ed0012020603b81ad1d35002627684c31cae047c75e80811e3e03ec2788f231e0a1a8c02182210922131c6eb8603039a07040e585fd0c021fc491e927309564b1c11d88d10f0e1604308858306aa10c4799815903c6005470c8009055a143c04d80970fb60d042858e390a262b1c0fa81070bde07cc74d41f583ea07dc7bf451381f6020478f81cb0aca131474d8e7303de17545ed450b81da48ba276c4c31cae12640408f1f009a014c0278ed31c72035c917804501da0022261c11f1d7a03ec78286a30086131c180c1a713d24f9a08fcf0501f6131c0408f1f023e01246fa8e5706023c4c2788f230983069c4f488928603047c00a8047001203ec257828109ed047e78280fb098e020478f83011e4613c46fa8f13006e01541418ef9050209dc0d880771dce3b4c3f7811f01ca308a180cdf51e0a1a5411480fb098e07340e581cf006e0c047898499005a013403584831ce6395c0ce80770fe248f425581730b023d0479743018db203ec17dc4af09ed0866170821881f703ec782421981ca096a0f8c0d50fdd047e02686c309fe39cc0318e3910f2234a07dc4c309ca37d2070c2e903360e8c15d92eb04ad035e0e681cf045601b401640cd89e61ef2040c0cd1d7a3c1435180430922153c2fb86030a6203ec71c822101ae38646eb81c10396073c0708df509c2013c03a82730fe21fcc152923d24e620c40639443095608ec02285130a1610c472b858706b6049c095811f0fb6020407b8e9b06364fac16081f1109a0864324887c81c3153c78280fb1c72033475e80d71c3203841528df509c2013c139c6a300864ba495f40fb84e6035c70c80fb1dce03a491780651da603ec77380d71c3203a417d830101c50bee78986c300c203ec77380d71c3203a46fa84d51e5a14fc48480e284e7035c70c854f01f63b9c07480e1039e019c19380dc81f7033406b8e190a9e180c2118417039617dc0e7831b05ae03ec0668ebd01ae38646fa8e9b008a3c1472b84e10d46) (q (ReplayFast.packedGroup 6 0x64e00481cb039e3c440c98ebb05a6011c063852f09ea4e920c9c0551e0602540228e550d46015407dc03701bb506c03a40959e0600fe35180370396073c03a82730fe20a9491e93f1018d000602f80090002126406e80950002017c00480fb03a600fc2c381d30012151424c80d710be01140238e311c9e3ac40278075034e1fc4465927306463c2201fc05f000203ec24c819301ae0114023803e8327017c000809501f6074c765819300a601d476f95250775074e0048545012207040e581cf002a01340368067018e0b4c75880751ba63b2c9f68e3081f70254000805f0012108c0e5841d039e03ec0e98015009a019c18786490a5e239406382a505a601d41398ead0b2a0eea324cee30c923b3a0e9c0fb012a000402f800903a6161e10c8ecf00a6161a10cc423083a239410c830e8b0f1ae42c346499c6a21e446c45878012108c20e88e52a420c3a0e9c0fb0d2a0254000849900be074c7638ee300a6137c02284831c95137e004852f039a072c0e7802d018e08a415284c184e63ab20e9c1932a4a074c027807507771fbc1e980e511d648ac32441d39c56074c02987f68327032c91781d301d61acc767805309bd03ee02f80010932035c023804500da1a5404a8009032613047238e53273614bc72c86eb10be388c027878704e6397415287b901f50c8e46886ab054a4b9a0e9c6030bfa17dc300927504323c8204ac00100be161c04a8015008a011c39187810f12217c01f869503264e6c9868ebf1cb21ad41598f3b1df60eec98782e11126226444e88610ff21f9c1918079047611b40c7926e8327005447488eb247a49cc1e984ab00ea01e4028818f0326390c64f88e08327202c0e9403f9d62393c34b8f070d661b6c47488eb24e60f4c01f807903263bc40c78c9f1cd51e260238045093200244048eb11c9e38c434b804f00ea1fc41e9927311d608ec36d83670d6a1acc7848f0b0f123c1a404c047008a153c24c800903962134956850901ee031415288a30fe20f4c93988eb11a24e6c9868e470d6a087440448a380ea01e40278e230342389a426c89d247a1fe4474807500f24c340278051031e1ad47128e3f07924cda405c1270475202675f8ec31d821e2637587370d564bba3c0c54f1d0613ec3de472380be025402285870e4601d403c805318091c8e02f8095008e011400d858700020f4c47587230f02014c71e478187a623ac3f8923d0932002476586491c921bac367821d261a3b5c35a86ab1db21cdc34647239d6243a475540958b0e000424c805f001207340e780d70e4614243c0878900ea1fc43f7923d01ca02549568eb11d9608a446c802d00ce38c23c4c1cd039e0134029802d04523aaa3c0c0010932035c11882888e47000424c80d700be00240e581cf018e1a4e16982888b0f000424c805f001203760178037006a00cc06b8eb11c9e1ab4169824f07060a32000c05f000203740178037006a1a4c00481cb039e151406382d31d6103762c380dd00121e0402a80750fe248f4391850910261512391c05500ea1fc4939923d001202440e581cf018e0a9416988d10e451e0600481cb039e3c3c29781f501d6031c71982a505a6013c7598075106a23422c3c0dd0b0e1fc403a807900aa014c02780511c663b34736846f1d1e0ee40d58ef28b0f02440048603039617f42fb8601039e48f49398693255a142406382a505a623442c392d28d27153c27a892a81bb00243758015008e1e043498509015e037491e88131e791e0602380150122180c2fe85f70c020a9405680dd247a49cc46892d30e47161c75840dd983e073c02a8053009e3b34719830b01b91a4e023804501221a4c3f8807500f201540298051031e3bfc7288eb31d9a39b434a82b3193e3bca349c00924e61a4c7278eb10d2e08ec38a83670d563c22349d23d0012161c728821d1e2e1aac38a45878d2a12440e080550d6e01d497187ef07a64b1447584b50d261e543cb8dd10442237a04ac5090a5e3b8c9568ede8003017c0e681cb012a00042c38f151dfe4e6c34a88e911d648f41e984ab00ea01e42c0804d00a2063c736818307723bcc0d2936b1ca1161e04881c100aa1adc97180750fe21fbc1e9923d258a23ac25a85871bb21a4c78346e3854a031a349c6370d6e1a54a0692c709fa19aa2c3c0090a9214fc9cd8eeb0b0e011c79e45878a8a072c0e78e310182031c07582d3000515162978f00800300240e581cf000200bc01b80331e0e3bfc79e8e4f05a653fc0638f090a5e1a4c2a28f00843303ac917409580be108c20e8311012a014c35c82191dc23ba44718e2d0b0e4b8c358c0371dbd199616980c68b0f3224289c0eb01c513fe0298015005e548210cc09500a6017c04881c10432376427f8015005e011c03a8ebf27da23d227fc2191bb2014c04880090382072c0e784ff0a5e07d406380eb05a638ec75f803527da01d227fc2191d3e13d43de42198d72014c00481cb039e0bac9a987f71176210442286650d2a0a9447c83d30e4601d401780c70a5e1e24780409580be00240e581cf1d9a3b5402a8eeb1d561ab41698047051a093c06383850a5e3b5c76786930a89017e007804d0b0e0254032806300be202410c84ff1c163b3473280310d6e50a403a44ff801e0254032805f0b0e202410c8395001e018c02680750fde0394915851305d6) (ReplayFast.packedGroup 6 0xe9c0b3816d04361f6a0e9c4c1095e4b8c45c8ae703a63b3a082c0dd0012000435286eb0d8a0c0438887130a1214bc15282d3020a002429786c50dd61cb4170831f04c2192218fc05500ea09cc3f78ecb01ca05c2082c055020a3ac403a87f10fde48f407292c70cc64b8c2a0872d1c520b8418581711d550c0600086c500121bac06e8055003a1a9421181cb083a073c18080750fe21fbc91e927301ca1cb417081710b0e0c3c977831f018e09dc284852f07da510c9638e29020a198c97f43ed80121a9437586c509fe12bc78088f725c61afc41d431f80aa002400e80dd0a6e01d43f9886100160a94169831f08da03dc1f68e8b04e639f21f6c1cb0f7a15941f6464980aa01d43f89273095e002495f82730cc63c0447b92e28b0f002400e8537000203ac18593e30b0e0a941698eab257e3b6c35087a31dad161e74086a50dd61b1418084ff039a072c20e81cf018e142476594431d5608a4127802d23960fb229bc1cb039e030438780be89ff009497b43018d8a1bac344868b0601136e375830081bb003c004800101ba137c03180650d8a1bac02a80750fde4b14072872d05c205c473285ad09b5137e36286eb0846107495c86c50dd64adc00740dd80aa01d43f792c501ca003c005800109be037403484ff0cc61aec70d873904ee1fea27fc05500ea1fbc96292e3096a13fc2d38e7489ff15242d38e2489bf015403a87ef258a0394007806500c6130425a84df26a6169c73244df801e01940318cb889831aec3618ed481bb12bc29b952502e1017e74f93531d01002e00580dd00be13ca06ec009003a017c77080dd00aa00040e581cf1dbe137c29780c7054a0b4c26044df806e3b8402a85fd0c02003c03a92cd0fde301c77680e5258a1b1c4818ec704ca01a42dd877e8017017c770800b01bb133c76f405f80be139476f405f80be01ac733819d083a126400e80d70846019c1878ec700a6000436480090d6201dc3f780e50cda3ad4774405f8932007406b8ec700a600043648009039a072c0e7800f005a1ac41148edf1d5a1a8c02f84df01ba399c0ce80770fe248f49399443257e07de28486e281bb08a41438ee30bfa17dc30080dd036616640fb8e830cb2193c54340dd839a17dc0c2931d2a02392c0fb81a712c1017e352887a803b007476f84e5002a003c022801d1c96011c7568edf0002017c13e93f51db9017e00e8015001e3b7c0238ead0d460114725802f1d8e014c06e401d802a003c0238045005e000402f84ff003a32fc2c3827d0c9201543918727034a1e0403b86b50fde4b143fd47819e0e503c7184727802a003c022802f1cb21b5471147239df638bc36ac6bb0e4d1ad627a81a5267a20e2324ceff1ca23acc1598ef28b2b1fc43f79273258a12cc33186bb257e3afa2c3c015001e011402f801d197e4c1430085f70b3203ac27987bd1d1e3a547228e9f1d16163429f8d8e8b0714fc41b4545842608345a84235840e2d5a00ec00109fe1b2c00a800f003a002435286eb046a4bba27fc54500be0054007801b003a002400086a509fe00547658ecd099e00bc76a811b0d761c9c715454580be0054000800904a2014c65f8545023654942c187ef01ca4d4c12d86c31e29160e01780748a8b0054007801b003a1a9427fc6eb0d8a1a3411ac2350dd6006c00e8301882e17dc36a41d380a6094403a87ef01ca4b149a98dcf25423c5202fc015001e0004004805f0326014c3648047008a00bc00d8015003a00243528ac903a60c04723807504e61fc43f782a5247a0394a2193530a124e1c72c43019592014c99f87f10fde48f4072935310fe011c00486a31d7e006c00e86a5082e17dc375868d0daa08d638880bb0e25074e56480530012393c75881a7267e280446587ef1e0e3c2407286eb0d1a1cdc78586c111a65484718405f800200549368001002a003c023805f03a600bc180827d034e01e43f8923d24e608d4778942d1d5d08d600a800f008a011c20b8421072218042fb8599005e002411a8eb1043a4eb476085091d8a1e8c55e4235801213d411a8725054a3c249728f0c85671a8c15944f58d4650221ddc3bb156a049456543bb8256049c557430180020054007805f03a60114180827d1c990c0600a800f008e01147238e4f0d46394c0178001001206c403c87f10fe648f4939886128864afc28482a5270e005400780451cb2108c20e8301062a388c176854319e10c060e780e705c24ddc72241d380be00540078047008a00bc7658e491d561a8c18041938d921a9404ac4f10dc1017e00a938d000300042778583000300047728f03006e064c76881d31e22017c361805300ea13fc4a387ee80bf00040c98ed100a6017c78180370012025403a8ebb0fe21ab4169824f247a0a341c183851caa087479341d38002064c768805300be3b9478180370012072c0e781d3002a019c04a8e3700ea3aec3f887ef05a648f407280c726860c96284935683a71264000805f039a073c0e98ebb064708a4023802c83a7017c0c980011da2014c781803700ea1fc491e86a3012a01149f38e548327000402f8f030326126406b8045008e395475d86a30566074c77b80511ce2327c0c7832483a7000402f8f030326126406b80471d761a8c0228e55006e002403a82730fe20a9491e9273258e12ac10e823b0a12160479383552921)))) (q (q (ReplayFast.packedGroup 6 0x37a404b8ddd093200bc06b8de7250a37b2017cdf11be613a46f480151bda13ec942850a804b025c00084d30012108c0e5841d0a5e009404e830f062a03746f981051bde126406b9061005e01140238ded130200fc6ef8de5018a163415293e0820b000406e8df3095e135c27b894c81bb002404b8423083a027418a86eb061e009400084d30a5e1a9413b926d270e1c446f28ded1bde0a9402184cb27c2162c431409d804a025c000800901ba041436582771d6a09f46f584d31bda37941158ddd1bd207340e78df705da027408d8def0996280c9fa802d008a377a08dcdeb1bda1b2c20b85f70842180424c80d709e201148ef8ddf0b320e443d28df8820b037400080971bba37a42698df3020a37dc17686b3023637bc24c80d7008a37b46ef84e324f1046e25784d70a9213dc671410581ba143c00440dd804a000404b8ddd1bd200246f382e900b203746f78171108a229c0828df309ae238c9b48df7248e37ea082c0010012009404b8ddd1bce016406e8def1bda132c47193b31bed03766f384d31bd208646f68df701ba064c6f940dd8d2a138c3fb40258002134c004852f012e37a421181cb083a073c0128015009a031c15282d31bca03746f684cb09c6002c6f78df31066035c0728de7061e4d4c0e08df681bb00042698009002a378c0e7852f0396031c16980250f7a03746f780d709e20a2206ec097084610744068009000237a404b8ddd01ba013408280691bce238c0b88df7108a1bac453808126d237ea082c4af0bfa18046f085bb0b4e07bc61840dd85c20bb41748df70a1e379a04bc00109a6002404b801501ba03ac0fa40dd8002025c0338def00c637840328de71bd237c426893cb0f5a3bbc6fb40978002134c982800109a617f42fb80eb1be2378c32c8ded09ba1ef427984fb0932025c066c0d704ee09f40228de51bd64fd46ef40978932193c0e681cb039e033401689991396080c102809712d103366f684d30bee18040228ddf0b3216346e140978452292c04ac401050d017e05a8710807f00042698695001214bc263802f008a011c0568ddf1bca1c5c431821d06ce4fca00ec6c300c2039497c400b80861a8c95f4001801632fc00584c70012000436492208017002400086a5012e002c364809480170024000801d012e037402f800b0d4a3bfc01f800f004a008c02680750fe21fbc91e80e5019a019476693531e2a1bac362868d0e5a136c1708711064a096a066c5fd00be17dc30186010012000400e80971dfe00fc709800b01ba003c02680750fe249cc1d492d30fde039426f8f150cda296a01fc0090396073c29781f501d6031c71982d3009e00fc7594097812e017c0668e8e812f0414005801d039a072c2fe85f7039e126406b81d3005a08a404b81f102ce3c0408d8e8a82cf126406b81cf039a00b41148167039600dc03a87f10fe648f443095211c22198c17092c70a12031c152832082cf059c76541f18452072c2fe85f700a63b3c740811b8cb206b432789691332272c14382050802292a04bc499003a035c04b8053009e38aa04bc41d0932007406b8423061e002c0e781cd03a600b41148097020a0004364872d0235059e0e581cf1d56059c0fb827283a7041400080090932007406b800b0846072c20e81cf009a01ac033830f0382549408d82d30506031c28481f1006e01d43f887ef247a039425392c703a6160433192e504b63b6a0f8ce6b1d963c1c77886bd25d9074e01b92c70cc61a7c12d8ed683831b2475a411b8382046c7808dcf006e21e20e0c1cb039e3afc783803504e601d415287f1018e48f4a22411b8396073c08d82a5018e14240b393531082211444183d30ab201d42a180371c61059e7558ecb006a23c4a21411b91763aac1398eca820b017c005801d00120004211841d001e009408d92c3020a035c0338167061e03d497893872a4a1f645818a1f1bfd041600e800b00be003c08d92c3009a008c012800900021a94709803100ea1fbc07281c100ca3b349a98f150dd61b1408241c18846107471980f509be3c545738315277d059e00e800b00be003c08d92c3009a00940008423083a035c0358067061e03d41ca80750fe20a0c0b38e0b1c0637fc0708e0e82cf108420e83cb02ce3b2c7328e2b0922145c03f893115c2510458d416783a6059c73581c11c49074e7788e2f0383145c70e4167883a10841eb83a301c20f2c71885171635046e02680251e1e035c035806703e1041638884db0d19017e004801d00be037401b84af019a3a2a06ec035006e072c0e783951d6214bc332405f80aa007400481cb039e0374082805f0a5e07d407580c7054a0b4c03a87ef258a1fec1398e3125163c1a02fc10501ba0154257800b003a000402f8277023601d43f792c50ff6059c45c8ae725163c820b3c05500ea1fc491e81cb039e4b8c2ca86bb054a031c28494431e0d046e13b809100aa073c032889f01ce01d43f792c50382059c97184b10d76168c08d41c180aa01d43f792c50fe248f40e08f211baa3c0400186bb28861a8c97184b509fa151c3354167895e14fc0668e9e8237073408d8f3b0b5a39d412f818c82371b2c12f877e80bf024402a8493038213040e980cb0236018c03a92e30fe21fbc3f980e5258a20c402f8dcf096a14fc29e8dd91daa39d4111817120ea065c2d582e705c6) (q (ReplayFast.packedGroup 6 0x37c621986150256076a6f7c61b025651c26f6c88b1bd7115423b4de98876186c40d89111bd11a7e22e869e9bd3059c90e879e9bcf206c0ed4de582da18e41d7941703f9378e35387649bc348c41b64ddf92321fac29b4c238c364f22244c449184612226eec3fd09811e2639487889b33007c00a80c2978311243af86270f6d2eae31285390bfe167a44cc8991bb92ad655a85e30bba366255acbc10bb22eaa44cc8991569377644c8d3e9bb31bfc6d84dd7896e13e23cdc2af0f3531fe0b1815f18fd37562bb92529ba71aac3894d178f72345a6e8c22d04560c426e7c6410f95355699382c29a2f0c141e64ced8aee33ae3128596931f01144c74ce38676283a66bc62524ed308e61183b0997f17746df4a6b885611e2534ca6914d600b265dc90f0fc106260358188997310e43f0486390c6109212ac6ff21a1094e12a82532911327e8f58478991347ac8f14c538a2a134a618c12515911f763ee8076985b17c42cc474b8d8a1d2a611c38729b5307e9028476980f0a5c19382d6980b18bca6d83870f6d2ea630a842d024a076a5c9c17929150de620f837905ad2dee22287ad05ae17dc1c287b696e711143ae870b0f611f7e21d91ee852b0a543ef4b1b868e0f2a495c43b0c3624aa55ec09115792c0e83f8ff905e64242574c2eb21a52b9e3b183929597107c16a4ac9887647bc411948686ef0ddc2124ac190e2206255ec7eb02cd2ad61f18ba294b70ccc2464a4d822e0e6243dc46b10f51e9631487a4943f185c28c879e942311541ef8476939b045c4e64a0f8faa425a501c42f0f3927a63be87ca93c7222420249cd8122075a4dbc147072d21ee395872910f5266e8fe815a931f09141c849818ebe16724a6c17b097216fa4a3c5f30bfe14e2498c22f10fd24ae3cf921f02cd24a614d8424909b10bc426847892270f8489948ed8c7223b2485c577265924260e6834923e123ee30d843b11f6076a481c231072123ee90f91e291f304dc0a4802c91ef18ec94f48f5883e0c42479d20508f123c622c83eb17c20872476c47923a207fa471c45708b230ca470c6eb05ad236644488d3a39e49146dd48d18ce24dca465c09102cd22e6212829b0e590966072825890c3107c20a842310c122de5e2816d16e5229e20f84150725228e123828e913f2e4c6aa8161189d1d0e1a58742913335641ef8bca91072a94550868c90ff0d24016487b888a47c4909834b0d1919ae312866b0b2d21e640c91cf03fd1e063bd878090c7140428182a2908311ec42081ea90c3484c9e0842490bf116422a8c4e909b222c48881c090830114061483ba40a101241bc64110110dc6212837105a920c61a58424901b19d4338877e8c9319241cc480b884a484c14d868c8f5b11143d6480980d2236a3fdcbe1253d1fce14b8445000247e416a47e982ba1f9e25c935e8fb33aa480447ad85ae1e9e1b884248f4b05340f647898e561a323c0c7770d191cd614d94348e4f11549034723912211da371d1e3022e1afe3a2859c8d6f18e40ff46b188b207fa350c7292869123e223848e8d3f05b4336c63903f919ae2ff85308ccb0a5c8e34649883e0b722fec44708f5033626680cc81c3014c07045ad8d7223b22cac42f2a0d161e0298cba8aeb10c4a4e448389c6120a2acc04327c90f3e23483ce8a8f15dca74454181b64b0229fc553292d14f610895048a6f10cc8db450f888a4db2285c03b252513fe02193e0808301049f344df8bbe2ea20e3c0592685041e0e3810689b7125c2ba4345844e0d120e4c7950e69020e0e48082852b089414a4263864e098a1d3c437074d059e21d816689a7010ca21417180c205c2260c443298505ce2728172896710e4a5144b188963ada247c62922d5108621791ec87db11040f440d78d5a035a1d9c44329790ec63178f3084c711ac395826324490e9e30c9510872b18641de951086cf186423b92052a210c9621d861b103624440ed935b23c50c8e12f931e8643112ca1e431f81624582180c0b327b50b9e20d8411066a0b5a171c44703d104be03f8039025d087631c816103f9086e19b848a8433032c0ff41f788ce22da0fac4fd0c2217ba0f9d2950ca107c620f8413047e0b5a0e9c311062a021462941c1885e1f820b3c61b03b9046e31681ea820b1c3c24740dd8c761f1c3e184530e361fa40ff40d7808e0b4c12740cd806e1a5435b80cd00ee1fc43f7923d258a3d0c25540cd8d6e00dc34a85dd0ba24d14255409d8766101c1d8409780a648aa02dc0430d4612aa01fc1cd039e0c8a017c6ab0f4d009603180e680030024211841d000237a404b8ddd004a37c4017803f1bde1b246f684dd00b6379c18782e9019a027467140cd8a863ad46fb409d800237a404b8ddd00b6379c174841d08460c3c01f8def093200bc0e68421039e02740668229050600b403584b91bc20f2c0f940cd800200fc6f7841d012e108c02d830f1bd237746f382e9004a027424c80cd00d612e46f08c2d19da335c0b094bf1775033620e8423061e07340e7802d01ee24a204ecde91bba379c174841d08460c3c2698ded0bee18040228ddf0b321634675405b800200946f8802f09a600fc6f78ded09ba1264066403f800200946f884d1095e13cc4a6402f800200946f880971bba37cc274802f1bde150402d86b709664e146f6402f800200946f88df309d2) (ReplayFast.packedGroup 6 0x4c52842d3911d711a46018869126a1407e28e92c69fdb139ca134907846a241c6edcddb0412080c5ff4ddb98b6083c5ed455d8a2a1a6c6ed855c8fa7110c3e94fa9856e4afa7c9cb4f0dfe2cea7a1c44103c93d0636286d105113cfe22c8635252d3cf62c791e29e770f846f544ab806e1a6c2554835856e20d245cc44523e222e22dac5b523a93ce601a80749e6f1b0c9794f3386c64602798d1c5042623ca797c61d0b2d3cb67c884cb1f253cae2208e589e5317fc2fa85969e4f332437f8da8975b2f0c5e585d317593c960218725246a12b2791c4430f611f4e3e987b29e4318748e94649888a08fc3244f1f8fbe1bd637a81fc9e3b0d1c1f991ba88eb0f6423a4f1b8d9212f278cc60f15a53c5e38194349e2b1c243ad87b69e2710a47054f118866076a4c0c1471301033602a80cc9df7082477d4e6b88ba39aa704c3f91c111a8614f86a08a7b10cc29e4f0f8846000437c841705b53c3601a80029e1710e4a694f098c223ea20e9cdd103a5035602b80d49e0f11149c14f0580c64c6a1cac43707293bfe2168efe86a307341a84bd196d208445e84f038c1a183c4d24f01842a252274dc20d1d353b1621b81dc9d873b0c76249e393c6470a77fcc1f03b93b2e0998eca9dfb487c4674efb88b2087277cc81b02ce024422282db083e0c9277bc32502ce107c8e64ef588b24b2275ecebd0ca13bce15086f69de311243db4eef883210441c94eed827e06fa00cc0270032030a775c34b0af13ba608681529dc308a47704ee78c5e1eda772c43d25f51e9622387a49573177c55c4ecd8af63b3255cc5e115710d9e21b83669dc710b40ee4ee1845a0b5a76ec60d0c122a4a76dc6f900013b2e2bf8eca9323177c4c84ed982fa2c6a76bc2b7056a3fb276ad1d114d535ee76a8b9f0b9a35ea76ac5d70b8a2e8263bc5cb0baa31da1bcc44506f13b4e22494fb0f6d2b563158530958f2b1c56a4bd384522f4a563cac7074e2b823f6c6350fda07ea025c24500953b461ff91e0984f309c64186ff18cd02be057802c9d9f0d1c23483ca9d9b0d249bf4ecb86924ff2764c18702293b1e2c48586901711144054ec5936a081c4c54ec3841a084c4bc4ec18c1a183c3048c1497a708ac1434545888a468a11ac545046a15145b5821117a5151610a8544846b082c11a4ebf87ae11da1a7c4690eee0d3a5f3c42d085610bc5f347a78bc21e9a75ed25703f91e9e2e585d5177d0df61be87a69d770d1c9d54eb7836e0e0c0de4eb38b9617546bd49e3a39e278a758c06300ca2c6a757d4ed042608345634ead888e072c43fd21310fe1092755c2ed05d24212597c5d50bbe2cba74fc63510f92b9e114822f15cd2dbe2f085d516dd327e2178c9f1405046e059811a95cf1a2c33c8ae69d37082c4ac4e99838210bc9034e8f9222233a73dc63508b239e6328925703fd39ce2f08e729cef2f840ff4c25984217646124e758bbe17546af4e719ce2082c10a8adc9ce717545cf4e719562083455b480f8dfe10e44074e6f8c5212c2736c021002a0562177c45f038a0bba735c63902da0802734c3a7240a29aa10dc465087e086a733c0690b7538be313929b0f65296621d881b1222059c52c80911c5d37863a98de098471d3c6114e658e8a1eca177d1cf10e200140fc82ef0759398e2e88dc89cbb52dc2124e5b8396396a45bc1e90ed1227e45b889e9cb718bc4cd4dc588ca392a69bc6af0ec934b66968dc51a6d34b63a78d2c8a8f18a42a346b5806e1ad241ac077106a4afa72cc62903d531fe1fa83fb06a522de63f88b68c9b009c1a6864c971718a42cc43c3816e04f40f2410f8786043a3a8c7511716344206fc017002a037a39ed1fd0e790616117802b004606141ea4e578c825362087c10f0e7d39561ff8e53848a0a1a39fc73f06a5394619f8de588ba379252dc40114b5393e0f28755022e4f2205cc62d027a02e2704c1751c1139368f592ca9c970feca584e1382be384a724c15d263d391e034925e9a5b1d346964e45867e37825c5c46d1715390e1f38d349c8310a41b641e7911229aa05cc0b903cd38fe217879e9c7b46a41ae484f8e3243621aec4350f410afe427880106ba0afa6eccdcd1bb2333a082c44d02092e2e3a883eb171502ee12080ba9c7711342124e0d8866383271cc3e7080938de09590309bc310cc6f08df09c6b443c38787b90ef21cd494d4e338bce076a718c7050e161e026efc4650652377a1d7c3db075d37163a98dc49c5f1be416c4e2d8efa4d1a05dc0bb05a938ae6f4888a9c531d042bf83529c2b38a470a8d109c530f9c1ee8d3e869f0d3c1e64e25867e0daa711c32704be119c912488d867e2232710c56d218d22361ec888c86a30d442124e1f804e00640604e1d8eaa184c09393c89c371184a424e199be2487c95e4e1787ca307c29b4de1825637826efc43f29092e8e30d8dde93d30ac4002475187ce0fa45d1474988d227a2337c7490ea219ba70ac3e11a05345e12f81f70626107c68b4e0f9c1e07da47ac1fb02ba2cc419187b911e9384e22e8871239e0eb40fc8e1184a2032c1874e0f883e0c8a706d21b1116382e1f384769beb10ec6fa4e09869a0c8a207c2a7081d3816135830e9c070d342124dff9046246c4604dfb8d520b626fcd2530bfe4a8a6fbd21b104d377e6ef920a9beb206c48891ef06ca478a6f9c12b2995))) (q (ReplayFast.packedGroup 6 0x1e261a0878890f70d0443d4861868221823c0c3410f01074e1a081d292bb0d044ae432186820c824cbc34124a926561a094fa82970d040a5450d868214324c8c34128f1263e1a093f693130d04981498586824bba4c0c341253523361a088cc82b70d040ad468d86821a32016c341005925ee2708c5281d30b340744977a4d619ec28345899a72326437f8d248a17142c2c494509283014c79c491d9d1e222a464c69b00860adc9ef487589ca1ef2414c3e514b91a2614b81f708ce1094191800100c61be401f82d68cff0d042338297068e402448481cf1e1e263c0168eb11c0919de2328dce8b87107c20a8390815f0d0405180ae8b230d04055891c89870d04356895c807f0d0401f800e80eb00dc57f8074893b130c6c6434f86820d3c3c444998aae154c6c9434192822a948a4834114a6126424e85910b9617544e489c50b8619042a389b30b7625ec1f08627185a47f40d98e848b23250455291490cfe2a142c8882902822e2a2c8c941154a19fc542863514a60d0430785910cee045c8e2881b11ae19442a791cc8cef250455283410d1219dc61689769053250455285cb132d19fe4a08aa50c6a45241a08a53093212742e186410b7605748e191cf1112235441488750cfe468c2a786511e0626044ca467f8cfe2504552834114a628c44e9899090eb19044a08aa5068245242a38a9324c63b745388650905325045528a53093a126432085bb02ba470c8e788d5105221d441389110b721dbc8a485c30c6a19fc1a089851192151c5498edd143a46a4328498592822a94529849d093219042dd815d2386473c46a88892292170c31a84590cfe0d04307842d0ca211dc2a791a31a012326529898511922622933c3e724cd3bf644889d3885a3cea1a0c3411dfa2a94529820d13a50d06344894106814a4e14b832b06294a2e31387d4a50b10a41f28476a4d318fc3e151ef88d21f228a4c9412291294e3448a52951f032c54751bf88c60ca49124eaba10e434c1799000960710fc9144a8f9d562c0a4d0c0b105a925c63e792908d1346fc55289a112e119de33b868923dd2a162ea8a84934326841f691bf151e2a924d0c9a1080213024d0d1bf13422a923e2c4650f8947368d191cca29325c45524aad857a0ad48a4448788c6121a4d0c9a1155a49a42c85279817a15aa93bc7cf0209076608b809103b149d621b82b903b946ee19491ba94c711042424a5d9df647444f24a1d943a298c95e8a5ca4df183c2168f3ea4d3274c10389a0932b183c3048994a4cf4a5423b45c38c82126424e85c293af154c32845c382fa170a4bdc9d712f5498e0e5862d23f9275e2c889d6a4af1194212521d82364d7490e472387ce1d3c21788c12792246c2038722a49b1d943a79092a48f02cc3d252358f9e1232919c43f290148c63e792a6a45f0e1c2cc522ba3d62792910c62d016607b290ec71529412e2e24e8b8aa413113c0f6520788d648928fcc62d29a9379619f83dd0ee23792424c43510924af28f7c59d0eca30b624e8a9d8c4e1662549c1cb0c5e47f252bc1f10a1d28462178a10947f235c48892bc934b05748e1497794ae25dc2ea8a9292ef12642f085cb12ee2a742a38147185a05f44d2815d13ae28fc21691c323a23cea530c5650dc1250633f8a610932250277ec1cb1df925064a091ed8aca13ca8eec329246546fe3e891bf0cbd474e8b487912355473633f8a60a37f19fc5308565128146ee23192d8a35b0adc00548978d76225a68bc6bd280d299e2348d168cff126433f8a6722e3136427784e522e144ce3208604a16b132c26b8fae8cff19dc33f84c7093244cc26590b4a26719dc33f84c709323eac26b86e11f5d442e2718fbca16b138c3708fbc9d7b18d422e8ebc9e5f1d348664a8f8baa2a3a77ec623226529fe32a86048b23164424c8a6714fe428c26b90a694ff1644265859114ce126427190b4912f0184175889726a5299e263867f0cee1b824dfc347088a51ea4ddcefd074d16464dd8591151d26ee8858a7e8b233cbc2c8468586622aca2c8c5910d091b8e19a823f05b116468d6861b137626fc3718a7f11ae206c48885910fbe059c8f18cb7022e02443a286f917562a3a4dfca7f137e235c40d891102ce147465b49bfa35a186c4ddc6510c6a18cc4df49718bc225c2371d1ad0c3626ec53f88d70b221b8c5334a7fa35a46ec342843b0c3629fc319865111ae206c48887df23c61f8408b87450b3a2a3a4ddc6510c6a26ea8ddd0a52162194c32a8e8b23f91a16342867f0cee1a2444151b7887a122a8d6d1a914c12a162e58a84a353153c8d1c49909e529c653f855314e11b8e40d89110dc61f7a2c8c81b12221f7c2c891e29e5f127430e8f2f0b3245ae3a2811711f53cbe24e8f2ea26718fc8fe5129812224aa885c58b0b1a23ea41ac69d106943f610590e9840e2d8a86fcc0d18d608146b846ef8dd61bbc18a50cf8ce2442a0cdc051006a066c03b4c2d8aee30b49af4f1d8ebe3c72828c6ab0f460eda402c517100900f634d803c8b53433c82885a92171433e2d385a520b53ea634e8fa88987155c2aa8da68683130c1a047d38c421f4a25bc4b70b71407e21d9207196d240635c8900871f014ca0f403d807a407a019c0550066069403b40d7871e035a75cc69509ce3ae2480c6db26322402848cd011a760f7468340e981d2) (q (ReplayFast.packedGroup 6 0x27ca04ac5650ecd003e04a92c9003600a4011822d045e110c212800f018e17dc00086f90f6e4bec301868126c6477c2b08ad4834339f415b8e8283232aa437f8a6c812b1e840c88979091a110421e8679003600ac3458229012a4abc3b2894525764ae40d0903b056e40f20d0c987056e41f40d08f84930f425c0d08f9e928b08a48ac9119128a411a4bed027056e40924bcc1910915251615b92b683231e84116822f128a10944a2848512f2072c00d8023005602541fa92af030606444b649798452072c33c801b00561a2c73e8e83056e472c04a92af25761d9495b903092cb4ab44a7c74f24a91e8600092130f4225162408bd28f4302544a7848d088210f433c801b00561a2c0a887650f42260c4d183f5130e2514011802b030625e40af8f610342408a3d0c43d133200ac220801b02a2253c24683d7084e0fd44be8a3512e64ae44aa861b0f420cfc487891510e221ac6f98961295a25943ee8948946b1a1c33c8713024619e43458765256641024ccc94f091a0f5c220843d084e19e4345876507ea266497e92ff0d0e19e438991b8933328944b48f5313322a9c51a81230c360cfc71e52fda5fa260a97fd2b90422268a97ec21112a14ace101874f13a925f64a88203135d253e220843d0456006c0158229256627744be8287012a4abc97f894ea567110421e86790456006c015868b04520a1c04a8481255e1d9495992fd26014ace11492b2a60324ac4b992ff14554bf6343867904524bf297fc6870cf2048c389902ea5fb1c4c83b4095845608a404a49a38e9e268a97dc01b004600a40e580bf001d4be6116822f087e3b8476d84249eaf289c3a78aa89ea728943a78aa69d871c3c2268ee099173b0c6458998835f254409589448347068c0d681af1ead06660d181ad03323d4a4c9c12313254bde52a820f13454bd637f91b8a5e7187c98852f187b237b2977c6870cf202f422587111dc12d86115822f16c14bb600d802b0c3a188c0ac52e993e6233c5364ded94b237b2971d2bd23d64a12093c125024e260a970c55f0cad248e496820512454b6615a92b6a5a710cc1078e16a59b4b341ed83d912b14b364a883df14314b2e3078a248d130c9c34452c98396113c90952c388d2484a95dc9dd0e9e27e295cc9510e9e25ca95bc9dd129e048c4be52b3a652260a83bd2b320ee0ad484752b3857a0ae483852ad94561d4c54852558e9a28821d7c33f075d1bde20a86f6902b1e0440a51fd8ef23b4a722c3d91c89479e3af93fea3531b249ce5149966615545a04f9384be49f278bcf9315f13c0e321946717690c5618a895d061d39fe571855315c12f8685a8faa94772d3451bc553168122b600f801501811f760b683dd0ee211748f3462d97c207f22adc1471e410d8622b831d1cd10a7e14f8f1682072c847818d5924aa3504081820d18a1040e0818361172a458468293db1aa248b46ad92bd1236224448c88bf1e06356430692551a8210a46a686330ca2153c07c831b08f20d9622c8c5086c33c0c8fe410382063142167c60b041a1164155c6ff2399040e7818d5924aa350410681030c5e18b46ad8d4b164202c465186ff0ab63532081c10303c20aac8fc8b208557111c682844b1946113c6ad81e124aa35047818d59041a11646a587170dfe40bc2ca836506c24334167907682074ab459080b31a9649546a08ca3085611ec7818d590c6a083422c81c5012228ec51b914911aa235c46e91cf115a244444881ff03fa233c53589e500ae356c6a691a90aa6033c064853f0f6e0adc15593951cfe000c400856707d6040c7b184c7006e1f728a4cf031ab2182c31a92551a8208348a452ad89622c82781cf03164107e60ae81f8a557474492252a1863a4b2a781cf03172a188c99085650bc6351a781d2171946188c7818d5103d24f6c0a08301089e02446a58d5b1a9a185c46786ff09fa245c45785250a9e4ec2781d4e11a0a3c0ca7852938baa354291fc6a7247d495694983ed1aa2532492a5293a5262e5294dc463065a472a949c5e11ab252d4590526382b61f1a92ac5d51ab147f62f08d58a3ef1de43ba868ca39b10bca358478a3531be46ac860b1a9a18cc2a9865111ae22b4488853f012238fc9168d5a8ab7181c311862f0c5a35646ad8d4b0aa618cc217855a89870a5c949832b061e484426182d4a34718fc3e884650f8d452632885531a993ce608b881b0fbd3c0e3e687d10c7e356c6a092bd07ce245c48d88af1122314421789e5040a2fd45908623242e328c30986590a9e158c2b28d4d1a96351c27e86ff093e147a76ed1cf23853b4e32087c29d63083c214861b1c2d3ab631e94ee9d1f0fac2178e3584122972718c81b12221f7c8fb879c9c5f1f3422487b29c0b18fc31087c702b61f22629c5650cbd30b6270850a97170b1c16884248357013c0d5807093ef00dc270805313ed2bfe042804506811c86272872082b71b343da86eb02b52a9614b922508220b5a549c6eb0d9e1a32018c04f006201c2542c90f1232473c3f581ff025f1f7c0978166905308244144a11885e1f848f58a1094e318f4882438b8c3e158c32e42cf808e0b3c1c594ea94a703ac98a47fd8dda0224283434186821ff2405c341101528c61a08ed292630d04498487f868221fa50ec3411d5927261a08e2e91f30d0447c49c5868238c24d9c3411c69) (ReplayFast.packedGroup 6 0x87e4f9821f127a08b4114831b116e267418d8229045a22dc216837f139e2794444888b239e206c52c868912e60e4c8e1819523891a26116822f13590dfe18d83d7045208b445b846d0cf2006c015822f13aa25540a8868916c211341bf83b70b3927561eb822f088a1a2470e421f93e60c6c49e821f045208b445b899c935b113477086f9000201ea10fc31b127a087c4ef89d907c2264c2168229045a22dc4d68ec3072626644ea49ad8d0e19e41168229135a024416c82d5089a1c424d6c22b04520a244c9842d08ee222c40d8eff13c6181c38a89ac93c7006c011802b00523bfc4d7860f14d127664c9822d045228f42268ec317a60ffc16a8a3313b2278a10fc31b045208b449e88b70f32017c222821f139a27b651c89df87f22f4a4e6c42d25e126861ff8ae6916f112c4d047158d0219e4530405f8d0e19e4116822905aa017c770448b8c4224f434386790f9a18fc3da838b0e2900764bf801d0822122c49e86870cf211a43e68c8b26ba046c38a8bd30c5e1edc33c868b180a22dc20149ad804600ac99780f9031a27340db497f93be00742298411091624f4115822d004608a4014846b0f7e039c4f68a8f135a25fc4a249ed88a61044245893d045608b41148ff91ffe3fdc4a282eb12ff3b0c9ae82d5138225fc4ff89e3812226ba4efc48b149d26b6115907f08d611a43dd87cd135a27ec84a8a09074a0eac4f149c187ae2f4a00ec48b003a425c5e983d704564224208898308a61a1c340822d045211ac396894521aa041416a899d05d627fc04889fd135f186477f401d803a10444c189a789160c364d3922b13390076208893d003a260c245893d0d0219e4115822919160a2462986e0803b063c34386810456008c114908920fa425c1448f7700a600d40388a010fde435400e90bb24da03dc186872c934f2b3c4c5448b8f9e122a4c3d2f9001d122e221893d08ca0ce42454983927a1a1c33c921c92c30f6419f8e4092a311ac5064879845a08a443c494f9396491453c494988c60ca497c4939885a3cc2492c3eb07ce254248fc46707a921e638782dc8ed7249449c820d12591d8e216861903b50e4e0938aa68723087c50c438d90f2077210fc127144a28ac4ce898306fe16047ab891f043e23ec56a890f239e26bc22c86350bc207fc8e1805701fa2a121bfc12706fe28942ea8a2086ff00ac00d8159024e26741bf8aa7150e386410289ca86ff259433c868b0ed6084c71b8a911f0a2702093c9a7072626741bf838d024e48ac115822f0ec640f41c88229147210b422a8deb1e7226c23b1ce1d045608bc915903d072310444a44127871a269c1c9899d0cf2006c015868b0eca05447908965024e48ac47d438d86fe269c1c9899d08da08bc114897313be4bdc1f58763071a0e4408b842d045608bc23b88891116473c40d81db0bce2a044ea929f248a18b451e8e4914250e364ce8393134e0dfc4b983eb0ec611141c689f892931df41e6476392e619e400d802b0d161d940a88a2b1e42048c4b2903e871b105c4d3897307d611b497b839313be18f44ce8367134629cc548861f0aee0e34302437f87ae269c1c9899d0cf2006c015868b24560dfc3b281511e42253c4f6897286ff26741c989a724560f5c216837f12e6252422c89e51d3226c444589610e8a261a1bfc99d0726269c915837f0c3a15dc917918e86ff0f5c4d38393133a19e400d802b0d1608bc11481530ec60e641bf89ed93be268c54849df88b227520d7c745035d0dfe1bf83811e4225b46188a8a934f0e4c4d3899d0cda0ffc1eb86790d161d944ee8965085a277c54889b108b227024efc42d13be28ac6f88de11036101ca2f49df885a26c470c8459135d277630e918e934f269c1c986790d161d9400d802b037e0564976918e93b30f9c1f08a14930f206c4c349a784560e4c57384111db2264c336899d04522aa44d3831b050d269e30d842d08f23ce464f466d8cda26721c9c99d072619b610289ce87272974554899d072610b454b89cf08b218e431689b102ba05b47ab8fe314710e4e1eb83e107ce495433682a5144e11b44a2842d045608a4143833b1da206fc1c9811711162b2493d8a048cdb49541158229050e0c6c95689d913da27744ef845724f63b3c444815d134e473c33652ad944e111481e5255927a08ac114832f050d29764ce8a5d2457083c102894894bb29741f5896ca41311644e74a5d885a25b454b8a5d139d253e4a7812711f53b6e76d8ee09f270fc47c94f398e8a222c79c83968727186c1178229103624443ce8cb70e8a1be41cb8393022e11140ef809125d2411e2b192f2a07b08bc114903b8726408e8b583909bcf045c6f34ae7845e08a4573438d803600ac9298f29071a0542478c20911e13f8e115822f04520fcc58d841115cf0e440a38ae69f0b18341068f53885e0f9c91588c09cfb18fc3b349839306084c5124e3d8056006c0a8822920fa425c81a92d91fc5387651c83df12d937ce97184071c39322619f8e1c95ab18345014a35863a11ca4d8cc8908ed268e2168c1f1751266631a860f08ee3bfc444888f0122473c45f81ff0ca2032c2a780f49327116422a89b0930f1f7c0d7c1171e41049e09381af12c1049e0938993144125e6317920892ab4b3450a8a2f07ca25524a2ca0d13e61e8618e8a4e801f119400746038322)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x64c83d822900a6239c47580e507a649947f689ed200228ac7f0405b80660bec01d4041a6920a3201dc033219228cc02090b900b642bc01990c90d2a3dd406882170db623ac1e9803b20f6232484a827900fb2504843403b808242e402d90af0066432434a8f75019a435c01d923d0db623ac1e98eb90b0200dc1c294f900f9034606690d7006643248578f75006e00ec91e88130a123ae42c0802f21b503367ba90af007648f40b9407d87365154800405b8066432435c8512808300cc86490af019a3dd2017c7a3005d00f60298696807723a43f890af1eea00dc01990c92736515486990010a76033485c40339eea00ec84f8033050641ea019c033210e00ec84f8193050a425201dc033210e42bc01b803b007a21141e98586807b00cc84390af006e3b1c01e907b0066421c02990af006e016c85c80d120b601ac9368173218a435c02086630d36096c03e8216808342bc96380410a2a145c819821701ae3f82068c05b217200f483d8033210e014c85780370746501c33482570d7a4b1c17090d32766085c28a90c5050250dc84a80e12001016e0199087215e00dc02d88a90ff2161a02dc033210e41d41cf839d02e20b842d0905b007a41ec79b92810b46016c10b93b322123aaa02dc053215e00dc111869b09564b1c02d87f10b0d01f61708033210e0a049d98ae92129016e31b905b045242bc2488ea31d4e128c0209033020e01243ed807d01a20d04800403d8066421c02990af006e3a8c75386a300761ad4819819b0fe21fbc91e927301ca4b14269805b001608ec3928611054a0d5c1af80e9218a00f4a1b90b902e241d479b928105260e842b8863709fa3dfa01ed0d70d4e0a9485784d30a12016c96280e50066421c0c990950d46088c2488ea31d4e40040d292e7042e00f415786fd1fc203bc6cc926d21721b0c0b88f3711be0bc42b888850391041e2b9810703e9069684390d31d5650aa074d0af09a6142401990870326425402980370a1625ec7f08217008a4e1c07490d3284640020cdc033210e42bc01d80370b0d00ee27290ae806742bc7ba84e5006640cc857827720f61a8c7ba803704fa427c13d90950456069485c805500763f840cd87f1247a49cc2698fa900160acc2848217054a43149c3858321a5066e857803728aa066c48042b3a15e09dc83d86a304f642547ba81a52172015401d8fe1006e3ea40058217054a14bc9c38a3d21a61b5480041a5a15e3dd401b827d213e09ec84a827720f606943f8923d24e6016c7d4800b0e4a160410b82a50e5e435a0d2c033206642bc7ba803704fa427c13d909504ee41ec11594550336400482d943715fe43144028fe0806742bc7ba803704fa427c13b907b034a13d441c83d30576400401990b9286e431427082b28067133c0194901a0b62bfc800472fa5ca436a34ec6b90d2f09e48434513a692421a1c7cfa9056e1cba0c9cf75215e139428990c9215e1a8c01a8053071e42e401d8fe103264004a1b90c514b227dc13990d30a1214541529387042d144e85786a300a60e3c85c86b909ce232434e87f7042e0b8447290d283270ba435185131f52002c10b82a50d2e1a7486493870326434c86284e114b11a7635c84e7012e039452e4193871e064c85c46978a1214bc4fb90c48a2720e41e984e528a90e3e1c784cb215d0e3e7ba86970d86018401a8901218a144c7f0803b071e1a7452c82e1042e4ecc8694901806a1a5c36180612796434c4a086c50fe21fbc93980e51f52096c10b82e11d69144e01a90af0d46144c3f78833112a51547d492bf09a6400410b82a50a1228f2289c6c300c2039412d81c705c2144c8004697a1921a5c5308f75006a2402530c4d72191297634b936694b3250497589aa947b294c07587172a060312519c791213d28ae0d3819d20662bfc82d4a258c2e13f42f74a21811214ac24d4a15889e3b9a509c0372109281601b946c93ff07344c88f0e89870cac14b81f684d7119c14b830f04d611342618991039a380a261c44d08ce0a5c787927f0985278e32089e293fb10b410688891116473c40d91c3032a076a4fdcaad1fd506860d0800090531a24977449d885220a224cc499093927e626c90b493db014ca2849e382fa38b239cc6df0e7121e6226887893bf083c5d449d988923c724eac62b1e29273635383b690c3106c43049c182062fd23fec52d0ff91cd63838734857f10c415f42538446094a4d9c7931e1519360e6864c935b26cc08248a3841a39ea0c2c22b03092236214888c8e730ffc451403b80761ce24bfc64125120a7c8fb49738c8247dc3e349718c822556221846512931f3c931897092871f5488949238f9a38121c9c44d0e1e4b7a02fc05f13e608b4114831b072624f445b866d149d1a262268edb0d111dae3b58923024e26d2344c22d045e007471d405f93e6017c1c9c43f06360dfe77086f90002087e116822f24ad017e10f89f3045a08a418d805f1dc20b648e3844d089602441c8837f072629521bfc39101220c6c4ce812706fe115c34480b51382278a344c99d1286186c1f38efe86ff26741bf8a1280bf087c4f9831b149e1a244bf805e8d130c6c37c8001045a08bc71d805f927a0c6c114822d116e017c4ce8427088a0e4450684571552186c4e68e1713da25b21c9c98b06ff186c6ff8166843f087c4f98949149d) (ReplayFast.packedGroup 6 0x453489e84cd228d00ae1158191223a1a04011802b0d1606343bf90630756455a02fc1c900be19e434580d70eca066a02fc6790d16035c3b281910d0e08a44b288290e2646e488c805f22b1066e0a0859c8327066c0c941a18ac203e2093c1910452434484b907d00bf0adc02f401d8322007496440bf8c464cba007c19105662674527822f001e02fc0938191054e06847418233058e2492119c1a10322425c7418689003600ac114823302a2409c95b82b520ee3bfc15792ca856b06443d582b4846706440d08e83058d06860c8822900be068411982c788920ad600e92128467249400d802b02a2289c02f8229055e0ad41199024855f10b423b888b10363bfc0eb860f024625a2153c00f017e049c0c882290faa425c83e805f055e2aa2119c12312d9049e5278191003600a40938689127a08cc16380c68467049c0c886890f9a122c2248e3c817f08cc15380bf127a0b460c8822b04520a2438a80f8817f06440938689003600a406380bf058f158c9f142a784660b1c4c5800f0452295421d82a70122059c411891b2416478c3f083910e8a290c1ff89b6854f064415383ff17a50a9e52a81910cf21a2c1148a190eca1d3c84990791fbe0ad402f4233831e003c117819105a2262c52589b505be0f5c1fc83ff145e286419f8de51bc2291c521857705e21a2431389e1054e08a40c8822b20e241fc7b2823300a6177c509908a854f08a40c8822b0d1227844c58a4b0c1e003c11782a720fa41bc7b180530bbe01e43f7801d0f4225140728dd104b61ee417dc6c100650a9e114819113c2068419f898b0866070c00d8029056a0a9c15b81dd103200143208e071d3a181429680c685e3286421981c3032219e4345822914aa1d943c9920b0e9e243c8499079000a0a9c02f42df83222f4a168c00f045e06441158229050e26741eb82d1139610b40c8822b045a11dc44491cf129e29e4504863b03fe032ca0842d187ae24f42168477111e22fc3078eff0122064407c89990a9e194431989bc855f0ad415b892a801f064433682af0d12003c4d38c8b058f0644344800f125a2f4c1fc8a2f07fe286419f822904560a241eb86210e2a03dc99780cb148e50944da42af855e0b1c3b542af8cda0644115868b04520b1c4c58a55136a322c18682af050e0a241ff8a2f07ae378c38a8a1901ee0cfc0659425148e27746f78a42858f0644159c00f087e0dfa157c191058d08be11782af0566064400782c7845608a4a4f830c855f0abc159c9930322003c15942af8322003c114920913c206849618191001e262c4f0801b005608a45e983f907e2256450c845102a2048c4be90350f5640ba117c2d1058e0b4415781910d12295415284530d0219e4345822f00be3a0c405924d07210b460c88453130d0b1e1868191045608a4a4f82af056728bc22e89b4855f0644344846d024e322c0c88689024e11b4152805f141d06c622487688337066c4e581931d3608244b441a5888e046a0c8c93d067224f434386810cf21a2c0c881a5110606c490b844f091506c6527893d133a10b419782af14f6293c18d8a0d08ae11e444491cf248a273a0d2c2af032229ec527893d063618cc159899d085a183c1638a0d08ae4a5c0d28553036229b2163c32f127906964ce860f085a18cc79881a508f24a5c08b8a6d1116153c40d81dd012237e42ea8a8a856706449648951127a29ec15781912592273c229862f149e0c6c92291cf111229ac25889f2855f293c1578aa1041a273a157d453032324f41978a0d0cf21a1c19a8713155229ec527831b0d02008c3458029139e039c069827f04120834102819112da220c4ce94e10eca3d5c80e427fa55649ea0c8c603139e19e43438713040a064410f899c8447182c75e421f8166411a0fac209253d07262278982836302d443c41a5933a39a44f9419b9d363c020c9c9b51d36292a0c8c9f3154206444e7820d040e293c91b899c82e710e446786ff2401041e2228eba81d3245448d886b1122526a070c4410396087a06bc4471341034630691cc819b090c603407d849224c203bc7830065016e364806b249d00f607e80570fad00ee02b807f269d00ce01990c9215e138c019803b09f6016c84a8033219200f434e8a32807b016c84a90af1eea00dc01990c900fa20fc422923d07a63ae43c885dd213e00f403b407d806643247ba805b212a01f480080ed019a01e40d8909f04f2421ca1d8096819b42bc01989db219101f601990c9215e3dd43c690d700fa3ae42c089db1eea00cc86490af009e120c81994571fda3f840c781b1033a011484f82df20b501f67ba8033219242bc027805b212a22743fc8fed0362427c13f827900fa41ea02dc0cd11d242bc7ba803711d60f4ca2a900124e6016c843822b00f21c84515909f1fc209d41d4907a819b00cc86490af2736434c02d90871eea033410b8791213e034402780512002416c1dc846e81a300cc8648791213e016c8438f75215e034413a907a81a300dc15b88350bba1562066c033007613dc02d90870da201b492790af1eea00dc86486eb11ca0c2c184864120021f1ca2a87f1247a05cc40990d70a124d5202dd0af1eea00cc86486951d4a014c0c987f720f6434c114805b2172120c3c6903321ae4e5435780cd0b5a085c86d8a9305a20b1c3df83c0819b3dd485780332192)) (q (ReplayFast.packedGroup 6 0x125434045798c4e1ecc3d784130e121c0c0c282d10af20642336c42d040a05b431c862c8ccf11a43bb87ca8c9f081422c8efe8c8f15f43a1450b840a49120a5c7c9126610440a586050dda1ed2003c50b000e2a8a2c8c5611bf114ce8ff89608a4f15dc92984f3028a04d425c801d015e140c9514007800e267a259c4291e75001e00385d515190b2e153922c858b1ee40ad423d8d4e1a9450a412d8ac23ca42994007800e04b411e948d0b962a6a11ec547025b17842478629039625d44a994db245a177c2e5895f12ce15dc320830b0c0a256c4a580890d7210a431a820d08b2035c3f4862c800f001c2f080c9091e18343c98497092a254c460890f1296071474f40c98bc21b0a008c74f0781001e3068793092e125400386470192243c43e81c50e4e001c3068495092e1e4c32380c9121e21f40e28011031e26e42a383010e25032606481410c1a07a421386bf0f39032633680118c9e191c30687930922125c24a80c910fa22ac290809100210326327867f038a1c5439340118baa4f6c54640078c1a124424a87210baa032424791610122001c48b88af0d1a1482003c5d50192123c09f82cb22c21c840c781cb06aa124400880070cce40ac856812d0fca20e43c1878f2162233c019909913d608f43dd82c520e50b2e2ea80c922c20244247813f06aa1c840c784910022001c33387451d1240ac09687e51072149c56a84b3148a27ac11e846520e60b2c90a45278c1a1e4c2488497092a243c48b887d115e191429040c98b221d14390860d0f32124424a871924b207a49ed842701221e7448b88af0a4e032437f89e68b231c843068793092e12542e58591144623043a789191d42270c31a88648b2349641f693db1216024452489ef0dfe1642390c7210cdb19b431a87278baa270a37ec5d5148919b60c7860d0f26125c24a85d514ca19b451189c30dfa2302390c3ed14a207a421381410c1a1e4c24b84950e42071431a84590b0621f40ae88891d7e06e2390c5470b96271a38ad25913511c4e389892107da24bc10689268e2724dc2e289348dfb0714a3a46db827e3b2c8b082a70dab05ec0db467f8dfe19fa361c5d512c51ae61f383eb12a51ad6467831d1c991a7632083208b23124424a85911c7d1a6e0ba8179054d1a5e38794008d1b154c53b430d8c4e0c32345c11723f11a262858aa28d0f173c3de46818fbe186c9d1467f8922125430b8887119d142e28587d1262624fa285c50b14a119662488e8c8a1719642858a6e8cf31d2c370466da7a6123c4b146598c3e18fc32c8563127d19ae30f91db0cb106be488881b0fbe06bc8f146698c7a4d1a331c75f221d145e29d85be8a17145c991854f0a16297c248849528a62aac30b85e312de538451488c1122e22bc28f85210dfe024441089f48a2f142c52f85cf0a16267c33487cd155619ac4b78a7d0cc618640e185170c762742335c5e314bd19a6a0a8663951a142c2ec8a5e8cbb107420b82b28c6f11ac1594603841e268a2d6c28509f516861a383f3079d142e28589d08917122c3a2866b1e521be489492a28b23245c45785268b0f113c159400f8656003a285d4530a15160e0e28497092a17bc41781fc829b05347904573885e2792296c6230cb1144e30f92e08a172aac296893f0aca144c32f81c50c7e1f4432c8767148a188c2b9843b0a15144e2b285130cbd14b62968aab085e071431f8573151a1d9c2b2893e8ae71e4c24b84950c26156e43e8cba8ab3187c92d452f8efa16fa296c63b14f9145e3c98497092a219448c8a0311821d1454c855b1451144e31d87d11481142e3e8898c89eb188c2b2865886fb11a415942c5858a0df2269c3e71be50ebe29b8ac1075d0aa624a849710950a5611282a905291336233910c8957307c0eb448b8c4a23ec8f1811712322af499c448387c20f8c1ee8b86878310bc3938a0287530a9c9d3808e87433b5c4fd439f82620a9a1c8c79906aa1d3c38c909c870b23cc0ee432188ca110c315832086ff00740a88157014a39621afc44b03d50d3e235832b244909ae9ae94dd219e5282007c00f04d50d0600789fe8643003c4a4430d801e2552185c00f12e10c26007897285e3003c4bf42df801e2bfa168c00f10290b1e0078a92856b003c8fb415b801e056a159c00f12450abe007867e854f003c2c840af801e02ba119c00f069d08be0078a30845b003c39e422b801e2722114c00f11f107260078e5a8337003c4e24193801e26b20c8c00f0f11061600787808297003c4cd4127801e265a070c00f1329035e007814a80bf003c4c8405d801e263a016c00f064100ae00789808053003c4664023801e1a3200ec00f0059006e02e9380801f003c00e801b032208b40078229127a22dc34386810cf2008c0148713005615942b1860324d644e484791450f7a133438a914a8057003c99180298056003c0708028803700ac00780e1003600a60c98191045a08a449e88b701c2017a00dc191045a08a449e88b701c208ac00d80230052188c31f894508d60c4450e8bd308060a2438a865d265e1ee40c2405f8d0e19e400e87130faa049a015c00f00be03840c88679045608b434582291052007414387d501ae0fe43118765033625940158945127a11ac16893d1061d00ae33c86870e260644340802322a2180c51c802b265e157c8ed86e124d6) (q (ReplayFast.packedGroup 6 0x1cd23b0c76119d5260e2bb85b900d64d1a4c0c5d51825259e887875d0eb225f24b1c62b045d1cd639a82b48a7b177c60544b7965622aca868b150852260425b88d711ba206c448853d0966259c1f389e513c62ac225bc963014a3c64a868b41162a260431985771156275c328854f13062d3c2268627167633b44ea870f0eae47043208193096d260e455863313ae25ec7c28ae08a9718cc27e85530a9526060528ad292ff1754568497d83220bc225bc4b7004525ee676916b1ba9258e4b19149014a3c64455897d0c6a116432888dd11223c4c4bd497d8bbe2b7a4bdc5df161525d63208e2c92e7474478949718bbe318a4b7c60f0c122fea4b6c5bd0b7205ec830491f889a17cc2be87b3123e1ed24b4c6a90dc1258e2ef8b229283235c46e88910fb524f65948ad113a62c72492c6350ca23af446a8edd16310eee1ce83ab2222420a1afc9250152007205bc3bb15a22afc0918b10814b0d7c2a3835f016e444c3be86430faa0294597457f885e125a1e0c6350c662b8a05bc64306be0f0405e856b165e15fc49e80b7097213ca49ececb0c8217cc2dd84b9127924ae14d82da8aff3b2c0bd893c87830d7c3218b2f0782255405282b5047a49e427d40a592c619044a685bd0afe02921e0c8ab125625041e0407b852e01ea4b3cb19160e2b6c4a4c4591e250f0656e83c115d90d7e3218931039619042bb86290c0a22ac05e848f06be15aca3187490906100c4a48a3b2135259631a8e7892c705ec0bb80a492bf1f2c71d86d125ad256e24184032135255638291b51429254e43d81d292a3444c4aa848392a6120c4a849598baa33724a9c48312a5255e0c0817f0039255688984032141254e1f583e7170925465c883e919fd253e9928d150e9a34324a5c5e1156125262f08aba814b029491649478baa2c724a2c5d516710f065728adb07822b624a0c5d516522d1c7c28b10816f112c09f8ecb016d24fe2f99404927b02948b049378baa2ca249ac5d515c924ce36384f6926317542f08abe925f0d1c1ea492d8e1a1c1c0114925924a0072495c60d0c122d1a493c5d519e9055e00b81568de31bc439a492593124b72491c0270afe3f6a490c3ff064e08fca7148e991ba224478941ed82f623a205bc1ed014b029405b491f8e161da2480c42924ce194247cc5e10baa2eda47ac34d1c750f061ec8755078122ae45592ce91e705ec9e1451f89fa539c28f48eb8e9a1d3c62148e982ee0072455c8ab11cf2bac472c20b158522ae45583ed2a19237e51b8b3a919b175463d48c9a9ca0072455cb2b114f0834575489d8aa62c9a443c5d5157d2216052808f0bea0d7a441c3db191122062ea8d80872f170c9be839690f308fc90182d90f46229a432c7a7197e2f1241ac26d123d20a61f5883b13bd208608b8960902b17546634385885a0e1205bc0b70039204e12f8ece900b098c3fdc70b0e0a008a3fbc89f20991fa61f08dec8fcb0cfc1ee8de08fc7209c8e788890fb710bc6fa89e48faf10cc0ee47ab8c3e194c30247a1915a4c123c4c6f9128d148624f85208f033e1469143c388960f0a3bbc4010666298a3b5c5d51b811afe31a86be8e431c5439047438c1a194491d88ce8e7b206c77b472f904a4912393c13d016e3d0a35cc63b0d850a5622c86b8800f001c14a403d800e00f201dc007007504be003812e8cdf001c3374253800e094a009c00700251c8600388808e2b001c3f147138c3614da37ec63317711b0e1ef87fa8d7f18cc63846b988aa3132346d3b71b911a2608b93088cff17845e4465984be299c06588f48bdf536c16f922c8b3711841fa8a628b331134159458f87d6180a2c1c445047e0d1c81d450ba436235a24bc889121e11dc24ac78f15a9124e22c831d1daa142a163c0e320050aa630d8819121e49d465b41b9903223544878167143e1942003c00713a1052e323802281933bf446e40078d1218d435c80070c1e070c24b8495029603243c9843b0bde2194411891923c6163c546414b82961e4c064c0c91555052e34485cb0192001c0e18495092e1a24307863510ca24640dc859d0e8a478c54d85770552235c35c9253029506e600381c30d1218d43078495092e17bc41180c90d72045c33f8f11145a051c2f08974829729d44eb8a8281931a3406485770c4e06e432084912a12105c3d9875702b63b4c8fe814a82b7056c16385b8882f190420b44918c8215dc31387af0f6a1d6c20bc411082e0c2437887c88373124434680c903721a2431a86b9000e183c0e18497092a178424988270cb2212a249c689000e183c35c868d0c82116406485770c4e470c0ae93470efa124c705888b1036076c08b8598892715dc31386b9000e1a24307849313a6222c40d81db022e166c3af8a288927189c50b91e712ad124634680c90c4e0c2c52841b98d12001c21684330bc21f3c313895b23ce286a064c0070d8606e4064842d0df906e636184590df9032636186fd0d1a1a2431a86b9000e183c24980c90c5a160c7308e910b6e1e2c01940c98d861bf434486350d72001c30781c30922125c24a815d01920f5c35f81b9022e076c40c8e8d10f9032634486b9000e183c23b888b1036076c08b81b701911bf634487cf0df91b0e35c849121611afe06486888d73001c344820713a11a3654c85cb0d111a06313802b0f5d19fe00381c3092e) (ReplayFast.packedGroup 6 0x27be23289ce8d13182c6288c4707c6220c19f874f18f61a249e449ed86722aca2cdc3390b3527ae10589e784222f724f0c20716c9120624084249353154c607494b82ba3c7a330c62f0615020629489a9010219844a549d78bc22f3241bc5e1106d252e4eb8b4f0e8618d44a549d7800e2be24bacb4f119e2be245ac633034722d40d146619346198449ec5e11705198604086d10672182c31a865111aa473c922845f03fa05744ba88f90c8211942bb9347127a472c305845f12ca18d432888d5239e491446b8911151e1ee44f0866113ae33124bac97511f1278646b8911119e36f24edc5df0bc22db24ebc8cf29a2325208acf0f05b2090408a49d196fe233c5e649cf8672472a4e5c9c1074e328a126c05f0ff60b6c16c829b13120934011496992d216e21bacad3074e2be2186c6330345086e3e7821a81031b4432087cf08ca1f1c3ba830b0bee4a44366830d0886020475a86730de63c8c3b4842506ea130248fc577123d20a6107882889270814249466d88ba19b2096c625025927263c98a248713183c4fe41a38c16275a0c5c1a303150dde1c48376938f1114a4143bf877e391a4e2c0071695270e2338f92937b0ca47724371a41a0a5c23183291e1e10fc1b84999842626624d9c3e7136526c621689b08c5b116431649b9841a3cfa07dc4e501f50abe22282ae936f081c93741c9889e07224dac45708b230d24d6c9d316a11b4636889a98bc23c0a463c3df118d269e1d38ca68e4335c4252c5531aed128e25284a30e411b4629485e117061b444d1860b1146034c5dd40d188ae03424d1c5e116e9267e14c829b0a0d1b4666f86d10bc2267a4d0c6330c6a315a4cfcb9b173a2dac305899d88be02920f9c1f308ed266e18e8b7e81a30c7437f80d084471114111499788ae0c7453549798bc22eea470c42b1e75231e2168dea91570f6419f8e4e913b10ac95046d18da2083410a8b74906f17545be46b5885e1ad239ec05f24051b462f08ba48a5317845da447f8bc22ef21afc89d164908de2828ef2845308a44bc40bb849e01240238978816f2f9c11b932a800f001c05b9043000e02dc58180ba85ff0bfc899427586520fec77240bb8176001c6ef80b681770d7c4988007016e0ca414b843f241a02f413a80bb25b623821afc931000e02dc455864311be15ac21f8641241a3a5403d835f25b6265c4cd934686bf190429491bb0f72391c9a342239222088a1a8c6c90b710c5e065815d0fd9088e9cc873c816f001c98580e3000e0ccc21f8e1b04460c5c05e8007066610fc32084650f9e236c242924b2396008400a80b711c21c6218bc007066610fc23284851156001c199835f07f61004111847f0c821f3c05b87190aee1894378831705121b744e6872d0ced0c5e3e783fb048634dc39a8316816f02f44558ced016e05541a8447f800e0ccc21f9481000e100455c435f9d063a049588e268447001c199843f1c36088c00383332465088e0718007080222ac32182230ad6237c7fe8f6d20a606741834351962e40c2111c00708fe0ccc455864302ba15ac46f8ffd211a088c17488372105088e5808ad704462bf218bd3d50ced09d621f8329052e02ec46384630a5246ec1af86d104ea0d4418b802291c333b46ea838702a10c5e14d88e08103020418b435fa37609841af499b8eea31fa4cbc06324bd264e3a98c7c8a5f05f429749918aee2a724c7c6a51bf524ae75a892a8e9319043a4497f8e9e23ea2e1c5c3240524ae495872c8a7b1834307853c92d323f42dd4397847e0e5a037c4b900dd0b7616d84b70e21045616c82db047e090c20f898905ba04524b3c28d12d20a1a4a3c2891e82498227fc4e509fd24f632088db2222399a356c5e10d5924d65b185d718251cfe21282ff0e7e16f2496d4470b71062e0c58f5503523d9a450c6712779180630082fe910b209c40d89111e791bbe2318297087e477425b86ef0e211ba65a482d88d5b190c5d644b785b61ab416a435da4fe24b217fce2908490bf614c888485bb15f47148929004508de21a8433180505a6913835c823b13bc2718fac81bb13f406980dc800f001c59540a98baa35fa052c0d312c900ce31391e6800f001c0198e57115600cc00384b71d5202944c9887b052e1114152868f04961c3416b811d05ba02a483e84c71d520d542d182ff05fa21fc84484b921763cdc4509273046d047622291fa814b263c003c033096e190c3ea8967000d01fe32087050e1621ec15a9288800f0f040528f19115612dc222803311be194446e889111ae206c46a91cf0c861f5423582970ad63a5471d833d1d763a5c74982e1132225fc49e8935128a251c2168ee3238a49bc2c2811d08b2470c4518169000a01fc04c887d0dd2001a4cac9d315a5264e32191491c4126360a38dd48067038c25b898d1d9600cc1ff81bf028606f40bd835e931b12dc45582a5131a2ae42ea84c7047e42c427f907c931b00cc25b86430faa1c3c5e08930924b115422b8afc87774cdc95240339156263425b80a51156190c4c880330f7215ac46f80e3218225fc49a8ffd24de0bb45824033932612dc32185a11322029478c88ab006615ac46f8935128e24940ae83bb0b7d264e49884b71156190c4c689918aee1f543af86270b2d263e455898d8c8615ac46f90c693171b4c36384f8930f04ec92947358f72)))) (q (q (ReplayFast.packedGroup 6 0x43e2bb810e902727fc1eb83e7102634d24ffc395063627f61fc8e0e93f719646ac45c3866a08fc1ff85c293ef0f841b349f599b230cc2b8c3e10cd911fe4f2847708ae30ca113c47f068e0a6c7834225844a089c002410182022b0a2adc61d0e3d154635193d882030404a608bca849315c42ad41eb85b2092400e410182022f2c2a881ea93e70c6c07c45519586485c4fa8b7483d72ed42a88bcb02022dfc5ba89f50c462e9422c86ff085e185c4678915122e21ac4578bbb09fa4c8c2a78525012207ac4868447022e2e343a783e727f515464f98bca8a43184427e85510a41266e4cd8ba493eb2e941028b6293e7514c5e642b388920aca4f5c459038a0cfc4d949238f9e248a2f7d4db245a0cbc53380db0bde0a9c085832293a3185ca1749a79c5615ca4b5c43b1c61210620a829d1081254622385fd026e0a9c0f541d990f207641cb48f586564842080c101179521f60c287ca8203514c08041f7865e07da3f0c6191dc51ede226870b0d4e1eda199d17b09ca3f1a182c39b01ed095614b846711e905ae8b88be082032f2c5da810102d61c5c5e687d104a90aae38c8f2e84ab09545bf416b86662c7a097d245177504065e68bcb02022ed207ec0fd025d04065d2830516ea185c561845902021c5c0b58b8316fe0c74155416b88b2185c2178b7f13a23d4c37f89bb12362e348e68b6311220d1c18d8623088e17f423b90d10eda0f5c53382df0645040622c81c50c2e10bc3c9921712d62d8c7a98b8d068e269c444888b239e206c48881db03ba25443f08511178606bc5e3863910fa07f40ff810102d604ba4d3c445085e11dc1eb850f047e408a182cba515862e5422a8305242e2d8c1f089af1362407c048874f0df21b8c5c6430593a2246448d87eb11220c124cec15d0efa19a2346c1cb089601ea241c1870905173608a86430b9a1a324adc3e5085211ca4a9d1d10856115c51a492388ca122413548e1934e2fe2241c483080641323e2c85305851dee1f88b1a8b3f189c3d1859e8ef304545a546ef8b9a2712330c1150f4d0ed67938dc684d7110423281cb0f9e5284a6d922d226213041358eb527721f1421283b5296d15362a9899c8a5304549db4157a012055c195834101b6003c3ea447f868e11a41f8850f01c21dec133927c86ff2bc41d38acc869b09b48df4275919e3332139cde91b1104e644482a914d5047e2bb9132822b0204294410f8c4e542424840819346043c2f08081041a2e92040c10f0bc2190c0408007023e4b3c22089310aee18a47958841011244ca040c5e1022a02042ea8139178504562f090e9021f178456185e104ea3c0c040810f022a09cc1a682290c1618d432888dd1122235c40d8305974a2dfc47089ca845318bc22781cb08d619043be87491d761ca414e8305124624bc0c082a704510d3678182750c1618d432888dd11222e9422c8f13171909ce30586350ca2153446b41158c1618d41bf410f8c16178478186350ca223744488275010211ac321829704e601fc226834d0806120c300935d12b63a1471d810f0e521cac08a847f16ae2d542598b5288ff120c77a8b91170e1f945cf41158c4e00ac2cb410f889a01fc195846b0c824a24a3e87750ef252dc08780db01d61fec08a42738102178413a86430faa09ca13acf030c6a182c13a865108fe235c330854d9036254a23fc60b06ff194446b891113a109d604082750f9e126a13ac63501023c0c1bf833108fe09d430586350ca2235c40d843f13d62e5c5b28b8f08ba1f5c377896488ff182c781865111ae206c46a88b3087e02043a481570e3627ac5b2847f171e13f42a687d70ddf032c04886ee93d737a45b1495396fe0e9c5b14951979a38fc5d2448787f6121a45bcc290dfe321a3f9cf17217d1c4622580b106564844388844b052e02c425b46f38aa631ca368c0d901b60072273c0db04c20c4a1c4c25f253207da0d4c42d03520e244f28819033e3b720d4d1c5085a0e240d489e4893711ac32094d90e520c243e387750e5611343fd80cc80ff1134235832b052e242403f85f700023c3c37c80ad238e1edc0e9824b0eb2064203fc46b06560a5c03f9403238e02b4125895284e711ac320832b052e0a94754895129b21114484887b096e092c02f82d720fa01343528f77219642c42738272869b119c195829722261d243ea872b089a003c06d834100f649fc1a6824c86ff4d741bf41398662072c2bb86291e5604e4899809f04c2036c24d831286ff11040e58331052e02c41b8807b116e1bbc7a1810b0482036c1bf413988823cac09c82a686e302c41b8468992122dec37c870b00021fcc418805f01b60c520dcc43b0c1606e20abc3ef137902060ab8bb502ae02041058c6a82af02040ab88e68c9b17546e342a38672533a0abc08102ae2e0c1058c3482af1b44040868902ae0c2c31789ea82af1a245ba8689010227ac0ab848f13e5055e36880810d1227ac0ab845f038a2f343058793172a2e3421a833f07ba23043a793c9121e045c0028f43052602c45bf415788ca1d244e78bcd0c161e4c22f81c50882072c5c684351182243c4fa864d16fe0a4c002833d084a4eec37982a31e863cac0ab49f59cde27ce2ea8bc293d743f45ba480f8e9e203a344c6d1010208441058689061618bc5ee46898102082c64386d10102082c4f5859b0d12) (ReplayFast.packedGroup 6 0x64e0c993468bdb537460d434f894611f41a78c8503a6093467d81d3049a1c3c05a86e30bd710b46dd8e43070915e62b086968947306c241d35d03a511f623680828713046c6ed42d181b253f2151c89f0905074e0e982a31b0d0ab62b080f6853f1ee47758190851b0ce470d426d8aee0a7c4be875719d908662b080f483a711f4667842b03a636c410c8d5904da32120ebc455085611cc0eb888a84db0f8422a94dd1836081477a88891116473c40d869f1b920af41568d350fca370a10ec45504121b0a10ccc8503a636c423e8dbb199e10ac31d821929ba09b41468c1b1a6a057410283e70c590866667821d063611f46dd863b08562f2c1f58e3507d6082422c8dc90efa2794316888902ba473c10c8388843b074c6d8847d1b7618ec22c8ccf08560874a6e826d183634d410283e708e622248e781fd02ba0a32162c2c50af21c0c384875703220b4210ec45903a636c423e8ccf08562f2c10483eb08e622248e7821d1b920af43be85ed1a6911f66428ccf19f611f422b81d31b62537460d820503ce074c6d894dd183608144698cfa83af070c0eb43238ebe33b20ebc123067e075a178c56101e509b631583f304da3bc411489c284db1124235875d04d90b1635085790d021d6c39582d0857f4f5433342bd857a1c0c384897d056a1d6432342bd8c563bc435089630eba1cac17842ad8c8215dc6ea811703b6179c0fe815d268e1dd44be829f8eb633aa0ebc8691036076c0eb836906da17ac15e82ad057d09b63ac82c5032249f414f826d01c10a361fc83230826097c1978b31051a0a1c35482c58c560b1414f818480e7131c039440f9a9e15c46df42298e061c240c241d3990a11b4284808303a611641048ccf1ab210ac35c8dba83a7074c22c846d0a12020c1048ccf1b7634d421583eb08ee23c41b388891b92306c8e78229248a33ea0faccf7070a36da0e9c46d0a12020c0c78355081e100c21483e508b208240e284a30c32048c29b8e871032473c0fa81d31ab1128e207842908da142404183e508b2082423b8889239e270447b8dba83eb33040fa8ca0881f103c236850901060f9410484a30efa17b622c842908ee22248e78dbb0c7618b40ff815d01960cbc1c4c467071102ee227862f294e02ea251c46d0a12020c24e8dc888ff1864969440f88da14240418cfb081e11f618e8cce881f116410488d912b50e16955847e86af106418ac41f06960c5217ccc110b8e305a131c9532489020e0418db084970cbc4fe413387fe04ca119c44b078602c40f2892102621b42099c2550266271a117c0a103da06f20ecc6190709074e30c809b1d8a207443587eb07b20cfc1b4840f0729020e0418d8682b7113414b82d7242211ac484824b03a61cac394887b0bee08ba041c1010106056c1198c851b9a185c0b981d8846732141198d591b9a185c17c8c1b04c633ea119ccfb046632121a7c205190907660ec8c1b040a1f6a0b9c33502e50be6737844b063e02c46e188ab1a6908ce3ea82331836098e10287b28467444c6e48e6f0b8e370a0ecc44b063e1c4434680b10d061ffc0f2417384c60fe412f950f1c46259c36f823282b7020c6ec87170202333c0ad8c851b9a1f54868832f22aa11c48b683f907fe35644f58d3482b732146678cfb010637346ec8101038a0a4c18e84570c2e1e4c21586b5239a38fc0b98205121e245c60d800510a60d5c7f88d3501224582041c10101064d7460d815b190a08146dd863b049a3564235881303b1056e642935d18360404102815a84ab0cac14b873c849b11ac1958297089a003c06d834104aa49fc126826d0e560d3a041c1011b76020c642863b08b211ac667842b05f2306c30c809b040a0e9c39c88191036473c4458e691dfe3cec18d83d713f50be6642862f245a536c055809f23d252340488117073e34d46e180db0ea6247c17c8d5912c2219c4368871115e1f742908dc91b4607b44c242f987f217ba041ccfb1b76333c0418c1b09263212041cccf19f60a4c18e84571b7613f42158a9f0c5e48b4a6d91e9291a32140488117073e34d46e181c50c76034c02686110ea611f46ac8961067e219c4378005239e215c04188b10bda1e543cb820105f2164c0b2871d094511f631791e91a6a52346e1875307ce536c08b922d0122333c67d831d10a21be450a847d0b8e53e439687491b912616130806e92430cbc07841f9819607e40db491fa94252441d847db88d6373419588131ea6269c2228d348f6736ec6e68619248a473c4448827122238fc13f8ef50fb61be418d83d71df234d22e1c15d019616f43dc947c83b30cac14b8459089a10b423b89af0c5a15c4445809102ba372440d9211096e190403f87051a6a0ad46f893471b85056e64284591b76113430c8cfb248a034c41391cf103622243f087630122045c0ec85c31a6a0f9c6f889211b863564313833f284a1ed43d98dc90e0a1c2c3ab802b0c82247c0ad4921889a10b41f38df108e6370c18d86270f6a1ecc1fc87050e161d5c168898527660a320eccc8508b21134216847908fe0c6c1eb83e703b234d20adc15b23f9204e19582971c2a242439ec9210e79089e19a82268e730e9c40c91cf248a33ec235863b08b207f40ae81ff0196207c457809b1026356434f83e11b920e5472b831b0e520c240878dc30fca148469a87391b45)) (q (ReplayFast.packedGroup 6 0x3c5c8aa44a38066233224acb4b000e201c3218e710ef2338c191950c890720a45ee41e783ce20da23fc3bf19a911f640d80fc884706fc08b894b0379106e09f91610d3606d2207c11712710efe49e83bf124e0ff48f043bf927a103c20d820d04262f3c17183be883730ac1038be9091e2562207c93d081e30d431a860d031e106c5058cdf17d61164217841f892e17548e791c303fe03f440d88231116246c24a857281fb015c07e81da88372c143cc86430faa111c09f82e324420c7c38b90d10baa3c9a207c40f0b9633e2207ccfd127a00cc49343d5863626621dfc5d5185d0eee23287cf1c950e660d28906872f326469288cf1a710d4e3a0835287131d345f643858bbe30221bcc167196e02443c443739b6a30c46de436d92f636f21a5c5e117190386070872c8693172c60c43338bc22d8a188c115178d0be618e8be485af158424542c99b8e175c5e642a38c621bf20ecc42d0c1e07648e68519252d0a6e2f08bc284df172c5a54253891e221a07fc0ff04a509a62e589c484cf080c389424386da089e08b81be8337186c3c984310136066c467890f123200143f594ae83e3117c9e6417f867e10c4445817f10d238920f5c8610621074e30d87930272407c4f48efe83371bfc04d8d55119d05fe3c9888911160014488879a825b0824239402b867200ac6c3407f80fe4a8a015cd350056003c6e6407f8a0214d46e9812c805700ac18d832f07ce01fc471884902fd01fe471842908f2222c48892bd033601fc1f28dc306022f2a0cdc42911c611e4445807f1bea306a03fc42900fd05fe6428dc302fe08145e58301183500ae19c802a823b066c08e83328337137427484eb1f5d06167b881a7205d00ae19a802a82ff361c1048c84823f40840ce8f5481073f1c26b8fba8057003c6ec808300561f547ee81ad21a1033e00b8dfc80ff33ec1c28c8480ef0cd438b402b866a1c5c007c1d3001e49dc0e9800f016a1c3c37180cf031e074c0078105089a0e24387862b016a443c19a839305b2106c14d824300fe01dc01582a30e6a15dc32087cb01c31b3c2dc4077816a23d4a7c876912561cdc03b87ca80ff074c00780b50e1e0cd416c824307260a6414d841b083e113488788f50c56061403f802b04ce0f5401280f080ff1da415f80778bf614e2007c00f0436074a007c47f001e01dc24180cf031e241c0e9832b052e1134235807f1132061c44f80e11cbe1eb4418880481c3061c3fb407783a611fc007811f26ba033c0c78899066a038403b819a81c32dcc19a823f089a1ed43d881f105ce17c42fb875912521f243e386cd004501de067818f03a611fc007811f26ba241c9538b730e0a01dc3ac80e103d647f44ae93b302fd07ae17c81eb081e35f208fc00f019e063c44c81d3066a11fc241811f0337063c483823f089a316c5ed8c69189e217c4638603135e222c63c809110361d7c9018763083e293208fc1d3066a11fc11f844d0336189c3af8bc1023e0e6420c841f06960d2490187fb00be09a414493af0e95047e0e9833508fe066c5e086f90002033c09d822706e6047c164805f1c761f043dd89831cc5047e23f81d3066a2f0437c80010c4e033c901899f023e398a113cbc10ebe0cd443c850f00be0d2c3fd826928ed066e067818f0906241c007889903a60cd423f823f089a09bc3d183790eb21d7437182e705ae02440568423044e202c0af819b070e0e5c0bf86dd15690e5e13488db131217e43208ec884df033c0c78483120e003c44c81d3066a11fc11f82a500ee3bc437181f105ce15142f885f7012202b41dd81530042236c0bf874b044e057c82590491eb220f445c9056844f34fc42f847c82ff074c19a847f047e0a2203bc1d3066a11fc11f800f019e063c22687050e1605fc03b81870776190415a864707321fec20c83bf0e960a2203bc0cf00ee07ac2e88dbe80ef41640e9870b0e0a0ad403b41eb831e1724432419b889a0e5c1dd904c82ff003c067815f1ab1003e23f81d302fe0cac007900901b60d020bfc0cf02fe444c731417f819e063c234847f068e074c22684a3044e108c14c817f0ebe2f040cd82c917164f141cc87fb029e04ec00e826f125e060478280f082ff033c23f846903a6120c251822708460a6414d83470a6e398c320877d12be24bc0c0817f00be07aa29bc1d3133e0a6421180cf031e11fc22682c917161ea43d18e63073244cc77480152485089e23481d3020e000437c8b7b044d128e19a81d282a300540a8447f83a6086c251847f1ade120c5ff8619019e063c3a88d110bda34fc19f848317fe074c1958297019e11ac6ed85371032384c62d447f8946120c2f680cf08fe376c69a833f08aa128c23580cf031e1d440e9832b052e4a142f58e13111111fe0678d0317e6352442f847e8bdb09340e945eb98d211fc5ed44a39b0e36c467d8d3508ae033c23f84a28a4314847f387e088fb2fcc6a48205135d0d3e0ba91e483eb01a40de40cf83ea033c0e981050f9e361a0fac1d30436020a094c337278d033e1a7847d190a17b4102842d03a6113405a870f11ea142442f82a50bd633bc5038cd913ea18ec1f089d303ea18b4444888b02ba473c40d81ff019e17bc67986151dc6076c094803d100517be32081928bd7074c05a870f0dc617aa1c2c3851b7517ae10281d3089a02d438788f50bd5) (q (ReplayFast.packedGroup 6 0x9c40d2814f0d5a4a9c29e89db0c6a425c1aa803901463ddc03a90c701ee150427580cb00963b3409d815d206a07ec0d391cf16b22de41548bae80eb1604051854f00ea032c06d87ed0096057476640759eee1424801804f2162139403a40af86aa00e4138832f029e09c42b090c7034a0d5401c85d7015e08a45b788371ce610ac22c864b0c8a03dc07c80cb01220e3449a42298af6261a0a7c27106aa00e4321858f029e1a143ea844917821d7c4ea8229053e4a242fc8cea829f163c1aa803904e2190c26f87d508d611243af89d5057a0a7c19781871d9a0d540a7803889bf163c1aa803904e20cc42b581871d9a02bc26f40a3853a036428180a3011d02be2b080f701f2036c057431581b60c520a7c2d109ce012e057801d029e012a2f5c6310d7d15ae1aa80390c8615aa138c355007224c423585eb0b962d2c13885770e521d84184416382c6058462845eb86aa00e4321856b04dd175e23191b68b1f0d5401c86430f4e15ae15e929b0fa9121e307860b16b505ae0b5917113f2442a188c5cd0621108e21b860f03b50fbe36e86df00450eee21e848686eb0cac14b84451c010386306860f16c902065b5869f172100e62e58033807200cc23f8c810102082c5a580e1066e4cec5e340e19902081c105845f038a10f45e383fd01c233346e58c190f264f4c09f91611b5a02441dd40e19902082c6ee8bc6810300cc01c8081138a0cdc99d85ea810311fc01980391902117c0e2843d010217ac1fe8ddd199a372c14987931376306409f916101220dd2040c47f006600e464080811b5a0ff422f863501c2377460c84231b950dce2ef8d9e810300cc01c808081c348dc5a540818be203840408b4b0c86219426f8561091619fa040c7cf010103865a592371831020695387a6807300cc23f803901c227bc1b9820715a6142404083fd0982001c22f81c5087a04fc8b08091169e2be43c983bb85260dd646784390dfe0b0a191cdbd1376330a070c0390066119419180e1139e001c4ba921f06e90dee2848f171036244456983a7196e2bea070c03300720c8c284808107fa175c05580e086e727bc5754333937630a2191c5091bba020201cc03313de00e2164c5df196102ae09f9161013e02ac0f681b4807300e459d429b81fa07f201cc039131a5432070c7170c86237c2b587f280730eec01983230072045491b90fc807300cc1dd832308fe045491b864100720cdc05a8f0f0536034c07088f885370b24320811501c218d422f81ff126a163c14d42c9822a190430180e18aee189437885770c821d8415a80e10ced00e616481150c820c8401c86250aee0ccc06989788667183422f863503fe209c4b5833285930454320832113ad00e616488371d8200e40698bbb06e6303a01cc43905261e4c22f8635038a10f40ff88271056473c40d880110b20cf449a83250fbe163c76283ef00723542191c03308fe23943208465087a24c4003811501c60c8c7138cd710c637541bd8cec8c07045432083210c990eee1dd860318d5185616f81bc8c07263446643bb877600ca108cb7704222f7a1ddc3bb0c06045491b85fa8c07045491b86030d3a04522fdc9e716e90eee2fd83bb259e0454301cb75190e2f74618897b18f517ee24788cc8587243c48b800510a60cf448182c28be317345d945efa22225a22f6c5d50bbe362a2ebc31f1389163e21d888485eb177c6ca40ff8baa332a01cc91123c632dc34c87930072117c0e2829301260aa440086fb05ea1ccc07f45398c1a183c5ef44958c1e18245eb4483892636e220fc9a918190f564d281ba86db18343048dc68647034c5a041a9834a06a20f3c60d0c1231f20d4ce7127a63aba019c4950066079c1068c8103ce084c10681a917b9079e62e8d83040e30040d4c44702361b6c08a4033892a11fc0f384830c6a117c0198d8318322a5430781a9085a0c8c20f8dca864706a45e3842d0c6a17546e0814713b2355c1f081d9a87e18b2019c47f090612540f38033064614e4216845f0c6a175c4bc8dbd0b1e0db42d08da71a9a07641f083d48baf10b4307845f248a034c41391cf1146206c2a991c5022e125c2c78dd51b65163e0d485d50b1d14e622f8c1d085e125c29bd1cf248a303a191c47f08be3624600860d0baa35fc4bd80a58e4202946bb4033890611fc24a81e70a6e14e40d485d50646163c0198114864706a42ea83230b1f36d45e19245239e168444489d31aa114e62f085d516c600cc60945378bc217545d280331afd120e640847f092a079c32184830faa317422b8bdd190e444c62883e113a626c474c888b111e1d1463d881b117e15dc3ef811726f614d6635830d18e5128e08b9252890711fc24a81e709460454241866318ba115c5ba8c7b0b1e2f72241c1150a0231741918b75090631ea0f3c1e70a6a069418f85d683cf14dc0f385391b0617ac9e98dcb199a03446d645eb8bc22f1a29cd4df0a72175e2e68bc68a73537c92387a683cf1b6c29c845f022a491c4bc9245239e22240f389971336175c66445398db604549238e728a6f14dc6404535863e14d229bc6db091e2dba29ac1a50229140662e831d185112563218b4b000e0cec40384950a6a3abca6f93d30a0114d623f84951696001c403864319c600cc5758007100e0cec0718ff90baa034c59f45198baa3322280c7170faa) (ReplayFast.packedGroup 6 0x2c3c1b3448982722bbc58685530911124e01d8b2b00762b4c5758af902722d042498b05162a17545a28f85169e09b413744b38a9a11fa241cd730a9a338215ec2bd19b6491441294d0857b183c2f882bc881f182c2a6424b987e0c3462041d39f0a339a0b2c31d04fd055e0ae862c807700ec0b281d302ae092c6008cdf1ae2183c2a68d768497055c0e981650076092c6008cdf0b96183c6c180991aee17c46b242bd8bbe336a0abc1d302ca18d401d824b057a183c65681570146172c6c186090777177c6b24361874e35c215ec03b1801074e0b2803b09bd059662e803b8496094c29a803b02ca183c0e98c8d057a32f42a68cc2857b183c2e58ccd0132330c2f88cb283a7092c1298535007605940e981a909260d846d341d38b96177c0e98099090633e20e9cce50926364a0d4ccf119d222d41d3416597d62f9429b899681331584293403b8a6a116431a8253049604e417082bd035210b40e98c9913e232f42e58ccd13c6328c1ec84b30c5a26bc444888f02ca02648e788bf03fe0c3401d41d388b2172c20781d30776278c2b58dac83a711640e283d90966074c1b3888b1b6636b440d91c5022e2642207c1391a4a15ec2e643bb9a96353445a89ca83530af429a825302722f945f78c0d03520c3460742bd84960af405185cb199a18241b9c5df19650af631580a30a6a094c125864506e6172c15e8dcb05ae0eea15ec6250aee278c9298597022e1d1421188fb1036222c15e43bb9b3e183c31a8dcb077636e21b9c42d0c1e116413683730ac20f9c77f899901220c6c2078df886e7172c1b943bb92820eea322c60f0c6a04e42bd86510b9634c43048d1d0aaa34a2318cf85183918ae051824b0b9630641c286098ac2375427984b9024d14d6129824b0a6a14046148bdd136a39a449c8c6b0c07045c2e58dd5190114d6129824b18522f743018c6b074e206c46b85348c07180c64382d712e1180e2e5826d190117e64f18c808a6f14dc44445f188be034c2aa89648497092c05445d78fc649120e9c42d067e074a2e6c30d1a51092e28c8253119a26042e285d51b6a11644b9849319ea10b422c91c302ba173418d824b13320f646a845cd88b2124c67a842d0c1e26dc23c854f1116206c0ee8091065e03d22e2c1390b1f1754697457b885a183c46a88d711ba473c40d88912386076c4f2815d022e0f5c0da41a988b2235446e91cf1122470c2598a6b02ba06a22b5c3e706cd14f61868c6a82572f744da8939025631ea281c5d5188514062808c3489cf139c6548df1191d139e1d384231ad604ac68444df840e300225bc3e11a09129609c8c46835306a412589c0892b23846b444898c1e2c34584809b042653d43f0448789fa203a0cdc2930386066a23ec213074e349217cc2130965074e1ec81d2855304e464c41a985f22faa09cc1390352183c304860b055211f4243848f034a2afc1058ae4890f04e40d482a9090e1224070820b0a7112263219231120d121e304860f092a082c5ae447d8b9a2d6c2478bb0855304e40d4860723d2183c30682a908fa121c9188c1c890f06a430391e90c1e300223ecec108fa25ba154c1390352181c8f4846d04a708341df41a98272094c1548e710552121c2e681a916e9121e15482530272190c1cc42a983520aa4243848f0db631da243c253027206a41dfcbdd042631720a1c143037d094e12981a91345094e0d483fd06aa0aa4a52825300650aa60d48aea84a7168c8f08c76835304e4103820b041a094c1548b570352123c08a8d7a855304e410683bf091e094c154848f126d0efe09c848704a704e410583bf21fa123c12992370cc10efe1fe8eed077e0ff409c820723c2304a1dfc355077e52942e28032877f12949e9813f1e8602442448f1708ca485418d84b715f210e43cf891710a60b041aa829325360efa25bc489169d129609c820715a5122609c820d041611f424494df1749122609c847d090f081c1068c0088fb0d5423287cf091200e489892ce82730d5409c803887771554328437f921e24648e787eb06fd0e3640d837086ff07f41b8d1cf0f2607140ff822501f90c5619783ff068e097c7048b931caa007406c829d03ed0b262e58d84857b30744e98d5a827304e4768804a8273012c09c83ff1dd90aa636d8eb2854718343048cca827304e428c429f8b96205209cc139119909c62e58c808453235c40d83a718d5055e6b883a71036235c25286508273260409c804b02ae11642ea85cb1b82168415e8d5113ee36a20abc13901521f3c1dd41398a3223344c08ec1029e012c2d0950d294a193494984370c6a0d54025818f08ba02a409c91cf03fa07fc79d85d511162a2423e414f8b961daa09dc919117e0c32057c5d5059102061bf8b248097012c1aa80390276190c04081570fb102060258355007204ec19580af052e01d408a8f0305460204058920281030c440a780af090e0204328414f809604ec1aa803906e202bc0a780e10656111403a81151e060a8c32888d511ae473c138822916e909c65e48de916bd053e4de84630656111414b86888103235446e91cf112202040a782298d3e2e520a7c9ad16d104ee134804a815f012c1aa80390b9a1bbc03ac46b1212111419580b500ea3c3c03d4075888a0a5c19580b501460dd416d84b7062a0072025c52906aa00e4138832f015e))))) (q (q (q (ReplayFast.packedGroup 6 0xa1c36581f524c1076619c844313aa093c00b8015008e490a0a7c519029e543205cc0b91879055e30a81be829f00ec200803b029e48dc09c826b0e2e1c640de85d51b8e34bc793874f0b9645a46e083dd02fa040a0a7c03b0b8a053c46685d5031a304c2008207037a06fc0ab817d022e11744bf8d52831b00ec20084c10075055e1038635037e06f408b815d0dea108a07fc7531b8d03661ee833f048502e65ea8c6518c21ef470c409f8212063201dc09f195a00ec04f8b2a80df127c6b2403b81b2027c05c803b0c8601bca4680ff0e2e1f5405790d081ff172c2a38d6c80df036404f81390c8601bc38c894f0faa4362037c09f017200ec1b0806f1ce9036604f8b2b013e02e401d81390c8603643cc81570dfe03fc2a38719129e0efa07fc09f01b2055c4678917115e243c43886ff007604e47598141253a06dc048869b0a7e34f462b8d0b0fba35d206cc09f007603fc06c85471101036607f809f017200eca46806f01b1055e04f80b91ae103fe04f8361059102be37f8d88813f077405781d9041a027c07f815708b2083447440ff815e027c07f41dd815e027c05c8af282af0c3457a40ff82722bba057c1d9013e00ec05781dd02ae151c7c280fe82af04e4814820d0c6a055c14f41dd827240a422c820d1936175424b8c97239e470c0ae82a6815f00ec04f80b9291a0a7c03780ae82af05040df81b707ae055a0eccc29013f0eec0ec860b013e02e409c8b1508b2083431a84de83b3027c57540d182fa479204fc3bb007604e404f81d90c6a083422c80d103ba233c1678743121e0c6c2a791cf03fe032c07b41dd885608341f389e5111e22fc1868dbc81a3083431a8d39044e03443a18131027a11fc2a786d12581076601d83bb03ba0a8c467891510d6076415383c10e9e47940db882118950f0604f813900760764153871907760a8c37f80b90c861d341dfc7170faa46e2153c141036d0a8e04f8c8683bb00ec09c81d9036e050428141d98776027c09c803b03b202e4321817702f60a9c9ed82a2813f00ec1dd860b03b202e409c948d013e01bc0ee85d5077e155c2a98d8e877f11641068635120107762ea85df1a31027e01d81d9291a02e40ee806fa9b648b41cf9503013e07b409888c9097213cc27b8a5304fa01ba1ddc1d90076151c09c80b9077631ac1df85d51f0a36aa1dfc5d51a410eee0ec803b0a8e0eec05c894487770eec01d81d901725234a6d9503245a027c1cf81ed08b2083431a842b037a0f5c4f28889239e07fc06585ed097201bc13e84f6877702e463542f18a6608a20ecc42b017200ec09c814f02820bc41b085cb253a02441dd8635041a089c69983e703b10eee6418c27119e245c457853f18e1089e22c820d044d0db622b8c3685e302e409c83610b960bc4633436782824a7434d81b686c300eca46814e86bf182c2598d2a85e31e046d742a38e321c5c64387d518f61d3497a422988aa11d2113c8cf0dfe243c2ca91cf07ae0f520f3c6ff1b95046e4a7884e817300ec08d8547017209ba08dd50d017300ec18080b9015103663de85d31afd02e601d811b084e5374059830101b2079c31a845901720a8c11480cb03fe25948e7854f111227cc23c40b98236109c8fc813101725374059830108b218d4113860d0452032c36881ff104e473c48888890f3a265c67a875508fd089e22c8635044e0db411480cb03fe473c444899719f908a6079854f252e0c6c07842278da203cc2a780f106360db44dc41e780760c04a6e81e701b247e409880b90166089c2808c87027231ec6238755136a327a113c6d105e207760ee8c6281b300ec18094dd041a079c08d842723f204c408b80b9016604e411386d10a0208a406c8c7b188e1d541f380e8845308346434227841a0bc43de81dd8ba631ea06cc13911d61e72040c5cb1a1d00ee11380d90c1e070c040803b019604e44d0822903ba1c844b286510fda102c22e88d511ae22cc40d849509ce0d846528c9d09fa152c4f1884b0b5632aa154c50b0ca107760408b2b0102268411380d9007604e46568d131aee07742a785551aca17541548d7e83bb10dc307865111ae206c0ee81db1be2024408b8d7f0b220eea154c4f309f602648d4422981023172113c0d90257081c1df40d99802020606c8081042618d401d80cb08b207fc8e788891dea209c40d91c507ae089a06ccaeb010200ec09580d9042618d4065845903fe473c44488270c1e228c09c82291e26324c2a98c9484db32f42a98cc28453206c109845902723c4c23e40d9842618d4065845903fe473c44480d90452084c22c8635019607fc8e788891e260aa2114c21308b2265c789847e81b3036410984590c6a032c0ff91cf1112084c22c8f13042604e4322858e825702040958c731852084c114853c82570204136850104da1294109812b1c72222c40d8603238909b6109860f0272311c1b3888b111e206c48888bf238a3b8c6f8811701220d7c637920b0b9631d41368c7086cf04e462382f918a2172c2fc88cc86bf18cc328855518f61644631408184a62f7431a803b019611640ff91cf111204e47898bee807700ec757849306ce0d7c4d08acd0c1e194446b881b01010d9e249803b1d5e04e456983c108b20d9c75783c10c6a122422c86350c1e137e46f89008783183c1e08e7f29ea2b1a1b3cb3715ea) (ReplayFast.packedGroup 6 0xec01981930152026423580d304aa084c6248c3905ae274c94a824a81a700ec4f180a50b963112052c32b04a50266008803b0066056c623401198ba02a4307864304260f9c2ea80d30faa0abc04c8c7d0022312a051c32b016a028c0ee82188133034c32187d5055e064c054827101320292069c0a9007600cc14b832b07260934052c21318e63144151853c8067029423f812908be02a41038193007600cc19b84650342533c90a80f501a618d4103860f03fe2594413854f1036232c07c40f586be349a019c03b066a00ca069c0d31a5100ce05285cb0066344c052847f0252172c019845f0c6a02a41038193007604ac69280b50ac203d4065813b03fe473c2bf8d388277064c2b08697007504ae0548207051904a605285cb0066311a052c0a90256064c01d813b014a0cdc21f812908ca0684a67848507ae074c31a8207086636f46a68da70f261d3c19f81b911f6512417741d3840e49142078827243636ca052c12b0276064c01d833501521754103821b1afe02942e581d30ac202642458d8483a718d4103860f04d61c8415440a5807615e4054821b08be081c30780a48277064c09580a9040e00ec0e983370342533c6788cfd027633a20e9c12b0152074c19a803a83a7086c66f412b807607cc09541a1866e02d40d0412b98ba04ac61a819300760cd4054860f08ae3c4c445881b1e22045c44788bf07ce3bfc04885d50076074c0d0865104da14f42f5899118dd09b61368c5f18ae315409dc13b241509b622b82a71c1a31d41868c6c83a7153c37980f9016a31aa0c9c5df0326074c01d8b0304d90af63dc85bc84db318c1368d650c6a1ef4054860f031e10b422c8da50baa15fc1bf91cf23c6470c3c78371240a0762136cc631aca02a401d832b043711641f3818c83a7177c0c98c630c6a00ec3de8297065602a4307824d02b60e4c24c865111ba2244a67909103b235920c9c9710152177c01d819303e60c5c103835503a60be4848821b057a359a10dc45f086618d47c2826d01a60bd20c9c03b0436177c0c983178b9600cc68e41938bbe33946b2897108be02a42ea8433007618d410385df0c1e25241f385cb111e18b413688bf02ba034c3288d910c82363c0c9849886170e3444542bd857a357217cc5d505f2357c2e589e31ac10be67c285cb1b3a278c6d041d383a6336a172c7b912d90b3e68989d31a090b266a08d7f2952189c2cf8e64855f444c13842ad91ae24449058d88825704ac05442a791ba224446b891124160db4789412b83a204aa151d29505f10a7e78991eb29a109b61068e7684a70fcc15740a9807602a40f9c465249502a601d81f324b2094c054426b890635e2129c1f3007602c42588607017a49649ae8233063e094c135829f08b20a8c153840f1b7a36d413687550a9e27cc64f42a799e233f467a8a3f06190a8e6748db31b52369c39792bc853f11fc692828d881e34a2135c1f3007602c422581e5022e12c4303935d063e094c6238723190d07ce600826b17ba07cc318426d8c1a1e4c22c8635038a10a445189b90ca20b9446b88dd100224444488a0306b227920f9cbdd04d6094c01d844d03e6182c60680b50e1e23d413641f3807607cc136cbeb08b2303c4b9924483e7116431a842906560a5c1c983e7083e07ca135c25317ba09b4606826b17de04cc01d425592120952136cbef007601d401c426b88fe103c60742538076094c92c80a904a600ec92c820d1199094e1298c0082b70cac23581a91212056c36886f90e160d5c00091f0848743f42fd411f8332047a096c459025908a6309947281d3007c0744227885208a20ecc2051de906d63568ab4835302b41ba4129887e04a201cc355007100ce1aa80328227044c1a941a388d619620c6c42d1331053e369893281d3009c1d440d9885203a201dc1b50c6a053c0d480d900760fb40d181d90272063464c88c1123222fc1368650831b063406c8cd083b3183c3058be2834706d431a81f503b2068c307814f0c4a06a406c8afb0916153c32888d71036244412141f58076053c31280d90b9607d20ecc1390076053c0ec80d906e507d61858ccc836b036461441a981b2068c1038c288347036401d814f07da2f9206cc03b029e0fb40fa863501b2081c0d181b5035210dc30788df0ca23c5c46b891106f61e7c59e41a9829e189c0d181a9007506d60da81a303ea0364103814f169e25ec13741b58346053c01d862503530c2c13741a3844e07d406c82070c6a06a41d381a3064506a601d81f5029e06d406c813903b2089c103860f0c6a369c6928db31182243c48c91cf0fd622fc9228ec50ca206a4048854f066203e2113c227007507660ec807e83bb182427991a909f503660ee814f00760fb409c8bef29a2245443583490e9e10e44f189c10802036203fc56100fe0ce420081570559077601d814f07da30740a7803b07da189c185834883b3110c19c84012452076414681dc84870de44b541b5836a177c59941fb8742000a0dac03b03ea18d419c84010486183c10381b50a9e03e407b809101963b1440c91cf03f605740de41b5840e183c31a865111ae206c2118ec5022e02440da831701e1090e01d814f07da0e120fac1f515d5089e3e7911683eb1294218803b029e0fb488b84010f9e14e4643874f1182245443580d918a2278c13841dd851e)) (q (ReplayFast.packedGroup 6 0x72c23580d90e7d04ae0bd898481b31df44a68568816b012c03d8b4b0c460364225847b022e00b4010801f265e0f0c05e81e90ad22534464877d07ae04ac4928b15169e02d45a2412b96122cb459482291631036603d8b4b009600b42258623017a07a4997863d12aa007c03d8b4b039615a4283894d0972053c27b823d0459029e21482f080f701eca7085c701b101ee58a807b2992012a03dc07b009600e431f80a724b204ac575874f02061f7443985cf122219ac78b92b48257012c01c8b4e8253185c7a9407b95d6012ca788b2b0c7210a403d83e7025207a40534129882a104c22c83f9295604a418d91cf23b104a6233825f07f20f2c1e6815d0f72483c100411b800e333a08ac0071b9903867358e110759035e0038c8480f7035ca70807b1629035e2e3807b01ae0366003848f1685035e0038b128193001c69a40b5a57a2454435875512c210d4424836f063608c4a5f8b208147171c63d407b95d6012c31f80a300f6029c92c846d100e11643cc84211e2e173c33540a78b8e2d12051c04b29922caa04cc0071ab101ee03d8b4e8103001c67d407b80960d5401cc7cd0071012e0038b4c80770cfc1ee94b2807348b4a4683b129421aac31781cb0c7e4f8ca7c91b50ed207249548a2124d100ce0038d868023255c2de40078076001c01c8643025e00441cc8032800f012c008800700f6083410a8b6680f7012c0088007007230ec1058b868097001c01c8b09041a2b6201dc03b0272064c025403b800e00ec0038b14807717840088b8c800f00ec003803900f6004411a407b8072001c757803b80f6001c04c80391ce2113c317847b0282229c01c8936800f178400380110076172c0408b75006600444a4888b103617540518bc716c6183c78881171ba9028e0088bc28103001c04c807a807700e400380111749001e003811500f602041f380bd007648b405394db08522ac431a862d02ba175455f80d70b962d2c55c86410fcd020608a8007017a028a003c115000e172c4e2803b110d001e0038f190b962d2c4e2857700762ac455789491116206c08d4007807209bc003803b174901ee2f0803900f603840408243017a00cc738408180f6020406c80bd0065020606c808101c203242e5807b006602d421a860d0072190c3a794d11ea60a7c1f389151236114c203886b11220dac202823106360b643ea870d0e0e0c245b840c9806600e40648b5681c3004406cc26900f5020603d8193179901ee01c86430076020403d80e10066028c48385df016647e43a794d107ce1ef408b856113e60362070c03b11ce020203dc03900f5020609480330266183404080a30d161c8a051c03b00722e92040c03b0072020401c80a3007600cc09980c91f0a04ea064ce19173e172c4bd8ba0814700ec5628ab71f0a2ac2040c08116ad00e601c812f002200cc0c680750696178401c812f0066063405a812b06623c3c21f8465052e109419e82d504620b6c37c9277246e004407081a1086605cc05180c90e9e0f740b441a196ca2d541ee8435034105ce0978011006648dc0c6927702e506863a7816882571194095872b0699063609780390662533c0978011034217840c641a1825e00cc91b8011048604bc0199237002217840b9c5cb178e2f345b18e1912f62f0a097c5e1025d04a601d8ac2822b04a408a826e825f04a4561412b852e0ca421f91dd1e1e0d72094c269007500e62f08129025600e4008892316c504ae2e589c500760c4401c83210c822d2a094c5e1007204a401983210c8200449db412983a2190c96881d102522c1459d8aeb081e2d02094c0390f9e190c08281f525a204a201cc5e1007205cc0958ac2807304ac5c181a1025600e45c68b750486534448791cf025d06865e6812b8256064e0088268826700ec5e6412b8256064c0b9803b11cd04ae01d81a1025604cc08a8b63246e2b0a0d0c03b031b04e45c64133827604cc0c641938076090a0c6c03b170505ce91b8032827700ec5ba413380762eec9228df7179904ae01d93b482530c1c163411b89463c42089cb450fca2c8207ac1ed299a0072069c5c7178503261038bd08147028c4f08210815312fc052c06701e1028e105821081335374019408196a23e145b2407b974e08345bb40338a52004601d80331606004431a80a9040e00ec019832b0c1e01ec0408099088a01d4390865104e6235a04cc07b0132020400880a9040e064c6c485d5014615842458d7e814718d4103860f0e42194446b88dd1222224490582ce81330204019803b00f6004405482070326190c05287d501321584051811a8133344c103860f0c6a1c841568650810300ec0198081026602a4008803b00660cac04c4081807605cc019407b81520044103803b00660a5c195860f089a0e4c235815b049a0324390807b19fe020422e8ebd0c82126c30085c312c901ee0548011040e183c31a803300760cac14b839301921c8432888d710d2206c126815b089a10cc2ea87d71e22024408b8f0f05aa23d403d823102260b22064c03b00660934195815b002202a404cc459043612dc0c64011807600cc581803b0066004404c813318750266008803b00660cac0548213013203242818445014a034c4e9888b1bd2321a069c5d5189503260548213002200ec019829706560e4c126815b0496032461c40998022) (q (ReplayFast.packedGroup 6 0x2f948a98c0c848f179c9e7424387d600ca116ce53054200720a5c247029501f6222842510fe01f4056822c846b035c0988205006508b62098aca845710bca37421b810249140fa41f389c2086a0e0c4e31126230c10840c98ede468a015cc4700722fbc01582051a262c5406481f3262500ae01581c10459043e2bb86210c7a1974248810f0c0a1bb420b82b5045649a43679104845b2c540158d1300722fbc0e280c901b218f4a56838b1a5e197c32d8d251a521594310863b1a3a34e42908091046a1d8c2c289c9105e34a431d802b1a26116411642359a5218ec0158d1308b220648e7822da48a07fc66a80cb124100ae0f9802b162a03241fb863f00521c7c1c58d390c3a1c5c2c482ab1a5d00ae06491c91629001e003802a801f001c0074101800e040210dc0070ab908660038d2c842b001c6ec4213800e4902108c0070bc908360038d448417001c6e44207800e358a100c007179507d60038dba83c3001c6d841dd800e370a0e9c0071b4506360038d1a8073001c69a9453000e34d4a648d131a72116431f8039171a074c1f58e991a5e078458a4039800e34d4a64863f007207040ee818c83a7001c69a862303ea34c431e81d30cb507d60038201171a34d403d81f50c7e00e40eed06d03b908060038d350412532468941f5800e34d40e98c4683e7001c3e88d3483a71f440e0418d800e063469a41c1800e34d40e981c10072001c0e08b151a6a074c31184b11a7218fc0ee93db06021d9c0488d25072e16242a78617122e526469441dd800e34e469a8623096232646978cb9121e245c45781dd0b8e34c20eec0071a72184c3c981c51a6a4cbca3f854f1a5234942c4863b0a3d07060e98b151a262e3410481c1000e1f3469a41d3800e344c69a8bef085a08140e98d2f03ba2e341f588f113ca34c444581af0f9a34e20eec00703a634bc6898bef040a2c5469a80d90f9a278c0ee8d3883a7001c6898bef040a2c5422c8d350f9a34e40ee8bef1a263a645648c3107ae045c5c684ed01b107060038d350c7e116469c8623096232640f08d2f1d32070442683d707c2243c18d831d1a0a473c66a81d3034507860038d350c4612c469c81f31a0a0d9c5c683eb03c215ca0f9c0071a6a188c2588d39085e3cec0f0c88b122251fc1cb41dd800e344c22c8d351a0a0b3c2b883e1111634c474c81af1a5d074e31d8d28839317445a541a1834206e6107820318b90686600819384122f720c6c62323d200620b9c33501f100463be801082db18f42ac416981f203cc1978024829f1a9481c413b885a0ef44ef413988224f72070c16d239e21c407041338b8212fc73681b68263001c60d40f5840a175a06cc0d9012e03d46e583e71832482c48d889103b2320207ac007012e03d46e680f5012e18fc2e38dc70ece04ae2b285cf1b4903d606c80f50256001c1f3920b123622440ec8c8482570f9c07a920b123622440ec85c718f6187499085650b9e318a07ac0071836038e07185c71825038e73e85650b9e302206ccd31000e036469a40df840a116430d842d03b218b4185888881b318fc06c87670aca173c68e40d98b8e34ba061c565264102f663d82051825025e0039453001d019604b8c430e9a3122016c5d918f5006603d8b4b0096006407a863d0a8e1c640168b17017a0192043c17d0e921df428b40658e2e3c5c8c68fd910ea433200cc04b010e01ec5a5863d0ab2188c071846b0396019400c817b247244cc2be85b30f961ca41f740978e9e264a032c04b010e00b406f807b169618f42ac9315121a03d4311865b01c60b842a387190e2e131c0e5818f162e3c5c09580d923563f643dc81b3236641ac359805100f21fbc07292c5012e12d489791a100ca48e4254408780f62d2c02580870c7a151c05ec66b0bb22d12043c04b00f62d2c311932f0ad2012c311807b169602f407a802d0a8e0064043827d036611ec1428411082a0c3c4038132810f01ec5a580bd003205f4025863d0c464cbc07a84f1005a196c0df813d03da021c3b68415011e141442e86df0569021e38b81cb03c24a34043913305fe15f43df823707dd0066025862300f62d2c99784f101ea00b431e865b0e2e16ec2df85ff0afa1ee43dd877d00321db437b83ee817b012c05e807b1696188c098401980f62d2c31e802d036e04f40e581e1003102f607a804b00f62d2c01680bd0a8e030c48681b301b31c6438b8b171e2e474a061c07b169600b4025862301ea18f432d80bd02fa030c235884101b206fc18c87b902571c6438b8b171e2e46ac3c3821681b3188c03d8b4b265e00b40e5813d03c24a3417f40c3839601ec5a5802d0096188c997863d017a030c0be817b06760a3c0d9847b128e0a2420888fd0f95030e02384f7251a16c489940bd81ea012c03d8b4b0c7a188c32d80bd005a06dc0de813d0282030c3b68411082a04e40958319003a03642ff808e818701ec5a5804b036e050409e80f50c7a02f401681cb03c2030c04391e50e7e11ac09cc807067604ce38c8717162e3c5c8a841318ad24cba097c31b1c1e201a07ac039009502d63dd877d1cb9006600c80c3010e1cfa016c02d089648a405a40d98c820af205ec13102ee06da05ac02d0e4e01ec5a5877711e6106407a80e305f900b605a8297009601ec5a5863d0c4600b405e932f089601ec5a5817b0042) (ReplayFast.packedGroup 6 0x4041078192823f066408f81a7032a3d620d7c0a31b8103ce22c8ee303b6024408b81f901e5068e0518d9e82f317d499a413f927e4cba050c2990142023c28282dc825f01ec3c9800f020e458409f831f0122085408d8293119e10e4161406f840605e40d1806f025e00a4104820307ee30047568d828347080c0378209025e371460080331b06188ca49406f825e08241018107034630040198d83091e111c3b68d7f01221f3410480290066080c6009217195a188c6c480af119e245c45781af0a9e15940378522835f4cbc01941a384061f440bcc131091e17740ee412f8052082410181790b9204ba0bcc48f026230040bac3f70ab504be0ee8d7f2992304a091c12304063c7a083c029020b078408385650209041e0f081071cfa36a2082c1050202178c6c64107820a1774080410583c2041c01594e1025e437c0ba81791b6604bc6b88d4b08aa0784083802b29c204141f08e991b5105e6a2981e082eb041c01583f3025e00a46b885a11b5a4784051412f83c2041ca63802a820f041c635412b81b20744069410786aa04ac0838205005204bc0698dac825f04ac1aa810708da437c0f080290c464cbc2b28d8d0a8e17646d4412b83c235c4087d4c10051041e01581e1085200a40838c0d0c46485c65e83e701a636b431e810f0cb631ac6d3863b0c5a057409591e51a9504ae4a481c507ce084c3a7817e820f00ac083810f88b231aa083c1e11c1a514c6d941059ae2352c6068ed10056437c22a8e0d042611547068db303c231ac6f2810f1b5900b60168c6281a7174408280d3020253740718b74820b04bc06b812f01461874082948d060239bc24793db18e6321c9908c6b185200ac048854f090d041605185a31da20362051c1050b9e028a069c5d116c5028e05185d101a5028e05185c71b35028e051818f034604ac10285a301b218fc31c85650ab24f8c99085f70c0e15c4083817502ba06dc0de811707e62b246ad4175885a081422c862d03fa0f5c4138de7037d041e6a88da91b8e0fcc4dd81bd028633240bc81751312041a0d1c5c718f60744097c5d1025704bca2980e3825e038c60e862302564c82071c12f01c604bc311816100560f9c0d181af06ce270499087711ca2159434341afa42e00ac0d787170e32171c3a783e71b52332479389eb22d20fe44e041af8c46535a0d1c62329ae04020b0d4e1034a0402097c639038a04c4100800f022a1e4c217811323d24f4c171860703c2077412484fd03e9044e007846d0faa00ac07e81058b8e077207ec00f022a10bc22c81c5060239bc0a093db03c2085438b811b208a024446789b3122e10341ad87c4819318fca3f407b801e0452014caeb009601ec08280c91586012c03d80fd025e00a45a781610c3e187459d8113168900a6014807a82c304bca62804a825f01ec3e8804a82273cd452d8af880f701ec5a58b2b08b2032456180fd06aa012c00c8ad325aa38345a787cd2226043c089407b809618fc595845901922b0c07e807b15a64b547068b4f0c42513a064c1c9009604bc59580c9020b532456940c982c22c840af845d025e2cac0828b4f01fa012c101861b01920eba0b0c04b025e2cac3e89112825f012c0828b4f01fa08241f281611642134c5a2877d0cd20574097416181fa0f941048105169e05360af812f8e9e068a082d453009500a6014804a81fb00ac0d7802b0096053456194c729c22cac56980fd009600ac0a68ac3298e2cac097863f0c421f3422486370f6a1d7c3ae837d160a2d1459085c707c22d2c32b854f020a2be41318b40820b012c3e6863f020a1c1459d82b501ba2d020a6c12f0e8a00ac025814d15a653242238b2b07d605840d18b4f0ebe17745a241a3885e15cc3168247111505861f58459009605740af816116422d2c3be837d0cd22d3c74c8b44829b0724097802b009617745a2875f295a068c5a740fd81fa2d3a097c02b025e0764595412f809600ac1358b4f08da0534097426b8c4238ba097c4590056012c21780fd15a6538456183eb11e23a640978b4a83b3012ca638ac30c7e1f442ee906d168906be02581af16561f446e241af809611b40a6c14d1586538496a414d84122baa097c14d168903f622c843b03b204bc23c888b103622248e7861b127606bc5a586391df609ac0fe884d01f906be21d84791116012c0d7884d1689076622c8e0c825f186c21d802b025e206c48881670fbe478c3cf80910572045c3a286f90c922be2097c02b08b211b40d181d1104e222c13781d9168a0f5c13881fd03fe0574065827326b22b2408b89bf025d09ce8898995164109c631d8b4084df068c025826f0c7209c2137c1d907ae068c025826f04e352b45a5426f88b207f40ae802b1df62b0c0a381ba8347186c21d804b0fa22cac7a9802b04e20c6c139882711163cec0ec8b2107ae0fac1a38ac3079e2d2c31c81a3100e09bc4df8147168909ce138831b0096186c3e88b2b1ea600ac21d881b1222059c3cf85e905722d1457c81af04462d2c1eb88f10c72037a138c04b0c361f445958f5308b210ec49d884d08f22d14444888b035e473c40d8b4b0d6e23c431c829a84df3864015804b0fa22cac56484591d32045c1eb83e1137e2c82136cf2d09ca136489a426b88b223b2134c1170451095621b88550581094e19683391609093645b8c6a8497)))) (q (q (ReplayFast.packedGroup 6 0x485c24781610102351c2178a111e7632c448e8d8a8103020422c862312a2123c0b08e8f1d32365c0c0846904ca1dea040c3eb02c101fe08f810080fb31641018bfc80d311bc047404b80fa0ee403f804b0c8201a42f781110305012e13c809908d6020403f83b900d2060c4848111039a009c92e925f266e01f4320827904fa11bc181928910fe28742db8381010613e402580f9018e19ac9bd81b4809711ac21291f108921ef4025866b0e2e040478b8184810301fc03e8641010209e41dc8465101201a492f8183039a0264237830309021f22040c07f0772100a03fc07d0c8209f41dc806904a205741eb807f04f210041ff80810b6e4a24237809981ee00a2040c08309f21ef43208081265e4cc49f181c90c4602e42dc876f013234ec6af8bf70fca341a04cd1f308b211dc31688890c7621c404e8d4281030834103888d031901fe320825124c244442f7840107fe375c04181c9040e06343de888d041901f6924827d09f201f41dc825102ba0f5c6cf8d470ee2027443b882d1a8e367c3de869f18c501f613e808280f703fc01540758aca055a019c1a908d624243688297066a0c3c0ad8075088a0284130834100f9001e003807b0051001e051807f0132035c019800704020f6c44181dd0102080c0148131246e1104314847b020e045c4e840818f26028c055811b086201fc04c80070402035c0af83db067e020417780de81031e4c05180ab023610c403f8099000e080406b803307b60cfc040825308c602c406fc0070402035c051881904ce04c401980ab0236243c4678107246e00a2058c45d038a00141488e12815701fc04c80070402035c0af845d01460f6c01481f500f618ec0918114806700a403d80a3006601fc04c800704020f6c06b82090299028e0038201014602ac019820901ad02ae0038201005600a4051816501ad028e01580a313de00a2051c02b005201ec019842f00fe0264003820107be115400780a30262186c5088f3b203e26c477f81dd11161be43a2809110361b8c3ef8215022e2eaa051c07f0132001c100803307be1154014807b014602c43d28e9903b9028e01480d700f600cc217800f000e080403f809914223cec10e81dd1116179c9238911042a38fa003c029000e02ac06f802b00fe026406b845d00f611b40518131046a3832051c00f08da1f5406f802b0146035c03d800707ae01fc04c823301fa046c0ee89eb04521a2c08240df80fe026407a80d708ba01ec00383d707fa00cc06f8e990db608d206fc00707fa00cc1aa80d703ea18ec03d83d7031e077406f82e3026103d6003807f0132082c07a83fd0066044c06b40f58416001c09580ab880200ca051c081000e028c03f809900f6001c1eb874f080200cc06b81c50156046c0fa80f5022b066c09840ab88b605fc44e40a387fe00aa003c0a30052001c1978080800f01fc04c80ab0066115401480a3000e035c0e281150262111c0d2812e822b00a405180ab066a046c03f809900660f84102826303e9044e1f0866d01a502ae14780a3822600a400780a301550386235819103d502ae019807f01321f5448940a380f602ac098861b014600ac0898033085e01fc04c8455046a038479d901f1dfe222c15c822302350386089803300fe0f8404c40ab814600ac00781130066063c0e880ab0416038c06b40a3822600cc03d842f0f2601fc04c8455067e0f6408a81310336046c051890f122a246c4358891044e2274040846b01ae071400282910aea03843a287550416242c0ee419b80f601fc04c80b11cde112c0f2826903b90456019807b03a2186c06b82351ea5044e03f809908ca48d4531811502624854015833f07ba308c08b826e814701ec46792bd020a0c040ee407f8052035c03d82430262044c051821b08c2076c08d82470102003c22f8203040209c40158007090a104c1e7819b0416041c2e381dd00fe173c0e9427193da086a121c59b0437003c05180330faa035c104820501c60a620b2c20300de48dc09840a38052028c0b2821b04010596121813102ca035c051802b022601ec00780330faa0f9c07e8390848701ec06b8165006611640518e0d00550596051802b005201ec0898461000e298c09880d7048e09cc90540a3814600a40078242814700a403d81130402106c098861b01ae1684105863904e200cc22c842f068e0d54051858106fe478c3a283150a1e020408d816503e909c61a3807b001e044c123843d051a080420d80d704e204c210dc07b022600ac00380d705361184531824702621c4c10d88188537035c03d802b001e00cc1f2829e8227044c1fa8032822700a406b800f08da0a6c15082010faa444c105811301b10a8606b807b001e0f5c14fc42f08da38d44a1820a8537035c03d842f001e11b41f987d5040223c414c4243822a0a34019842f0faa090c06b8e350533444c105428d851a00ac559828f867200a2146c461022a0d545d1813108820fd42428007005109ce487821ba39e086a138c325104e086a137c401037d09263a98c1481ff1d3c07f415783b2055c07b424787ea0cc470d94ab0919084e35e937083f31a8c11d41e1841e04ea0e0c58d0381076e19a921883b3159407c4083810613ac27484d11f79020e04184ef09b246520e4c5f327f106e6234887c833318843db41938202064c0dc8c008327) (q (ReplayFast.packedGroup 6 0xdc0288101036a2efc29585af0f55014680683ff0f7244ec18986bd02620bcc37288470cde334a01bc5b50d921b8433a91df1e5200dc080840107f21dfc25489dd251500de0828f1a806300e48a0402380621fc43f7927301ca08e4098914e80333de400c803921c900660118f79041a0062011cf7900a2014c02a905d21ba439c01190e304fa43ac3c3818e80473de402990dd00aa439c36b805120ba1e3c3c590f1250643ca00cc007003243ac011805b0106439c36484f121ca04240808037027e2d2c9ce80f6806f3de401b802321e61e2c871805b036640dc2c681c5250e01ca084cf79003243ac8728037004643cc3c590e30a1209f403990dd0fe21fbc360923d01ca06c400d825d0b1a41741ce9037036604240b68188815705e42984083804643cc7bc83c711521fe403c8f7880473de404190e700460404279855f000d020e00c90eb00b63de427890e5006e281403990f10fea23140e28581015648fa00cc78d21e21e1c879879121c6020c87b905d21ea016c7bc81950352439401b8695028e3fb481b87f1070e48f48288eb9035e43b42c085090d221c647f28007008a15941d980191c3e05620d4c6d901ad06567bc820121c9020e36c8f7921ce020c0118203000d063e26290f2828f06540e0410d82da001a02dc18f000e060c2d1805b0352043482e85a721ce13c47bc81bb0416438c3c790f127c648fc0a389cc821b081c7bc405b8b46016c0c185d1020218fc28987b9021906a62d1805ba1e64de42d2905d00b6439a0c7c5a321d61e1c3c6879121e606a4878410d9ef21b1c2d1818f21ce169c82e820d021a4392106c1ad20e1043601b8055140a01cc87887ef0e6e0394086877e831f43bc36384f124924e7492784c521ca000c86e8287200a0c4c026905d0a86063c179819d1701082e872820720ba014401190e70d92063a0ddc20720ba014401190e721ca1b240dd818f831e0fe4502927121e1081e01184c521cd008e0c0802321c906a68719393051104361ce83c9040d008e257818f09e6001c2b2802321e616941e388a50f1623148718b4b038a16fc2c681b3206d008e25784f70d8e001c01b8055031e1b7c502807321e21fbc3fa8737258a2314011820b0352071435d858121de48fc37586210f720432105c5a30b4e1dfc82e83f907920a1a100c0370d2a3fb408087f10a120802103d07521b9080e2af8100840348f40d741d783ae429a092c10718f62f7412688ff024907dea60800683eb10b425541f3990e307422c82051cd107ae4ef820f1075079621d843917c90496092825483bb1f34a7841db8c7e001a0a8c1a302a242920ebc1152179074e85881a3219507360c18d82838b131c10841b1898e129a0d7c4c7258d06a626384b480f3131c03c403989ca00e20d1c4e30071066e2ec80388323138401c418d894200e20c5c4eb0071060e2e780388303136401c417f89ae00e20b9c4d5007105ae268803882cb133c01c415b899600e20abc4c90071054e277803882a313a401c4081841e0202008c641002104a61078128829b00dc0f9413b815a05ca098c059042504be1358006825702b4117412987be075a091cc190fbe372a08ec02102a1046e1368038822b137401c40cf819e009c0a94113a68e15dc49641118bb600e2087c02b14ae32b2086c7b503621eba082c52b19ad03fe30f800681fb1b4418940f5837e062c08040df821a044403fc1b700fd03763fe8507011603c206dc19d09fe419a013c0270042039a06bc11d09f600e2065c1af1afd02e63108006810713e40418038816305ac01c40a3893e00e2050c5e3007300e46b2809d821e001a043c7d1000d00e6014803900bb514c003403980ba00e43de8da519ca318c13f8d9281030fac09d405d80721ef4003831b00ba33946d28457063a10bc65992170102302202ec0ab063600e43de80070a9e158c67281071b260c7431f8cb3010e1f34310844d00ba1ed46a38c630e161c1406e82b50346367c9538de50055021e0039217181210b401c8ce508ae1ef46d280818142027411f87e91a8d00e63de800718c611ac01c80870b0e2ccc2b18da50102041c094802a810f00a46c98c090072001c04385630146026c08340a3800e00e42b18c090146186408340a39812318c31d87bd010e3b1440c91cf0d62032c40f88af000e00e42b180a30a9e11ac31f8da5020e1f343108637056613f429287c90f8e105401586f90d9a1ca43d786810e8a366c0fb8e451a8d028e01c854f000e021c3de861b0052158c0838d930dfe0e9c04d8b98807300a401c8107000e18fc3354039810e001c3de93e30a82369430b80a3000e4f8c6d28c630f7a188c4a88f53007102ae9f18006814726ec60440a18f7a36947068d1c810f021c6598007242e00a2043c46b000e18fc3de8c09010e1f342cc82b318423244050888b103637c48368cb081431ef44a440878142222c0148c63181210b43de89e5196600cc5c4803301b2340404384c28143302421687bd000e206c0508b35196a31940198d1f1b2a37c431d8d9d01462ebc10e83e5093a351c316899d1b41028e0198335181210b423580070c7e1ef4236906d01b2278c2bb82e5212251f4168862d01b6049ca1f40a18f7a186c0148cb318c600cc7a98d1c813b0fc42c1408f811e46bc3c391bc811f1e343c191b08103) (ReplayFast.packedGroup 6 0x18ec0fe929f000a07fa053c335010201e4666409582ba00240408079012a0824640409582ba03bc18d815d080a222c4888095000e030c247808100f20cd46e58c81005609d422c8421014e041a061c0c3028901f603e8209041e2f62061c15101860574064808100f2002418d81eb18310576040807903ee360a0a8c08100f237020a0cf71007242a2040c00702a24cc40a0808082a30024092c125000d0506003863d0a5a15940a241258aca0282040c00903ee068419a8007028a15940a88107010232b460093e313763622040c151000e05142b2800903ee06840648335063602045ee8c1308b20504310932e8103041c30c80810812116461493e3024902061ca808082a3001c0b68145814200220a0c84d03c23072064c00907d200ac00483eb00f207dc6c1800907c60fac0fb8d4108d20322093c16503224662064c347065e00241f583d70efa1d241e6943304a20324093412f8c462542093c1f7066a32b2064c15d00120fac0fb871b0636317466f845f05260bdc42d882d019103be1f5800881c71d7c09740c983e235da053c6f9043d02560ee800680f31744004c0070192002203bce8b007200f2039c07323363f340b29180801301e4004800702c2040406891d700ee1594a7b407781a247942e0833500ee02c41a181c280ef52548f2815d022e074c0034009800e040403c80d10c7e00248f791d728a653c432f93a100ee03642b280e28013001c3e6810100f20344053815100ee11a431f83f9065e475c1a7800901e60afc0a08de303823e9c3c78fd88013001c07a807702a200240fb8565012a1c644a7850d01ae469c7ec8fef04f60a048979115231a014c61640a7800e18fc06c84f501de001c080807901b21f340e8833500ee475c48280a7038503be080807923ae12fc05840e382a2070a05bd17503023eca053c24d020e038c04dc1e7199901e603c800702020cd418d809b02c202dc2b280ef121a48b49ed81170e2e0a140b480a702a103ce94791d50f9502de04d9323000d026e18d833500f20f5c0038127016e1594080932f0c0e1884079809b020e0514115845506c9026e0808079024e02dc0038565265e188407983350c0e18f404a81f71b121e4c0f2879f121e245c48c88af0fd6041c6008cad0136041c6bf8c011aee317478481de828b07cc66840b7800e514c05b413d84922fc2079c007265e181c1eb833506360544126824b027a051c20288891116473c40d80f2816f01e41eb810103ee0cd418d8717050a0ffc05b816902a20934125813d08b211cc444888b239e206c0bd8117028a06da0bdc763020d05160ae81fd0c76075a0a0c1a902fe054c7df413d866a06d2093c079020207dc19783ff011902d673e8006813f4c840034079800e040403c80b50aca027c27940b580f2040404f80b4814f040c03d80a70055027e0de80f500d6027a089c7cd000d03b67b890a902ca42da074cfdd234a05948c840b5800e040407a8117037a057419a831b28a602d40e2815102c2050408182010b1102d619a87170385023606c803b9b0631746bb8d4119be00ec0154079800e514c08081d5000e06f419a871700f2197c2b281c3288e04f47ee407982020cbc0ea83350e2e002400381bd01ea03a40bd863d03ee01e430e91e1012a049c0a285770c0a11442f7808d016a29c4089926b051619c4127407982020cd438b81d5000e06f407680790386511c0b4c13d1f62068c7e9413d8072054c8c34079866a1c5c080832f03aa085c00381bd01ea03a40bb863d0aca07240bc85ef01ae0a0409e80790fe21fbc93980e503f20d540ac81e3002e05a20fcc203262e4384892803503f1080e8af855121f104f638b878b1f4d03b62db91ed038503a60bb817b000e18f419a8623017e0b2c09e839f0eda20442b280ed0e2e07b420880e90bfe0b943e585b70385075607a8117037a05dc0bd83350636075436d8141059616240a88103040301ec05341d7820e36f437f8cc283ab001c07a8117037a05740e9d453038b0cd418d8151049a092c0a381b108b211e4444888b239e206c71981fc838707047df815b1f61070601c818122e506a60d491868377000c78680431f5901ce039917702e63ed2039c19100e5030e0038623018506d60a881b1849a08141254081810233220d7c0a1032905460fb8335015f32b40578106828f10b42158be480af015c8c2818b1f71015e08a80391fa100f60a38f6e8027074c32a815103ad001602b81d508ee222c44481c30f26407c4d882250d321d1c01e8715002623bc1a284db000a212c37382b10a221c020d4c1a302b6467a0cac00702020324014418f88224dba0c4cfd503463ee20a3c1a31ed104267b5815b1ed104168c1919d02ca3f3a041c27d010500de044803681070a0c55240739f86055c7e6405b87f2097ca8789670d8e1b14266405186ee056201bc52b0a0d00c6018818b022a3e42018cf95007244da00cc0190235008e7ca818122850066364801904fa008c7c38f91022a010c3518f95286e3d1c37086a50d4e3e5c7cd87831f3a3e7c01887b91f3100c611086bd02621b9441f88470cde4f5a011c27d0072446c018803903161b240508019044244dca1b900d0dc2477c352913d0f0644fc01b8fe90f72008a01bc6c923be44f43c1913f0dc21a9489c94371dbe09f40cd80a10306))) (q (ReplayFast.packedGroup 6 0xc60058019030206b48ad90fb006a1cec392401980720064005402d807206043c7915a80371e3c7d0401982b6162c7be8f251f45003e08480390302428a006c00d030200e48bc400d9f8a056c7dc400b80163ed40ad8fc28017060401c917680131b7c35386a50d5209f4030800f00160034a2380090d1e00e47c08f8d1ebe3f64021858b095a2254072813100363f5c10b87b91fb90036005800f00c2006413e86a70dbe1a3c0168031008646b44198839102e226c01c8f1b288e00242d184ad0b1604447c78f6102de0ba400680d48063001c005802d001e018435486a70dbe00e47c1858b1e36511c4ee80811eb500b600786df0072003c00c86a90d4e1a3c7b180931ee5002e00786df0072003c0058061286e006435486a50d4e1a3c7a28f4f01263d42007c03100160184a1b801904fa1aa435286df001e401c80a900b1ff6014c02c8197288e3fca007c03100fa006413e86a90d4a003c8549073210200d415b8fa9107a20cc85580e50f720bec0e3400f8062013c03e801904fa1aa4352800f21fe449401a81ad140201c48c587ef0f72039410b86c1038d003e03086df0ce249ac00c86a90062013c0d680590d4e4404030806b20be07bc030807d00161a9c36f8f1b001e27740164059806a1cec7d4403180fa002c0309437003209f414286a90d4a1b7c7bd8f891f623d247b482b700b222ec7d9926d0f72234478d94470c8200c47ae898303de309203ecfb900fa002c030943700321aa488190b1006a3ea441c83d3202e06b415d407d8d4a4642030c06100fa3eac36f86a50d52006404a917321f600d47d4883907a6014c8518fab035a01c2030c6a70136029c03e80190d4a3ec43548f7b056e3ed436f809500c21e0c7db87b911763eca053c6df0301026e03e8fb922f21a9403e919100fa1aa488186df003201f404a80351f5220cc072817113560b844689192812b09f489081811f1101f636f803900321aa435286a70d1e01f47be8fc31f7e024e021809480fb1b7c0ad400b8d52016c0dd8003003209f435286a70dbe1a3c03e800b01263f2404acfa90b1620e444d84ad001300240034093807201f603c917d1f5a448c7d482b7106620e407283d3135645fc29d9013038e0aec3608111230647d406d407980f23eb40c0916e80f300e40ad8fba807700ec8be406fa24605948934019850a1aa436f8018801f15b42b3800f0faa10041fd9237043204742ce4031831e0332005c0391f990026004850904fa0a1402d86a90d4a1b7c2b4800300de0a944c7800b1066039403e8031012601e446880cd08961e840c74093a65e3c6a03ec6df00b60a14004806f0332263c28485690ce2188c30e88ad24d601f436f8509001215a43538671050a263c456926b00e61aa402d8003054a002c41980e504fa1a9403c88d1019a111403d407980f23eec7c593e91f9501e60b281271356449a037c6a90a1215a405186a50d4e19c403c806f0a123c5a03ecf9502ca450a03cc03b1e3649ac4ee8d9903f62bda01dd19702ca3f22015cf6d02ca42ca004c6a70dbe001c015800907ee1f4c1fd807302ea01ea004c6df00120fe40d740098dbe1a94353803b00f2001c03781cd000e0f5c03e8009190230646e58295040a025203ec3d701a607442168093032a01f471a8c8681270ffc06c407d885a0f5c0ca8403041e38d4019833280f300ec170802b000e1b7c0c682850d521a9435389dd00de01e41ff81ae80f301ec03c815b00f900ee01586a70dbe028c01d8073000e1a9431f806f0ece024a04ad01f0a3a26ba049cd7f1aa233d422a8007050a0f5c35486a50d4e371c03d86b507fe33240ca9217131e15146098091022e083c0fa403b800e142414283d70dbe024c32987cd0076371c6bf8d5119ea046c30b8455063a332490b898f1826024405e8efe8077001c46886a90d4a1a9c36f86710cea27743bf87cb08220b9c01d83ff091e06540c381a10b52026c0a0403b880600ec0f480d88127234435286df01d2001c35286a727521aa431f87c90f860b9c40689dd076901f68d0838f228d01e688381651f0500ae03c851b0dbe028c0c6827d050a016c3548039003200ac0018f8b071e0ba41758f4d0a763f2a015c00707ae1a9c36f867124da12f4a238021002a2774050819507fe0fe40db802b1aa2045c0ac942f047a371a03cc0070dbe028c02d86a50d4e19c401c8fc9286e12f4a238f4f1ee227740408f5e80b71a9436f86710a9e01e40838029000a01f428a830500b502060f78c7a80fb1b7c03e818b02d63eaa03ec6df0ce200a4002854f060901e6352854f000e187c055406f8f9a4ea202dc05b02ae05cc7d8405ba2e606447df4009a992077431184b1000a360c6668c811b9600240158161034a01bc2fe8149025e04dc08387170dfe423c18e8cf90da2150413083130aca4a3c0764009a992360c64081dd1b96188c2588ccd0c7e0014004947f020e185c4f58f53020608245e383f900ea016a004c3e70c4612c4666800519f21ad40838563016603e2002c15d018603bc053800900f202040fb809500fa001c18d8c19190211641ca8107000a1f34071802b1b7204a41318d57058a33e2002c009066a057404a8147018603bc18d807901023204096888b103622248e781f700fa306405384590b02372c0918eb102ce046409080931b72) (q (ReplayFast.packedGroup 6 0x324048809d0032193c12590cd231a41042c680bc803331ec126918d0b1a410200bc0010016001407b91a909e5004e09e874f0711004600280750015003e0b18d5702be3202006c001013d002e0058001002e009a005c00101ad001e0408001800e0004005802300b10006000800b00ad001e003800f001a0162007c00100160152003c019001a00040058005000e016405484bb00250036052802f0002001400c80610d8e1b2400581db0e96030c20881390226029c007801f0385000600580010106004478d80710019004600080710021000600080730016006c00b800c803701cc008c00b009e0622000c001006e19ec005801100360162008c0370cf619cc00c800500b602240058977097a01aca79922302d200c4008803b02010046052805d0021007e0d880ae800f04940ca4001800203ac003800b00361b2c00286c50d9200d400f86e50072007c08d8313004206047a48f890a92225a010d0110336008201cc00b003e00640838005023603ac18980a302b600e47a5802183060bb467c857719e9007e00f815b016d004600c802101420682003c007032a004400c800b02d201f405280310326044c01e4007802200640058059007e12f494786710cf606e4003403f8016006401dc043000d00be005801a8023002c00c802e8003001430280010df2181403e8097039610740e78019001600fc043803b00b201dc0798011000e064a01fc0ad010e00140008019049a072c125841d001602bc01d820500ed00f60508020806b006400581c3005f00bc00d805d114100be06b856901c601840178059000a0e6c9a4869301e100c601e81530072429a017c0610035009e02680788043093410480ae803f02dc01c8fc08007000c00f84b90d923b2c04a8009017e02ac04085f700423adc13b85b707fe52541228281047e23249ca814b046e08b43df80508043020c2d0801f016603340018ecb001202fc010911108d60ffc0de827b00ea050c46485b70cca031414e80691b9d008665780050051007e00180178d92006a001c0d309e6020c00d800306a1002605580b901fe007c06b88a1003600241ff80168013020405580b901fe035c04a801f1142006c27980d1005e1c5c0a780d3019a02fc0de8021001200a2010c17701060b3416f812b008a078c16980c1050e3bbca7e9110803f06fc0db81770daa02ac07f80b901ae1a940a7871711421b8427982830b5a16dc6e784110dd2017c0144017815602e404180b30e2e06cc06c898b012a02fc3ba8017027600a200bc15901ae16b4352827d01c2009c04c40158192021407b401380b2010c9358061000f001c00a81b6800f035c02c801f036647d4035840107fe00149a4926b0b820a24338808302ee16c401f816901ba53e4003824f002e011c4bb809b0c0a02e405781b10025001e002803f0482017c00e80f10116001c047401f800a010200ac059000a06f41ff8401002a19f433886cf0da61b5c1448049049e025c0508765003e04d405880310119007e09981590106037c2de401580b249ac0de840107fe0f5c08b8059000a007c010801500da0a241188169097a020c01a8159039601bc05080bb049e162405781030ce610a419f850706d21814437856f1162041c03d83b5014618442c94035810602c49a38097006902f605e8d7e81c7017438b400794fe001a009c013000d03769cf800681b74e5c00340bf817e001a03ac075000d036609f800681ab14b400340d38392001a066c179000d03260ec8006818749a400340b38ab2001a058c9dd000d02ae9978006814f1db400340a587ee001a050d217000d026e4868006812b4cc400340938ece001a041c63d000d020632f800680fb196c00340738caa001a038c653000d01be311800680c3025c450405b8dda037202cc4f70161015e3678055a4d60014052404f82a600e48c4404d831605ac08a8faa808714bc0be93490efa0fe41e840038006488a01dc0030cf100d635783b68063001407e402d864e020a015c00501f203dc0db839f00ce13ca011c6c50037000c37040198ac6001a005c565000d002600280f880071aa402d800b00061a9c36f801b269201cc004801906c61a9401d827b00460adc01880070fa2043c238802b2149006e018800b0012016c35486a70dbe00d446887b905c2010c00c802d0036041441983a50d820962021c03511a20b8401887b90d52016c005800300121a9c36f86710d1e0e6c78d926b288e06ec2d1804d0086013c41f8843108a49cc45e83d3047601548b2906522ce1b0439883ab0ee5013e12b825b0d82459c1d19068806b1aa402d800b0006002435386df0ce21a3c027839b288e06ec01a805700c2016480790191a2e3fd2030c0391f15016609880391f95015e891917f0262404a01ac83f24e608ec01a883f24e608ec42283d300aa00e47d2405586c63f3480d81ab2185013e02d86df00f1010e88f912b0f0a44b201acf3322b900c600586df00ad00b60378f8a8037000c0dd80730e4a00668ae916302ca3e92005c6df00324d2436f86a70016002401680090dbe006c7d0815b1f45006e36f86a70f1e002a00cc0090d4e1b7c3388967000a15b400c8f1b288e27740de80a103362afa00cc67100121b7c4b380050ad2142435486a70d1e003c018800b0d1e006400d40318062015402980192241) (ReplayFast.packedGroup 4 0x29000e021c0018195000201bc0064001834200140018001000e06540ed80870126177406540058002002c04180d5012a04340048003000a004407b800f019e01fa008c009001e002c086807f0016000404a8009015602e408687170006020c06a803302a9003e002800101ee03e4042802505be002c007810d015603d405c804b01ae053c9038716801f000400280f700c653dc005400980260044004819d002a41540a6904e8013001400080f90022004c08f804501ee021400580031eb2067c7b3800900ce039c00e810b001e020c086809501aa031c0aa83830cc9003e033939d24a220d4007400980020022009c011000a000407c80f705be061400b81a7002a033400980db020d005e002800101ee03e416f80151eaa05348154015800a000407c80f71eda00440ce81a720a60b7c81640139ee214547b4401180060652004c4f3004d000e00080d7000202d400b800b000a032400181b7008a00040158015010203dc008810d0012036427980c70f72019c01680e680070014000800b002a03dc00880c9013a0b7c0258063002e02ac086800902ee02fc00181ed0c0e02e402f83c50e32004c4a780af1fb244548c6912f2082014c35180fa80271c6400883d7001600140648091003201943278012803300441eb800b000a)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok38412 : (runProg 6 (evenMask 217) (s38412,get4 s38412 0) p38412).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H3_R1_H1_R1.H1 := by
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
  have Z6 := (m.upC 0 0 [1, 16] (by decide))
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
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
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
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
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z218 := (m.lowC 4 0 [5, 6, 12, 20, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z255 := (m.upC 5 0 [4, 13, 21] (by decide))
  have Z256 := (m.upC 5 0 [4, 13, 37] (by decide))
  have Z257 := (m.upC 5 0 [4, 21, 37] (by decide))
  have Z265 := (m.upC 5 0 [1, 13, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z283 := (m.upC 5 1 [4, 21, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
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
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z316 := (m.upC 6 0 [4, 22, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z351 := (m.lowC 6 1 [7, 2, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z389 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z395 := (m.upC 7 1 [5, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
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
  have Z477 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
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
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z529 := (m.upC 10 0 [14, 2, 26] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z534 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z536 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z537 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z546 := (m.upC 10 1 [11, 2, 26] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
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
  have Z569 := (m.upC 11 0 [10, 9, 43] (by decide))
  have Z570 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z572 := (m.upC 11 0 [10, 15, 43] (by decide))
  have Z573 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z574 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z575 := (m.upC 11 0 [10, 27, 43] (by decide))
  have Z576 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z578 := (m.upC 11 0 [9, 15, 43] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z580 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z581 := (m.upC 11 0 [9, 27, 43] (by decide))
  have Z582 := (m.upC 11 0 [15, 3, 27] (by decide))
  have Z583 := (m.upC 11 0 [15, 3, 43] (by decide))
  have Z584 := (m.upC 11 0 [15, 27, 43] (by decide))
  have Z585 := (m.upC 11 0 [3, 27, 43] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z637 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z638 := (m.upC 12 0 [4, 28, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z682 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z689 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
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
  have Z729 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z732 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z733 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z741 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z742 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z745 := (m.lowC 14 0 [15, 12, 10, 6, 30] (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z778 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z780 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z781 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z783 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z784 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z787 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z789 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z790 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z793 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z798 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z799 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z802 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z803 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
  have Z830 := (m.sepC 16 (by decide))
  have Z840 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z846 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z849 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z850 := (m.upC 16 0 [24, 0, 48] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z872 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z875 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z876 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z901 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z905 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z928 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z953 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z954 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z958 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z968 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z972 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z982 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1017 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1020 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1022 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1024 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1026 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1028 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1030 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1033 := (m.upC 19 1 [23, 27, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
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
  have Z1088 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1096 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1098 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1099 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1101 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1102 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1105 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1106 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1107 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1108 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1111 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1112 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1117 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1119 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1120 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1127 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1128 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1131 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1133 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1137 := (m.upC 21 1 [23, 5, 53] (by decide))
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
  have Z1149 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1151 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1153 := (m.upC 22 0 [23, 18, 30] (by decide))
  have Z1154 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1155 := (m.upC 22 0 [23, 18, 54] (by decide))
  have Z1158 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1160 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1165 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1169 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1170 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1172 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1181 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1183 := (m.upC 22 1 [23, 30, 54] (by decide))
  have Z1184 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1186 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1187 := (m.upC 22 1 [20, 18, 54] (by decide))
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
  have Z1203 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1222 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1224 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1226 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1227 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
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
  have Z1251 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1260 := (m.upC 24 0 [25, 28, 8] (by decide))
  have Z1267 := (m.upC 24 0 [26, 28, 56] (by decide))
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
  have Z1311 := (m.upC 25 0 [24, 27, 57] (by decide))
  have Z1315 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1316 := (m.upC 25 0 [24, 17, 57] (by decide))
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
  have Z1344 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1345 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1346 := (m.upC 25 1 [27, 29, 57] (by decide))
  have Z1347 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1348 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1349 := (m.upC 25 1 [27, 9, 57] (by decide))
  have Z1350 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1351 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1352 := (m.upC 25 1 [29, 9, 57] (by decide))
  have Z1353 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1354 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1356 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1357 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1358 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1359 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1362 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1365 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1368 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1369 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1374 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1377 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1381 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1384 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1385 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1390 := (m.upC 26 1 [27, 24, 58] (by decide))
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
  have Z1423 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1425 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1426 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1429 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1432 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1434 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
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
  have Z1462 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1466 := (m.pinC 28 0 (by decide))
  have Z1467 := (m.pinC 28 1 (by decide))
  have Z1468 := (m.upC 28 0 [29, 30] (by decide))
  have Z1473 := (m.upC 28 0 [30, 24] (by decide))
  have Z1474 := (m.upC 28 0 [30, 20] (by decide))
  have Z1476 := (m.upC 28 0 [30, 60] (by decide))
  have Z1477 := (m.upC 28 0 [24, 20] (by decide))
  have Z1483 := (m.lowC 28 0 [29, 30, 24, 20, 12, 60] (by decide))
  have Z1484 := (m.upC 28 1 [29, 30] (by decide))
  have Z1485 := (m.upC 28 1 [29, 24] (by decide))
  have Z1486 := (m.upC 28 1 [29, 20] (by decide))
  have Z1487 := (m.upC 28 1 [29, 12] (by decide))
  have Z1489 := (m.upC 28 1 [30, 24] (by decide))
  have Z1490 := (m.upC 28 1 [30, 20] (by decide))
  have Z1491 := (m.upC 28 1 [30, 12] (by decide))
  have Z1493 := (m.upC 28 1 [24, 20] (by decide))
  have Z1494 := (m.upC 28 1 [24, 12] (by decide))
  have Z1496 := (m.upC 28 1 [20, 12] (by decide))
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
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1555 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1556 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1567 := (m.upC 30 0 [28, 22, 14] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1623 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1639 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1645 := (m.upC 31 1 [29, 27, 63] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1669 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1675 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1679 := (m.upC 32 0 [40, 48, 0] (by decide))
  have Z1701 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1705 := (m.upC 32 1 [40, 48, 0] (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1725 := (m.upC 33 0 [35, 37, 1] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1730 := (m.upC 33 0 [37, 41, 1] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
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
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1886 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1917 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1930 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1934 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1935 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1936 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1940 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1941 := (m.upC 37 0 [33, 45, 53] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1947 := (m.lowC 37 0 [36, 39, 33, 53, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1982 := (m.upC 38 0 [39, 34, 46] (by decide))
  have Z1983 := (m.upC 38 0 [39, 34, 54] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1987 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z1989 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1994 := (m.upC 38 0 [34, 46, 54] (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z1999 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2031 := (m.upC 39 0 [38, 37, 35] (by decide))
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2069 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2074 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2090 := (m.upC 40 0 [41, 44, 8] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2138 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2140 := (m.upC 41 0 [40, 43, 9] (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2147 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2150 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2152 := (m.upC 41 0 [43, 57, 9] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2181 := (m.upC 41 1 [45, 57, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2184 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2197 := (m.upC 42 0 [43, 34, 58] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2199 := (m.upC 42 0 [43, 58, 10] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2231 := (m.upC 42 1 [40, 58, 10] (by decide))
  have Z2232 := (m.upC 42 1 [46, 34, 58] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2246 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2250 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2252 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2253 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2255 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2256 := (m.upC 43 0 [41, 35, 59] (by decide))
  have Z2257 := (m.upC 43 0 [41, 35, 11] (by decide))
  have Z2258 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2259 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2261 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2262 := (m.upC 43 0 [35, 59, 11] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2297 := (m.upC 44 0 [45, 46] (by decide))
  have Z2299 := (m.upC 44 0 [45, 36] (by decide))
  have Z2300 := (m.upC 44 0 [45, 60] (by decide))
  have Z2307 := (m.upC 44 0 [40, 60] (by decide))
  have Z2312 := (m.lowC 44 0 [45, 46, 40, 36, 60, 12] (by decide))
  have Z2313 := (m.upC 44 1 [45, 46] (by decide))
  have Z2314 := (m.upC 44 1 [45, 40] (by decide))
  have Z2315 := (m.upC 44 1 [45, 36] (by decide))
  have Z2317 := (m.upC 44 1 [45, 12] (by decide))
  have Z2318 := (m.upC 44 1 [46, 40] (by decide))
  have Z2319 := (m.upC 44 1 [46, 36] (by decide))
  have Z2321 := (m.upC 44 1 [46, 12] (by decide))
  have Z2322 := (m.upC 44 1 [40, 36] (by decide))
  have Z2324 := (m.upC 44 1 [40, 12] (by decide))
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
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2384 := (m.upC 46 0 [47, 44, 38] (by decide))
  have Z2386 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2393 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2397 := (m.upC 46 0 [44, 38, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2440 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2442 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2444 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2446 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2453 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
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
  have Z2490 := (m.upC 48 0 [49, 50] (by decide))
  have Z2491 := (m.upC 48 0 [49, 52] (by decide))
  have Z2493 := (m.upC 48 0 [49, 32] (by decide))
  have Z2494 := (m.upC 48 0 [49, 16] (by decide))
  have Z2495 := (m.upC 48 0 [50, 52] (by decide))
  have Z2497 := (m.upC 48 0 [50, 32] (by decide))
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
  have Z2552 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2553 := (m.upC 49 1 [48, 53, 57] (by decide))
  have Z2555 := (m.upC 49 1 [48, 53, 17] (by decide))
  have Z2557 := (m.upC 49 1 [48, 57, 17] (by decide))
  have Z2575 := (m.sepC 50 (by decide))
  have Z2576 := (m.upC 50 0 [51, 48, 54] (by decide))
  have Z2577 := (m.upC 50 0 [51, 48, 58] (by decide))
  have Z2578 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2579 := (m.upC 50 0 [51, 48, 18] (by decide))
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
  have Z2628 := (m.sepC 51 (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2664 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2670 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2675 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2681 := (m.sepC 52 (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2688 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2700 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2713 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2714 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2719 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2720 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2726 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2743 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2744 := (m.upC 53 0 [52, 37, 21] (by decide))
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
  have Z2784 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2786 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2806 := (m.upC 54 0 [50, 38, 22] (by decide))
  have Z2808 := (m.lowC 54 0 [55, 52, 50, 62, 38] (by decide))
  have Z2809 := (m.lowC 54 0 [55, 52, 50, 62, 22] (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2811 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2812 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2828 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2831 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2836 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2893 := (m.sepC 56 (by decide))
  have Z2895 := (m.upC 56 0 [57, 58, 48] (by decide))
  have Z2902 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2916 := (m.lowC 56 0 [57, 58, 60, 40, 24] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2927 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2933 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2939 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2947 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2950 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2952 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2958 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2959 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2961 := (m.upC 57 0 [59, 49, 25] (by decide))
  have Z2962 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2989 := (m.upC 57 1 [61, 49, 41] (by decide))
  have Z2990 := (m.upC 57 1 [61, 49, 25] (by decide))
  have Z2991 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [49, 41, 25] (by decide))
  have Z2993 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z2994 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z2995 := (m.lowC 57 1 [56, 59, 61, 41, 25] (by decide))
  have Z2996 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z2997 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3009 := (m.upC 58 0 [59, 42, 26] (by decide))
  have Z3025 := (m.lowC 58 0 [56, 62, 50, 42, 26] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3042 := (m.upC 58 1 [62, 50, 42] (by decide))
  have Z3043 := (m.upC 58 1 [62, 50, 26] (by decide))
  have Z3044 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3049 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
  have Z3054 := (m.upC 59 0 [58, 57, 51] (by decide))
  have Z3055 := (m.upC 59 0 [58, 57, 43] (by decide))
  have Z3056 := (m.upC 59 0 [58, 57, 27] (by decide))
  have Z3060 := (m.upC 59 0 [58, 51, 43] (by decide))
  have Z3061 := (m.upC 59 0 [58, 51, 27] (by decide))
  have Z3062 := (m.upC 59 0 [58, 43, 27] (by decide))
  have Z3066 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3068 := (m.upC 59 0 [57, 43, 27] (by decide))
  have Z3072 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3124 := (m.upC 60 0 [56, 44, 28] (by decide))
  have Z3125 := (m.upC 60 0 [52, 44, 28] (by decide))
  have Z3147 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3195 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3196 := (m.upC 61 1 [63, 57, 45] (by decide))
  have Z3197 := (m.upC 61 1 [63, 57, 29] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3202 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3242 := (m.upC 62 1 [63, 58, 54] (by decide))
  have Z3244 := (m.upC 62 1 [63, 58, 30] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3361 := (m.bitC 4 0 (by decide))
  have Z3366 := (m.bitC 4 3 (by decide))
  have Z3368 := (m.bitC 4 4 (by decide))
  have Z3370 := (m.bitC 4 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3405 := (m.bitC 8 2 (by decide))
  have Z3410 := (m.bitC 8 5 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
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
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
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
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3855 := (m.bitC 58 3 (by decide))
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
  have Z3881 := (m.conC 6 (by decide))
  have Z3923 := (m.poolC true [25] [16, 32] 1 0 (by decide))
  have Z3975 := (m.poolC true [7, 11] [32] 0 0 (by decide))
  have Z3978 := (m.poolC true [7, 13] [16] 1 0 (by decide))
  have Z3982 := (m.poolC true [7, 14] [16] 1 0 (by decide))
  have Z3983 := (m.poolC true [7, 14] [32] 0 0 (by decide))
  have Z3994 := (m.poolC true [7, 22] [16] 1 0 (by decide))
  have Z3996 := (m.poolC true [7, 22] [32] 0 1 (by decide))
  have Z4006 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4007 := (m.poolC true [7, 31] [32] 0 0 (by decide))
  have Z4013 := (m.poolC true [7, 37] [16] 0 0 (by decide))
  have Z4020 := (m.poolC true [7, 38] [32] 0 1 (by decide))
  have Z4023 := (m.poolC true [7, 41] [32] 0 0 (by decide))
  have Z4027 := (m.poolC true [7, 42] [32] 0 0 (by decide))
  have Z4030 := (m.poolC true [7, 47] [16] 1 0 (by decide))
  have Z4033 := (m.poolC true [7, 55] [16] 0 0 (by decide))
  have Z4034 := (m.poolC true [7, 55] [16] 1 0 (by decide))
  have Z4035 := (m.poolC true [7, 55] [32] 0 0 (by decide))
  have Z4036 := (m.poolC true [7, 55] [32] 0 1 (by decide))
  have Z4042 := (m.poolC true [7, 61] [16] 1 0 (by decide))
  have Z4050 := (m.poolC true [11, 13] [16] 1 0 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4054 := (m.poolC true [11, 14] [16] 1 0 (by decide))
  have Z4055 := (m.poolC true [11, 14] [32] 0 0 (by decide))
  have Z4056 := (m.poolC true [11, 14] [32] 0 1 (by decide))
  have Z4062 := (m.poolC true [11, 21] [16] 1 0 (by decide))
  have Z4070 := (m.poolC true [11, 25] [16] 1 0 (by decide))
  have Z4071 := (m.poolC true [11, 25] [32] 0 0 (by decide))
  have Z4074 := (m.poolC true [11, 26] [16] 1 0 (by decide))
  have Z4075 := (m.poolC true [11, 26] [32] 0 0 (by decide))
  have Z4078 := (m.poolC true [11, 31] [16] 1 0 (by decide))
  have Z4079 := (m.poolC true [11, 31] [32] 0 0 (by decide))
  have Z4080 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4083 := (m.poolC true [11, 35] [32] 0 0 (by decide))
  have Z4094 := (m.poolC true [11, 41] [16] 1 0 (by decide))
  have Z4095 := (m.poolC true [11, 41] [32] 0 0 (by decide))
  have Z4098 := (m.poolC true [11, 42] [16] 1 0 (by decide))
  have Z4099 := (m.poolC true [11, 42] [32] 0 0 (by decide))
  have Z4102 := (m.poolC true [11, 47] [16] 1 0 (by decide))
  have Z4105 := (m.poolC true [11, 55] [16] 0 0 (by decide))
  have Z4106 := (m.poolC true [11, 55] [16] 1 0 (by decide))
  have Z4107 := (m.poolC true [11, 55] [32] 0 0 (by decide))
  have Z4108 := (m.poolC true [11, 55] [32] 0 1 (by decide))
  have Z4114 := (m.poolC true [11, 61] [16] 1 0 (by decide))
  have Z4115 := (m.poolC true [11, 61] [32] 0 0 (by decide))
  have Z4116 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4122 := (m.poolC true [13, 14] [16] 1 0 (by decide))
  have Z4124 := (m.poolC true [13, 14] [32] 0 1 (by decide))
  have Z4130 := (m.poolC true [13, 21] [16] 1 0 (by decide))
  have Z4134 := (m.poolC true [13, 22] [16] 1 0 (by decide))
  have Z4136 := (m.poolC true [13, 22] [32] 0 1 (by decide))
  have Z4138 := (m.poolC true [13, 25] [16] 1 0 (by decide))
  have Z4140 := (m.poolC true [13, 25] [32] 0 1 (by decide))
  have Z4142 := (m.poolC true [13, 26] [16] 1 0 (by decide))
  have Z4144 := (m.poolC true [13, 26] [32] 0 1 (by decide))
  have Z4146 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4147 := (m.poolC true [13, 31] [32] 0 0 (by decide))
  have Z4148 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4152 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4162 := (m.poolC true [13, 41] [16] 1 0 (by decide))
  have Z4164 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4168 := (m.poolC true [13, 42] [32] 0 1 (by decide))
  have Z4170 := (m.poolC true [13, 47] [16] 1 0 (by decide))
  have Z4172 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4174 := (m.poolC true [13, 55] [16] 1 0 (by decide))
  have Z4175 := (m.poolC true [13, 55] [32] 0 0 (by decide))
  have Z4176 := (m.poolC true [13, 55] [32] 0 1 (by decide))
  have Z4182 := (m.poolC true [13, 61] [16] 1 0 (by decide))
  have Z4184 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4194 := (m.poolC true [14, 21] [16] 1 0 (by decide))
  have Z4195 := (m.poolC true [14, 21] [32] 0 0 (by decide))
  have Z4196 := (m.poolC true [14, 21] [32] 0 1 (by decide))
  have Z4198 := (m.poolC true [14, 22] [16] 1 0 (by decide))
  have Z4202 := (m.poolC true [14, 25] [16] 1 0 (by decide))
  have Z4206 := (m.poolC true [14, 26] [16] 1 0 (by decide))
  have Z4208 := (m.poolC true [14, 26] [32] 0 1 (by decide))
  have Z4210 := (m.poolC true [14, 31] [16] 1 0 (by decide))
  have Z4212 := (m.poolC true [14, 31] [32] 0 1 (by decide))
  have Z4219 := (m.poolC true [14, 37] [32] 0 0 (by decide))
  have Z4220 := (m.poolC true [14, 37] [32] 0 1 (by decide))
  have Z4222 := (m.poolC true [14, 38] [16] 1 0 (by decide))
  have Z4224 := (m.poolC true [14, 38] [32] 0 1 (by decide))
  have Z4226 := (m.poolC true [14, 41] [16] 1 0 (by decide))
  have Z4227 := (m.poolC true [14, 41] [32] 0 0 (by decide))
  have Z4228 := (m.poolC true [14, 41] [32] 0 1 (by decide))
  have Z4231 := (m.poolC true [14, 42] [32] 0 0 (by decide))
  have Z4232 := (m.poolC true [14, 42] [32] 0 1 (by decide))
  have Z4234 := (m.poolC true [14, 47] [16] 1 0 (by decide))
  have Z4236 := (m.poolC true [14, 47] [32] 0 1 (by decide))
  have Z4238 := (m.poolC true [14, 55] [16] 1 0 (by decide))
  have Z4239 := (m.poolC true [14, 55] [32] 0 0 (by decide))
  have Z4240 := (m.poolC true [14, 55] [32] 0 1 (by decide))
  have Z4246 := (m.poolC true [14, 61] [16] 1 0 (by decide))
  have Z4248 := (m.poolC true [14, 61] [32] 0 1 (by decide))
  have Z4314 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4316 := (m.poolC true [21, 22] [32] 0 1 (by decide))
  have Z4318 := (m.poolC true [21, 25] [16] 1 0 (by decide))
  have Z4322 := (m.poolC true [21, 26] [16] 1 0 (by decide))
  have Z4326 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4334 := (m.poolC true [21, 37] [16] 1 0 (by decide))
  have Z4336 := (m.poolC true [21, 37] [32] 0 1 (by decide))
  have Z4339 := (m.poolC true [21, 38] [32] 0 0 (by decide))
  have Z4340 := (m.poolC true [21, 38] [32] 0 1 (by decide))
  have Z4343 := (m.poolC true [21, 41] [32] 0 0 (by decide))
  have Z4346 := (m.poolC true [21, 42] [16] 1 0 (by decide))
  have Z4347 := (m.poolC true [21, 42] [32] 0 0 (by decide))
  have Z4353 := (m.poolC true [21, 55] [16] 0 0 (by decide))
  have Z4354 := (m.poolC true [21, 55] [16] 1 0 (by decide))
  have Z4355 := (m.poolC true [21, 55] [32] 0 0 (by decide))
  have Z4356 := (m.poolC true [21, 55] [32] 0 1 (by decide))
  have Z4362 := (m.poolC true [21, 61] [16] 1 0 (by decide))
  have Z4374 := (m.poolC true [22, 26] [16] 1 0 (by decide))
  have Z4378 := (m.poolC true [22, 31] [16] 1 0 (by decide))
  have Z4386 := (m.poolC true [22, 37] [16] 1 0 (by decide))
  have Z4388 := (m.poolC true [22, 37] [32] 0 1 (by decide))
  have Z4392 := (m.poolC true [22, 38] [32] 0 1 (by decide))
  have Z4394 := (m.poolC true [22, 41] [16] 1 0 (by decide))
  have Z4401 := (m.poolC true [22, 47] [16] 0 0 (by decide))
  have Z4402 := (m.poolC true [22, 47] [16] 1 0 (by decide))
  have Z4405 := (m.poolC true [22, 55] [16] 0 0 (by decide))
  have Z4406 := (m.poolC true [22, 55] [16] 1 0 (by decide))
  have Z4407 := (m.poolC true [22, 55] [32] 0 0 (by decide))
  have Z4408 := (m.poolC true [22, 55] [32] 0 1 (by decide))
  have Z4414 := (m.poolC true [22, 61] [16] 1 0 (by decide))
  have Z4422 := (m.poolC true [25, 26] [16] 1 0 (by decide))
  have Z4423 := (m.poolC true [25, 26] [32] 0 0 (by decide))
  have Z4426 := (m.poolC true [25, 31] [16] 1 0 (by decide))
  have Z4427 := (m.poolC true [25, 31] [32] 0 0 (by decide))
  have Z4432 := (m.poolC true [25, 35] [32] 0 1 (by decide))
  have Z4436 := (m.poolC true [25, 37] [32] 0 1 (by decide))
  have Z4442 := (m.poolC true [25, 41] [16] 1 0 (by decide))
  have Z4443 := (m.poolC true [25, 41] [32] 0 0 (by decide))
  have Z4450 := (m.poolC true [25, 47] [16] 1 0 (by decide))
  have Z4454 := (m.poolC true [25, 55] [16] 1 0 (by decide))
  have Z4455 := (m.poolC true [25, 55] [32] 0 0 (by decide))
  have Z4462 := (m.poolC true [25, 61] [16] 1 0 (by decide))
  have Z4463 := (m.poolC true [25, 61] [32] 0 0 (by decide))
  have Z4470 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4476 := (m.poolC true [26, 35] [32] 0 1 (by decide))
  have Z4478 := (m.poolC true [26, 37] [16] 1 0 (by decide))
  have Z4494 := (m.poolC true [26, 47] [16] 1 0 (by decide))
  have Z4497 := (m.poolC true [26, 55] [16] 0 0 (by decide))
  have Z4498 := (m.poolC true [26, 55] [16] 1 0 (by decide))
  have Z4499 := (m.poolC true [26, 55] [32] 0 0 (by decide))
  have Z4506 := (m.poolC true [26, 61] [16] 1 0 (by decide))
  have Z4508 := (m.poolC true [26, 61] [32] 0 1 (by decide))
  have Z4523 := (m.poolC true [31, 38] [32] 0 0 (by decide))
  have Z4526 := (m.poolC true [31, 41] [16] 1 0 (by decide))
  have Z4527 := (m.poolC true [31, 41] [32] 0 0 (by decide))
  have Z4530 := (m.poolC true [31, 42] [16] 1 0 (by decide))
  have Z4531 := (m.poolC true [31, 42] [32] 0 0 (by decide))
  have Z4534 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4536 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4538 := (m.poolC true [31, 55] [16] 1 0 (by decide))
  have Z4539 := (m.poolC true [31, 55] [32] 0 0 (by decide))
  have Z4540 := (m.poolC true [31, 55] [32] 0 1 (by decide))
  have Z4546 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4548 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4553 := (m.poolC true [35, 37] [16] 0 0 (by decide))
  have Z4556 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4564 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4575 := (m.poolC true [35, 55] [32] 0 0 (by decide))
  have Z4576 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4584 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4595 := (m.poolC true [37, 41] [32] 0 0 (by decide))
  have Z4596 := (m.poolC true [37, 41] [32] 0 1 (by decide))
  have Z4602 := (m.poolC true [37, 47] [16] 1 0 (by decide))
  have Z4604 := (m.poolC true [37, 47] [32] 0 1 (by decide))
  have Z4606 := (m.poolC true [37, 55] [16] 1 0 (by decide))
  have Z4607 := (m.poolC true [37, 55] [32] 0 0 (by decide))
  have Z4608 := (m.poolC true [37, 55] [32] 0 1 (by decide))
  have Z4614 := (m.poolC true [37, 61] [16] 1 0 (by decide))
  have Z4615 := (m.poolC true [37, 61] [32] 0 0 (by decide))
  have Z4623 := (m.poolC true [38, 41] [32] 0 0 (by decide))
  have Z4630 := (m.poolC true [38, 47] [16] 1 0 (by decide))
  have Z4634 := (m.poolC true [38, 55] [16] 1 0 (by decide))
  have Z4635 := (m.poolC true [38, 55] [32] 0 0 (by decide))
  have Z4636 := (m.poolC true [38, 55] [32] 0 1 (by decide))
  have Z4642 := (m.poolC true [38, 61] [16] 1 0 (by decide))
  have Z4643 := (m.poolC true [38, 61] [32] 0 0 (by decide))
  have Z4652 := (m.poolC true [41, 42] [32] 0 1 (by decide))
  have Z4654 := (m.poolC true [41, 47] [16] 1 0 (by decide))
  have Z4657 := (m.poolC true [41, 55] [16] 0 0 (by decide))
  have Z4658 := (m.poolC true [41, 55] [16] 1 0 (by decide))
  have Z4659 := (m.poolC true [41, 55] [32] 0 0 (by decide))
  have Z4660 := (m.poolC true [41, 55] [32] 0 1 (by decide))
  have Z4666 := (m.poolC true [41, 61] [16] 1 0 (by decide))
  have Z4668 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4677 := (m.poolC true [42, 55] [16] 0 0 (by decide))
  have Z4678 := (m.poolC true [42, 55] [16] 1 0 (by decide))
  have Z4679 := (m.poolC true [42, 55] [32] 0 0 (by decide))
  have Z4687 := (m.poolC true [42, 61] [32] 0 0 (by decide))
  have Z4688 := (m.poolC true [42, 61] [32] 0 1 (by decide))
  have Z4693 := (m.poolC true [47, 55] [16] 0 0 (by decide))
  have Z4694 := (m.poolC true [47, 55] [16] 1 0 (by decide))
  have Z4695 := (m.poolC true [47, 55] [32] 0 0 (by decide))
  have Z4696 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4702 := (m.poolC true [47, 61] [16] 1 0 (by decide))
  have Z4714 := (m.poolC true [55, 61] [16] 1 0 (by decide))
  have Z4715 := (m.poolC true [55, 61] [32] 0 0 (by decide))
  have Z4716 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [7, 11, 14] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [7, 11, 22] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [7, 11, 25] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [7, 11, 35] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [7, 11, 37] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [7, 11, 38] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [7, 11, 41] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [7, 11, 47] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [7, 11, 55] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 61] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [7, 13, 38] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 55] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 14, 21] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [7, 14, 22] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [7, 14, 25] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [7, 14, 26] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 31] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 14, 35] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 14, 37] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [7, 14, 38] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 14, 41] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [7, 14, 42] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 14, 47] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 14, 55] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 14, 61] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 21, 37] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [7, 21, 38] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 21, 41] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [7, 22, 26] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [7, 22, 37] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [7, 22, 38] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [7, 25, 26] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [7, 25, 35] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [7, 25, 37] [] 0 0 (by decide))
  have Z4830 := (m.poolC true [7, 25, 38] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 25, 41] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [7, 25, 47] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [7, 25, 55] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [7, 26, 37] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [7, 26, 41] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [7, 26, 47] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [7, 26, 55] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [7, 31, 37] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [7, 31, 38] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 35, 41] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [7, 37, 38] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [7, 37, 41] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [7, 37, 55] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 37, 61] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [7, 38, 41] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [7, 38, 55] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [7, 41, 47] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 41, 55] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [7, 42, 47] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [7, 42, 55] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 14] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [11, 13, 61] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 14, 25] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [11, 14, 26] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 14, 31] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [11, 14, 35] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [11, 14, 41] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [11, 14, 42] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 14, 47] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [11, 14, 55] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 14, 61] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [11, 22, 38] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [11, 22, 55] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [11, 25, 61] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [11, 26, 61] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [11, 31, 38] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [11, 35, 61] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [11, 37, 42] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [11, 38, 41] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [11, 38, 42] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [11, 38, 55] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [11, 38, 61] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [11, 42, 61] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [11, 55, 61] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [13, 14, 22] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 14, 26] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 14, 31] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [13, 14, 35] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 14, 41] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 14, 42] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 14, 55] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 14, 61] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [13, 31, 38] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [13, 38, 55] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [14, 21, 22] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [14, 21, 35] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [14, 21, 41] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [14, 21, 42] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [14, 21, 55] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [14, 22, 31] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [14, 22, 38] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [14, 22, 41] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [14, 22, 42] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 47] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [14, 22, 55] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [14, 22, 61] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [14, 25, 26] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [14, 25, 31] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [14, 25, 35] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [14, 25, 37] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [14, 25, 38] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [14, 25, 41] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [14, 25, 42] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [14, 25, 55] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [14, 25, 61] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [14, 26, 41] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [14, 26, 42] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 47] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [14, 26, 55] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [14, 31, 35] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [14, 31, 37] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [14, 31, 38] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [14, 31, 42] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [14, 31, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [14, 31, 61] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [14, 35, 41] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [14, 35, 55] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [14, 35, 61] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [14, 37, 42] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [14, 37, 47] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [14, 37, 55] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [14, 37, 61] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [14, 38, 41] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [14, 38, 42] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [14, 38, 55] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [14, 38, 61] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [14, 41, 42] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [14, 41, 47] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [14, 41, 55] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [14, 41, 61] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 42, 47] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [14, 42, 55] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [14, 42, 61] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [14, 47, 55] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [14, 55, 61] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [21, 22, 25] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [21, 25, 38] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [21, 31, 38] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [21, 35, 61] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [21, 37, 38] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [21, 38, 47] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [21, 38, 55] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [21, 38, 61] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [22, 25, 41] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [22, 25, 55] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [22, 26, 38] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [22, 31, 35] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [22, 35, 38] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [22, 35, 55] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [22, 35, 61] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [22, 37, 55] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [22, 38, 41] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [22, 38, 42] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [22, 38, 47] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [22, 38, 55] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [22, 42, 47] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [22, 42, 55] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [25, 31, 38] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [25, 35, 61] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [25, 38, 55] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [25, 38, 61] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [25, 42, 61] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [26, 31, 38] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [26, 35, 38] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [26, 38, 55] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [26, 41, 61] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [26, 55, 61] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [31, 35, 38] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [31, 37, 38] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [31, 38, 42] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [31, 38, 55] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [31, 38, 61] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [31, 42, 61] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [35, 38, 41] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [35, 38, 42] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [35, 38, 55] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [35, 38, 61] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [35, 41, 61] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [35, 42, 61] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [37, 38, 55] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [37, 42, 61] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [37, 55, 61] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [38, 41, 55] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [38, 42, 55] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [38, 47, 55] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [42, 55, 61] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5875 := (m.poolC false [3] [12, 60] 1 0 (by decide))
  have Z5899 := (m.poolC false [17] [12, 60] 1 0 (by decide))
  have Z5915 := (m.poolC false [33] [12, 60] 1 0 (by decide))
  have Z5923 := (m.poolC false [39] [12, 60] 1 0 (by decide))
  have Z5935 := (m.poolC false [53] [12, 60] 1 0 (by decide))
  have Z5939 := (m.poolC false [54] [12, 60] 1 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [12] 1 0 (by decide))
  have Z5958 := (m.poolC false [3, 6] [12] 1 0 (by decide))
  have Z5962 := (m.poolC false [3, 9] [12] 1 0 (by decide))
  have Z5966 := (m.poolC false [3, 10] [12] 1 0 (by decide))
  have Z5970 := (m.poolC false [3, 15] [12] 1 0 (by decide))
  have Z5974 := (m.poolC false [3, 17] [12] 1 0 (by decide))
  have Z5978 := (m.poolC false [3, 18] [12] 1 0 (by decide))
  have Z5982 := (m.poolC false [3, 23] [12] 1 0 (by decide))
  have Z5986 := (m.poolC false [3, 27] [12] 1 0 (by decide))
  have Z5990 := (m.poolC false [3, 33] [12] 1 0 (by decide))
  have Z5994 := (m.poolC false [3, 34] [12] 1 0 (by decide))
  have Z5998 := (m.poolC false [3, 39] [12] 1 0 (by decide))
  have Z6006 := (m.poolC false [3, 51] [12] 1 0 (by decide))
  have Z6010 := (m.poolC false [3, 53] [12] 1 0 (by decide))
  have Z6014 := (m.poolC false [3, 54] [12] 1 0 (by decide))
  have Z6018 := (m.poolC false [3, 57] [12] 1 0 (by decide))
  have Z6022 := (m.poolC false [3, 58] [12] 1 0 (by decide))
  have Z6026 := (m.poolC false [3, 63] [12] 1 0 (by decide))
  have Z6030 := (m.poolC false [5, 6] [12] 1 0 (by decide))
  have Z6034 := (m.poolC false [5, 9] [12] 1 0 (by decide))
  have Z6038 := (m.poolC false [5, 10] [12] 1 0 (by decide))
  have Z6042 := (m.poolC false [5, 15] [12] 1 0 (by decide))
  have Z6043 := (m.poolC false [5, 15] [60] 0 0 (by decide))
  have Z6046 := (m.poolC false [5, 17] [12] 1 0 (by decide))
  have Z6050 := (m.poolC false [5, 18] [12] 1 0 (by decide))
  have Z6054 := (m.poolC false [5, 23] [12] 1 0 (by decide))
  have Z6058 := (m.poolC false [5, 27] [12] 1 0 (by decide))
  have Z6062 := (m.poolC false [5, 33] [12] 1 0 (by decide))
  have Z6066 := (m.poolC false [5, 34] [12] 1 0 (by decide))
  have Z6070 := (m.poolC false [5, 39] [12] 1 0 (by decide))
  have Z6078 := (m.poolC false [5, 51] [12] 1 0 (by decide))
  have Z6082 := (m.poolC false [5, 53] [12] 1 0 (by decide))
  have Z6086 := (m.poolC false [5, 54] [12] 1 0 (by decide))
  have Z6090 := (m.poolC false [5, 57] [12] 1 0 (by decide))
  have Z6094 := (m.poolC false [5, 58] [12] 1 0 (by decide))
  have Z6098 := (m.poolC false [5, 63] [12] 1 0 (by decide))
  have Z6102 := (m.poolC false [6, 9] [12] 1 0 (by decide))
  have Z6106 := (m.poolC false [6, 10] [12] 1 0 (by decide))
  have Z6110 := (m.poolC false [6, 15] [12] 1 0 (by decide))
  have Z6114 := (m.poolC false [6, 17] [12] 1 0 (by decide))
  have Z6118 := (m.poolC false [6, 18] [12] 1 0 (by decide))
  have Z6122 := (m.poolC false [6, 23] [12] 1 0 (by decide))
  have Z6126 := (m.poolC false [6, 27] [12] 1 0 (by decide))
  have Z6130 := (m.poolC false [6, 33] [12] 1 0 (by decide))
  have Z6134 := (m.poolC false [6, 34] [12] 1 0 (by decide))
  have Z6138 := (m.poolC false [6, 39] [12] 1 0 (by decide))
  have Z6146 := (m.poolC false [6, 51] [12] 1 0 (by decide))
  have Z6150 := (m.poolC false [6, 53] [12] 1 0 (by decide))
  have Z6154 := (m.poolC false [6, 54] [12] 1 0 (by decide))
  have Z6158 := (m.poolC false [6, 57] [12] 1 0 (by decide))
  have Z6162 := (m.poolC false [6, 58] [12] 1 0 (by decide))
  have Z6166 := (m.poolC false [6, 63] [12] 1 0 (by decide))
  have Z6170 := (m.poolC false [9, 10] [12] 1 0 (by decide))
  have Z6174 := (m.poolC false [9, 15] [12] 1 0 (by decide))
  have Z6178 := (m.poolC false [9, 17] [12] 1 0 (by decide))
  have Z6182 := (m.poolC false [9, 18] [12] 1 0 (by decide))
  have Z6186 := (m.poolC false [9, 23] [12] 1 0 (by decide))
  have Z6190 := (m.poolC false [9, 27] [12] 1 0 (by decide))
  have Z6194 := (m.poolC false [9, 33] [12] 1 0 (by decide))
  have Z6198 := (m.poolC false [9, 34] [12] 1 0 (by decide))
  have Z6202 := (m.poolC false [9, 39] [12] 1 0 (by decide))
  have Z6210 := (m.poolC false [9, 51] [12] 1 0 (by decide))
  have Z6214 := (m.poolC false [9, 53] [12] 1 0 (by decide))
  have Z6218 := (m.poolC false [9, 54] [12] 1 0 (by decide))
  have Z6222 := (m.poolC false [9, 57] [12] 1 0 (by decide))
  have Z6226 := (m.poolC false [9, 58] [12] 1 0 (by decide))
  have Z6234 := (m.poolC false [10, 15] [12] 1 0 (by decide))
  have Z6235 := (m.poolC false [10, 15] [60] 0 0 (by decide))
  have Z6238 := (m.poolC false [10, 17] [12] 1 0 (by decide))
  have Z6242 := (m.poolC false [10, 18] [12] 1 0 (by decide))
  have Z6246 := (m.poolC false [10, 23] [12] 1 0 (by decide))
  have Z6250 := (m.poolC false [10, 27] [12] 1 0 (by decide))
  have Z6254 := (m.poolC false [10, 33] [12] 1 0 (by decide))
  have Z6258 := (m.poolC false [10, 34] [12] 1 0 (by decide))
  have Z6262 := (m.poolC false [10, 39] [12] 1 0 (by decide))
  have Z6270 := (m.poolC false [10, 51] [12] 1 0 (by decide))
  have Z6274 := (m.poolC false [10, 53] [12] 1 0 (by decide))
  have Z6278 := (m.poolC false [10, 54] [12] 1 0 (by decide))
  have Z6282 := (m.poolC false [10, 57] [12] 1 0 (by decide))
  have Z6286 := (m.poolC false [10, 58] [12] 1 0 (by decide))
  have Z6290 := (m.poolC false [10, 63] [12] 1 0 (by decide))
  have Z6294 := (m.poolC false [15, 17] [12] 1 0 (by decide))
  have Z6295 := (m.poolC false [15, 17] [60] 0 0 (by decide))
  have Z6298 := (m.poolC false [15, 18] [12] 1 0 (by decide))
  have Z6302 := (m.poolC false [15, 23] [12] 1 0 (by decide))
  have Z6306 := (m.poolC false [15, 27] [12] 1 0 (by decide))
  have Z6307 := (m.poolC false [15, 27] [60] 0 0 (by decide))
  have Z6309 := (m.poolC false [15, 33] [12] 0 0 (by decide))
  have Z6310 := (m.poolC false [15, 33] [12] 1 0 (by decide))
  have Z6311 := (m.poolC false [15, 33] [60] 0 0 (by decide))
  have Z6314 := (m.poolC false [15, 34] [12] 1 0 (by decide))
  have Z6315 := (m.poolC false [15, 34] [60] 0 0 (by decide))
  have Z6317 := (m.poolC false [15, 39] [12] 0 0 (by decide))
  have Z6318 := (m.poolC false [15, 39] [12] 1 0 (by decide))
  have Z6319 := (m.poolC false [15, 39] [60] 0 0 (by decide))
  have Z6326 := (m.poolC false [15, 51] [12] 1 0 (by decide))
  have Z6330 := (m.poolC false [15, 53] [12] 1 0 (by decide))
  have Z6331 := (m.poolC false [15, 53] [60] 0 0 (by decide))
  have Z6334 := (m.poolC false [15, 54] [12] 1 0 (by decide))
  have Z6337 := (m.poolC false [15, 57] [12] 0 0 (by decide))
  have Z6341 := (m.poolC false [15, 58] [12] 0 0 (by decide))
  have Z6342 := (m.poolC false [15, 58] [12] 1 0 (by decide))
  have Z6343 := (m.poolC false [15, 58] [60] 0 0 (by decide))
  have Z6346 := (m.poolC false [15, 63] [12] 1 0 (by decide))
  have Z6350 := (m.poolC false [17, 18] [12] 1 0 (by decide))
  have Z6354 := (m.poolC false [17, 23] [12] 1 0 (by decide))
  have Z6358 := (m.poolC false [17, 27] [12] 1 0 (by decide))
  have Z6362 := (m.poolC false [17, 33] [12] 1 0 (by decide))
  have Z6366 := (m.poolC false [17, 34] [12] 1 0 (by decide))
  have Z6369 := (m.poolC false [17, 39] [12] 0 0 (by decide))
  have Z6370 := (m.poolC false [17, 39] [12] 1 0 (by decide))
  have Z6371 := (m.poolC false [17, 39] [60] 0 0 (by decide))
  have Z6378 := (m.poolC false [17, 51] [12] 1 0 (by decide))
  have Z6382 := (m.poolC false [17, 53] [12] 1 0 (by decide))
  have Z6386 := (m.poolC false [17, 54] [12] 1 0 (by decide))
  have Z6390 := (m.poolC false [17, 57] [12] 1 0 (by decide))
  have Z6394 := (m.poolC false [17, 58] [12] 1 0 (by decide))
  have Z6398 := (m.poolC false [17, 63] [12] 1 0 (by decide))
  have Z6402 := (m.poolC false [18, 23] [12] 1 0 (by decide))
  have Z6406 := (m.poolC false [18, 27] [12] 1 0 (by decide))
  have Z6410 := (m.poolC false [18, 33] [12] 1 0 (by decide))
  have Z6414 := (m.poolC false [18, 34] [12] 1 0 (by decide))
  have Z6418 := (m.poolC false [18, 39] [12] 1 0 (by decide))
  have Z6426 := (m.poolC false [18, 51] [12] 1 0 (by decide))
  have Z6430 := (m.poolC false [18, 53] [12] 1 0 (by decide))
  have Z6434 := (m.poolC false [18, 54] [12] 1 0 (by decide))
  have Z6438 := (m.poolC false [18, 57] [12] 1 0 (by decide))
  have Z6442 := (m.poolC false [18, 58] [12] 1 0 (by decide))
  have Z6446 := (m.poolC false [18, 63] [12] 1 0 (by decide))
  have Z6450 := (m.poolC false [23, 27] [12] 1 0 (by decide))
  have Z6454 := (m.poolC false [23, 33] [12] 1 0 (by decide))
  have Z6458 := (m.poolC false [23, 34] [12] 1 0 (by decide))
  have Z6462 := (m.poolC false [23, 39] [12] 1 0 (by decide))
  have Z6470 := (m.poolC false [23, 51] [12] 1 0 (by decide))
  have Z6474 := (m.poolC false [23, 53] [12] 1 0 (by decide))
  have Z6478 := (m.poolC false [23, 54] [12] 1 0 (by decide))
  have Z6482 := (m.poolC false [23, 57] [12] 1 0 (by decide))
  have Z6486 := (m.poolC false [23, 58] [12] 1 0 (by decide))
  have Z6490 := (m.poolC false [23, 63] [12] 1 0 (by decide))
  have Z6494 := (m.poolC false [27, 33] [12] 1 0 (by decide))
  have Z6498 := (m.poolC false [27, 34] [12] 1 0 (by decide))
  have Z6502 := (m.poolC false [27, 39] [12] 1 0 (by decide))
  have Z6510 := (m.poolC false [27, 51] [12] 1 0 (by decide))
  have Z6514 := (m.poolC false [27, 53] [12] 1 0 (by decide))
  have Z6518 := (m.poolC false [27, 54] [12] 1 0 (by decide))
  have Z6530 := (m.poolC false [27, 63] [12] 1 0 (by decide))
  have Z6534 := (m.poolC false [33, 34] [12] 1 0 (by decide))
  have Z6538 := (m.poolC false [33, 39] [12] 1 0 (by decide))
  have Z6546 := (m.poolC false [33, 51] [12] 1 0 (by decide))
  have Z6550 := (m.poolC false [33, 53] [12] 1 0 (by decide))
  have Z6554 := (m.poolC false [33, 54] [12] 1 0 (by decide))
  have Z6558 := (m.poolC false [33, 57] [12] 1 0 (by decide))
  have Z6562 := (m.poolC false [33, 58] [12] 1 0 (by decide))
  have Z6566 := (m.poolC false [33, 63] [12] 1 0 (by decide))
  have Z6570 := (m.poolC false [34, 39] [12] 1 0 (by decide))
  have Z6578 := (m.poolC false [34, 51] [12] 1 0 (by decide))
  have Z6582 := (m.poolC false [34, 53] [12] 1 0 (by decide))
  have Z6586 := (m.poolC false [34, 54] [12] 1 0 (by decide))
  have Z6590 := (m.poolC false [34, 57] [12] 1 0 (by decide))
  have Z6594 := (m.poolC false [34, 58] [12] 1 0 (by decide))
  have Z6598 := (m.poolC false [34, 63] [12] 1 0 (by decide))
  have Z6606 := (m.poolC false [39, 51] [12] 1 0 (by decide))
  have Z6610 := (m.poolC false [39, 53] [12] 1 0 (by decide))
  have Z6614 := (m.poolC false [39, 54] [12] 1 0 (by decide))
  have Z6654 := (m.poolC false [51, 53] [12] 1 0 (by decide))
  have Z6658 := (m.poolC false [51, 54] [12] 1 0 (by decide))
  have Z6662 := (m.poolC false [51, 57] [12] 1 0 (by decide))
  have Z6666 := (m.poolC false [51, 58] [12] 1 0 (by decide))
  have Z6670 := (m.poolC false [51, 63] [12] 1 0 (by decide))
  have Z6674 := (m.poolC false [53, 54] [12] 1 0 (by decide))
  have Z6678 := (m.poolC false [53, 57] [12] 1 0 (by decide))
  have Z6681 := (m.poolC false [53, 58] [12] 0 0 (by decide))
  have Z6682 := (m.poolC false [53, 58] [12] 1 0 (by decide))
  have Z6683 := (m.poolC false [53, 58] [60] 0 0 (by decide))
  have Z6686 := (m.poolC false [53, 63] [12] 1 0 (by decide))
  have Z6690 := (m.poolC false [54, 57] [12] 1 0 (by decide))
  have Z6694 := (m.poolC false [54, 58] [12] 1 0 (by decide))
  have Z6698 := (m.poolC false [54, 63] [12] 1 0 (by decide))
  have Z6702 := (m.poolC false [57, 58] [12] 1 0 (by decide))
  have Z6706 := (m.poolC false [57, 63] [12] 1 0 (by decide))
  have Z6710 := (m.poolC false [58, 63] [12] 1 0 (by decide))
  have Z6734 := (m.poolC false [3, 6, 17] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 6, 23] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 6, 33] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 6, 34] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 6, 39] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 6, 53] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 6, 57] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 10, 17] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 10, 53] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 10, 57] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 53] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 15, 57] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 58] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 15, 63] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 63] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 57] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 23, 53] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 23, 54] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 23, 57] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 23, 58] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 23, 63] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 27, 57] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 33, 54] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 57] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 58] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 63] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 34, 57] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 63] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 39, 57] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 39, 58] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 39, 63] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 51, 63] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 53, 54] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 53, 57] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 53, 58] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 53, 63] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 15, 57] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 15, 58] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 15, 63] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 53, 57] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 53, 58] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [6, 10, 33] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [6, 10, 39] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [6, 15, 18] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [6, 15, 33] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [6, 15, 54] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [6, 15, 58] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [6, 15, 63] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [6, 17, 23] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [6, 17, 33] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [6, 17, 39] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [6, 18, 33] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [6, 23, 33] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [6, 27, 39] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [6, 33, 34] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [6, 33, 39] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [6, 33, 53] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [6, 33, 63] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [6, 39, 54] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [6, 39, 57] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [6, 53, 57] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [6, 53, 58] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [9, 10, 57] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [9, 15, 53] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [9, 15, 57] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [9, 15, 58] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [9, 15, 63] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7214 := (m.poolC false [9, 17, 63] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [9, 23, 63] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [9, 53, 57] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [9, 53, 58] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [9, 53, 63] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [9, 57, 63] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [10, 15, 18] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [10, 15, 23] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [10, 15, 33] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [10, 15, 53] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [10, 15, 54] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [10, 15, 57] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [10, 15, 58] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [10, 17, 33] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [10, 17, 39] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [10, 23, 57] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [10, 39, 58] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [10, 53, 57] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [10, 53, 58] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [15, 17, 33] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [15, 17, 53] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [15, 17, 57] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [15, 17, 58] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [15, 17, 63] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 33] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [15, 18, 54] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 18, 58] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [15, 18, 63] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [15, 23, 33] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [15, 23, 53] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [15, 23, 54] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [15, 23, 57] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [15, 23, 58] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [15, 23, 63] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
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
  have Z7459 := (m.poolC false [15, 34, 58] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [15, 34, 63] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 39, 53] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [15, 39, 54] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [15, 39, 57] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 39, 58] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [15, 39, 63] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [15, 51, 58] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [15, 51, 63] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [15, 53, 57] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 53, 58] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [15, 53, 63] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 54, 58] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [15, 54, 63] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [15, 57, 58] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [15, 57, 63] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [15, 58, 63] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 23, 54] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [17, 23, 57] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 23, 58] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 33, 57] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 33, 63] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [17, 34, 57] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 39, 54] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [17, 39, 57] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 39, 58] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [17, 39, 63] [] 0 0 (by decide))
  have Z7558 := (m.poolC false [17, 53, 57] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 53, 58] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [17, 57, 63] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 23, 33] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [18, 23, 57] [] 0 0 (by decide))
  have Z7580 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 33, 53] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7609 := (m.poolC false [18, 39, 57] [] 0 0 (by decide))
  have Z7610 := (m.poolC false [18, 39, 58] [] 0 0 (by decide))
  have Z7624 := (m.poolC false [18, 53, 57] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 53, 58] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [23, 27, 63] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [23, 33, 53] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [23, 33, 54] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [23, 33, 57] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [23, 33, 58] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [23, 33, 63] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [23, 34, 53] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [23, 34, 57] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [23, 39, 53] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [23, 51, 53] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [23, 51, 57] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [23, 53, 54] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [23, 53, 57] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [23, 53, 58] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [23, 53, 63] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [23, 57, 58] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [23, 57, 63] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [27, 33, 53] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [27, 33, 57] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [27, 39, 57] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [27, 39, 58] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [27, 53, 57] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [27, 53, 58] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [27, 53, 63] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [33, 34, 54] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [33, 34, 57] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 63] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [33, 39, 54] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [33, 39, 57] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 39, 58] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 51, 63] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [33, 53, 54] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [33, 53, 57] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 53, 58] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [33, 53, 63] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [33, 54, 63] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [34, 39, 53] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [34, 39, 54] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [34, 39, 57] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [34, 39, 58] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [34, 51, 53] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [34, 53, 57] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [34, 53, 58] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [34, 53, 63] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [39, 53, 57] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [39, 53, 58] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [51, 53, 57] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [51, 53, 58] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [51, 57, 63] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [51, 58, 63] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [53, 54, 57] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [53, 54, 58] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [53, 57, 58] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [53, 57, 63] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [53, 58, 63] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [57, 58, 63] [] 0 0 (by decide))
  intro h8 h44 h56 h60 h64 h68 h79 h80 h84 h98 h103 h108 h120 h124 h127
  have u8 := negOk (f:=f) (i:=8) (fun eq => h8 ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := posOk (f:=f) (i:=44) ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mpr h44)
  have u56 := negOk (f:=f) (i:=56) (fun eq => h56 ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mp eq))
  have u60 := posOk (f:=f) (i:=60) ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mpr h60)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u68 := negOk (f:=f) (i:=68) (fun eq => h68 ((cell (p:=z) (x:=3) (s:=1) (by decide) (by decide)).mp eq))
  have u79 := negOk (f:=f) (i:=79) (fun eq => h79 ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mp eq))
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u98 := negOk (f:=f) (i:=98) (fun eq => h98 ((cell (p:=z) (x:=33) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := posOk (f:=f) (i:=127) ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mpr h127)
  have u1 := Z1
  have u65 := Z2
  have u20 := (R u84 Z989 84)
  have u29 := Z1466
  have u93 := Z1467
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have u125 := (R u127 (R u109 (R u93 Z3147 93) 109) 127)
  have u63 := (R u127 Z3211 127)
  have good : Claims4 f s38412 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3370,(R Z7080 u80 80),(R u1 Z3 1)⟩,⟨Z750,Z4388,Z750,Z750⟩,⟨(R u84 Z1456 84),(R (R Z5144 u56 56) u120 120),(R u84 Z1456 84),(R u84 Z1456 84)⟩,⟨(R u109 Z2324 109),Z6034,(R u109 Z2324 109),(R u109 Z2324 109)⟩⟩,⟨⟨(R u1 Z206 1),Z3594,(R (R Z7413 u80 80) u98 98),(R u1 Z206 1)⟩,⟨(R u84 Z1028 84),(R Z4642 u103 103),(R u84 Z1028 84),(R u84 Z1028 84)⟩,⟨Z1645,(R (R (R Z5299 u56 56) u79 79) u120 120),Z1645,Z1645⟩,⟨(R u113 Z2514 113),(R Z6298 u80 80),(R u113 Z2514 113),(R u113 Z2514 113)⟩⟩,⟨⟨(R u1 Z415 1),Z3837,(R Z7528 u98 98),(R u1 Z415 1)⟩,⟨Z1184,(R Z4817 u8 8),Z1184,Z1184⟩,⟨(R u109 Z1905 109),Z5588,(R u109 Z1905 109),(R u109 Z1905 109)⟩,⟨(R Z2757 u56 56),(R Z6538 u98 98),(R Z2757 u56 56),(R Z2757 u56 56)⟩⟩,⟨⟨Z558,Z4136,(R Z7745 u98 98),Z558⟩,⟨Z1346,(R Z4971 u103 103),Z1346,Z1346⟩,⟨Z2136,Z5736,Z2136,Z2136⟩,⟨(R u60 Z3054 60),(R Z6801 u68 68),(R u60 Z3054 60),(R u60 Z3054 60)⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),Z3456,(R Z7173 u80 80),(R u65 Z25 65)⟩,⟨(R u49 (R u1 Z840 1) 49),Z4442,(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨(R u93 Z1494 93),(R Z5212 u79 79),(R u93 Z1494 93),(R u93 Z1494 93)⟩,⟨(R u109 Z2358 109),(R Z6098 u64 64),(R u109 Z2358 109),(R u109 Z2358 109)⟩⟩,⟨⟨Z276,Z3644,(R (R Z7443 u64 64) u80 80),Z276⟩,⟨(R u93 Z1088 93),(R (R Z4694 u56 56) u120 120),(R u93 Z1088 93),(R u93 Z1088 93)⟩,⟨Z1725,Z5449,Z1725,Z1725⟩,⟨(R u49 Z2531 49),(R Z6337 u80 80),(R u49 Z2531 49),(R u49 Z2531 49)⟩⟩,⟨⟨Z470,(R Z3975 u8 8),(R Z7588 u98 98),Z470⟩,⟨(R (R (R Z1224 u8 8) u20 20) u56 56),(R (R (R Z4845 u8 8) u56 56) u120 120),(R (R (R Z1224 u8 8) u20 20) u56 56),(R (R (R Z1224 u8 8) u20 20) u56 56)⟩,⟨Z1946,Z5618,Z1946,Z1946⟩,⟨(R (R Z2809 u56 56) u63 63),Z6614,(R (R Z2809 u56 56) u63 63),(R (R Z2809 u56 56) u63 63)⟩⟩,⟨⟨Z576,(R (R Z4176 u56 56) u120 120),Z7788,Z576⟩,⟨Z1365,Z5006,Z1365,Z1365⟩,⟨(R (R Z2188 u98 98) u108 108),Z5777,(R (R Z2188 u98 98) u108 108),(R (R Z2188 u98 98) u108 108)⟩,⟨Z3183,(R (R Z6829 u68 68) u98 98),Z3183,Z3183⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3501,Z7284,(R u1 Z44 1)⟩,⟨(R u84 Z921 84),(R Z4523 u103 103),(R u84 Z921 84),(R u84 Z921 84)⟩,⟨(R u93 Z1529 93),(R (R Z5239 u79 79) u103 103),(R u93 Z1529 93),(R u93 Z1529 93)⟩,⟨(R u127 (R u109 Z2420 109) 127),(R Z6166 u64 64),(R u127 (R u109 Z2420 109) 127),(R u127 (R u109 Z2420 109) 127)⟩⟩,⟨⟨Z295,Z3713,(R Z7464 u80 80),Z295⟩,⟨Z1119,(R Z4746 u8 8),Z1119,Z1119⟩,⟨(R Z1814 u103 103),(R Z5483 u103 103),(R Z1814 u103 103),(R Z1814 u103 103)⟩,⟨(R u49 Z2590 49),Z6390,(R u49 Z2590 49),(R u49 Z2590 49)⟩⟩,⟨⟨Z498,(R (R (R Z4036 u8 8) u56 56) u120 120),(R (R Z7651 u64 64) u98 98),Z498⟩,⟨(R u29 Z1260 29),(R (R (R (R Z4879 u8 8) u56 56) u103 103) u120 120),(R u29 Z1260 29),(R u29 Z1260 29)⟩,⟨Z1984,(R (R Z5659 u56 56) u120 120),Z1984,Z1984⟩,⟨(R u113 Z2939 113),(R Z6706 u64 64),(R u113 Z2939 113),(R u113 Z2939 113)⟩⟩,⟨⟨Z618,(R Z4226 u79 79),Z618,Z618⟩,⟨Z1401,Z5037,Z1401,Z1401⟩,⟨(R Z2240 u108 108),(R (R Z5839 u56 56) u120 120),(R Z2240 u108 108),(R Z2240 u108 108)⟩,⟨(R u127 Z3247 127),(R Z6852 u68 68),(R u127 Z3247 127),(R u127 Z3247 127)⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3547,Z7312,(R u1 Z104 1)⟩,⟨(R u84 Z968 84),(R (R Z4576 u56 56) u120 120),(R u84 Z968 84),(R u84 Z968 84)⟩,⟨(R u93 Z1580 93),(R Z5270 u79 79),(R u93 Z1580 93),(R u93 Z1580 93)⟩,⟨(R (R Z2487 u80 80) u108 108),(R Z6235 u80 80),(R (R Z2487 u80 80) u108 108),(R (R Z2487 u80 80) u108 108)⟩⟩,⟨⟨(R Z349 u103 103),Z3767,Z7496,(R Z349 u103 103)⟩,⟨Z1148,(R (R Z4775 u8 8) u79 79),Z1148,Z1148⟩,⟨Z1831,Z5540,Z1831,Z1831⟩,⟨(R (R Z2675 u120 120) u124 124),Z6458,(R (R Z2675 u120 120) u124 124),(R (R Z2675 u120 120) u124 124)⟩⟩,⟨⟨Z519,Z4094,(R Z7694 u98 98),Z519⟩,⟨Z1321,Z4916,Z1321,Z1321⟩,⟨Z2069,Z5711,Z2069,Z2069⟩,⟨Z2992,(R Z6776 u68 68),Z2992,Z2992⟩⟩,⟨⟨Z714,Z4326,Z714,Z714⟩,⟨(R u60 Z1420 60),Z5088,(R u60 Z1420 60),(R u60 Z1420 60)⟩,⟨(R u60 (R u44 Z2261 44) 60),(R Z5966 u68 68),(R u60 (R u44 Z2261 44) 60),(R u60 (R u44 Z2261 44) 60)⟩,⟨Z3323,(R Z6944 u80 80),Z3323,Z3323⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z8 1),Z3382,Z7087,(R u1 Z8 1)⟩,⟨Z783,Z4402,Z783,Z783⟩,⟨(R u29 Z1474 29),(R (R Z5153 u56 56) u120 120),(R u29 Z1474 29),(R u29 Z1474 29)⟩,⟨(R u45 Z2330 45),Z6046,(R u45 Z2330 45),(R u45 Z2330 45)⟩⟩,⟨⟨(R u65 Z227 65),Z3614,(R (R Z7422 u64 64) u80 80),(R u65 Z227 65)⟩,⟨(R u84 (R Z1038 u68 68) 84),(R (R Z4657 u56 56) u120 120),(R u84 (R Z1038 u68 68) 84),(R u84 (R Z1038 u68 68) 84)⟩,⟨(R Z1655 u80 80),Z5418,(R Z1655 u80 80),(R Z1655 u80 80)⟩,⟨(R u113 Z2518 113),(R (R Z6309 u80 80) u98 98),(R u113 Z2518 113),(R u113 Z2518 113)⟩⟩,⟨⟨(R u65 Z434 65),Z3861,Z7540,(R u65 Z434 65)⟩,⟨Z1192,(R Z4827 u8 8),Z1192,Z1192⟩,⟨Z1924,Z5599,Z1924,Z1924⟩,⟨Z2777,(R Z6558 u98 98),Z2777,Z2777⟩⟩,⟨⟨Z562,Z4144,(R (R Z7758 u64 64) u98 98),Z562⟩,⟨Z1350,Z4981,Z1350,Z1350⟩,⟨(R u44 Z2147 44),(R (R Z5748 u56 56) u120 120),(R u44 Z2147 44),(R u44 Z2147 44)⟩,⟨(R u60 Z3061 60),(R (R Z6808 u68 68) u98 98),(R u60 Z3061 60),(R u60 Z3061 60)⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3463,(R Z7191 u80 80),(R u65 Z29 65)⟩,⟨(R u113 (R u65 Z866 65) 113),(R (R Z4455 u56 56) u120 120),(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨(R u29 Z1501 29),(R (R (R Z5218 u56 56) u79 79) u120 120),(R u29 Z1501 29),(R u29 Z1501 29)⟩,⟨(R u109 Z2362 109),Z6114,(R u109 Z2362 109),(R u109 Z2362 109)⟩⟩,⟨⟨Z283,Z3651,(R (R Z7448 u80 80) u98 98),Z283⟩,⟨Z1098,(R (R Z4714 u56 56) u120 120),Z1098,Z1098⟩,⟨Z1735,Z5457,Z1735,Z1735⟩,⟨(R u113 Z2552 113),(R (R Z6346 u64 64) u80 80),(R u113 Z2552 113),(R u113 Z2552 113)⟩⟩,⟨⟨Z477,(R Z3994 u8 8),Z7599,Z477⟩,⟨Z1229,(R Z4852 u8 8),Z1229,Z1229⟩,⟨Z1950,(R (R (R Z5628 u56 56) u103 103) u120 120),Z1950,Z1950⟩,⟨(R u127 Z2828 127),Z6666,(R u127 Z2828 127),(R u127 Z2828 127)⟩⟩,⟨⟨(R u44 Z581 44),(R Z4195 u79 79),Z7810,(R u44 Z581 44)⟩,⟨Z1377,Z5015,Z1377,Z1377⟩,⟨(R u44 Z2199 44),(R (R Z5798 u56 56) u120 120),(R u44 Z2199 44),(R u44 Z2199 44)⟩,⟨Z3198,(R Z6836 u68 68),Z3198,Z3198⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3517,(R Z7294 u80 80),(R u65 Z69 65)⟩,⟨Z926,Z4531,Z926,Z926⟩,⟨(R u93 Z1533 93),(R Z5245 u79 79),(R u93 Z1533 93),(R u93 Z1533 93)⟩,⟨Z2444,Z6182,Z2444,Z2444⟩⟩,⟨⟨Z299,Z3735,(R Z7477 u80 80),Z299⟩,⟨Z1131,(R Z4753 u8 8),Z1131,Z1131⟩,⟨Z1819,(R (R Z5490 u56 56) u120 120),Z1819,Z1819⟩,⟨(R u113 Z2604 113),Z6406,(R u113 Z2604 113),(R u113 Z2604 113)⟩⟩,⟨⟨Z502,(R Z4054 u79 79),Z7662,Z502⟩,⟨(R u93 Z1286 93),(R Z4889 u8 8),(R u93 Z1286 93),(R u93 Z1286 93)⟩,⟨Z1996,Z5675,Z1996,Z1996⟩,⟨(R u60 Z2950 60),(R (R Z6738 u68 68) u98 98),(R u60 Z2950 60),(R u60 Z2950 60)⟩⟩,⟨⟨(R u45 (R u29 Z638 29) 45),(R Z4232 u79 79),(R u45 (R u29 Z638 29) 45),(R u45 (R u29 Z638 29) 45)⟩,⟨Z1406,Z5045,Z1406,Z1406⟩,⟨(R u44 Z2246 44),(R (R Z5853 u56 56) u120 120),(R u44 Z2246 44),(R u44 Z2246 44)⟩,⟨(R u127 (R Z3261 u125 125) 127),(R Z6858 u68 68),(R u127 (R Z3261 u125 125) 127),(R u127 (R Z3261 u125 125) 127)⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3564,Z7375,(R u65 Z128 65)⟩,⟨(R u84 Z972 84),Z4602,(R u84 Z972 84),(R u84 Z972 84)⟩,⟨(R u127 (R u93 Z1592 93) 127),(R Z5280 u79 79),(R u127 (R u93 Z1592 93) 127),(R u127 (R u93 Z1592 93) 127)⟩,⟨(R u49 Z2494 49),Z6250,(R u49 Z2494 49),(R u49 Z2494 49)⟩⟩,⟨⟨Z382,Z3794,Z7504,Z382⟩,⟨Z1154,(R (R Z4779 u8 8) u79 79),Z1154,Z1154⟩,⟨(R u44 Z1835 44),(R (R Z5555 u56 56) u120 120),(R u44 Z1835 44),(R u44 Z1835 44)⟩,⟨(R u49 Z2700 49),Z6478,(R u49 Z2700 49),(R u49 Z2700 49)⟩⟩,⟨⟨Z529,Z4102,Z7724,Z529⟩,⟨Z1328,(R Z4925 u79 79),Z1328,Z1328⟩,⟨(R (R Z2079 u103 103) u120 120),(R Z5717 u103 103),(R (R Z2079 u103 103) u120 120),(R (R Z2079 u103 103) u120 120)⟩,⟨(R Z2996 u124 124),(R (R (R Z6783 u68 68) u80 80) u98 98),(R Z2996 u124 124),(R Z2996 u124 124)⟩⟩,⟨⟨(R Z720 u80 80),(R Z4340 u103 103),(R Z720 u80 80),(R Z720 u80 80)⟩,⟨(R u60 Z1429 60),Z5104,(R u60 Z1429 60),(R u60 Z1429 60)⟩,⟨(R u45 Z2299 45),(R Z5982 u68 68),(R u45 Z2299 45),(R u45 Z2299 45)⟩,⟨Z3335,(R Z6972 u98 98),Z3335,Z3335⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3410,(R Z7128 u98 98),(R u1 Z16 1)⟩,⟨Z790,(R (R Z4408 u56 56) u120 120),Z790,Z790⟩,⟨(R u93 Z1484 93),Z5173,(R u93 Z1484 93),(R u93 Z1484 93)⟩,⟨(R u45 Z2334 45),(R Z6062 u98 98),(R u45 Z2334 45),(R u45 Z2334 45)⟩⟩,⟨⟨Z247,Z3619,(R Z7430 u80 80),Z247⟩,⟨Z1042,Z4666,Z1042,Z1042⟩,⟨(R u49 (R u1 Z1669 1) 49),Z5433,(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u49 Z2523 49),(R Z6315 u80 80),(R u49 Z2523 49),(R u49 Z2523 49)⟩⟩,⟨⟨(R u65 Z447 65),Z3874,Z7544,(R u65 Z447 65)⟩,⟨Z1196,(R Z4831 u8 8),Z1196,Z1196⟩,⟨Z1934,Z5603,Z1934,Z1934⟩,⟨(R Z2781 u120 120),Z6578,(R Z2781 u120 120),(R Z2781 u120 120)⟩⟩,⟨⟨Z566,Z4152,(R (R Z7762 u64 64) u98 98),Z566⟩,⟨Z1354,Z4991,Z1354,Z1354⟩,⟨Z2156,(R Z5762 u103 103),Z2156,Z2156⟩,⟨(R u60 (R u44 Z3072 44) 60),(R (R Z6819 u68 68) u98 98),(R u60 (R u44 Z3072 44) 60),(R u60 (R u44 Z3072 44) 60)⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3471,(R Z7199 u80 80),(R u1 Z36 1)⟩,⟨Z883,Z4476,Z883,Z883⟩,⟨(R u29 Z1505 29),(R Z5229 u79 79),(R u29 Z1505 29),(R u29 Z1505 29)⟩,⟨(R u45 Z2383 45),(R Z6130 u98 98),(R u45 Z2383 45),(R u45 Z2383 45)⟩⟩,⟨⟨Z287,Z3677,(R (R (R Z7452 u64 64) u80 80) u98 98),Z287⟩,⟨Z1105,(R (R Z4734 u8 8) u79 79),Z1105,Z1105⟩,⟨Z1787,Z5466,Z1787,Z1787⟩,⟨Z2575,(R Z6362 u98 98),Z2575,Z2575⟩⟩,⟨⟨Z486,(R Z4013 u8 8),Z7625,Z486⟩,⟨Z1235,(R Z4863 u8 8),Z1235,Z1235⟩,⟨(R Z1971 u98 98),(R (R Z5639 u56 56) u120 120),(R Z1971 u98 98),(R Z1971 u98 98)⟩,⟨(R u49 Z2895 49),Z6681,(R u49 Z2895 49),(R u49 Z2895 49)⟩⟩,⟨⟨(R u44 Z585 44),(R Z4206 u79 79),(R Z7842 u64 64),(R u44 Z585 44)⟩,⟨Z1384,Z5022,Z1384,Z1384⟩,⟨Z2230,(R (R Z5807 u56 56) u120 120),Z2230,Z2230⟩,⟨(R Z3206 u125 125),(R (R Z6843 u68 68) u98 98),(R Z3206 u125 125),(R Z3206 u125 125)⟩⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3530,(R Z7298 u80 80),(R u1 Z90 1)⟩,⟨Z936,(R (R Z4539 u56 56) u120 120),Z936,Z936⟩,⟨Z1552,(R (R (R Z5254 u56 56) u79 79) u120 120),Z1552,Z1552⟩,⟨(R Z2459 u64 64),Z6198,(R Z2459 u64 64),(R Z2459 u64 64)⟩⟩,⟨⟨Z316,Z3741,(R (R Z7482 u64 64) u80 80),Z316⟩,⟨Z1139,(R Z4761 u8 8),Z1139,Z1139⟩,⟨(R u44 Z1823 44),(R (R Z5504 u56 56) u120 120),(R u44 Z1823 44),(R u44 Z1823 44)⟩,⟨(R u113 Z2614 113),Z6426,(R u113 Z2614 113),(R u113 Z2614 113)⟩⟩,⟨⟨Z506,Z4070,Z7679,Z506⟩,⟨(R u93 Z1299 93),(R Z4904 u79 79),(R u93 Z1299 93),(R u93 Z1299 93)⟩,⟨Z2031,(R (R Z5689 u56 56) u120 120),Z2031,Z2031⟩,⟨(R u60 Z2961 60),(R Z6745 u68 68),(R u60 Z2961 60),(R u60 Z2961 60)⟩⟩,⟨⟨Z671,(R (R (R Z4239 u56 56) u79 79) u120 120),Z671,Z671⟩,⟨Z1410,(R Z5061 u79 79),Z1410,Z1410⟩,⟨(R u60 (R u44 Z2252 44) 60),Z5899,(R u60 (R u44 Z2252 44) 60),(R u60 (R u44 Z2252 44) 60)⟩,⟨(R u127 Z3300 127),(R (R Z6862 u64 64) u68 68),(R u127 Z3300 127),(R u127 Z3300 127)⟩⟩⟩,⟨⟨⟨(R (R Z162 u8 8) u20 20),Z3572,(R Z7399 u80 80),(R (R Z162 u8 8) u20 20)⟩,⟨Z988,(R (R Z4608 u56 56) u120 120),Z988,Z988⟩,⟨Z1623,(R (R Z5286 u79 79) u103 103),Z1623,Z1623⟩,⟨(R u113 Z2506 113),Z6270,(R u113 Z2506 113),(R u113 Z2506 113)⟩⟩,⟨⟨(R (R Z400 u68 68) u80 80),Z3811,Z7509,(R (R Z400 u68 68) u80 80)⟩,⟨Z1165,(R Z4802 u8 8),Z1165,Z1165⟩,⟨Z1850,(R (R (R Z5562 u56 56) u103 103) u120 120),Z1850,Z1850⟩,⟨(R u113 Z2719 113),(R Z6494 u98 98),(R u113 Z2719 113),(R u113 Z2719 113)⟩⟩,⟨⟨Z536,(R (R Z4108 u56 56) u120 120),(R Z7735 u98 98),Z536⟩,⟨Z1335,(R Z4931 u79 79),Z1335,Z1335⟩,⟨(R u45 Z2084 45),(R (R Z5721 u56 56) u120 120),(R u45 Z2084 45),(R u45 Z2084 45)⟩,⟨(R u60 Z3009 60),(R (R Z6788 u68 68) u80 80),(R u60 Z3009 60),(R u60 Z3009 60)⟩⟩,⟨⟨Z732,(R (R Z4353 u56 56) u120 120),Z732,Z732⟩,⟨(R u84 Z1441 84),Z5125,(R u84 Z1441 84),(R u84 Z1441 84)⟩,⟨(R u109 Z2313 109),(R Z5998 u68 68),(R u109 Z2313 109),(R u109 Z2313 109)⟩,⟨Z3352,Z7029,Z3352,Z3352⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3451,Z7148,(R u65 Z21 65)⟩,⟨(R Z799 u8 8),Z4426,(R Z799 u8 8),(R Z799 u8 8)⟩,⟨(R u93 Z1489 93),(R (R Z5179 u56 56) u120 120),(R u93 Z1489 93),(R u93 Z1489 93)⟩,⟨(R u45 Z2338 45),Z6082,(R u45 Z2338 45),(R u45 Z2338 45)⟩⟩,⟨⟨Z265,Z3635,(R (R Z7434 u80 80) u98 98),Z265⟩,⟨(R u93 Z1076 93),(R (R Z4679 u56 56) u120 120),(R u93 Z1076 93),(R u93 Z1076 93)⟩,⟨(R u113 (R u65 Z1701 65) 113),(R (R Z5439 u56 56) u120 120),(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u49 Z2527 49),(R Z6326 u80 80),(R u49 Z2527 49),(R u49 Z2527 49)⟩⟩,⟨⟨Z460,Z3878,(R Z7565 u64 64),Z460⟩,⟨Z1200,(R Z4838 u8 8),Z1200,Z1200⟩,⟨Z1940,Z5610,Z1940,Z1940⟩,⟨(R Z2786 u120 120),Z6594,(R Z2786 u120 120),(R Z2786 u120 120)⟩⟩,⟨⟨(R u44 Z572 44),Z4170,Z7772,(R u44 Z572 44)⟩,⟨Z1358,Z5002,Z1358,Z1358⟩,⟨(R (R Z2184 u98 98) u108 108),Z5769,(R (R Z2184 u98 98) u108 108),(R (R Z2184 u98 98) u108 108)⟩,⟨Z3158,(R Z6825 u68 68),Z3158,Z3158⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3495,Z7207,(R u1 Z40 1)⟩,⟨(R Z906 u20 20),(R (R Z4498 u56 56) u120 120),(R Z906 u20 20),(R Z906 u20 20)⟩,⟨(R u29 Z1509 29),(R Z5235 u79 79),(R u29 Z1509 29),(R u29 Z1509 29)⟩,⟨(R u45 Z2395 45),Z6150,(R u45 Z2395 45),(R u45 Z2395 45)⟩⟩,⟨⟨Z291,Z3689,(R Z7459 u80 80),Z291⟩,⟨Z1111,(R Z4741 u8 8),Z1111,Z1111⟩,⟨Z1800,Z5474,Z1800,Z1800⟩,⟨(R u49 Z2579 49),Z6371,(R u49 Z2579 49),(R u49 Z2579 49)⟩⟩,⟨⟨Z492,(R Z4030 u8 8),(R Z7647 u98 98),Z492⟩,⟨(R u84 Z1244 84),(R Z4869 u8 8),(R u84 Z1244 84),(R u84 Z1244 84)⟩,⟨(R Z1975 u98 98),(R (R Z5648 u56 56) u120 120),(R Z1975 u98 98),(R Z1975 u98 98)⟩,⟨(R u113 Z2927 113),Z6690,(R u113 Z2927 113),(R u113 Z2927 113)⟩⟩,⟨⟨(R (R Z614 u80 80) u108 108),(R Z4219 u79 79),(R Z7847 u64 64),(R (R Z614 u80 80) u108 108)⟩,⟨Z1394,(R Z5030 u103 103),Z1394,Z1394⟩,⟨(R Z2236 u108 108),(R (R (R Z5824 u56 56) u103 103) u120 120),(R Z2236 u108 108),(R Z2236 u108 108)⟩,⟨(R u127 Z3242 127),(R (R (R Z6847 u64 64) u68 68) u98 98),(R u127 Z3242 127),(R u127 Z3242 127)⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3540,(R Z7304 u80 80),(R u1 Z100 1)⟩,⟨(R Z958 u20 20),Z4553,(R Z958 u20 20),(R Z958 u20 20)⟩,⟨(R u29 Z1556 29),(R Z5262 u79 79),(R u29 Z1556 29),(R u29 Z1556 29)⟩,⟨(R (R Z2483 u80 80) u108 108),Z6218,(R (R Z2483 u80 80) u108 108),(R (R Z2483 u80 80) u108 108)⟩⟩,⟨⟨Z329,Z3762,(R (R Z7487 u64 64) u80 80),Z329⟩,⟨Z1144,(R (R Z4771 u8 8) u79 79),Z1144,Z1144⟩,⟨(R u44 Z1827 44),Z5527,(R u44 Z1827 44),(R u44 Z1827 44)⟩,⟨Z2628,Z6442,Z2628,Z2628⟩⟩,⟨⟨Z510,Z4078,(R Z7686 u64 64),Z510⟩,⟨Z1311,Z4911,Z1311,Z1311⟩,⟨(R (R Z2053 u8 8) u56 56),(R (R Z5698 u56 56) u120 120),(R (R Z2053 u8 8) u56 56),(R (R Z2053 u8 8) u56 56)⟩,⟨Z2979,(R (R Z6764 u68 68) u80 80),Z2979,Z2979⟩⟩,⟨⟨Z693,Z4314,Z693,Z693⟩,⟨Z1414,(R Z5067 u79 79),Z1414,Z1414⟩,⟨(R u60 (R u44 Z2256 44) 60),Z5939,(R u60 (R u44 Z2256 44) 60),(R u60 (R u44 Z2256 44) 60)⟩,⟨Z3318,(R Z6875 u68 68),Z3318,Z3318⟩⟩⟩,⟨⟨⟨(R (R Z166 u8 8) u20 20),Z3585,(R Z7408 u80 80),(R (R Z166 u8 8) u20 20)⟩,⟨(R u84 Z1020 84),(R Z4630 u103 103),(R u84 Z1020 84),(R u84 Z1020 84)⟩,⟨(R Z1630 u64 64),(R Z5293 u79 79),(R Z1630 u64 64),(R Z1630 u64 64)⟩,⟨(R u113 Z2510 113),Z6286,(R u113 Z2510 113),(R u113 Z2510 113)⟩⟩,⟨⟨(R (R Z405 u68 68) u80 80),Z3821,Z7517,(R (R Z405 u68 68) u80 80)⟩,⟨Z1172,(R (R (R Z4809 u8 8) u56 56) u120 120),Z1172,Z1172⟩,⟨(R (R Z1869 u68 68) u108 108),(R (R Z5573 u56 56) u120 120),(R (R Z1869 u68 68) u108 108),(R (R Z1869 u68 68) u108 108)⟩,⟨Z2734,Z6514,Z2734,Z2734⟩⟩,⟨⟨Z546,(R Z4122 u79 79),(R (R Z7740 u64 64) u98 98),Z546⟩,⟨Z1342,Z4956,Z1342,Z1342⟩,⟨(R u109 Z2115 109),(R Z5730 u103 103),(R u109 Z2115 109),(R u109 Z2115 109)⟩,⟨(R u127 Z3042 127),(R Z6794 u68 68),(R u127 Z3042 127),(R u127 Z3042 127)⟩⟩,⟨⟨Z745,Z4362,Z745,Z745⟩,⟨(R u84 Z1447 84),(R Z5140 u103 103),(R u84 Z1447 84),(R u84 Z1447 84)⟩,⟨(R u109 Z2318 109),(R Z6018 u68 68),(R u109 Z2318 109),(R u109 Z2318 109)⟩,⟨Z3359,(R Z7070 u80 80),Z3359,Z3359⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3372,(R (R Z7081 u64 64) u80 80),(R u1 Z5 1)⟩,⟨Z778,(R Z4392 u103 103),Z778,Z778⟩,⟨(R Z1462 u124 124),Z5146,(R Z1462 u124 124),(R Z1462 u124 124)⟩,⟨(R u109 Z2326 109),Z6038,(R u109 Z2326 109),(R u109 Z2326 109)⟩⟩,⟨⟨Z218,Z3595,(R Z7415 u80 80),Z218⟩,⟨(R u84 Z1030 84),(R Z4643 u103 103),(R u84 Z1030 84),(R u84 Z1030 84)⟩,⟨Z1650,(R Z5301 u79 79),Z1650,Z1650⟩,⟨(R u113 Z2515 113),(R Z6302 u80 80),(R u113 Z2515 113),(R u113 Z2515 113)⟩⟩,⟨⟨(R u1 Z420 1),Z3841,(R (R Z7530 u64 64) u98 98),(R u1 Z420 1)⟩,⟨Z1186,(R (R Z4818 u8 8) u103 103),Z1186,Z1186⟩,⟨(R u109 Z1906 109),Z5593,(R u109 Z1906 109),(R u109 Z1906 109)⟩,⟨Z2768,(R Z6546 u98 98),Z2768,Z2768⟩⟩,⟨⟨(R Z559 u79 79),Z4138,(R Z7746 u98 98),(R Z559 u79 79)⟩,⟨Z1347,(R (R Z4975 u56 56) u120 120),Z1347,Z1347⟩,⟨(R u44 Z2138 44),(R (R Z5739 u56 56) u120 120),(R u44 Z2138 44),(R u44 Z2138 44)⟩,⟨(R u60 (R u44 Z3055 44) 60),(R Z6803 u68 68),(R u60 (R u44 Z3055 44) 60),(R u60 (R u44 Z3055 44) 60)⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),Z3458,Z7185,(R u65 Z26 65)⟩,⟨(R u49 (R u1 Z846 1) 49),Z4443,(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨(R u93 Z1496 93),(R Z5213 u79 79),(R u93 Z1496 93),(R u93 Z1496 93)⟩,⟨(R u109 Z2359 109),Z6102,(R u109 Z2359 109),(R u109 Z2359 109)⟩⟩,⟨⟨Z277,Z3645,(R (R Z7444 u80 80) u98 98),Z277⟩,⟨Z1091,(R (R Z4695 u56 56) u120 120),Z1091,Z1091⟩,⟨Z1729,(R (R Z5450 u56 56) u120 120),Z1729,Z1729⟩,⟨(R u49 Z2532 49),(R Z6341 u80 80),(R u49 Z2532 49),(R u49 Z2532 49)⟩⟩,⟨⟨Z471,(R Z3978 u8 8),(R Z7589 u98 98),Z471⟩,⟨(R (R (R Z1226 u8 8) u20 20) u56 56),(R Z4849 u8 8),(R (R (R Z1226 u8 8) u20 20) u56 56),(R (R (R Z1226 u8 8) u20 20) u56 56)⟩,⟨Z1947,Z5619,Z1947,Z1947⟩,⟨(R Z2810 u56 56),Z6654,(R Z2810 u56 56),(R Z2810 u56 56)⟩⟩,⟨⟨(R u44 Z578 44),Z4182,Z7789,(R u44 Z578 44)⟩,⟨Z1368,Z5007,Z1368,Z1368⟩,⟨Z2189,(R (R Z5779 u56 56) u120 120),Z2189,Z2189⟩,⟨Z3195,(R Z6830 u68 68),Z3195,Z3195⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3503,Z7285,(R u1 Z45 1)⟩,⟨(R u84 Z922 84),Z4526,(R u84 Z922 84),(R u84 Z922 84)⟩,⟨(R u93 Z1530 93),(R Z5240 u79 79),(R u93 Z1530 93),(R u93 Z1530 93)⟩,⟨Z2435,Z6170,Z2435,Z2435⟩⟩,⟨⟨Z296,Z3726,(R Z7465 u80 80),Z296⟩,⟨Z1120,(R (R (R Z4747 u8 8) u56 56) u120 120),Z1120,Z1120⟩,⟨Z1815,(R (R (R Z5484 u56 56) u103 103) u120 120),Z1815,Z1815⟩,⟨(R u49 Z2591 49),Z6394,(R u49 Z2591 49),(R u49 Z2591 49)⟩⟩,⟨⟨Z499,(R Z4042 u8 8),Z7652,Z499⟩,⟨(R u29 Z1267 29),(R Z4884 u8 8),(R u29 Z1267 29),(R u29 Z1267 29)⟩,⟨Z1987,(R Z5664 u103 103),Z1987,Z1987⟩,⟨(R Z2942 u125 125),(R Z6710 u64 64),(R Z2942 u125 125),(R Z2942 u125 125)⟩⟩,⟨⟨(R u45 (R u29 Z628 29) 45),(R Z4227 u79 79),(R u45 (R u29 Z628 29) 45),(R u45 (R u29 Z628 29) 45)⟩,⟨Z1402,(R (R Z5038 u56 56) u120 120),Z1402,Z1402⟩,⟨Z2241,(R (R Z5843 u56 56) u120 120),Z2241,Z2241⟩,⟨(R u127 (R Z3258 u125 125) 127),(R Z6853 u68 68),(R u127 (R Z3258 u125 125) 127),(R u127 (R Z3258 u125 125) 127)⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3550,Z7340,(R u65 Z125 65)⟩,⟨(R u84 Z969 84),Z4584,(R u84 Z969 84),(R u84 Z969 84)⟩,⟨(R u93 Z1581 93),(R (R (R Z5273 u56 56) u79 79) u120 120),(R u93 Z1581 93),(R u93 Z1581 93)⟩,⟨(R u49 Z2490 49),Z6238,(R u49 Z2490 49),(R u49 Z2490 49)⟩⟩,⟨⟨(R (R Z350 u79 79) u103 103),Z3773,Z7501,(R (R Z350 u79 79) u103 103)⟩,⟨Z1149,(R (R (R Z4776 u8 8) u79 79) u103 103),Z1149,Z1149⟩,⟨(R u44 Z1832 44),(R Z5543 u103 103),(R u44 Z1832 44),(R u44 Z1832 44)⟩,⟨Z2681,Z6462,Z2681,Z2681⟩⟩,⟨⟨Z522,Z4095,Z7697,Z522⟩,⟨Z1322,(R (R Z4917 u56 56) u120 120),Z1322,Z1322⟩,⟨Z2071,Z5712,Z2071,Z2071⟩,⟨(R Z2993 u124 124),(R (R Z6779 u68 68) u80 80),(R Z2993 u124 124),(R Z2993 u124 124)⟩⟩,⟨⟨Z715,Z4334,Z715,Z715⟩,⟨(R u60 Z1423 60),Z5093,(R u60 Z1423 60),(R u60 Z1423 60)⟩,⟨(R u60 (R u44 Z2262 44) 60),(R (R Z5970 u68 68) u80 80),(R u60 (R u44 Z2262 44) 60),(R u60 (R u44 Z2262 44) 60)⟩,⟨Z3325,(R (R Z6945 u64 64) u80 80),Z3325,Z3325⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),Z3385,(R Z7097 u98 98),(R u1 Z11 1)⟩,⟨Z784,(R (R Z4405 u56 56) u120 120),Z784,Z784⟩,⟨(R u29 Z1476 29),Z5155,(R u29 Z1476 29),(R u29 Z1476 29)⟩,⟨(R u45 Z2331 45),Z6050,(R u45 Z2331 45),(R u45 Z2331 45)⟩⟩,⟨⟨(R u65 Z233 65),Z3615,(R (R Z7424 u80 80) u98 98),(R u65 Z233 65)⟩,⟨(R u84 (R Z1039 u68 68) 84),(R (R Z4658 u56 56) u120 120),(R u84 (R Z1039 u68 68) 84),(R u84 (R Z1039 u68 68) 84)⟩,⟨(R Z1656 u80 80),Z5422,(R Z1656 u80 80),(R Z1656 u80 80)⟩,⟨(R u113 Z2519 113),(R (R Z6310 u80 80) u98 98),(R u113 Z2519 113),(R u113 Z2519 113)⟩⟩,⟨⟨(R u65 Z440 65),Z3866,Z7541,(R u65 Z440 65)⟩,⟨Z1193,(R Z4828 u8 8),Z1193,Z1193⟩,⟨Z1925,(R Z5600 u103 103),Z1925,Z1925⟩,⟨Z2778,(R Z6562 u98 98),Z2778,Z2778⟩⟩,⟨⟨(R Z563 u79 79),Z4146,(R Z7759 u98 98),(R Z563 u79 79)⟩,⟨Z1351,Z4986,Z1351,Z1351⟩,⟨(R u44 Z2150 44),Z5754,(R u44 Z2150 44),(R u44 Z2150 44)⟩,⟨(R u60 (R u44 Z3062 44) 60),(R Z6810 u68 68),(R u60 (R u44 Z3062 44) 60),(R u60 (R u44 Z3062 44) 60)⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3464,(R (R Z7192 u80 80) u98 98),(R u65 Z31 65)⟩,⟨(R u113 (R u65 Z872 65) 113),Z4462,(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨(R u29 Z1502 29),(R Z5224 u79 79),(R u29 Z1502 29),(R u29 Z1502 29)⟩,⟨(R u109 Z2363 109),Z6118,(R u109 Z2363 109),(R u109 Z2363 109)⟩⟩,⟨⟨Z284,Z3671,(R (R Z7449 u80 80) u98 98),Z284⟩,⟨Z1099,(R (R Z4715 u56 56) u120 120),Z1099,Z1099⟩,⟨Z1736,Z5458,Z1736,Z1736⟩,⟨(R u113 Z2553 113),Z6350,(R u113 Z2553 113),(R u113 Z2553 113)⟩⟩,⟨⟨Z478,(R Z3996 u8 8),Z7609,Z478⟩,⟨Z1230,(R (R (R Z4855 u8 8) u56 56) u120 120),Z1230,Z1230⟩,⟨Z1954,(R Z5630 u103 103),Z1954,Z1954⟩,⟨(R u127 Z2831 127),(R Z6670 u64 64),(R u127 Z2831 127),(R u127 Z2831 127)⟩⟩,⟨⟨Z582,(R Z4196 u79 79),Z7834,Z582⟩,⟨Z1380,Z5016,Z1380,Z1380⟩,⟨Z2204,Z5800,Z2204,Z2204⟩,⟨Z3199,(R (R Z6839 u68 68) u98 98),Z3199,Z3199⟩⟩⟩,⟨⟨⟨(R (R Z87 u68 68) u98 98),Z3521,(R Z7295 u80 80),(R (R Z87 u68 68) u98 98)⟩,⟨Z927,Z4534,Z927,Z927⟩,⟨(R u93 Z1534 93),(R Z5251 u79 79),(R u93 Z1534 93),(R u93 Z1534 93)⟩,⟨(R u44 Z2446 44),Z6186,(R u44 Z2446 44),(R u44 Z2446 44)⟩⟩,⟨⟨Z300,Z3737,(R (R Z7478 u64 64) u80 80),Z300⟩,⟨Z1133,(R Z4755 u8 8),Z1133,Z1133⟩,⟨(R u44 Z1820 44),Z5492,(R u44 Z1820 44),(R u44 Z1820 44)⟩,⟨(R u113 Z2605 113),(R Z6410 u98 98),(R u113 Z2605 113),(R u113 Z2605 113)⟩⟩,⟨⟨Z503,(R Z4055 u79 79),Z7673,Z503⟩,⟨(R u93 Z1287 93),(R (R (R Z4890 u8 8) u56 56) u120 120),(R u93 Z1287 93),(R u93 Z1287 93)⟩,⟨Z1999,(R (R Z5676 u56 56) u120 120),Z1999,Z1999⟩,⟨Z2952,(R Z6739 u68 68),Z2952,Z2952⟩⟩,⟨⟨(R u109 (R u93 Z654 93) 109),(R Z4234 u79 79),(R u109 (R u93 Z654 93) 109),(R u109 (R u93 Z654 93) 109)⟩,⟨Z1407,(R (R Z5047 u56 56) u120 120),Z1407,Z1407⟩,⟨(R u60 (R u44 Z2248 44) 60),(R (R Z5858 u56 56) u120 120),(R u60 (R u44 Z2248 44) 60),(R u60 (R u44 Z2248 44) 60)⟩,⟨(R u127 (R Z3263 u125 125) 127),(R Z6859 u68 68),(R u127 (R Z3263 u125 125) 127),(R u127 (R Z3263 u125 125) 127)⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3566,Z7389,(R u65 Z129 65)⟩,⟨Z979,Z4604,Z979,Z979⟩,⟨(R u127 (R u93 Z1594 93) 127),(R (R (R Z5281 u56 56) u79 79) u120 120),(R u127 (R u93 Z1594 93) 127),(R u127 (R u93 Z1594 93) 127)⟩,⟨(R u49 Z2495 49),(R Z6254 u98 98),(R u49 Z2495 49),(R u49 Z2495 49)⟩⟩,⟨⟨Z383,Z3799,Z7506,Z383⟩,⟨Z1155,(R (R (R (R Z4780 u8 8) u56 56) u79 79) u120 120),Z1155,Z1155⟩,⟨(R u44 Z1836 44),(R Z5559 u103 103),(R u44 Z1836 44),(R u44 Z1836 44)⟩,⟨(R u113 Z2708 113),Z6482,(R u113 Z2708 113),(R u113 Z2708 113)⟩⟩,⟨⟨Z530,(R (R Z4105 u56 56) u120 120),Z7725,Z530⟩,⟨Z1329,(R Z4926 u79 79),Z1329,Z1329⟩,⟨(R (R Z2080 u103 103) u120 120),Z5718,(R (R Z2080 u103 103) u120 120),(R (R Z2080 u103 103) u120 120)⟩,⟨Z2997,(R (R Z6784 u68 68) u80 80),Z2997,Z2997⟩⟩,⟨⟨(R Z721 u80 80),Z4343,(R Z721 u80 80),(R Z721 u80 80)⟩,⟨(R u60 Z1432 60),(R (R Z5111 u56 56) u120 120),(R u60 Z1432 60),(R u60 Z1432 60)⟩,⟨(R u45 Z2300 45),(R Z5986 u68 68),(R u45 Z2300 45),(R u45 Z2300 45)⟩,⟨Z3337,Z6974,Z3337,Z3337⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3417,(R Z7129 u98 98),(R u1 Z18 1)⟩,⟨Z793,Z4414,Z793,Z793⟩,⟨(R u93 Z1485 93),(R (R Z5174 u56 56) u120 120),(R u93 Z1485 93),(R u93 Z1485 93)⟩,⟨(R u45 Z2335 45),Z6066,(R u45 Z2335 45),(R u45 Z2335 45)⟩⟩,⟨⟨Z255,Z3620,(R Z7431 u80 80),Z255⟩,⟨(R u29 Z1044 29),Z4668,(R u29 Z1044 29),(R u29 Z1044 29)⟩,⟨(R u49 (R u1 Z1675 1) 49),Z5434,(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u49 Z2524 49),(R Z6317 u80 80),(R u49 Z2524 49),(R u49 Z2524 49)⟩⟩,⟨⟨(R u65 Z452 65),Z3875,(R Z7545 u64 64),(R u65 Z452 65)⟩,⟨Z1197,(R Z4833 u8 8),Z1197,Z1197⟩,⟨Z1935,(R (R Z5604 u56 56) u120 120),Z1935,Z1935⟩,⟨(R Z2782 u120 120),Z6582,(R Z2782 u120 120),(R Z2782 u120 120)⟩⟩,⟨⟨Z567,Z4162,(R (R Z7765 u64 64) u98 98),Z567⟩,⟨Z1355,Z4997,Z1355,Z1355⟩,⟨Z2161,(R (R (R Z5764 u56 56) u103 103) u120 120),Z2161,Z2161⟩,⟨(R u45 (R u29 Z3115 29) 45),(R Z6820 u68 68),(R u45 (R u29 Z3115 29) 45),(R u45 (R u29 Z3115 29) 45)⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3488,(R Z7200 u80 80),(R u1 Z37 1)⟩,⟨Z901,Z4478,Z901,Z901⟩,⟨(R u29 Z1506 29),(R Z5230 u79 79),(R u29 Z1506 29),(R u29 Z1506 29)⟩,⟨(R u45 Z2384 45),Z6134,(R u45 Z2384 45),(R u45 Z2384 45)⟩⟩,⟨⟨Z288,Z3680,(R Z7453 u80 80),Z288⟩,⟨Z1106,(R Z4737 u8 8),Z1106,Z1106⟩,⟨Z1788,(R (R Z5469 u56 56) u120 120),Z1788,Z1788⟩,⟨(R u49 Z2576 49),Z6366,(R u49 Z2576 49),(R u49 Z2576 49)⟩⟩,⟨⟨Z488,(R (R Z4020 u8 8) u103 103),(R Z7642 u64 64),Z488⟩,⟨(R u84 Z1238 84),(R (R (R Z4864 u8 8) u56 56) u120 120),(R u84 Z1238 84),(R u84 Z1238 84)⟩,⟨(R Z1972 u98 98),Z5641,(R Z1972 u98 98),(R Z1972 u98 98)⟩,⟨(R u49 Z2902 49),Z6682,(R u49 Z2902 49),(R u49 Z2902 49)⟩⟩,⟨⟨Z594,(R Z4208 u79 79),Z7843,Z594⟩,⟨Z1385,Z5023,Z1385,Z1385⟩,⟨Z2231,(R (R Z5812 u56 56) u120 120),Z2231,Z2231⟩,⟨(R Z3207 u125 125),(R (R Z6844 u68 68) u98 98),(R Z3207 u125 125),(R Z3207 u125 125)⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3531,(R Z7299 u80 80),(R u1 Z91 1)⟩,⟨Z953,(R (R Z4540 u56 56) u120 120),Z953,Z953⟩,⟨Z1553,(R Z5258 u79 79),Z1553,Z1553⟩,⟨Z2469,Z6202,Z2469,Z2469⟩⟩,⟨⟨Z320,Z3756,(R Z7484 u80 80),Z320⟩,⟨Z1140,(R (R (R Z4764 u8 8) u56 56) u120 120),Z1140,Z1140⟩,⟨Z1824,Z5514,Z1824,Z1824⟩,⟨(R u113 Z2615 113),Z6430,(R u113 Z2615 113),(R u113 Z2615 113)⟩⟩,⟨⟨Z507,Z4071,Z7680,Z507⟩,⟨Z1304,Z4908,Z1304,Z1304⟩,⟨Z2032,Z5691,Z2032,Z2032⟩,⟨(R u60 Z2962 60),(R Z6748 u68 68),(R u60 Z2962 60),(R u60 Z2962 60)⟩⟩,⟨⟨Z682,(R (R (R Z4240 u56 56) u79 79) u120 120),Z682,Z682⟩,⟨Z1411,(R Z5062 u79 79),Z1411,Z1411⟩,⟨(R u44 Z2253 44),(R Z5915 u98 98),(R u44 Z2253 44),(R u44 Z2253 44)⟩,⟨Z3306,(R Z6869 u68 68),Z3306,Z3306⟩⟩⟩,⟨⟨⟨(R Z163 u8 8),Z3574,(R (R Z7401 u80 80) u98 98),(R Z163 u8 8)⟩,⟨(R u84 Z1016 84),Z4614,(R u84 Z1016 84),(R u84 Z1016 84)⟩,⟨Z1627,(R (R (R (R Z5288 u56 56) u79 79) u103 103) u120 120),Z1627,Z1627⟩,⟨(R u113 Z2507 113),Z6274,(R u113 Z2507 113),(R u113 Z2507 113)⟩⟩,⟨⟨(R (R Z401 u68 68) u80 80),Z3813,Z7510,(R (R Z401 u68 68) u80 80)⟩,⟨Z1167,(R Z4804 u8 8),Z1167,Z1167⟩,⟨(R (R (R Z1866 u68 68) u98 98) u108 108),Z5567,(R (R (R Z1866 u68 68) u98 98) u108 108),(R (R (R Z1866 u68 68) u98 98) u108 108)⟩,⟨(R u113 Z2720 113),Z6498,(R u113 Z2720 113),(R u113 Z2720 113)⟩⟩,⟨⟨Z537,Z4114,(R Z7736 u98 98),Z537⟩,⟨Z1336,(R Z4932 u79 79),Z1336,Z1336⟩,⟨(R u45 Z2090 45),Z5723,(R u45 Z2090 45),(R u45 Z2090 45)⟩,⟨(R Z3025 u63 63),(R (R Z6790 u68 68) u80 80),(R Z3025 u63 63),(R Z3025 u63 63)⟩⟩,⟨⟨Z733,(R (R Z4354 u56 56) u120 120),Z733,Z733⟩,⟨Z1442,Z5133,Z1442,Z1442⟩,⟨(R u109 Z2314 109),(R Z6006 u68 68),(R u109 Z2314 109),(R u109 Z2314 109)⟩,⟨Z3353,(R Z7058 u98 98),Z3353,Z3353⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3452,Z7149,(R u65 Z22 65)⟩,⟨(R Z802 u8 8),Z4427,(R Z802 u8 8),(R Z802 u8 8)⟩,⟨(R u93 Z1490 93),(R (R Z5183 u56 56) u120 120),(R u93 Z1490 93),(R u93 Z1490 93)⟩,⟨(R u45 Z2339 45),Z6086,(R u45 Z2339 45),(R u45 Z2339 45)⟩⟩,⟨⟨Z267,Z3639,(R Z7436 u80 80),Z267⟩,⟨(R u93 Z1077 93),Z4687,(R u93 Z1077 93),(R u93 Z1077 93)⟩,⟨(R u113 (R u65 Z1704 65) 113),Z5441,(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u49 Z2528 49),(R Z6330 u80 80),(R u49 Z2528 49),(R u49 Z2528 49)⟩⟩,⟨⟨Z465,Z3879,(R Z7568 u98 98),Z465⟩,⟨Z1201,(R Z4840 u8 8),Z1201,Z1201⟩,⟨Z1941,Z5612,Z1941,Z1941⟩,⟨Z2787,(R Z6598 u64 64),Z2787,Z2787⟩⟩,⟨⟨Z573,Z4172,Z7773,Z573⟩,⟨Z1359,Z5003,Z1359,Z1359⟩,⟨(R Z2185 u108 108),(R (R Z5770 u56 56) u120 120),(R Z2185 u108 108),(R Z2185 u108 108)⟩,⟨(R Z3180 u64 64),(R Z6826 u68 68),(R Z3180 u64 64),(R Z3180 u64 64)⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3496,(R Z7214 u64 64),(R u1 Z41 1)⟩,⟨(R Z907 u20 20),(R (R Z4499 u56 56) u120 120),(R Z907 u20 20),(R Z907 u20 20)⟩,⟨(R u29 Z1510 29),(R Z5236 u79 79),(R u29 Z1510 29),(R u29 Z1510 29)⟩,⟨(R u45 Z2397 45),Z6154,(R u45 Z2397 45),(R u45 Z2397 45)⟩⟩,⟨⟨Z292,Z3690,(R (R Z7460 u64 64) u80 80),Z292⟩,⟨Z1112,(R Z4742 u8 8),Z1112,Z1112⟩,⟨Z1811,Z5476,Z1811,Z1811⟩,⟨(R u49 Z2587 49),Z6378,(R u49 Z2587 49),(R u49 Z2587 49)⟩⟩,⟨⟨Z495,(R (R (R Z4033 u8 8) u56 56) u120 120),(R Z7648 u98 98),Z495⟩,⟨(R Z1251 u120 120),(R (R (R Z4872 u8 8) u56 56) u120 120),(R Z1251 u120 120),(R Z1251 u120 120)⟩,⟨(R Z1976 u98 98),Z5653,(R Z1976 u98 98),(R Z1976 u98 98)⟩,⟨(R u113 Z2928 113),Z6694,(R u113 Z2928 113),(R u113 Z2928 113)⟩⟩,⟨⟨(R (R Z615 u68 68) u108 108),(R Z4220 u79 79),(R Z7848 u64 64),(R (R Z615 u68 68) u108 108)⟩,⟨Z1395,(R (R (R Z5032 u56 56) u103 103) u120 120),Z1395,Z1395⟩,⟨(R Z2237 u108 108),(R (R (R Z5828 u56 56) u103 103) u120 120),(R Z2237 u108 108),(R Z2237 u108 108)⟩,⟨(R u127 Z3244 127),(R Z6848 u68 68),(R u127 Z3244 127),(R u127 Z3244 127)⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3542,(R Z7305 u80 80),(R u1 Z101 1)⟩,⟨(R Z959 u20 20),Z4556,(R Z959 u20 20),(R Z959 u20 20)⟩,⟨(R u29 Z1564 29),(R Z5263 u79 79),(R u29 Z1564 29),(R u29 Z1564 29)⟩,⟨(R (R Z2484 u80 80) u108 108),Z6222,(R (R Z2484 u80 80) u108 108),(R (R Z2484 u80 80) u108 108)⟩⟩,⟨⟨Z332,Z3763,(R (R Z7488 u64 64) u80 80),Z332⟩,⟨Z1145,(R (R Z4772 u8 8) u79 79),Z1145,Z1145⟩,⟨Z1828,Z5532,Z1828,Z1828⟩,⟨(R (R Z2651 u20 20) u56 56),(R Z6446 u64 64),(R (R Z2651 u20 20) u56 56),(R (R Z2651 u20 20) u56 56)⟩⟩,⟨⟨Z511,Z4079,(R Z7688 u98 98),Z511⟩,⟨Z1315,Z4912,Z1315,Z1315⟩,⟨(R (R Z2055 u8 8) u56 56),(R (R Z5703 u56 56) u120 120),(R (R Z2055 u8 8) u56 56),(R (R Z2055 u8 8) u56 56)⟩,⟨Z2989,(R Z6765 u68 68),Z2989,Z2989⟩⟩,⟨⟨Z694,Z4316,Z694,Z694⟩,⟨Z1416,(R Z5068 u79 79),Z1416,Z1416⟩,⟨(R u44 Z2257 44),(R Z5954 u68 68),(R u44 Z2257 44),(R u44 Z2257 44)⟩,⟨Z3319,(R Z6876 u68 68),Z3319,Z3319⟩⟩⟩,⟨⟨⟨(R (R Z167 u8 8) u20 20),Z3589,(R Z7409 u80 80),(R (R Z167 u8 8) u20 20)⟩,⟨(R u84 Z1022 84),(R (R (R Z4634 u56 56) u103 103) u120 120),(R u84 Z1022 84),(R u84 Z1022 84)⟩,⟨(R Z1631 u64 64),(R (R (R Z5294 u56 56) u79 79) u120 120),(R Z1631 u64 64),(R Z1631 u64 64)⟩,⟨(R u113 Z2511 113),(R Z6290 u64 64),(R u113 Z2511 113),(R u113 Z2511 113)⟩⟩,⟨⟨Z406,Z3823,(R Z7522 u98 98),Z406⟩,⟨Z1180,(R Z4811 u8 8),Z1180,Z1180⟩,⟨(R (R (R Z1870 u68 68) u98 98) u108 108),(R (R Z5577 u56 56) u120 120),(R (R (R Z1870 u68 68) u98 98) u108 108),(R (R (R Z1870 u68 68) u98 98) u108 108)⟩,⟨Z2743,Z6518,Z2743,Z2743⟩⟩,⟨⟨Z547,(R Z4124 u79 79),(R Z7742 u98 98),Z547⟩,⟨Z1343,Z4957,Z1343,Z1343⟩,⟨(R u109 Z2116 109),Z5732,(R u109 Z2116 109),(R u109 Z2116 109)⟩,⟨(R u127 Z3043 127),(R (R Z6796 u68 68) u98 98),(R u127 Z3043 127),(R u127 Z3043 127)⟩⟩,⟨⟨Z746,Z4374,Z746,Z746⟩,⟨(R u84 Z1450 84),Z5141,(R u84 Z1450 84),(R u84 Z1450 84)⟩,⟨(R u109 Z2319 109),(R Z6022 u68 68),(R u109 Z2319 109),(R u109 Z2319 109)⟩,⟨Z3361,(R (R Z7072 u80 80) u98 98),Z3361,Z3361⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3373,Z7083,(R u1 Z6 1)⟩,⟨Z780,Z4394,Z780,Z780⟩,⟨(R u29 Z1468 29),Z5148,(R u29 Z1468 29),(R u29 Z1468 29)⟩,⟨(R (R u109 Z2328 109) u125 125),(R Z6042 u80 80),(R (R u109 Z2328 109) u125 125),(R (R u109 Z2328 109) u125 125)⟩⟩,⟨⟨(R u65 Z221 65),Z3596,(R Z7419 u80 80),(R u65 Z221 65)⟩,⟨(R u84 Z1033 84),Z4652,(R u84 Z1033 84),(R u84 Z1033 84)⟩,⟨(R Z1653 u80 80),(R (R (R Z5303 u56 56) u79 79) u120 120),(R Z1653 u80 80),(R Z1653 u80 80)⟩,⟨(R u113 Z2516 113),(R Z6306 u80 80),(R u113 Z2516 113),(R u113 Z2516 113)⟩⟩,⟨⟨(R u1 Z421 1),Z3854,Z7531,(R u1 Z421 1)⟩,⟨Z1187,(R (R (R Z4822 u8 8) u56 56) u120 120),Z1187,Z1187⟩,⟨(R u109 Z1917 109),(R (R Z5594 u56 56) u120 120),(R u109 Z1917 109),(R u109 Z1917 109)⟩,⟨Z2769,(R Z6550 u98 98),Z2769,Z2769⟩⟩,⟨⟨(R Z560 u79 79),Z4140,(R (R Z7747 u64 64) u98 98),(R Z560 u79 79)⟩,⟨Z1348,Z4979,Z1348,Z1348⟩,⟨(R u44 Z2140 44),Z5741,(R u44 Z2140 44),(R u44 Z2140 44)⟩,⟨(R u60 Z3056 60),(R (R Z6805 u64 64) u68 68),(R u60 Z3056 60),(R u60 Z3056 60)⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3460,(R Z7188 u80 80),(R u65 Z27 65)⟩,⟨(R u49 (R u1 Z849 1) 49),Z4450,(R u49 (R u1 Z849 1) 49),(R u49 (R u1 Z849 1) 49)⟩,⟨(R (R u93 Z1499 93) u125 125),(R Z5215 u79 79),(R (R u93 Z1499 93) u125 125),(R (R u93 Z1499 93) u125 125)⟩,⟨(R u109 Z2360 109),Z6106,(R u109 Z2360 109),(R u109 Z2360 109)⟩⟩,⟨⟨Z281,Z3647,(R (R Z7445 u80 80) u98 98),Z281⟩,⟨Z1095,(R (R Z4696 u56 56) u120 120),Z1095,Z1095⟩,⟨Z1730,Z5455,Z1730,Z1730⟩,⟨(R u113 Z2549 113),(R Z6342 u80 80),(R u113 Z2549 113),(R u113 Z2549 113)⟩⟩,⟨⟨Z472,(R (R Z3982 u8 8) u79 79),(R Z7592 u98 98),Z472⟩,⟨(R (R (R Z1227 u8 8) u20 20) u56 56),(R Z4850 u8 8),(R (R (R Z1227 u8 8) u20 20) u56 56),(R (R (R Z1227 u8 8) u20 20) u56 56)⟩,⟨Z1948,(R (R Z5621 u56 56) u120 120),Z1948,Z1948⟩,⟨(R (R Z2811 u56 56) u63 63),Z6658,(R (R Z2811 u56 56) u63 63),(R (R Z2811 u56 56) u63 63)⟩⟩,⟨⟨Z579,Z4184,(R Z7790 u64 64),Z579⟩,⟨Z1369,(R (R Z5008 u56 56) u120 120),Z1369,Z1369⟩,⟨(R u44 Z2197 44),(R (R Z5784 u56 56) u120 120),(R u44 Z2197 44),(R u44 Z2197 44)⟩,⟨Z3196,(R Z6831 u68 68),Z3196,Z3196⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3505,(R Z7286 u64 64),(R u65 Z66 65)⟩,⟨(R u84 Z923 84),Z4527,(R u84 Z923 84),(R u84 Z923 84)⟩,⟨(R u93 Z1531 93),(R Z5241 u79 79),(R u93 Z1531 93),(R u93 Z1531 93)⟩,⟨(R u44 Z2440 44),(R Z6174 u80 80),(R u44 Z2440 44),(R u44 Z2440 44)⟩⟩,⟨⟨Z297,Z3729,(R Z7466 u80 80),Z297⟩,⟨Z1127,(R Z4749 u8 8),Z1127,Z1127⟩,⟨(R Z1817 u103 103),(R Z5486 u103 103),(R Z1817 u103 103),(R Z1817 u103 103)⟩,⟨(R u113 Z2602 113),(R Z6398 u64 64),(R u113 Z2602 113),(R u113 Z2602 113)⟩⟩,⟨⟨Z500,Z4050,Z7655,Z500⟩,⟨Z1278,(R (R (R Z4885 u8 8) u56 56) u120 120),Z1278,Z1278⟩,⟨Z1989,Z5667,Z1989,Z1989⟩,⟨Z2946,(R Z6734 u68 68),Z2946,Z2946⟩⟩,⟨⟨(R u45 (R u29 Z634 29) 45),(R Z4228 u79 79),(R u45 (R u29 Z634 29) 45),(R u45 (R u29 Z634 29) 45)⟩,⟨Z1403,Z5042,Z1403,Z1403⟩,⟨(R u44 Z2243 44),Z5845,(R u44 Z2243 44),(R u44 Z2243 44)⟩,⟨(R u127 (R Z3259 u125 125) 127),(R (R Z6855 u64 64) u68 68),(R u127 (R Z3259 u125 125) 127),(R u127 (R Z3259 u125 125) 127)⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3560,Z7345,(R u65 Z126 65)⟩,⟨(R u84 Z970 84),Z4595,(R u84 Z970 84),(R u84 Z970 84)⟩,⟨(R u127 (R u93 Z1583 93) 127),(R Z5275 u79 79),(R u127 (R u93 Z1583 93) 127),(R u127 (R u93 Z1583 93) 127)⟩,⟨(R u49 Z2491 49),Z6242,(R u49 Z2491 49),(R u49 Z2491 49)⟩⟩,⟨⟨(R (R Z351 u79 79) u103 103),Z3774,(R Z7502 u98 98),(R (R Z351 u79 79) u103 103)⟩,⟨Z1151,(R (R Z4777 u8 8) u79 79),Z1151,Z1151⟩,⟨(R u44 Z1833 44),(R (R Z5547 u56 56) u120 120),(R u44 Z1833 44),(R u44 Z1833 44)⟩,⟨(R u49 Z2682 49),Z6470,(R u49 Z2682 49),(R u49 Z2682 49)⟩⟩,⟨⟨Z524,Z4098,Z7709,Z524⟩,⟨Z1323,Z4919,Z1323,Z1323⟩,⟨Z2074,(R (R Z5713 u56 56) u120 120),Z2074,Z2074⟩,⟨(R Z2994 u124 124),(R (R Z6781 u68 68) u80 80),(R Z2994 u124 124),(R Z2994 u124 124)⟩⟩,⟨⟨(R Z718 u80 80),Z4336,(R Z718 u80 80),(R Z718 u80 80)⟩,⟨Z1425,(R (R Z5098 u56 56) u120 120),Z1425,Z1425⟩,⟨(R u44 Z2264 44),(R Z5974 u68 68),(R u44 Z2264 44),(R u44 Z2264 44)⟩,⟨Z3326,Z6947,Z3326,Z3326⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3388,(R Z7108 u98 98),(R u1 Z12 1)⟩,⟨Z787,(R (R Z4406 u56 56) u120 120),Z787,Z787⟩,⟨(R u29 Z1477 29),(R (R Z5161 u56 56) u120 120),(R u29 Z1477 29),(R u29 Z1477 29)⟩,⟨(R u45 Z2332 45),Z6054,(R u45 Z2332 45),(R u45 Z2332 45)⟩⟩,⟨⟨(R u65 Z239 65),Z3616,(R Z7426 u80 80),(R u65 Z239 65)⟩,⟨(R u84 (R Z1040 u68 68) 84),(R (R Z4659 u56 56) u120 120),(R u84 (R Z1040 u68 68) 84),(R u84 (R Z1040 u68 68) 84)⟩,⟨(R Z1657 u80 80),(R (R Z5427 u56 56) u120 120),(R Z1657 u80 80),(R Z1657 u80 80)⟩,⟨(R u113 Z2521 113),(R (R Z6311 u80 80) u98 98),(R u113 Z2521 113),(R u113 Z2521 113)⟩⟩,⟨⟨(R u65 Z441 65),Z3868,Z7542,(R u65 Z441 65)⟩,⟨Z1194,(R Z4829 u8 8),Z1194,Z1194⟩,⟨Z1930,Z5601,Z1930,Z1930⟩,⟨Z2779,(R (R Z6566 u64 64) u98 98),Z2779,Z2779⟩⟩,⟨⟨(R Z564 u79 79),Z4147,(R Z7760 u98 98),(R Z564 u79 79)⟩,⟨Z1352,(R (R Z4987 u56 56) u120 120),Z1352,Z1352⟩,⟨(R u44 Z2151 44),(R (R Z5757 u56 56) u120 120),(R u44 Z2151 44),(R u44 Z2151 44)⟩,⟨(R u60 (R u44 Z3066 44) 60),(R Z6813 u68 68),(R u60 (R u44 Z3066 44) 60),(R u60 (R u44 Z3066 44) 60)⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3465,(R Z7194 u80 80),(R u65 Z34 65)⟩,⟨(R u113 (R u65 Z875 65) 113),Z4463,(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨(R u29 Z1503 29),(R (R Z5227 u79 79) u103 103),(R u29 Z1503 29),(R u29 Z1503 29)⟩,⟨(R u109 Z2364 109),Z6122,(R u109 Z2364 109),(R u109 Z2364 109)⟩⟩,⟨⟨Z285,Z3672,(R (R Z7450 u80 80) u98 98),Z285⟩,⟨Z1101,(R (R Z4716 u56 56) u120 120),Z1101,Z1101⟩,⟨Z1737,(R (R Z5460 u56 56) u120 120),Z1737,Z1737⟩,⟨(R u113 Z2555 113),Z6354,(R u113 Z2555 113),(R u113 Z2555 113)⟩⟩,⟨⟨Z481,(R Z4006 u8 8),Z7610,Z481⟩,⟨(R u84 Z1232 84),(R Z4857 u8 8),(R u84 Z1232 84),(R u84 Z1232 84)⟩,⟨Z1960,Z5633,Z1960,Z1960⟩,⟨(R (R Z2836 u103 103) u120 120),Z6674,(R (R Z2836 u103 103) u120 120),(R (R Z2836 u103 103) u120 120)⟩⟩,⟨⟨(R u44 Z583 44),(R Z4198 u79 79),Z7835,(R u44 Z583 44)⟩,⟨Z1381,(R (R Z5017 u56 56) u120 120),Z1381,Z1381⟩,⟨Z2209,(R (R Z5803 u56 56) u120 120),Z2209,Z2209⟩,⟨Z3202,(R (R Z6840 u68 68) u98 98),Z3202,Z3202⟩⟩⟩,⟨⟨⟨Z88,Z3527,(R Z7296 u80 80),Z88⟩,⟨Z928,Z4536,Z928,Z928⟩,⟨(R u93 Z1535 93),(R Z5252 u79 79),(R u93 Z1535 93),(R u93 Z1535 93)⟩,⟨Z2450,Z6190,Z2450,Z2450⟩⟩,⟨⟨Z314,Z3738,(R Z7480 u80 80),Z314⟩,⟨Z1137,(R Z4757 u8 8),Z1137,Z1137⟩,⟨Z1821,(R (R Z5495 u56 56) u120 120),Z1821,Z1821⟩,⟨(R u113 Z2612 113),Z6414,(R u113 Z2612 113),(R u113 Z2612 113)⟩⟩,⟨⟨Z504,(R Z4056 u79 79),Z7675,Z504⟩,⟨(R u93 Z1292 93),(R (R (R Z4894 u8 8) u56 56) u120 120),(R u93 Z1292 93),(R u93 Z1292 93)⟩,⟨Z2001,(R (R (R Z5683 u56 56) u103 103) u120 120),Z2001,Z2001⟩,⟨(R u60 Z2958 60),(R Z6740 u68 68),(R u60 Z2958 60),(R u60 Z2958 60)⟩⟩,⟨⟨(R u109 (R u93 Z663 93) 109),(R Z4236 u79 79),(R u109 (R u93 Z663 93) 109),(R u109 (R u93 Z663 93) 109)⟩,⟨Z1408,(R (R Z5052 u56 56) u120 120),Z1408,Z1408⟩,⟨(R u44 Z2249 44),(R (R Z5864 u56 56) u120 120),(R u44 Z2249 44),(R u44 Z2249 44)⟩,⟨(R u127 Z3293 127),(R Z6860 u68 68),(R u127 Z3293 127),(R u127 Z3293 127)⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3568,Z7390,(R u65 Z130 65)⟩,⟨Z980,(R (R Z4606 u56 56) u120 120),Z980,Z980⟩,⟨Z1606,(R Z5283 u79 79),Z1606,Z1606⟩,⟨(R u49 Z2497 49),Z6258,(R u49 Z2497 49),(R u49 Z2497 49)⟩⟩,⟨⟨Z389,Z3800,Z7507,Z389⟩,⟨Z1158,(R (R Z4782 u8 8) u79 79),Z1158,Z1158⟩,⟨Z1837,(R Z5560 u103 103),Z1837,Z1837⟩,⟨(R u113 Z2713 113),Z6486,(R u113 Z2713 113),(R u113 Z2713 113)⟩⟩,⟨⟨Z531,(R (R Z4106 u56 56) u120 120),(R Z7726 u64 64),Z531⟩,⟨Z1330,(R Z4927 u79 79),Z1330,Z1330⟩,⟨(R (R Z2081 u103 103) u120 120),Z5719,(R (R Z2081 u103 103) u120 120),(R (R Z2081 u103 103) u120 120)⟩,⟨(R Z2998 u124 124),(R (R Z6785 u68 68) u80 80),(R Z2998 u124 124),(R Z2998 u124 124)⟩⟩,⟨⟨Z722,Z4346,Z722,Z722⟩,⟨(R Z1434 u20 20),Z5120,(R Z1434 u20 20),(R Z1434 u20 20)⟩,⟨(R u45 Z2307 45),(R (R Z5990 u68 68) u98 98),(R u45 Z2307 45),(R u45 Z2307 45)⟩,⟨Z3339,Z7011,Z3339,Z3339⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3418,(R Z7132 u98 98),(R u65 Z19 65)⟩,⟨Z796,Z4422,Z796,Z796⟩,⟨(R u93 Z1486 93),Z5176,(R u93 Z1486 93),(R u93 Z1486 93)⟩,⟨(R u45 Z2336 45),Z6070,(R u45 Z2336 45),(R u45 Z2336 45)⟩⟩,⟨⟨Z256,Z3632,(R Z7432 u80 80),Z256⟩,⟨Z1065,(R (R Z4677 u56 56) u120 120),Z1065,Z1065⟩,⟨(R u49 (R u1 Z1678 1) 49),(R Z5435 u103 103),(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u49 Z2525 49),(R Z6318 u80 80),(R u49 Z2525 49),(R u49 Z2525 49)⟩⟩,⟨⟨Z455,Z3876,Z7558,Z455⟩,⟨Z1198,(R (R (R Z4834 u8 8) u56 56) u120 120),Z1198,Z1198⟩,⟨Z1936,Z5606,Z1936,Z1936⟩,⟨(R Z2783 u120 120),Z6586,(R Z2783 u120 120),(R Z2783 u120 120)⟩⟩,⟨⟨(R u44 Z569 44),Z4164,Z7770,(R u44 Z569 44)⟩,⟨Z1356,(R (R Z4998 u56 56) u120 120),Z1356,Z1356⟩,⟨Z2181,(R Z5766 u103 103),Z2181,Z2181⟩,⟨(R u45 (R u29 Z3124 29) 45),(R Z6821 u68 68),(R u45 (R u29 Z3124 29) 45),(R u45 (R u29 Z3124 29) 45)⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3489,(R (R Z7201 u64 64) u80 80),(R u1 Z38 1)⟩,⟨(R Z904 u20 20),Z4494,(R Z904 u20 20),(R Z904 u20 20)⟩,⟨(R u29 Z1507 29),(R (R (R Z5231 u56 56) u79 79) u120 120),(R u29 Z1507 29),(R u29 Z1507 29)⟩,⟨(R u45 Z2386 45),Z6138,(R u45 Z2386 45),(R u45 Z2386 45)⟩⟩,⟨⟨Z289,Z3684,(R Z7455 u80 80),Z289⟩,⟨Z1107,(R Z4738 u8 8),Z1107,Z1107⟩,⟨Z1789,Z5471,Z1789,Z1789⟩,⟨(R u49 Z2577 49),Z6369,(R u49 Z2577 49),(R u49 Z2577 49)⟩⟩,⟨⟨Z489,(R Z4023 u8 8),(R Z7643 u98 98),Z489⟩,⟨(R u84 Z1239 84),(R Z4866 u8 8),(R u84 Z1239 84),(R u84 Z1239 84)⟩,⟨(R Z1973 u98 98),(R (R Z5643 u56 56) u120 120),(R Z1973 u98 98),(R Z1973 u98 98)⟩,⟨Z2916,Z6683,Z2916,Z2916⟩⟩,⟨⟨(R (R Z612 u68 68) u80 80),(R Z4210 u79 79),Z7844,(R (R Z612 u68 68) u80 80)⟩,⟨Z1390,(R (R Z5025 u56 56) u120 120),Z1390,Z1390⟩,⟨Z2232,(R (R (R Z5819 u56 56) u103 103) u120 120),Z2232,Z2232⟩,⟨(R Z3208 u125 125),(R (R Z6845 u68 68) u98 98),(R Z3208 u125 125),(R Z3208 u125 125)⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3533,(R Z7302 u80 80),(R u1 Z92 1)⟩,⟨Z954,Z4546,Z954,Z954⟩,⟨(R u29 Z1554 29),(R Z5259 u79 79),(R u29 Z1554 29),(R u29 Z1554 29)⟩,⟨Z2475,Z6210,Z2475,Z2475⟩⟩,⟨⟨(R Z321 u8 8),Z3758,(R (R Z7485 u64 64) u80 80),(R Z321 u8 8)⟩,⟨Z1142,(R (R Z4769 u8 8) u79 79),Z1142,Z1142⟩,⟨Z1825,(R (R Z5517 u56 56) u120 120),Z1825,Z1825⟩,⟨(R u113 Z2616 113),Z6434,(R u113 Z2616 113),(R u113 Z2616 113)⟩⟩,⟨⟨Z508,Z4074,(R Z7681 u64 64),Z508⟩,⟨Z1307,Z4909,Z1307,Z1307⟩,⟨Z2035,Z5693,Z2035,Z2035⟩,⟨Z2965,(R (R Z6749 u68 68) u80 80),Z2965,Z2965⟩⟩,⟨⟨Z689,(R Z4246 u79 79),Z689,Z689⟩,⟨Z1412,(R Z5063 u79 79),Z1412,Z1412⟩,⟨(R u60 (R u44 Z2254 44) 60),Z5923,(R u60 (R u44 Z2254 44) 60),(R u60 (R u44 Z2254 44) 60)⟩,⟨(R (R Z3316 u120 120) u124 124),(R (R Z6873 u64 64) u68 68),(R (R Z3316 u120 120) u124 124),(R (R Z3316 u120 120) u124 124)⟩⟩⟩,⟨⟨⟨(R (R Z164 u8 8) u20 20),Z3575,(R Z7403 u80 80),(R (R Z164 u8 8) u20 20)⟩,⟨(R u84 Z1017 84),Z4615,(R u84 Z1017 84),(R u84 Z1017 84)⟩,⟨(R Z1628 u64 64),(R (R Z5290 u79 79) u103 103),(R Z1628 u64 64),(R Z1628 u64 64)⟩,⟨(R u113 Z2508 113),Z6278,(R u113 Z2508 113),(R u113 Z2508 113)⟩⟩,⟨⟨(R Z402 u68 68),Z3816,(R Z7511 u64 64),(R Z402 u68 68)⟩,⟨Z1169,(R (R Z4805 u8 8) u103 103),Z1169,Z1169⟩,⟨(R (R Z1867 u68 68) u98 98),(R (R Z5568 u56 56) u120 120),(R (R Z1867 u68 68) u98 98),(R (R Z1867 u68 68) u98 98)⟩,⟨(R u113 Z2726 113),Z6502,(R u113 Z2726 113),(R u113 Z2726 113)⟩⟩,⟨⟨Z541,Z4115,(R Z7737 u98 98),Z541⟩,⟨Z1337,(R (R (R Z4933 u56 56) u79 79) u120 120),Z1337,Z1337⟩,⟨Z2107,(R Z5726 u103 103),Z2107,Z2107⟩,⟨(R u127 Z3037 127),(R (R Z6791 u68 68) u80 80),(R u127 Z3037 127),(R u127 Z3037 127)⟩⟩,⟨⟨Z741,(R (R Z4355 u56 56) u120 120),Z741,Z741⟩,⟨(R u84 Z1444 84),(R (R Z5134 u56 56) u120 120),(R u84 Z1444 84),(R u84 Z1444 84)⟩,⟨(R u109 Z2315 109),(R Z6010 u68 68),(R u109 Z2315 109),(R u109 Z2315 109)⟩,⟨Z3355,Z7060,Z3355,Z3355⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3454,Z7164,(R u65 Z23 65)⟩,⟨(R Z803 u8 8),Z4432,(R Z803 u8 8),(R Z803 u8 8)⟩,⟨(R u93 Z1491 93),(R (R Z5188 u56 56) u120 120),(R u93 Z1491 93),(R u93 Z1491 93)⟩,⟨(R u109 Z2356 109),Z6090,(R u109 Z2356 109),(R u109 Z2356 109)⟩⟩,⟨⟨(R Z270 u8 8),Z3641,(R Z7441 u80 80),(R Z270 u8 8)⟩,⟨(R u93 Z1082 93),Z4688,(R u93 Z1082 93),(R u93 Z1082 93)⟩,⟨(R u113 (R u65 Z1705 65) 113),Z5443,(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u49 Z2529 49),(R Z6331 u80 80),(R u49 Z2529 49),(R u49 Z2529 49)⟩⟩,⟨⟨Z466,Z3881,Z7575,Z466⟩,⟨Z1203,(R Z4842 u8 8),Z1203,Z1203⟩,⟨Z1943,(R (R Z5613 u56 56) u120 120),Z1943,Z1943⟩,⟨Z2806,Z6606,Z2806,Z2806⟩⟩,⟨⟨(R u44 Z574 44),(R (R Z4174 u56 56) u120 120),Z7774,(R u44 Z574 44)⟩,⟨Z1360,(R Z5004 u103 103),Z1360,Z1360⟩,⟨(R (R Z2186 u98 98) u108 108),Z5772,(R (R Z2186 u98 98) u108 108),(R (R Z2186 u98 98) u108 108)⟩,⟨(R Z3181 u64 64),(R Z6827 u68 68),(R Z3181 u64 64),(R Z3181 u64 64)⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3498,(R Z7237 u64 64),(R u1 Z42 1)⟩,⟨Z908,Z4506,Z908,Z908⟩,⟨(R u93 Z1527 93),(R Z5237 u79 79),(R u93 Z1527 93),(R u93 Z1527 93)⟩,⟨(R u109 Z2409 109),Z6158,(R u109 Z2409 109),(R u109 Z2409 109)⟩⟩,⟨⟨Z293,Z3691,(R Z7462 u80 80),Z293⟩,⟨Z1114,(R (R Z4743 u8 8) u103 103),Z1114,Z1114⟩,⟨(R Z1812 u103 103),(R (R Z5477 u56 56) u120 120),(R Z1812 u103 103),(R Z1812 u103 103)⟩,⟨(R u49 Z2588 49),Z6382,(R u49 Z2588 49),(R u49 Z2588 49)⟩⟩,⟨⟨Z496,(R (R (R Z4034 u8 8) u56 56) u120 120),(R Z7649 u98 98),Z496⟩,⟨Z1254,(R Z4874 u8 8),Z1254,Z1254⟩,⟨Z1982,(R Z5655 u103 103),Z1982,Z1982⟩,⟨(R u113 Z2933 113),(R Z6698 u64 64),(R u113 Z2933 113),(R u113 Z2933 113)⟩⟩,⟨⟨(R (R (R Z616 u68 68) u80 80) u108 108),(R (R Z4222 u79 79) u103 103),(R Z7852 u64 64),(R (R (R Z616 u68 68) u80 80) u108 108)⟩,⟨Z1396,(R Z5034 u103 103),Z1396,Z1396⟩,⟨(R Z2238 u108 108),(R (R (R Z5833 u56 56) u103 103) u120 120),(R Z2238 u108 108),(R Z2238 u108 108)⟩,⟨(R u127 Z3245 127),(R Z6850 u68 68),(R u127 Z3245 127),(R u127 Z3245 127)⟩⟩⟩,⟨⟨⟨(R u1 Z102 1),Z3545,Z7308,(R u1 Z102 1)⟩,⟨(R Z960 u20 20),Z4564,(R Z960 u20 20),(R Z960 u20 20)⟩,⟨(R u29 Z1565 29),(R (R (R Z5264 u56 56) u79 79) u120 120),(R u29 Z1565 29),(R u29 Z1565 29)⟩,⟨(R Z2485 u80 80),Z6226,(R Z2485 u80 80),(R Z2485 u80 80)⟩⟩,⟨⟨(R Z347 u79 79),Z3764,Z7489,(R Z347 u79 79)⟩,⟨Z1146,(R (R Z4773 u8 8) u79 79),Z1146,Z1146⟩,⟨(R u44 Z1829 44),Z5535,(R u44 Z1829 44),(R u44 Z1829 44)⟩,⟨(R u84 Z2664 84),Z6450,(R u84 Z2664 84),(R u84 Z2664 84)⟩⟩,⟨⟨Z512,Z4080,(R Z7689 u98 98),Z512⟩,⟨Z1316,Z4914,Z1316,Z1316⟩,⟨(R (R Z2056 u8 8) u56 56),(R Z5709 u103 103),(R (R Z2056 u8 8) u56 56),(R (R Z2056 u8 8) u56 56)⟩,⟨Z2990,(R (R Z6769 u68 68) u98 98),Z2990,Z2990⟩⟩,⟨⟨Z695,Z4318,Z695,Z695⟩,⟨(R u60 Z1417 60),(R (R (R Z5069 u56 56) u79 79) u120 120),(R u60 Z1417 60),(R u60 Z1417 60)⟩,⟨(R u60 (R u44 Z2258 44) 60),(R Z5958 u68 68),(R u60 (R u44 Z2258 44) 60),(R u60 (R u44 Z2258 44) 60)⟩,⟨Z3320,(R (R Z6877 u64 64) u68 68),Z3320,Z3320⟩⟩⟩,⟨⟨⟨Z194,Z3591,(R (R Z7410 u64 64) u80 80),Z194⟩,⟨(R u84 Z1024 84),(R (R (R Z4635 u56 56) u103 103) u120 120),(R u84 Z1024 84),(R u84 Z1024 84)⟩,⟨(R Z1632 u64 64),(R Z5296 u79 79),(R Z1632 u64 64),(R Z1632 u64 64)⟩,⟨(R u113 Z2512 113),(R Z6294 u80 80),(R u113 Z2512 113),(R u113 Z2512 113)⟩⟩,⟨⟨(R u1 Z408 1),Z3825,(R Z7523 u98 98),(R u1 Z408 1)⟩,⟨Z1181,(R Z4814 u8 8),Z1181,Z1181⟩,⟨(R u45 Z1873 45),(R (R Z5582 u56 56) u120 120),(R u45 Z1873 45),(R u45 Z1873 45)⟩,⟨Z2744,(R Z6530 u64 64),Z2744,Z2744⟩⟩,⟨⟨Z548,Z4130,(R Z7743 u98 98),Z548⟩,⟨Z1344,Z4959,Z1344,Z1344⟩,⟨(R u109 Z2121 109),Z5733,(R u109 Z2121 109),(R u109 Z2121 109)⟩,⟨(R u127 Z3044 127),(R Z6797 u68 68),(R u127 Z3044 127),(R u127 Z3044 127)⟩⟩,⟨⟨Z747,Z4378,Z747,Z747⟩,⟨Z1451,Z5142,Z1451,Z1451⟩,⟨(R u109 Z2321 109),(R (R Z6026 u64 64) u68 68),(R u109 Z2321 109),(R u109 Z2321 109)⟩,⟨Z3366,(R Z7074 u80 80),Z3366,Z3366⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3375,(R Z7085 u98 98),(R u1 Z7 1)⟩,⟨Z781,Z4401,Z781,Z781⟩,⟨(R u29 Z1473 29),Z5150,(R u29 Z1473 29),(R u29 Z1473 29)⟩,⟨Z2329,(R Z6043 u80 80),Z2329,Z2329⟩⟩,⟨⟨(R u65 Z226 65),Z3613,(R Z7421 u80 80),(R u65 Z226 65)⟩,⟨(R u84 (R Z1036 u68 68) 84),Z4654,(R u84 (R Z1036 u68 68) 84),(R u84 (R Z1036 u68 68) 84)⟩,⟨Z1654,(R (R (R Z5308 u56 56) u79 79) u120 120),Z1654,Z1654⟩,⟨(R u113 Z2517 113),(R Z6307 u80 80),(R u113 Z2517 113),(R u113 Z2517 113)⟩⟩,⟨⟨Z429,Z3855,Z7536,Z429⟩,⟨Z1191,(R Z4826 u8 8),Z1191,Z1191⟩,⟨(R Z1920 u103 103),Z5598,(R Z1920 u103 103),(R Z1920 u103 103)⟩,⟨Z2770,(R Z6554 u98 98),Z2770,Z2770⟩⟩,⟨⟨(R Z561 u79 79),Z4142,(R Z7754 u98 98),(R Z561 u79 79)⟩,⟨Z1349,Z4980,Z1349,Z1349⟩,⟨Z2145,(R (R Z5743 u56 56) u120 120),Z2145,Z2145⟩,⟨(R u60 (R u44 Z3060 44) 60),(R Z6806 u68 68),(R u60 (R u44 Z3060 44) 60),(R u60 (R u44 Z3060 44) 60)⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3462,(R Z7190 u80 80),(R u65 Z28 65)⟩,⟨(R u49 (R u1 Z850 1) 49),(R (R Z4454 u56 56) u120 120),(R u49 (R u1 Z850 1) 49),(R u49 (R u1 Z850 1) 49)⟩,⟨Z1500,(R Z5216 u79 79),Z1500,Z1500⟩,⟨(R u109 Z2361 109),(R Z6110 u80 80),(R u109 Z2361 109),(R u109 Z2361 109)⟩⟩,⟨⟨Z282,Z3649,(R (R Z7447 u80 80) u98 98),Z282⟩,⟨Z1096,Z4702,Z1096,Z1096⟩,⟨Z1734,(R Z5456 u103 103),Z1734,Z1734⟩,⟨(R u113 Z2550 113),(R Z6343 u80 80),(R u113 Z2550 113),(R u113 Z2550 113)⟩⟩,⟨⟨Z475,(R (R Z3983 u8 8) u79 79),Z7597,Z475⟩,⟨(R u84 Z1228 84),(R (R Z4851 u8 8) u103 103),(R u84 Z1228 84),(R u84 Z1228 84)⟩,⟨Z1949,Z5623,Z1949,Z1949⟩,⟨(R (R Z2812 u56 56) u63 63),Z6662,(R (R Z2812 u56 56) u63 63),(R (R Z2812 u56 56) u63 63)⟩⟩,⟨⟨(R u44 Z580 44),(R Z4194 u79 79),Z7809,(R u44 Z580 44)⟩,⟨Z1374,Z5010,Z1374,Z1374⟩,⟨(R u44 Z2198 44),(R (R (R Z5792 u56 56) u103 103) u120 120),(R u44 Z2198 44),(R u44 Z2198 44)⟩,⟨Z3197,(R Z6834 u68 68),Z3197,Z3197⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3506,(R Z7291 u64 64),(R u65 Z67 65)⟩,⟨(R u84 Z924 84),Z4530,(R u84 Z924 84),(R u84 Z924 84)⟩,⟨(R u93 Z1532 93),(R (R (R Z5243 u56 56) u79 79) u120 120),(R u93 Z1532 93),(R u93 Z1532 93)⟩,⟨(R u44 Z2442 44),Z6178,(R u44 Z2442 44),(R u44 Z2442 44)⟩⟩,⟨⟨Z298,Z3733,(R (R Z7467 u64 64) u80 80),Z298⟩,⟨Z1128,(R (R Z4751 u8 8) u79 79),Z1128,Z1128⟩,⟨Z1818,Z5488,Z1818,Z1818⟩,⟨(R u113 Z2603 113),Z6402,(R u113 Z2603 113),(R u113 Z2603 113)⟩⟩,⟨⟨Z501,Z4052,Z7657,Z501⟩,⟨(R u93 Z1281 93),(R Z4887 u8 8),(R u93 Z1281 93),(R u93 Z1281 93)⟩,⟨Z1994,(R (R Z5668 u56 56) u120 120),Z1994,Z1994⟩,⟨(R u60 Z2947 60),(R Z6736 u68 68),(R u60 Z2947 60),(R u60 Z2947 60)⟩⟩,⟨⟨(R u45 (R u29 Z637 29) 45),(R Z4231 u79 79),(R u45 (R u29 Z637 29) 45),(R u45 (R u29 Z637 29) 45)⟩,⟨Z1404,(R (R Z5043 u56 56) u120 120),Z1404,Z1404⟩,⟨(R u60 (R u44 Z2245 44) 60),(R (R Z5848 u56 56) u120 120),(R u60 (R u44 Z2245 44) 60),(R u60 (R u44 Z2245 44) 60)⟩,⟨(R u127 (R Z3260 u125 125) 127),(R Z6857 u68 68),(R u127 (R Z3260 u125 125) 127),(R u127 (R Z3260 u125 125) 127)⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3563,(R Z7354 u98 98),(R u65 Z127 65)⟩,⟨(R u84 Z971 84),Z4596,(R u84 Z971 84),(R u84 Z971 84)⟩,⟨(R u93 Z1590 93),(R Z5279 u79 79),(R u93 Z1590 93),(R u93 Z1590 93)⟩,⟨(R u49 Z2493 49),Z6246,(R u49 Z2493 49),(R u49 Z2493 49)⟩⟩,⟨⟨(R (R Z352 u79 79) u103 103),Z3793,Z7503,(R (R Z352 u79 79) u103 103)⟩,⟨Z1153,(R (R Z4778 u8 8) u79 79),Z1153,Z1153⟩,⟨Z1834,Z5549,Z1834,Z1834⟩,⟨(R u49 Z2688 49),Z6474,(R u49 Z2688 49),(R u49 Z2688 49)⟩⟩,⟨⟨Z528,Z4099,Z7710,Z528⟩,⟨Z1327,(R Z4924 u79 79),Z1327,Z1327⟩,⟨(R (R Z2077 u103 103) u120 120),Z5715,(R (R Z2077 u103 103) u120 120),(R (R Z2077 u103 103) u120 120)⟩,⟨(R Z2995 u124 124),(R (R Z6782 u68 68) u80 80),(R Z2995 u124 124),(R Z2995 u124 124)⟩⟩,⟨⟨(R Z719 u80 80),(R Z4339 u103 103),(R Z719 u80 80),(R Z719 u80 80)⟩,⟨(R u60 Z1426 60),Z5100,(R u60 Z1426 60),(R u60 Z1426 60)⟩,⟨(R u45 Z2297 45),(R Z5978 u68 68),(R u45 Z2297 45),(R u45 Z2297 45)⟩,⟨Z3328,Z6951,Z3328,Z3328⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3405,Z7120,(R u1 Z15 1)⟩,⟨Z789,(R (R Z4407 u56 56) u120 120),Z789,Z789⟩,⟨(R u29 Z1483 29),(R (R (R Z5168 u56 56) u103 103) u120 120),(R u29 Z1483 29),(R u29 Z1483 29)⟩,⟨(R u45 Z2333 45),Z6058,(R u45 Z2333 45),(R u45 Z2333 45)⟩⟩,⟨⟨Z244,Z3618,(R Z7429 u80 80),Z244⟩,⟨(R u84 (R Z1041 u68 68) 84),(R (R Z4660 u56 56) u120 120),(R u84 (R Z1041 u68 68) 84),(R u84 (R Z1041 u68 68) 84)⟩,⟨(R Z1658 u80 80),Z5432,(R Z1658 u80 80),(R Z1658 u80 80)⟩,⟨Z2522,(R Z6314 u80 80),Z2522,Z2522⟩⟩,⟨⟨(R u65 Z446 65),Z3873,Z7543,(R u65 Z446 65)⟩,⟨Z1195,(R (R Z4830 u8 8) u103 103),Z1195,Z1195⟩,⟨Z1931,Z5602,Z1931,Z1931⟩,⟨Z2780,Z6570,Z2780,Z2780⟩⟩,⟨⟨Z565,Z4148,(R Z7761 u98 98),Z565⟩,⟨Z1353,Z4989,Z1353,Z1353⟩,⟨(R u44 Z2152 44),(R Z5761 u103 103),(R u44 Z2152 44),(R u44 Z2152 44)⟩,⟨(R u60 (R u44 Z3068 44) 60),(R Z6815 u68 68),(R u60 (R u44 Z3068 44) 60),(R u60 (R u44 Z3068 44) 60)⟩⟩⟩,⟨⟨⟨Z35,Z3467,(R Z7197 u80 80),Z35⟩,⟨(R u113 (R u65 Z876 65) 113),Z4470,(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨(R u29 Z1504 29),(R Z5228 u79 79),(R u29 Z1504 29),(R u29 Z1504 29)⟩,⟨(R u109 Z2365 109),Z6126,(R u109 Z2365 109),(R u109 Z2365 109)⟩⟩,⟨⟨Z286,Z3675,(R (R Z7451 u80 80) u98 98),Z286⟩,⟨Z1102,(R Z4733 u8 8),Z1102,Z1102⟩,⟨Z1765,Z5464,Z1765,Z1765⟩,⟨(R u113 Z2557 113),Z6358,(R u113 Z2557 113),(R u113 Z2557 113)⟩⟩,⟨⟨Z483,(R Z4007 u8 8),Z7624,Z483⟩,⟨(R u84 Z1233 84),(R Z4861 u8 8),(R u84 Z1233 84),(R u84 Z1233 84)⟩,⟨Z1966,(R (R Z5634 u56 56) u120 120),Z1966,Z1966⟩,⟨Z2893,Z6678,Z2893,Z2893⟩⟩,⟨⟨(R u44 Z584 44),(R Z4202 u79 79),(R Z7841 u64 64),(R u44 Z584 44)⟩,⟨Z1383,Z5019,Z1383,Z1383⟩,⟨Z2229,Z5805,Z2229,Z2229⟩,⟨(R Z3205 u125 125),(R (R Z6842 u68 68) u98 98),(R Z3205 u125 125),(R Z3205 u125 125)⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3528,(R (R Z7297 u80 80) u98 98),(R u1 Z89 1)⟩,⟨Z934,(R (R Z4538 u56 56) u120 120),Z934,Z934⟩,⟨(R u93 Z1536 93),(R Z5253 u79 79),(R u93 Z1536 93),(R u93 Z1536 93)⟩,⟨(R u44 Z2453 44),(R Z6194 u98 98),(R u44 Z2453 44),(R u44 Z2453 44)⟩⟩,⟨⟨Z315,Z3739,(R Z7481 u80 80),Z315⟩,⟨Z1138,(R (R Z4760 u8 8) u103 103),Z1138,Z1138⟩,⟨Z1822,(R (R Z5499 u56 56) u120 120),Z1822,Z1822⟩,⟨(R u113 Z2613 113),Z6418,(R u113 Z2613 113),(R u113 Z2613 113)⟩⟩,⟨⟨Z505,Z4062,Z7678,Z505⟩,⟨(R u93 Z1293 93),(R (R (R Z4899 u8 8) u56 56) u120 120),(R u93 Z1293 93),(R u93 Z1293 93)⟩,⟨Z2030,Z5688,Z2030,Z2030⟩,⟨(R u60 Z2959 60),(R Z6743 u68 68),(R u60 Z2959 60),(R u60 Z2959 60)⟩⟩,⟨⟨(R u109 (R u93 Z664 93) 109),(R (R (R Z4238 u56 56) u79 79) u120 120),(R u109 (R u93 Z664 93) 109),(R u109 (R u93 Z664 93) 109)⟩,⟨Z1409,(R Z5059 u79 79),Z1409,Z1409⟩,⟨(R u60 (R u44 Z2250 44) 60),(R Z5875 u68 68),(R u60 (R u44 Z2250 44) 60),(R u60 (R u44 Z2250 44) 60)⟩,⟨(R u127 Z3294 127),(R Z6861 u68 68),(R u127 Z3294 127),(R u127 Z3294 127)⟩⟩⟩,⟨⟨⟨(R Z139 u68 68),Z3569,(R Z7398 u80 80),(R Z139 u68 68)⟩,⟨Z982,(R (R Z4607 u56 56) u120 120),Z982,Z982⟩,⟨Z1620,(R (R Z5285 u79 79) u103 103),Z1620,Z1620⟩,⟨(R u49 Z2505 49),Z6262,(R u49 Z2505 49),(R u49 Z2505 49)⟩⟩,⟨⟨Z395,Z3810,Z7508,Z395⟩,⟨Z1160,(R Z4800 u8 8),Z1160,Z1160⟩,⟨(R u44 Z1838 44),(R Z5561 u103 103),(R u44 Z1838 44),(R u44 Z1838 44)⟩,⟨(R u113 Z2714 113),(R Z6490 u64 64),(R u113 Z2714 113),(R u113 Z2714 113)⟩⟩,⟨⟨Z534,(R (R Z4107 u56 56) u120 120),(R Z7733 u98 98),Z534⟩,⟨Z1333,(R Z4930 u79 79),Z1333,Z1333⟩,⟨Z2083,Z5720,Z2083,Z2083⟩,⟨Z2999,(R (R Z6787 u68 68) u80 80),Z2999,Z2999⟩⟩,⟨⟨Z729,Z4347,Z729,Z729⟩,⟨Z1440,(R (R Z5123 u56 56) u120 120),Z1440,Z1440⟩,⟨(R u45 Z2312 45),(R Z5994 u68 68),(R u45 Z2312 45),(R u45 Z2312 45)⟩,⟨Z3351,Z7028,Z3351,Z3351⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3422,(R (R Z7136 u64 64) u98 98),(R u65 Z20 65)⟩,⟨(R Z798 u8 8),Z4423,(R Z798 u8 8),(R Z798 u8 8)⟩,⟨(R u93 Z1487 93),Z5178,(R u93 Z1487 93),(R u93 Z1487 93)⟩,⟨(R u45 Z2337 45),Z6078,(R u45 Z2337 45),(R u45 Z2337 45)⟩⟩,⟨⟨Z257,Z3633,(R (R Z7433 u64 64) u80 80),Z257⟩,⟨(R u93 Z1070 93),(R (R Z4678 u56 56) u120 120),(R u93 Z1070 93),(R u93 Z1070 93)⟩,⟨(R u49 (R u1 Z1679 1) 49),Z5436,(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u49 Z2526 49),(R Z6319 u80 80),(R u49 Z2526 49),(R u49 Z2526 49)⟩⟩,⟨⟨Z459,Z3877,Z7559,Z459⟩,⟨Z1199,(R Z4836 u8 8),Z1199,Z1199⟩,⟨Z1937,Z5608,Z1937,Z1937⟩,⟨(R Z2784 u120 120),Z6590,(R Z2784 u120 120),(R Z2784 u120 120)⟩⟩,⟨⟨Z570,Z4168,Z7771,Z570⟩,⟨Z1357,Z5000,Z1357,Z1357⟩,⟨(R (R Z2183 u98 98) u108 108),Z5768,(R (R Z2183 u98 98) u108 108),(R (R Z2183 u98 98) u108 108)⟩,⟨(R u45 (R u29 Z3125 29) 45),(R Z6824 u68 68),(R u45 (R u29 Z3125 29) 45),(R u45 (R u29 Z3125 29) 45)⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3491,Z7203,(R u1 Z39 1)⟩,⟨(R Z905 u20 20),(R (R Z4497 u56 56) u120 120),(R Z905 u20 20),(R Z905 u20 20)⟩,⟨(R u29 Z1508 29),(R Z5233 u79 79),(R u29 Z1508 29),(R u29 Z1508 29)⟩,⟨(R u45 Z2393 45),Z6146,(R u45 Z2393 45),(R u45 Z2393 45)⟩⟩,⟨⟨Z290,Z3688,(R Z7456 u80 80),Z290⟩,⟨Z1108,(R Z4740 u8 8),Z1108,Z1108⟩,⟨Z1799,(R Z5473 u103 103),Z1799,Z1799⟩,⟨(R u49 Z2578 49),Z6370,(R u49 Z2578 49),(R u49 Z2578 49)⟩⟩,⟨⟨Z491,(R Z4027 u8 8),(R Z7644 u98 98),Z491⟩,⟨Z1241,(R (R Z4868 u8 8) u103 103),Z1241,Z1241⟩,⟨Z1974,Z5645,Z1974,Z1974⟩,⟨(R u113 Z2921 113),(R Z6686 u64 64),(R u113 Z2921 113),(R u113 Z2921 113)⟩⟩,⟨⟨(R (R (R Z613 u68 68) u80 80) u108 108),(R Z4212 u79 79),Z7846,(R (R (R Z613 u68 68) u80 80) u108 108)⟩,⟨Z1393,(R Z5029 u103 103),Z1393,Z1393⟩,⟨Z2235,(R Z5823 u103 103),Z2235,Z2235⟩,⟨(R Z3209 u125 125),(R (R Z6846 u68 68) u98 98),(R Z3209 u125 125),(R Z3209 u125 125)⟩⟩⟩,⟨⟨⟨(R u1 Z99 1),Z3536,(R Z7303 u80 80),(R u1 Z99 1)⟩,⟨(R Z957 u20 20),Z4548,(R Z957 u20 20),(R Z957 u20 20)⟩,⟨(R u29 Z1555 29),(R (R Z5260 u79 79) u103 103),(R u29 Z1555 29),(R u29 Z1555 29)⟩,⟨(R Z2482 u108 108),Z6214,(R Z2482 u108 108),(R Z2482 u108 108)⟩⟩,⟨⟨(R Z323 u8 8),Z3759,(R Z7486 u80 80),(R Z323 u8 8)⟩,⟨Z1143,(R (R Z4770 u8 8) u79 79),Z1143,Z1143⟩,⟨(R u44 Z1826 44),(R Z5524 u103 103),(R u44 Z1826 44),(R u44 Z1826 44)⟩,⟨(R u113 Z2617 113),Z6438,(R u113 Z2617 113),(R u113 Z2617 113)⟩⟩,⟨⟨Z509,Z4075,Z7685,Z509⟩,⟨Z1309,Z4910,Z1309,Z1309⟩,⟨Z2041,(R (R Z5694 u56 56) u120 120),Z2041,Z2041⟩,⟨Z2978,(R Z6753 u68 68),Z2978,Z2978⟩⟩,⟨⟨Z692,(R Z4248 u79 79),Z692,Z692⟩,⟨Z1413,(R Z5066 u79 79),Z1413,Z1413⟩,⟨(R u44 Z2255 44),Z5935,(R u44 Z2255 44),(R u44 Z2255 44)⟩,⟨Z3317,(R Z6874 u68 68),Z3317,Z3317⟩⟩⟩,⟨⟨⟨(R Z165 u20 20),Z3578,(R Z7406 u80 80),(R Z165 u20 20)⟩,⟨(R u84 Z1019 84),(R Z4623 u103 103),(R u84 Z1019 84),(R u84 Z1019 84)⟩,⟨(R Z1629 u64 64),(R Z5292 u79 79),(R Z1629 u64 64),(R Z1629 u64 64)⟩,⟨(R u113 Z2509 113),Z6282,(R u113 Z2509 113),(R u113 Z2509 113)⟩⟩,⟨⟨(R (R Z404 u68 68) u80 80),Z3818,Z7514,(R (R Z404 u68 68) u80 80)⟩,⟨Z1170,(R Z4806 u8 8),Z1170,Z1170⟩,⟨(R (R (R Z1868 u68 68) u98 98) u108 108),Z5572,(R (R (R Z1868 u68 68) u98 98) u108 108),(R (R (R Z1868 u68 68) u98 98) u108 108)⟩,⟨(R Z2731 u125 125),Z6510,(R Z2731 u125 125),(R Z2731 u125 125)⟩⟩,⟨⟨Z542,Z4116,(R Z7738 u98 98),Z542⟩,⟨Z1341,(R Z4935 u79 79),Z1341,Z1341⟩,⟨(R u109 Z2110 109),(R (R (R Z5728 u56 56) u103 103) u120 120),(R u109 Z2110 109),(R u109 Z2110 109)⟩,⟨(R u127 Z3038 127),(R (R (R Z6792 u64 64) u68 68) u80 80),(R u127 Z3038 127),(R u127 Z3038 127)⟩⟩,⟨⟨Z742,(R (R Z4356 u56 56) u120 120),Z742,Z742⟩,⟨Z1445,Z5138,Z1445,Z1445⟩,⟨(R u109 Z2317 109),(R Z6014 u68 68),(R u109 Z2317 109),(R u109 Z2317 109)⟩,⟨Z3357,(R Z7069 u80 80),Z3357,Z3357⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3455,Z7165,(R u65 Z24 65)⟩,⟨Z830,Z4436,Z830,Z830⟩,⟨(R u93 Z1493 93),(R Z5208 u79 79),(R u93 Z1493 93),(R u93 Z1493 93)⟩,⟨(R u109 Z2357 109),Z6094,(R u109 Z2357 109),(R u109 Z2357 109)⟩⟩,⟨⟨Z275,Z3642,(R Z7442 u80 80),Z275⟩,⟨(R u93 Z1083 93),(R (R Z4693 u56 56) u120 120),(R u93 Z1083 93),(R u93 Z1083 93)⟩,⟨Z1723,Z5445,Z1723,Z1723⟩,⟨(R u49 Z2530 49),(R Z6334 u80 80),(R u49 Z2530 49),(R u49 Z2530 49)⟩⟩,⟨⟨Z469,Z3923,Z7580,Z469⟩,⟨(R (R Z1222 u8 8) u20 20),(R Z4844 u8 8),(R (R Z1222 u8 8) u20 20),(R (R Z1222 u8 8) u20 20)⟩,⟨Z1945,Z5615,Z1945,Z1945⟩,⟨(R (R Z2808 u56 56) u63 63),Z6610,(R (R Z2808 u56 56) u63 63),(R (R Z2808 u56 56) u63 63)⟩⟩,⟨⟨(R u44 Z575 44),(R (R Z4175 u56 56) u120 120),Z7782,(R u44 Z575 44)⟩,⟨Z1362,Z5005,Z1362,Z1362⟩,⟨(R Z2187 u98 98),(R (R Z5775 u56 56) u120 120),(R Z2187 u98 98),(R Z2187 u98 98)⟩,⟨(R Z3182 u64 64),(R (R Z6828 u64 64) u68 68),(R Z3182 u64 64),(R Z3182 u64 64)⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3500,Z7245,(R u1 Z43 1)⟩,⟨(R u84 Z920 84),Z4508,(R u84 Z920 84),(R u84 Z920 84)⟩,⟨(R u93 Z1528 93),(R Z5238 u79 79),(R u93 Z1528 93),(R u93 Z1528 93)⟩,⟨(R u127 (R u109 Z2411 109) 127),Z6162,(R u127 (R u109 Z2411 109) 127),(R u127 (R u109 Z2411 109) 127)⟩⟩,⟨⟨Z294,Z3703,(R Z7463 u80 80),Z294⟩,⟨Z1117,(R Z4744 u8 8),Z1117,Z1117⟩,⟨(R Z1813 u103 103),Z5479,(R Z1813 u103 103),(R Z1813 u103 103)⟩,⟨(R u49 Z2589 49),Z6386,(R u49 Z2589 49),(R u49 Z2589 49)⟩⟩,⟨⟨Z497,(R (R (R Z4035 u8 8) u56 56) u120 120),(R Z7650 u98 98),Z497⟩,⟨(R u29 Z1255 29),(R (R Z4876 u8 8) u103 103),(R u29 Z1255 29),(R u29 Z1255 29)⟩,⟨Z1983,Z5658,Z1983,Z1983⟩,⟨(R u113 Z2934 113),Z6702,(R u113 Z2934 113),(R u113 Z2934 113)⟩⟩,⟨⟨(R (R (R Z617 u68 68) u80 80) u108 108),(R (R Z4224 u79 79) u103 103),(R (R (R Z617 u68 68) u80 80) u108 108),(R (R (R Z617 u68 68) u80 80) u108 108)⟩,⟨Z1400,Z5036,Z1400,Z1400⟩,⟨(R Z2239 u108 108),Z5838,(R Z2239 u108 108),(R Z2239 u108 108)⟩,⟨(R u127 Z3246 127),(R Z6851 u68 68),(R u127 Z3246 127),(R u127 Z3246 127)⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3546,(R Z7310 u98 98),(R u1 Z103 1)⟩,⟨(R u84 Z967 84),(R (R Z4575 u56 56) u120 120),(R u84 Z967 84),(R u84 Z967 84)⟩,⟨(R u29 Z1567 29),(R Z5266 u79 79),(R u29 Z1567 29),(R u29 Z1567 29)⟩,⟨(R (R Z2486 u80 80) u108 108),(R Z6234 u80 80),(R (R Z2486 u80 80) u108 108),(R (R Z2486 u80 80) u108 108)⟩⟩,⟨⟨(R (R Z348 u79 79) u103 103),Z3765,Z7493,(R (R Z348 u79 79) u103 103)⟩,⟨Z1147,(R (R Z4774 u8 8) u79 79),Z1147,Z1147⟩,⟨Z1830,(R (R Z5538 u56 56) u120 120),Z1830,Z1830⟩,⟨(R u84 Z2670 84),(R Z6454 u98 98),(R u84 Z2670 84),(R u84 Z2670 84)⟩⟩,⟨⟨Z518,Z4083,(R Z7692 u98 98),Z518⟩,⟨Z1318,Z4915,Z1318,Z1318⟩,⟨Z2067,Z5710,Z2067,Z2067⟩,⟨Z2991,(R Z6774 u68 68),Z2991,Z2991⟩⟩,⟨⟨Z696,Z4322,Z696,Z696⟩,⟨Z1419,(R Z5071 u79 79),Z1419,Z1419⟩,⟨(R u60 (R u44 Z2259 44) 60),(R Z5962 u68 68),(R u60 (R u44 Z2259 44) 60),(R u60 (R u44 Z2259 44) 60)⟩,⟨Z3321,(R Z6943 u80 80),Z3321,Z3321⟩⟩⟩,⟨⟨⟨(R u1 Z195 1),Z3593,(R Z7411 u80 80),(R u1 Z195 1)⟩,⟨(R u84 Z1026 84),(R (R (R Z4636 u56 56) u103 103) u120 120),(R u84 Z1026 84),(R u84 Z1026 84)⟩,⟨Z1639,(R Z5298 u79 79),Z1639,Z1639⟩,⟨(R u113 Z2513 113),(R Z6295 u80 80),(R u113 Z2513 113),(R u113 Z2513 113)⟩⟩,⟨⟨(R u1 Z414 1),Z3830,(R Z7526 u98 98),(R u1 Z414 1)⟩,⟨Z1183,(R Z4816 u8 8),Z1183,Z1183⟩,⟨(R u45 Z1886 45),Z5587,(R u45 Z1886 45),(R u45 Z1886 45)⟩,⟨Z2754,(R Z6534 u98 98),Z2754,Z2754⟩⟩,⟨⟨Z554,Z4134,(R Z7744 u98 98),Z554⟩,⟨Z1345,(R (R Z4962 u56 56) u120 120),Z1345,Z1345⟩,⟨(R u109 Z2122 109),(R (R Z5734 u56 56) u120 120),(R u109 Z2122 109),(R u109 Z2122 109)⟩,⟨(R Z3049 u124 124),(R Z6798 u68 68),(R Z3049 u124 124),(R Z3049 u124 124)⟩⟩,⟨⟨Z748,Z4386,Z748,Z748⟩,⟨(R u84 Z1453 84),Z5143,(R u84 Z1453 84),(R u84 Z1453 84)⟩,⟨(R u109 Z2322 109),Z6030,(R u109 Z2322 109),(R u109 Z2322 109)⟩,⟨Z3368,(R Z7078 u80 80),Z3368,Z3368⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p38412 ok38412)
