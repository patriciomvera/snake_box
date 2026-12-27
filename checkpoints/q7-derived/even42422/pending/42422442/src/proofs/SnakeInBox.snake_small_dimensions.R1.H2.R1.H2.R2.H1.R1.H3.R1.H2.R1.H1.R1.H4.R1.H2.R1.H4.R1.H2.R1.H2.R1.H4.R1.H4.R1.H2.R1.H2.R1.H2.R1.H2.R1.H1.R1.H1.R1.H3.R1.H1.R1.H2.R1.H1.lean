import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H3_R1_H1_R1_H2_R1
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
private def s27769 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 963877532842246168) (lf 57349) (lf 57349)) (node (lf 103364630315148) (lf 7527028273677414498334) (lf 103364630315148) (lf 103364630315148)) (node (lf 4362592287) (lf 7969822183543728963604) (lf 4362592287) (lf 4362592287)) (lf 16577847527)) (node (node (lf 84122371432583) (lf 15033983072) (lf 84122371432583) (lf 84122371432583)) (node (lf 57728185999399) (lf 123156577386536) (lf 57728185999399) (lf 57728185999399)) (node (lf 127557845958792) (lf 8560036937906308562980) (lf 127557845958792) (lf 127557845958792)) (lf 16577896691)) (node (node (lf 87420906365067) (lf 918813494458548240) (lf 87420906365067) (lf 87420906365067)) (node (lf 8781505959233624260750) (lf 1008905279020630068) (lf 8781505959233624260750) (lf 8781505959233624260750)) (lf 1761367) (lf 3547567)) (node (node (lf 30238650343447) (lf 123155503644696) (lf 30238650343447) (lf 30238650343447)) (node (lf 1515577) (lf 130851011411976) (lf 1515577) (lf 1515577)) (lf 14832738461) (lf 3162439))) (node (node (node (lf 1597587) (lf 878301993499017246) (lf 1597587) (lf 1597587)) (node (lf 303139) (lf 8264925058224903012382) (lf 303139) (lf 303139)) (node (lf 1441187619047702584) (lf 118757322850326) (lf 1441187619047702584) (lf 1441187619047702584)) (lf 16175145129)) (node (node (lf 6198790635083801870468) (lf 6641530507245635469328) (lf 6198790635083801870468) (lf 6198790635083801870468)) (node (lf 128104447385737) (lf 100067101294636) (lf 128104447385737) (lf 128104447385737)) (node (lf 130306960629957) (lf 9076626837863919976486) (lf 130306960629957) (lf 130306960629957)) (lf 2023543)) (node (node (lf 6420178585566483398790) (lf 8264843990133075312664) (lf 6420178585566483398790) (lf 6420178585566483398790)) (node (lf 64325524299813) (lf 963870381587464246) (lf 64325524299813) (lf 64325524299813)) (lf 119311441649815) (lf 3391773)) (node (node (lf 118208171532435) (lf 6715371533333206204444) (lf 118208171532435) (lf 118208171532435)) (node (lf 35737953443865) (lf 7969885227341442498568) (lf 35737953443865) (lf 35737953443865)) (lf 1585320401457348696) (lf 3490135))) (node (node (node (lf 13221601413) (lf 11678277678) (lf 13221601413) (lf 13221601413)) (node (lf 99517413531813) (lf 918821191039942686) (lf 99517413531813) (lf 99517413531813)) (node (lf 1728707) (lf 101166210285606) (lf 1728707) (lf 1728707)) (lf 132507057823917)) (node (node (lf 42333143932933) (lf 6346436645261274316816) (lf 42333143932933) (lf 42333143932933)) (node (lf 8633859947400709554314) (lf 819750795330633774) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 122059348295822) (lf 135255903092846) (lf 122059348295822) (lf 122059348295822)) (lf 7986913337)) (node (node (lf 12013707411) (lf 8264916047727113371672) (lf 12013707411) (lf 12013707411)) (node (lf 6936804533563976614036) (lf 131954281152576) (lf 6936804533563976614036) (lf 6936804533563976614036)) (lf 5973401625) (lf 3391789)) (node (node (lf 31337759301641) (lf 95667980976156) (lf 31337759301641) (lf 31337759301641)) (node (lf 833265998702641304) (lf 118756651761676) (lf 833265998702641304) (lf 833265998702641304)) (lf 1925315) (lf 3228009))) (node (node (node (lf 10134610055) (lf 963882483530252364) (lf 10134610055) (lf 10134610055)) (node (lf 127005338443943) (lf 7084360464600666636328) (lf 127005338443943) (lf 127005338443943)) (node (lf 15503909063) (lf 118760409858116) (lf 15503909063) (lf 15503909063)) (lf 132507192058031)) (node (node (lf 112710479093893) (lf 783705505637187600) (lf 112710479093893) (lf 112710479093893)) (node (lf 1433647) (lf 7527091336166825705524) (lf 1433647) (lf 1433647)) (node (lf 7718215763) (lf 9076897063737167347768) (lf 7718215763) (lf 7718215763)) (lf 210014103650366)) (node (node (lf 86321931657363) (lf 100065759117336) (lf 86321931657363) (lf 86321931657363)) (node (lf 135802102669491) (lf 5534689829625983565832) (lf 135802102669491) (lf 135802102669491)) (lf 1827037) (lf 3359035)) (node (node (lf 119307280490633) (lf 105563585773596) (lf 119307280490633) (lf 119307280490633)) (node (lf 1548349) (lf 82473304375316) (lf 1548349) (lf 1548349)) (lf 15638241445) (lf 3359103)))) (node (node (node (node (lf 1138821) (lf 10201096216) (lf 1138821) (lf 1138821)) (node (lf 990895282651824268) (lf 8855193846986918133790) (lf 990895282651824268) (lf 990895282651824268)) (node (lf 516151) (lf 1228822) (lf 516151) (lf 516151)) (lf 16577781927)) (node (node (lf 10268778631) (lf 5756068777307456864272) (lf 10268778631) (lf 10268778631)) (node (lf 57727112224777) (lf 95669054717996) (lf 57727112224777) (lf 57727112224777)) (node (lf 1679563) (lf 129753378816036) (lf 1679563) (lf 1679563)) (lf 16309182643)) (node (node (lf 96216999387271) (lf 9664364560) (lf 96216999387271) (lf 96216999387271)) (node (lf 7717953587) (lf 8855401024664405458996) (lf 7717953587) (lf 7717953587)) (lf 52232641372183) (lf 3293449)) (node (node (lf 47832447049751) (lf 6420178592157042720796) (lf 47832447049751) (lf 47832447049751)) (node (lf 3825655861) (lf 8560027915313891016712) (lf 3825655861) (lf 3825655861)) (lf 794719) (lf 3293515))) (node (node (node (lf 4630585349) (lf 963877533244899358) (lf 4630585349) (lf 4630585349)) (node (lf 1351843) (lf 810734799982854174) (lf 1351843) (lf 1351843)) (node (lf 175926223028280) (lf 7305739397988488773654) (lf 175926223028280) (lf 175926223028280)) (lf 15906726091)) (node (node (lf 13624254603) (lf 702640712344371216) (lf 13624254603) (lf 13624254603)) (node (lf 1044936279962468488) (lf 112161729380396) (lf 1044936279962468488) (lf 1044936279962468488)) (node (lf 1062970472097464516) (lf 129754720993336) (lf 1062970472097464516) (lf 1062970472097464516)) (lf 974903)) (node (node (lf 1140957193) (lf 711652309645639704) (lf 1140957193) (lf 1140957193)) (node (lf 93091568025198314593337364) (lf 8855401025763917086774) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (lf 9076798002144061571270) (lf 3522845)) (node (node (lf 118209782210711) (lf 7895963154052764991516) (lf 118209782210711) (lf 118209782210711)) (node (lf 106115288719541) (lf 81373255860236) (lf 106115288719541) (lf 106115288719541)) (lf 843877) (lf 3490139))) (node (node (node (lf 1543577607) (lf 13087703092) (lf 1543577607) (lf 1543577607)) (node (lf 99517413499013) (lf 963857187447930910) (lf 99517413499013) (lf 99517413499013)) (node (lf 11953940565910645915652) (lf 1622086) (lf 11953940565910645915652) (lf 11953940565910645915652)) (lf 1080994218402152620)) (node (node (lf 95117487743115) (lf 7084306408210998558736) (lf 95117487743115) (lf 95117487743115)) (node (lf 11068532865973856059404) (lf 864786791604420654) (lf 11068532865973856059404) (lf 11068532865973856059404)) (node (lf 1071978770662473870) (lf 7969885253729721565240) (lf 1071978770662473870) (lf 1071978770662473870)) (lf 7852597337)) (node (node (lf 14161436819) (lf 7895990173451506008088) (lf 14161436819) (lf 14161436819)) (node (lf 9002857884217955877012) (lf 131955086458956) (lf 9002857884217955877012) (lf 9002857884217955877012)) (lf 6510288921) (lf 3506479)) (node (node (lf 48929945329673) (lf 810733700471226396) (lf 48929945329673) (lf 48929945329673)) (node (lf 499763) (lf 8560117989505461846028) (lf 499763) (lf 499763)) (lf 8929278100447367282850) (lf 3375473))) (node (node (node (lf 13355901063) (lf 688163) (lf 13355901063) (lf 13355901063)) (node (lf 127005875364007) (lf 7896026211044618059816) (lf 127005875364007) (lf 127005875364007)) (node (lf 13356277897) (lf 118760544075846) (lf 13356277897) (lf 13356277897)) (lf 1974385)) (node (node (lf 7526974222789667537028) (lf 7084360451406527102992) (lf 7526974222789667537028) (lf 7526974222789667537028)) (node (lf 11142328850567594852390) (lf 8855256909476329340980) (lf 11142328850567594852390) (lf 11142328850567594852390)) (node (lf 14430134419) (lf 9003056061838852423768) (lf 14430134419) (lf 14430134419)) (lf 1966272)) (node (node (lf 99516339658901) (lf 8265006119719660945432) (lf 99516339658901) (lf 99516339658901)) (node (lf 135802102669479) (lf 7969660047360073564168) (lf 135802102669479) (lf 135802102669479)) (lf 1827019) (lf 3350935)) (node (node (lf 972861642219094152) (lf 112160655638556) (lf 972861642219094152) (lf 972861642219094152)) (node (lf 4094074925) (lf 101165002326036) (lf 4094074925) (lf 4094074925)) (lf 16443547845) (lf 3473791)))) (node (node (node (node (lf 1138823) (lf 963877533110681628) (lf 1138823) (lf 1138823)) (node (lf 1288081174635470870) (lf 7527046288075924013086) (lf 1288081174635470870) (lf 1288081174635470870)) (node (lf 12953575607) (lf 127553416003606) (lf 12953575607) (lf 12953575607)) (lf 7047274537)) (node (node (lf 9731907717) (lf 6420151563962208682000) (lf 9731907717) (lf 9731907717)) (node (lf 10920940896786378440712) (lf 7896017206044386557996) (lf 10920940896786378440712) (lf 10920940896786378440712)) (node (lf 1663115) (lf 8560118002699601379364) (lf 1663115) (lf 1663115)) (lf 7852564533)) (node (node (lf 11745239183) (lf 5829873772398985314328) (lf 11745239183) (lf 11745239183)) (node (lf 16308936883) (lf 7527136373262611120182) (lf 16308936883) (lf 16308936883)) (lf 103367511432038939215151126) (lf 3375377)) (node (node (lf 118207768879251) (lf 7526983236581629083676) (lf 118207768879251) (lf 118207768879251)) (node (lf 3825655849) (lf 118756383326216) (lf 3825655849) (lf 3825655849)) (lf 778271) (lf 3342675))) (node (node (node (lf 4630683653) (lf 13087522846) (lf 4630683653) (lf 4630683653)) (node (lf 1351717) (lf 7527091324072197799966) (lf 1351717) (lf 1351717)) (node (lf 106115624304824) (lf 91270471270436) (lf 106115624304824) (lf 106115624304824)) (lf 1941613)) (node (node (lf 1155085) (lf 6420178585559972954128) (lf 1155085) (lf 1155085)) (node (lf 3020251147) (lf 117659287601196) (lf 3020251147) (lf 3020251147)) (node (lf 1062970472097415308) (lf 129756868477016) (lf 1062970472097415308) (lf 1062970472097415308)) (lf 135805995245751)) (node (node (lf 79724123619464) (lf 6641584554839210524696) (lf 79724123619464) (lf 79724123619464)) (node (lf 99517816152213) (lf 7896125303430559924288) (lf 99517816152213) (lf 99517816152213)) (lf 9076798002144061472918) (lf 3473695)) (node (node (lf 7896026205551489900690) (lf 774704903452196892) (lf 7896026205551489900690) (lf 7896026205551489900690)) (node (lf 106115288719513) (lf 101164465455116) (lf 106115288719513) (lf 106115288719513)) (lf 1990885) (lf 3440993))) (node (node (node (lf 2617368583) (lf 12214362166) (lf 2617368583) (lf 2617368583)) (node (lf 8412490009117514285188) (lf 117658348077086) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 1026932878448541828) (lf 1949806) (lf 1026932878448541828) (lf 1026932878448541828)) (lf 1957999)) (node (node (lf 112711552835723) (lf 92368640737296) (lf 112711552835723) (lf 112711552835723)) (node (lf 130304812884133) (lf 112161863598126) (lf 130304812884133) (lf 130304812884133)) (node (lf 7584096273) (lf 9002983986652628320312) (lf 7584096273) (lf 7584096273)) (lf 1693418338862825560)) (node (node (lf 46731190509587) (lf 7084360455804573614104) (lf 46731190509587) (lf 46731190509587)) (node (lf 65424633258023) (lf 1080987063388209236) (lf 65424633258023) (lf 65424633258023)) (lf 15101272217) (lf 3391797)) (node (node (lf 10330573028832560988168) (lf 98966515908636) (lf 10330573028832560988168) (lf 10330573028832560988168)) (node (lf 1414164371881738282) (lf 8560262104693537964044) (lf 1414164371881738282) (lf 1414164371881738282)) (lf 7315693637) (lf 3375481))) (node (node (node (lf 13745036271623) (lf 1080981571400237142) (lf 13745036271623) (lf 13745036271623)) (node (lf 8486285992611741450374) (lf 7896071247040891846696) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 15638143173) (lf 127557845188696) (lf 15638143173) (lf 15638143173)) (lf 7584194665)) (node (node (lf 7527046286980976582788) (lf 98965710602256) (lf 7527046286980976582788) (lf 7527046286980976582788)) (node (lf 131403384971407) (lf 7896071253637961613364) (lf 131403384971407) (lf 131403384971407)) (node (lf 48933972254741) (lf 9076897090125446414440) (lf 48933972254741) (lf 48933972254741)) (lf 3187075)) (node (node (lf 702645114753925252) (lf 112160387203096) (lf 702645114753925252) (lf 702645114753925252)) (node (lf 105015642742935) (lf 7969669054559328321544) (lf 105015642742935) (lf 105015642742935)) (lf 6510321749) (lf 3473729)) (node (node (lf 1286173) (lf 10469670940) (lf 1286173) (lf 1286173)) (node (lf 12953559213) (lf 130851816718356) (lf 12953559213) (lf 12953559213)) (lf 7449944167) (lf 963877532305375248)))) (node (node (node (node (lf 1204363) (lf 756694358199435294) (lf 1204363) (lf 1204363)) (node (lf 122056462221454) (lf 7084333437505344225310) (lf 122056462221454) (lf 122056462221454)) (node (lf 12819292319) (lf 91269531746326) (lf 12819292319) (lf 12819292319)) (lf 15638257833)) (node (node (lf 92919001391241) (lf 83572547584016) (lf 92919001391241) (lf 92919001391241)) (node (lf 101716168335497) (lf 7527091331768779194412) (lf 101716168335497) (lf 101716168335497)) (node (lf 7315497029) (lf 127554489745446) (lf 7315497029) (lf 7315497029)) (lf 16443654324)) (node (node (lf 96217938911367) (lf 6715317487938654404632) (lf 96217938911367) (lf 96217938911367)) (node (lf 8929043885775664726162) (lf 105565330604086) (lf 8929043885775664726162) (lf 8929043885775664726162)) (lf 119311441748119) (lf 3408153)) (node (node (lf 100615582834823) (lf 86871887822876) (lf 100615582834823) (lf 100615582834823)) (node (lf 4362543157) (lf 134149546344456) (lf 4362543157) (lf 4362543157)) (lf 1827031) (lf 3490133))) (node (node (node (lf 11074084997) (lf 11275624488) (lf 11074084997) (lf 11074084997)) (node (lf 29140078338053) (lf 8855256897381701435422) (lf 29140078338053) (lf 29140078338053)) (node (lf 680003) (lf 118758262374436) (lf 680003) (lf 680003)) (lf 132507057873101)) (node (node (lf 24740957921293) (lf 711647911599128592) (lf 24740957921293) (lf 24740957921293)) (node (lf 11611234443) (lf 8264952088618760306734) (lf 11611234443) (lf 11611234443)) (node (lf 14966907023) (lf 130857453863016) (lf 14966907023) (lf 14966907023)) (lf 135805928128694)) (node (node (lf 9731932296) (lf 6420241640352802766872) (lf 9731932296) (lf 9731932296)) (node (lf 134702591025317) (lf 12885590080) (lf 134702591025317) (lf 134702591025317)) (lf 5973401685) (lf 3326247)) (node (node (lf 1253401) (lf 7084333436405832597532) (lf 1253401) (lf 1253401)) (node (lf 101716973658265) (lf 127552744914956) (lf 101716973658265) (lf 101716973658265)) (lf 1990887) (lf 3162467))) (node (node (node (lf 9597689991) (lf 12886237248) (lf 9597689991) (lf 9597689991)) (node (lf 30239724216359) (lf 8264916056523206393896) (lf 30239724216359) (lf 30239724216359)) (node (lf 1892551) (lf 108863999754296) (lf 1892551) (lf 1892551)) (lf 13503521126143666995246)) (node (node (lf 95118293082253) (lf 7527046280379342618640) (lf 95118293082253) (lf 95118293082253)) (node (lf 1062944631225090188) (lf 117659421818926) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 184725470445584) (lf 9003056044246666379320) (lf 184725470445584) (lf 184725470445584)) (lf 1693417238545760312)) (node (node (lf 46732801155093) (lf 7084369463003828371480) (lf 46732801155093) (lf 46732801155093)) (node (lf 93696104703966975552176150) (lf 131955757547606) (lf 93696104703966975552176150) (lf 93696104703966975552176150)) (lf 761931) (lf 3424567)) (node (node (lf 119307280507029) (lf 7896026204447548293148) (lf 119307280507029) (lf 119307280507029)) (node (lf 1564851) (lf 1163278) (lf 1564851) (lf 1564851)) (lf 6778560549) (lf 3539321))) (node (node (node (lf 9739988966106397196292) (lf 14362894422) (lf 9739988966106397196292) (lf 9739988966106397196292)) (node (lf 31338833174565) (lf 1080956277062533160) (lf 31338833174565) (lf 31338833174565)) (node (lf 127557845958852) (lf 134155988795496) (lf 127557845958852) (lf 127557845958852)) (lf 16175194345)) (node (node (lf 25840603766799) (lf 100065222246416) (lf 25840603766799) (lf 25840603766799)) (node (lf 1071961176664260774) (lf 918833285667848244) (lf 1071961176664260774) (lf 1071961176664260774)) (lf 102762089264516544363790356) (lf 3326211)) (node (node (lf 810733705035423876) (lf 10201235480) (lf 810733705035423876) (lf 810733705035423876)) (node (lf 9076653869361651925142) (lf 1114120) (lf 9076653869361651925142) (lf 9076653869361651925142)) (lf 6241820701) (lf 3178821)) (node (node (lf 1279072875734867980) (lf 131951865233436) (lf 1279072875734867980) (lf 1279072875734867980)) (node (lf 12684992669) (lf 108861583835156) (lf 12684992669) (lf 12684992669)) (lf 16040927463) (lf 783715955561054232))))) (node (node (node (node (node (lf 90119) (lf 1080971123154092056) (lf 90119) (lf 90119)) (node (lf 120956816359564) (lf 756691604454309918) (lf 120956816359564) (lf 120956816359564)) (node (lf 532543) (lf 9002839851673342902292) (lf 532543) (lf 532543)) (lf 16040911047)) (node (node (lf 92918464454791) (lf 16107462768) (lf 92918464454791) (lf 92918464454791)) (node (lf 57727112241161) (lf 131952670539816) (lf 57727112241161) (lf 57727112241161)) (node (lf 127557845942408) (lf 101166076067876) (lf 127557845942408) (lf 127557845942408)) (lf 16443662547)) (node (node (lf 96216999387275) (lf 112159850332176) (lf 96216999387275) (lf 96216999387275)) (node (lf 1466419) (lf 1080962874132299828) (lf 1466419) (lf 1466419)) (lf 65426915254343) (lf 3178761)) (node (node (lf 47830836387863) (lf 131951596797976) (lf 47830836387863) (lf 47830836387863)) (node (lf 35737953558581) (lf 134149546344456) (lf 35737953558581) (lf 35737953558581)) (lf 123160135041180) (lf 3211591))) (node (node (node (lf 7158066364012550996100) (lf 878307491057238046) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 319523) (lf 95668115193886) (lf 319523) (lf 319523)) (node (lf 1441187619047702584) (lf 130851950936086) (lf 1441187619047702584) (lf 1441187619047702584)) (lf 1080992019110461608)) (node (node (lf 1006739467) (lf 6715317483540607893520) (lf 1006739467) (lf 1006739467)) (node (lf 828755251310133384) (lf 864785692092792876) (lf 828755251310133384) (lf 828755251310133384)) (node (lf 121509793800333) (lf 107764488110136) (lf 121509793800333) (lf 121509793800333)) (lf 974963)) (node (node (lf 1187857) (lf 85772107743256) (lf 1187857) (lf 1187857)) (node (lf 64324987297813) (lf 1080963973643927606) (lf 64324987297813) (lf 64324987297813)) (lf 135804250415255) (lf 3440925)) (node (node (lf 118209782145171) (lf 7084306414808068325404) (lf 118209782145171) (lf 118209782145171)) (node (lf 4362543145) (lf 8560181037701221892104) (lf 4362543145) (lf 4362543145)) (lf 15101321433) (lf 3359067))) (node (node (node (lf 11074183301) (lf 13087653934) (lf 11074183301) (lf 11074183301)) (node (lf 95119098552453) (lf 7896125284738862252062) (lf 95119098552453) (lf 95119098552453)) (node (lf 1613893) (lf 127554489745446) (lf 1613893) (lf 1613893)) (lf 132507057627309)) (node (node (lf 42334217805837) (lf 6420223621556246741008) (lf 42334217805837) (lf 42334217805837)) (node (lf 1417261) (lf 7896026214343152943150) (lf 1417261) (lf 1417261)) (node (lf 130855441318030) (lf 135256305746036) (lf 130855441318030) (lf 130855441318030)) (lf 7986815065)) (node (node (lf 14161191059) (lf 94568200896536) (lf 14161191059) (lf 14161191059)) (node (lf 9002857885867424759972) (lf 13690896460) (lf 9002857885867424759972) (lf 9002857885867424759972)) (lf 6510288981) (lf 3457325)) (node (node (lf 48929945346057) (lf 6715425576528734748700) (lf 48929945346057) (lf 48929945346057)) (node (lf 864792845495894168) (lf 135249326424076) (lf 864792845495894168) (lf 864792845495894168)) (lf 1925283) (lf 3342697))) (node (node (node (lf 11208351879) (lf 13691543628) (lf 11208351879) (lf 11208351879)) (node (lf 100616656707719) (lf 810740297540993064) (lf 100616656707719) (lf 100616656707719)) (node (lf 14430036103) (lf 127556503011396) (lf 14430036103) (lf 14430036103)) (lf 16175194287)) (node (node (lf 112711552835717) (lf 8264925050528321617936) (lf 112711552835717) (lf 112711552835717)) (node (lf 61026049810447) (lf 819754093865517108) (lf 61026049810447) (lf 61026049810447)) (node (lf 5704933395) (lf 8707836088069808390212) (lf 5704933395) (lf 5704933395)) (lf 1720439936224313406)) (node (node (lf 99516071190675) (lf 7527136356769936703512) (lf 99516071190675) (lf 99516071190675)) (node (lf 105015777091751) (lf 81372987424776) (lf 105015777091751) (lf 105015777091751)) (lf 1810643) (lf 3391803)) (node (node (lf 119309428007061) (lf 918820091528314908) (lf 119309428007061) (lf 119309428007061)) (node (lf 4362575925) (lf 6789077440436839301140) (lf 4362575925) (lf 4362575925)) (lf 16443613413) (lf 3383707)))) (node (node (node (node (lf 1204357) (lf 13087473688) (lf 1204357) (lf 1204357)) (node (lf 1302559) (lf 92369580261406) (lf 1302559) (lf 1302559)) (node (lf 4228243487) (lf 101165136543766) (lf 4228243487) (lf 4228243487)) (lf 15503777959)) (node (node (lf 11342520455) (lf 5829855753602429288464) (lf 11342520455) (lf 11342520455)) (node (lf 57728185999369) (lf 7084360466799689891884) (lf 57728185999369) (lf 57728185999369)) (node (lf 15772262603) (lf 134151425392676) (lf 15772262603) (lf 15772262603)) (lf 1108019665060905138)) (node (node (lf 9731956871) (lf 117657408552976) (lf 9731956871) (lf 9731956871)) (node (lf 92487031301390908245950482) (lf 117659824472116) (lf 92487031301390908245950482) (lf 92487031301390908245950482)) (lf 65426780905495) (lf 3326217)) (node (node (lf 84023517546404981246148614) (lf 6641539521041959993372) (lf 84023517546404981246148614) (lf 84023517546404981246148614)) (node (lf 35737953558569) (lf 6789149491433807593480) (lf 35737953558569) (lf 35737953558569)) (lf 6510338079) (lf 3178833))) (node (node (node (lf 1409392645) (lf 1080971123556745246) (lf 1409392645) (lf 1409392645)) (node (lf 1368227) (lf 8264952079822667284510) (lf 1368227) (lf 1368227)) (node (lf 175926223011896) (lf 7969822184643240591382) (lf 175926223011896) (lf 175926223011896)) (lf 15906726059)) (node (node (lf 11476787339) (lf 85771570872336) (lf 11476787339) (lf 11476787339)) (node (lf 1044936279962452104) (lf 963864884029325356) (lf 1044936279962452104) (lf 1044936279962452104)) (node (lf 990904631520952460) (lf 134152767569976) (lf 990904631520952460) (lf 990904631520952460)) (lf 7986667575)) (node (node (lf 1224988445433233416) (lf 7895918115857467949080) (lf 1224988445433233416) (lf 1224988445433233416)) (node (lf 93091568025198314593222676) (lf 117659958689846) (lf 93091568025198314593222676) (lf 93091568025198314593222676)) (lf 8191327264458147414166) (lf 3359007)) (node (node (lf 118209782145159) (lf 8264898035527627112476) (lf 118209782145159) (lf 118209782145159)) (node (lf 101717107974313) (lf 82472767504396) (lf 101717107974313) (lf 101717107974313)) (lf 106994141370981130044981282) (lf 3318163))) (node (node (node (lf 2617319431) (lf 878307492667850806) (lf 2617319431) (lf 2617319431)) (node (lf 125906229502117) (lf 1080950779504394270) (lf 125906229502117) (lf 125906229502117)) (node (lf 15369609413) (lf 1769560) (lf 15369609413) (lf 15369609413)) (lf 1080994218401956012)) (node (node (lf 112709673787531) (lf 7527028265980833103888) (lf 112709673787531) (lf 112709673787531)) (node (lf 95119232770189) (lf 7896071250339426730030) (lf 95119232770189) (lf 95119232770189)) (node (lf 7584096333) (lf 9076689898154307928120) (lf 7584096333) (lf 7584096333)) (lf 7852597305)) (node (node (lf 945853788350218387) (lf 8264925054926368129048) (lf 945853788350218387) (lf 945853788350218387)) (node (lf 9002857885867424645268) (lf 1008923970718318676) (lf 9002857885867424645268) (lf 9002857885867424645268)) (lf 15101272279) (lf 3277107)) (node (node (lf 48932092846101) (lf 7896017197248293535772) (lf 48932092846101) (lf 48932092846101)) (node (lf 499755) (lf 8707691942095406694412) (lf 499755) (lf 499755)) (lf 7047258181) (lf 3457393))) (node (node (node (lf 13356032135) (lf 1335380) (lf 13356032135) (lf 13356032135)) (node (lf 127005875298439) (lf 8264961092519480180776) (lf 127005875298439) (lf 127005875298439)) (node (lf 15638143175) (lf 127556637229126) (lf 15638143175) (lf 15638143175)) (lf 62129856946281)) (node (node (lf 7527046280383705464964) (lf 7527082309176361648144) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 11142328850567594852366) (lf 100067638165556) (lf 11142328850567594852366) (lf 11142328850567594852366)) (node (lf 16309182611) (lf 9076843038133824847960) (lf 16309182611) (lf 16309182611)) (lf 1835200)) (node (node (lf 99516071190661) (lf 8855301930079440338968) (lf 99516071190661) (lf 99516071190661)) (node (lf 135802102669463) (lf 82472499068936) (lf 135802102669463) (lf 135802102669463)) (lf 1728715) (lf 3375425)) (node (node (lf 972878684850667668) (lf 963856087936303132) (lf 972878684850667668) (lf 972878684850667668)) (node (lf 4094074909) (lf 107762072190996) (lf 4094074909) (lf 4094074909)) (lf 16443547813) (lf 3506559)))) (node (node (node (node (lf 1204359) (lf 10940022812) (lf 1204359) (lf 1204359)) (node (lf 1288081174635470862) (lf 8264916051025648255006) (lf 1288081174635470862) (lf 1288081174635470862)) (node (lf 12953575599) (lf 130851950936086) (lf 12953575599) (lf 12953575599)) (lf 7584161833)) (node (node (lf 92919001325701) (lf 6641512492847125954576) (lf 92919001325701) (lf 92919001325701)) (node (lf 101716168335525) (lf 8264952087519248678956) (lf 101716168335525) (lf 101716168335525)) (node (lf 1679437) (lf 9002839860469435924516) (lf 1679437) (lf 1679437)) (lf 7852433461)) (node (node (lf 96217938911371) (lf 6198808653873847435288) (lf 96217938911371) (lf 96217938911371)) (node (lf 12282388627) (lf 864791189650931766) (lf 12282388627) (lf 12282388627)) (lf 103367511432038939215052822) (lf 3408145)) (node (node (lf 87421443301511) (lf 711654508668895260) (lf 87421443301511) (lf 87421443301511)) (node (lf 3825655833) (lf 127552476479496) (lf 3825655833) (lf 3825655833)) (lf 15101321431) (lf 3375445))) (node (node (node (lf 4630814725) (lf 819747502097350696) (lf 4630814725) (lf 4630814725)) (node (lf 29140078370853) (lf 819741999237611550) (lf 29140078370853) (lf 29140078370853)) (node (lf 565315) (lf 1343524) (lf 565315) (lf 565315)) (lf 62129722712109)) (node (node (lf 24740152582155) (lf 6641539514444890226704) (lf 24740152582155) (lf 24740152582155)) (node (lf 3154468875) (lf 123156845821996) (lf 3154468875) (lf 3154468875)) (node (lf 16040681671) (lf 130856380121176) (lf 16040681671) (lf 16040681671)) (lf 135805189939383)) (node (node (lf 79724123619464) (lf 6715371531134182948888) (lf 79724123619464) (lf 79724123619464)) (node (lf 103916265447589) (lf 112163071557696) (lf 103916265447589) (lf 103916265447589)) (lf 9076798001593970114710) (lf 3490079)) (node (node (lf 7896026202252887867526) (lf 7895981168451274506268) (lf 7896026202252887867526) (lf 7896026202252887867526)) (node (lf 101717107875993) (lf 107761535320076) (lf 101717107875993) (lf 101717107875993)) (lf 1876163) (lf 3490145))) (node (node (node (lf 4764852231) (lf 13087719478) (lf 4764852231) (lf 4764852231)) (node (lf 8412526037914533249156) (lf 123155906297886) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 1630279) (lf 1998964) (lf 1630279) (lf 1630279)) (lf 7584210991)) (node (node (lf 86321394720901) (lf 6420241635954756255760) (lf 86321394720901) (lf 86321394720901)) (node (lf 130303739076749) (lf 963865983540953134) (lf 130303739076749) (lf 130303739076749)) (node (lf 184725470445644) (lf 9076770962947600744504) (lf 184725470445644) (lf 184725470445644)) (lf 1693418338862825528)) (node (node (lf 46732801122323) (lf 8264952076524132401176) (lf 46732801122323) (lf 46732801122323)) (node (lf 65424633258007) (lf 15033172052) (lf 65424633258007) (lf 65424633258007)) (lf 123159866687640) (lf 3424565)) (node (node (lf 10330573028832560971784) (lf 7084369465202851627036) (lf 10330573028832560971784) (lf 10330573028832560971784)) (node (lf 1564861) (lf 8707836057283482812428) (lf 1564861) (lf 1564861)) (lf 7315693605) (lf 3408249))) (node (node (node (lf 22541129293831) (lf 14362001443) (lf 22541129293831) (lf 22541129293831)) (node (lf 8486322021408760414342) (lf 105564391079976) (lf 8486322021408760414342) (lf 8486322021408760414342)) (node (lf 14564237449) (lf 134154915053656) (lf 14564237449) (lf 14564237449)) (lf 1657386792662171752)) (node (node (lf 1171471) (lf 7527091316375616405520) (lf 1171471) (lf 1171471)) (node (lf 105015105872015) (lf 8265006135112823734324) (lf 105015105872015) (lf 105015105872015)) (lf 64327403610133) (lf 3227907)) (node (node (lf 810733705035423890) (lf 963853888913047576) (lf 810733705035423890) (lf 810733705035423890)) (node (lf 135801968320663) (lf 9002686722688942260232) (lf 135801968320663) (lf 135801968320663)) (lf 6510321741) (lf 3506497)) (node (node (lf 1279055281468375052) (lf 8855401011470265925660) (lf 1279055281468375052) (lf 1279055281468375052)) (node (lf 12953559197) (lf 134150351650836) (lf 12953559197) (lf 12953559197)) (lf 7986815079) (lf 9664225296)))) (node (node (node (node (lf 1335435) (lf 783715955963707422) (lf 1335435) (lf 1335435)) (node (lf 122058542669974) (lf 7527055295275178770462) (lf 122058542669974) (lf 122058542669974)) (node (lf 12819226783) (lf 9076545764274534137878) (lf 12819226783) (lf 12819226783)) (lf 16175145189)) (node (node (lf 10268844169) (lf 5829873768000938803216) (lf 10268844169) (lf 10268844169)) (node (lf 128105521160359) (lf 819749695819005996) (lf 128105521160359) (lf 128105521160359)) (node (lf 5167947789) (lf 134151559610406) (lf 5167947789) (lf 5167947789)) (lf 134706416615604)) (node (node (lf 10671480967) (lf 7084252369413516525592) (lf 10671480967) (lf 10671480967)) (node (lf 1482805) (lf 918834385179476022) (lf 1482805) (lf 1482805)) (lf 122610110881991) (lf 3424537)) (node (node (lf 118207768879239) (lf 6346436651858344083484) (lf 118207768879239) (lf 118207768879239)) (node (lf 31339638497305) (lf 7969822176946659196936) (lf 31339638497305) (lf 31339638497305)) (lf 14967038111) (lf 3539285))) (node (node (node (lf 13221568645) (lf 13087604776) (lf 13221568645) (lf 13221568645)) (node (lf 88255274378863047984037892) (lf 100066161770526) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 1614019) (lf 127554355527716) (lf 1614019) (lf 1614019)) (lf 132507057873069)) (node (node (lf 42333143965709) (lf 8264852992934283558928) (lf 42333143965709) (lf 42333143965709)) (node (lf 15772000427) (lf 98967723868206) (lf 15772000427) (lf 15772000427)) (node (lf 16040648847) (lf 134155988795496) (lf 16040648847) (lf 16040648847)) (lf 135805122822326)) (node (node (lf 1543675923) (lf 6641602569237720039448) (lf 1543675923) (lf 1543675923)) (node (lf 134702591025301) (lf 8265105220901695832128) (lf 134702591025301) (lf 134702591025301)) (lf 48934106603545) (lf 3375401)) (node (node (lf 13745439023113) (lf 783712102706954268) (lf 13745439023113) (lf 13745439023113)) (node (lf 106115288604825) (lf 129751768203276) (lf 106115288604825) (lf 106115288604825)) (lf 1892547) (lf 3309923))) (node (node (node (lf 10134560903) (lf 12885450816) (lf 10134560903) (lf 10134560903)) (node (lf 88859811120685952352403462) (lf 94569274638376) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 1630343) (lf 118759604551736) (lf 1630343) (lf 1630343)) (lf 16175194347)) (node (node (lf 112710479126669) (lf 774698306382430224) (lf 112710479126669) (lf 112710479126669)) (node (lf 1062952877763674252) (lf 123156980039726) (lf 1062952877763674252) (lf 1062952877763674252)) (node (lf 1513271053890715664) (lf 9076843020541638803512) (lf 1513271053890715664) (lf 1513271053890715664)) (lf 210014640652382)) (node (node (lf 29139004465157) (lf 819738700702728216) (lf 29139004465157) (lf 29139004465157)) (node (lf 93696104730989123407757334) (lf 131956428636256) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (lf 778323) (lf 3473719)) (node (node (lf 101715094462601) (lf 100066027552796) (lf 101715094462601) (lf 101715094462601)) (node (lf 1564843) (lf 127552879132686) (lf 1564843) (lf 1564843)) (lf 15906709733) (lf 3187075))) (node (node (node (lf 9740061023700435124228) (lf 15033172003) (lf 9740061023700435124228) (lf 9740061023700435124228)) (node (lf 22542605918217) (lf 11274977320) (lf 22542605918217) (lf 22542605918217)) (node (lf 118760544960648) (lf 135255768875116) (lf 118760544960648) (lf 118760544960648)) (lf 16175177961)) (node (node (lf 25840603750411) (lf 864770298930003984) (lf 25840603750411) (lf 25840603750411)) (node (lf 1071952929991475342) (lf 7896125296833490157620) (lf 1071952929991475342) (lf 1071952929991475342)) (lf 102762974726248130400632852) (lf 3449251)) (node (node (lf 1237015) (lf 8265105198911463276568) (lf 1237015) (lf 1237015)) (node (lf 9076626847213796245654) (lf 101164197019656) (lf 9076626847213796245654) (lf 9076626847213796245654)) (lf 6241755165) (lf 3195205)) (node (node (lf 10478164998020038557708) (lf 6346436652957855711262) (lf 10478164998020038557708) (lf 10478164998020038557708)) (node (lf 1564735) (lf 118757188632596) (lf 1564735) (lf 1564735)) (lf 16577798375) (lf 819738698689306648))))) (node (node (node (node (node (lf 77978150488493595035746308) (lf 10200834072) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 120958896808084) (lf 7895963155152276619294) (lf 120958896808084) (lf 120958896808084)) (node (lf 4228309039) (lf 9002893894868871446548) (lf 4228309039) (lf 4228309039)) (lf 16040911015)) (node (node (lf 9731907719) (lf 16107044931) (lf 9731907719) (lf 9731907719)) (node (lf 31338833158153) (lf 783720898799976492) (lf 31338833158153) (lf 31338833158153)) (node (lf 1663051) (lf 118758262374436) (lf 1663051) (lf 1663051)) (lf 16577880275)) (node (node (lf 9731956875) (lf 963849490866536464) (lf 9731956875) (lf 9731956875)) (node (lf 3691421747) (lf 12080283700) (lf 3691421747) (lf 3691421747)) (lf 48934106488855) (lf 3211529)) (node (node (lf 47832447000599) (lf 6198817663272125448220) (lf 47832447000599) (lf 47832447000599)) (node (lf 31339772813353) (lf 6125057697579801018376) (lf 31339772813353) (lf 31339772813353)) (lf 1826911) (lf 3342663))) (node (node (node (lf 1089541) (lf 918841536971112478) (lf 1089541) (lf 1089541)) (node (lf 352291) (lf 7084360459103108497438) (lf 352291) (lf 352291)) (node (lf 1441187619047702584) (lf 134150485868566) (lf 1441187619047702584) (lf 1441187619047702584)) (lf 7449960523)) (node (node (lf 9597722763) (lf 7084252365015470014480) (lf 9597722763) (lf 9597722763)) (node (lf 1044936279962468516) (lf 7896071249239915102252) (lf 1044936279962468516) (lf 1044936279962468516)) (node (lf 130305886822541) (lf 118759604551736) (lf 130305886822541) (lf 130305886822541)) (lf 974951)) (node (node (lf 1140973581) (lf 6420178589958019465240) (lf 1140973581) (lf 1140973581)) (node (lf 93089501971846011145191444) (lf 12214501430) (lf 93089501971846011145191444) (lf 93089501971846011145191444)) (lf 135804116164759) (lf 3473693)) (node (node (lf 100615985488007) (lf 7527028272577902870556) (lf 100615985488007) (lf 100615985488007)) (node (lf 4362543129) (lf 8560262102494514708488) (lf 4362543129) (lf 4362543129)) (lf 15101305049) (lf 3391835))) (node (node (node (lf 13221666949) (lf 963869287243235380) (lf 13221666949) (lf 13221666949)) (node (lf 125905692598437) (lf 8265060166213724373022) (lf 125905692598437) (lf 125905692598437)) (node (lf 11953940565911115702338) (lf 1507384) (lf 11953940565911115702338) (lf 11953940565911115702338)) (lf 130307497500845)) (node (node (lf 81000834017446539126980612) (lf 6641584550441164013584) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 59926403915789) (lf 8264961095818015064110) (lf 59926403915789) (lf 59926403915789)) (node (lf 130856783528078) (lf 8707746009480191049784) (lf 130856783528078) (lf 130856783528078)) (lf 7986815033)) (node (node (lf 12013723795) (lf 7084333434206809341976) (lf 12013723795) (lf 12013723795)) (node (lf 9002857885867424759956) (lf 117661435084876) (lf 9002857885867424759956) (lf 9002857885867424759956)) (lf 53332287332377) (lf 3359023)) (node (node (lf 48932092846103) (lf 7084360458003596869660) (lf 48932092846103) (lf 48932092846103)) (node (lf 864792845361676440) (lf 7231952416195958210572) (lf 864792845361676440) (lf 864792845361676440)) (lf 1990851) (lf 3285391))) (node (node (node (lf 13355835527) (lf 13690830915) (lf 13355835527) (lf 13355835527)) (node (lf 127005875314855) (lf 98967321215016) (lf 127005875314855) (lf 127005875314855)) (node (lf 14564253893) (lf 129755526299716) (lf 14564253893) (lf 14564253893)) (lf 16040911023)) (node (node (lf 112711552966797) (lf 95667175669776) (lf 112711552966797) (lf 112711552966797)) (node (lf 61026049777679) (lf 7896026217641687826484) (lf 61026049777679) (lf 61026049777679)) (node (lf 102158438002440724053245970) (lf 8560262136579375169606) (lf 102158438002440724053245970) (lf 102158438002440724053245970)) (lf 16175079617)) (node (node (lf 99516339626131) (lf 864774696976515096) (lf 99516339626131) (lf 99516339626131)) (node (lf 105015777091735) (lf 81372987424776) (lf 105015777091735) (lf 105015777091735)) (lf 1810635) (lf 3506491)) (node (node (lf 119309428007049) (lf 7896125283639350624284) (lf 119309428007049) (lf 119309428007049)) (node (lf 4362575917) (lf 7969669061156398088212) (lf 4362575917) (lf 4362575917)) (lf 15906676933) (lf 3408255)))) (node (node (node (node (lf 1335429) (lf 878288799225069596) (lf 1335429) (lf 1335429)) (node (lf 1288063580368977934) (lf 6641602572536254922782) (lf 1288063580368977934) (lf 1288063580368977934)) (node (lf 516143) (lf 108861718052886) (lf 516143) (lf 516143)) (lf 9076870068535266164902)) (node (node (lf 84122371432581) (lf 6198790635077291409424) (lf 84122371432581) (lf 84122371432581)) (node (lf 10920724715757726105608) (lf 7527082324569524437036) (lf 10920724715757726105608) (lf 10920724715757726105608)) (node (lf 13758980235) (lf 135250937036836) (lf 13758980235) (lf 13758980235)) (lf 2007157)) (node (node (lf 96217938927759) (lf 123154966773776) (lf 96217938927759) (lf 96217938927759)) (node (lf 12282405043) (lf 123157382692916) (lf 12282405043) (lf 12282405043)) (lf 103367511432038939215151174) (lf 3195149)) (node (node (lf 87421443301523) (lf 6715326497336932417564) (lf 87421443301523) (lf 87421443301523)) (node (lf 35737953558553) (lf 8560036922513145774088) (lf 35737953558553) (lf 35737953558553)) (lf 778327) (lf 3211601))) (node (node (node (lf 4630618117) (lf 10940039198) (lf 4630618117) (lf 4630618117)) (node (lf 1400995) (lf 8855247890182446678046) (lf 1400995) (lf 1400995)) (node (lf 12953575609) (lf 9076626829067826954262) (lf 12953575609) (lf 12953575609)) (lf 16040943787)) (node (node (lf 13624270987) (lf 6198817656675055681552) (lf 13624270987) (lf 13624270987)) (node (lf 1400875) (lf 1080958476085788716) (lf 1400875) (lf 1400875)) (node (lf 1062962225558880396) (lf 135252279214136) (lf 1062962225558880396) (lf 1062962225558880396)) (lf 7986798679)) (node (node (lf 79724190736521) (lf 8264852997332330070040) (lf 79724190736521) (lf 79724190736521)) (node (lf 101716973740197) (lf 123157516910646) (lf 101716973740197) (lf 101716973740197)) (lf 9076798002144061571222) (lf 3408159)) (node (node (lf 6715326495144419672198) (lf 92369446043676) (lf 6715326495144419672198) (lf 6715326495144419672198)) (node (lf 101717107974297) (lf 82472767504396) (lf 101717107974297) (lf 101717107974297)) (lf 1892581) (lf 3375457))) (node (node (node (lf 4764803079) (lf 963877534855512118) (lf 4764803079) (lf 4764803079)) (node (lf 6641602578041397330052) (lf 10603888670) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 13758931077) (lf 1900648) (lf 13758931077) (lf 13758931077)) (lf 1067481769849749676)) (node (node (lf 95118293049483) (lf 756683907872915472) (lf 95118293049483) (lf 95118293049483)) (node (lf 130303739125925) (lf 105564793733166) (lf 130303739125925) (lf 130303739125925)) (node (lf 6510190609) (lf 8560262128882793775160) (lf 6510190609) (lf 6510190609)) (lf 7852466233)) (node (node (lf 1220629) (lf 95667712540696) (lf 1220629) (lf 1220629)) (node (lf 1499191) (lf 1080981565829988436) (lf 1499191) (lf 1499191)) (lf 123709622509721) (lf 3309875)) (node (node (lf 48932092846089) (lf 8264952078723155656732) (lf 48932092846089) (lf 48932092846089)) (node (lf 516147) (lf 9002839847275296391180) (lf 516147) (lf 516147)) (lf 7047258149) (lf 3482023))) (node (node (node (lf 7305658333200028598407) (lf 688195) (lf 7305658333200028598407) (lf 7305658333200028598407)) (node (lf 6715398561535624495238) (lf 100066832859176) (lf 6715398561535624495238) (lf 6715398561535624495238)) (node (lf 14564253833) (lf 134153707094086) (lf 14564253833) (lf 14564253833)) (lf 7584211053)) (node (node (lf 7527046286980976582794) (lf 810727103401459728) (lf 7527046286980976582794) (lf 7527046286980976582794)) (node (lf 96218744414351) (lf 7527136372163099492404) (lf 96218744414351) (lf 96218744414351)) (node (lf 1089988771729391762) (lf 9003074076237361938520) (lf 1089988771729391762) (lf 1089988771729391762)) (lf 16107962560)) (node (node (lf 99516339626117) (lf 105563317338136) (lf 99516339626117) (lf 99516339626117)) (node (lf 100617327796375) (lf 82472499068936) (lf 100617327796375) (lf 100617327796375)) (lf 122060556353738) (lf 3408193)) (node (node (lf 972878684850667656) (lf 1008892084881096732) (lf 972878684850667656) (lf 972878684850667656)) (node (lf 4094009373) (lf 118757188632596) (lf 4094009373) (lf 4094009373)) (lf 15369543845) (lf 3539327)))) (node (node (node (node (lf 1335431) (lf 10469531676) (lf 1335431) (lf 1335431)) (node (lf 10551960982613777367054) (lf 94568603549726) (lf 10551960982613777367054) (lf 10551960982613777367054)) (node (lf 12953575583) (lf 134150485868566) (lf 12953575583) (lf 12953575583)) (lf 13282160193960349040680)) (node (node (lf 10268778629) (lf 7526956208386795044880) (lf 10268778629) (lf 10268778629)) (node (lf 92919941079177) (lf 98967589650476) (lf 92919941079177) (lf 92919941079177)) (node (lf 5167996997) (lf 101166210285606) (lf 5167996997) (lf 5167996997)) (lf 16443654372)) (node (node (lf 10671480971) (lf 6420169582758764707864) (lf 10671480971) (lf 10671480971)) (node (lf 16308953267) (lf 7896071254737473241142) (lf 16308953267) (lf 16308953267)) (lf 103367511432038389123694614) (lf 3162391)) (node (node (lf 100615985504407) (lf 7895918118056491204636) (lf 100615985504407) (lf 100615985504407)) (node (lf 35737953542185) (lf 129751499767816) (lf 35737953542185) (lf 35737953542185)) (lf 1843423) (lf 3391829))) (node (node (node (lf 9463472261) (lf 963862690173468712) (lf 9463472261) (lf 9463472261)) (node (lf 24741763391493) (lf 7896026205547059920926) (lf 24741763391493) (lf 24741763391493)) (node (lf 581699) (lf 101166076067876) (lf 581699) (lf 581699)) (lf 62129722466349)) (node (node (lf 24740957888523) (lf 6715326490739862650896) (lf 24740957888523) (lf 24740957888523)) (node (lf 7181033515) (lf 131952938975276) (lf 7181033515) (lf 7181033515)) (node (lf 13624729743) (lf 135254426697816) (lf 13624729743) (lf 13624729743)) (lf 135805928259798)) (node (node (lf 9731948684) (lf 7084306412609045069848) (lf 9731948684) (lf 9731948684)) (node (lf 103916265447573) (lf 963875879145603136) (lf 103916265447573) (lf 103916265447573)) (lf 1777753) (lf 3195173)) (node (node (lf 7896026205551489900678) (lf 94568469331996) (lf 7896026205551489900678) (lf 7896026205551489900678)) (node (lf 106115288703145) (lf 108861046964236) (lf 106115288703145) (lf 106115288703145)) (lf 1876131) (lf 3514795))) (node (node (node (lf 2617434119) (lf 107215269298240) (lf 2617434119) (lf 2617434119)) (node (lf 8412526040113556504708) (lf 131951999451166) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 1468229558381068294) (lf 2015350) (lf 1468229558381068294) (lf 1468229558381068294)) (lf 7449960495)) (node (node (lf 95117487743109) (lf 6641602564839673528336) (lf 95117487743109) (lf 95117487743109)) (node (lf 846771849111306380) (lf 1008901980485746734) (lf 846771849111306380) (lf 846771849111306380)) (node (lf 184724396539920) (lf 8707908139066776682552) (lf 184724396539920) (lf 184724396539920)) (lf 1693418338862694456)) (node (node (lf 29139004497941) (lf 8855247886883911794712) (lf 29139004497941) (lf 29139004497941)) (node (lf 93696104730989123407855654) (lf 16107044948) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (lf 778333) (lf 3522869)) (node (node (lf 84122774184073) (lf 7527091322972686172188) (lf 84122774184073) (lf 84122774184073)) (node (lf 1548467) (lf 9002983962463372509196) (lf 1548467) (lf 1548467)) (lf 7852564549) (lf 3424633))) (node (node (node (lf 13745036271621) (lf 14362632278) (lf 13745036271621) (lf 13745036271621)) (node (lf 8486322024707295297670) (lf 112161460944936) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 15637979273) (lf 135254426697816) (lf 15637979273) (lf 15637979273)) (lf 132507192107241)) (node (node (lf 17043571204107) (lf 819734302656217104) (lf 17043571204107) (lf 17043571204107)) (node (lf 131403384938639) (lf 8855301945472603127860) (lf 131403384938639) (lf 131403384938639)) (lf 64327135043605) (lf 3260675)) (node (node (lf 810731505810817156) (lf 1008889885857841176) (lf 810731505810817156) (lf 810731505810817156)) (node (lf 7010591510958326464662) (lf 90169080578056) (lf 7010591510958326464662) (lf 7010591510958326464662)) (lf 6510321693) (lf 3522881)) (node (node (lf 1279072873654419468) (lf 117658213859356) (lf 1279072873654419468) (lf 1279072873654419468)) (node (lf 12685058221) (lf 101165002326036) (lf 12685058221) (lf 12685058221)) (lf 7047274567) (lf 13087408144)))) (node (node (node (node (lf 1597579) (lf 810737553727979550) (lf 1597579) (lf 1597579)) (node (lf 122058542669966) (lf 783713202218582046) (lf 122058542669966) (lf 122058542669966)) (node (lf 864796144030826654) (lf 101165136543766) (lf 864796144030826654) (lf 864796144030826654)) (lf 132506789388457)) (node (node (lf 11342585993) (lf 6198808649475800924176) (lf 11342585993) (lf 11342585993)) (node (lf 101716168319113) (lf 7896026213243641315372) (lf 101716168319113) (lf 101716168319113)) (node (lf 7315496973) (lf 135251071254566) (lf 7315496973) (lf 7315496973)) (lf 134706416615604)) (node (node (lf 11745222791) (lf 702645110390882328) (lf 11745222791) (lf 11745222791)) (node (lf 31339638579237) (lf 8265060179407863906358) (lf 31339638579237) (lf 31339638579237)) (lf 122610110881943) (lf 3490073)) (node (node (lf 118209782161559) (lf 6420223628153316507676) (lf 118209782161559) (lf 118209782161559)) (node (lf 3825639465) (lf 8560117987306438590472) (lf 3825639465) (lf 3825639465)) (lf 1826975) (lf 3359063))) (node (node (node (lf 10000375941) (lf 11544059948) (lf 10000375941) (lf 10000375941)) (node (lf 88255274414891845003001860) (lf 864777995511398430) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 1630403) (lf 134151425392676) (lf 1630403) (lf 1630403)) (lf 130307900154029)) (node (node (lf 42334217707533) (lf 8855148803294062952464) (lf 42334217707533) (lf 42334217707533)) (node (lf 11745452171) (lf 7084369475098456277038) (lf 11745452171) (lf 11745452171)) (node (lf 16040845455) (lf 135255500439656) (lf 16040845455) (lf 16040845455)) (lf 7986913385)) (node (node (lf 3422724115) (lf 6715389545532692463640) (lf 3422724115) (lf 3422724115)) (node (lf 103915996881045) (lf 117660629778496) (lf 103915996881045) (lf 103915996881045)) (lf 6510288983) (lf 3457321)) (node (node (lf 31337759301653) (lf 7895990175650529263644) (lf 31337759301653) (lf 31337759301653)) (node (lf 864792845495992488) (lf 134149814779916) (lf 864792845495992488) (lf 864792845495992488)) (lf 1892515) (lf 3342691))) (node (node (node (lf 11208302727) (lf 13087801408) (lf 11208302727) (lf 11208302727)) (node (lf 100617059377319) (lf 8264925063722461151272) (lf 100617059377319) (lf 100617059377319)) (node (lf 15503909063) (lf 127555697705016) (lf 15503909063) (lf 15503909063)) (lf 132507192090799)) (node (node (lf 112711552868493) (lf 94567664025616) (lf 112711552868493) (lf 112711552868493)) (node (lf 8707709974640019669132) (lf 131953073193006) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 1728595) (lf 8781713129760258621496) (lf 1728595) (lf 1728595)) (lf 210014640652350)) (node (node (lf 46732801187861) (lf 7896026202248525037592) (lf 46732801187861) (lf 46732801187861)) (node (lf 101717107957927) (lf 76974940848136) (lf 101717107957927) (lf 101717107957927)) (lf 680011) (lf 3506487)) (node (node (lf 119309428007063) (lf 864776895999770652) (lf 119309428007063) (lf 119309428007063)) (node (lf 1466539) (lf 101164599672846) (lf 1466539) (lf 1466539)) (lf 16443580645) (lf 3219847))) (node (node (node (lf 9740061028098951421958) (lf 15033720928) (lf 9740061028098951421958) (lf 9740061028098951421958)) (node (lf 57727112241189) (lf 8855401018067335692328) (lf 57727112241189) (lf 57727112241189)) (node (lf 127556637982856) (lf 91270471270436) (lf 127556637982856) (lf 127556637982856)) (lf 132507124990184)) (node (node (lf 25840603750407) (lf 8265006115321614434320) (lf 25840603750407) (lf 25840603750407)) (node (lf 1071961176664260750) (lf 112162266251316) (lf 1071961176664260750) (lf 1071961176664260750)) (lf 102762974708232082422267924) (lf 3482023)) (node (node (lf 17044108140563) (lf 8855401009271242670104) (lf 17044108140563) (lf 17044108140563)) (node (lf 9076653869361651826838) (lf 118756383326216) (lf 9076653869361651826838) (lf 9076653869361651826838)) (lf 15101305037) (lf 3227973)) (node (node (lf 103914386137229) (lf 6715371534432717832222) (lf 103914386137229) (lf 103914386137229)) (node (lf 4362592311) (lf 127553281785876) (lf 4362592311) (lf 4362592311)) (lf 15638257863) (lf 107212584943640))))) (node (node (node (node (node (lf 1106053) (lf 10939990040) (lf 1106053) (lf 1106053)) (node (lf 120958896808076) (lf 8264898036627138740254) (lf 120958896808076) (lf 120958896808076)) (node (lf 4228309023) (lf 9002983966861419020308) (lf 4228309023) (lf 4228309023)) (lf 16577781959)) (node (node (lf 92919001325703) (lf 16107724912) (lf 92919001325703) (lf 92919001325703)) (node (lf 57728185999397) (lf 8264925065921484406828) (lf 57728185999397) (lf 57728185999397)) (node (lf 12175328511995280900106) (lf 127554355527716) (lf 12175328511995280900106) (lf 12175328511995280900106)) (lf 16577880243)) (node (node (lf 87420906365063) (lf 1008885487811330064) (lf 87420906365063) (lf 87420906365063)) (node (lf 3557187603) (lf 8265105214304626065460) (lf 3557187603) (lf 3557187603)) (lf 65426915254295) (lf 3227913)) (node (node (lf 47830836371463) (lf 6346391615862070296604) (lf 47830836371463) (lf 47830836371463)) (node (lf 31339772813337) (lf 6789140484234552836104) (lf 31339772813337) (lf 31339772813337)) (lf 6510338135) (lf 3260747))) (node (node (node (lf 2483101701) (lf 107212987596830) (lf 2483101701) (lf 2483101701)) (node (lf 417827) (lf 7527082316872943042590) (lf 417827) (lf 417827)) (node (lf 175926223028284) (lf 135249997512726) (lf 175926223028284) (lf 175926223028284)) (lf 16040960235)) (node (node (lf 11476770955) (lf 7526974222785304559632) (lf 11476770955) (lf 11476770955)) (node (lf 1044928033423917192) (lf 105564659515436) (lf 1044928033423917192) (lf 1044928033423917192)) (node (lf 130306960629901) (lf 127555697705016) (lf 130306960629901) (lf 130306960629901)) (lf 974935)) (node (node (lf 1140973577) (lf 6715326495137909162008) (lf 1140973577) (lf 1140973577)) (node (lf 93091568025198314593337380) (lf 8265105215404137693238) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (lf 135804116066455) (lf 3490077)) (node (node (lf 118208171532423) (lf 756690504942682140) (lf 118208171532423) (lf 118208171532423)) (node (lf 3825541145) (lf 78074720927756) (lf 3825541145) (lf 3825541145)) (lf 123709958095064) (lf 3440987))) (node (node (node (lf 13221798021) (lf 12080930868) (lf 13221798021) (lf 13221798021)) (node (lf 99517145063557) (lf 112160789856286) (lf 99517145063557) (lf 99517145063557)) (node (lf 11953940561512599404548) (lf 1605700) (lf 11953940561512599404548) (lf 11953940561512599404548)) (lf 1080994218402152652)) (node (node (lf 86321394720907) (lf 6715371526736136437776) (lf 86321394720907) (lf 86321394720907)) (node (lf 11068316684945203691532) (lf 100067235512366) (lf 11068316684945203691532) (lf 11068316684945203691532)) (node (lf 130856783495310) (lf 9002893914660080746552) (lf 130856783495310) (lf 130856783495310)) (lf 7986683961)) (node (node (lf 14161207443) (lf 783709903683698712) (lf 14161207443) (lf 14161207443)) (node (lf 9002839869819446395028) (lf 123158993305676) (lf 9002839869819446395028) (lf 9002839869819446395028)) (lf 5973385241) (lf 3457327)) (node (node (lf 31337759285257) (lf 7527082315773431414812) (lf 31337759285257) (lf 31337759285257)) (node (lf 516157) (lf 7969822179145682452492) (lf 516157) (lf 516157)) (lf 1990819) (lf 3309935))) (node (node (node (lf 11208417415) (lf 13691805772) (lf 11208417415) (lf 11208417415)) (node (lf 100617059360903) (lf 7084369471799921393704) (lf 100617059360903) (lf 100617059360903)) (node (lf 15637995717) (lf 134153572876356) (lf 15637995717) (lf 15637995717)) (lf 1080995317913796782)) (node (node (lf 6346382602072256233604) (lf 6715425569931664982032) (lf 6346382602072256233604) (lf 6346382602072256233604)) (node (lf 11142112669538808283150) (lf 8264961099116549947444) (lf 11142112669538808283150) (lf 11142112669538808283150)) (node (lf 16309215443) (lf 9002983994349209714758) (lf 16309215443) (lf 16309215443)) (lf 1966304)) (node (node (lf 86321931657349) (lf 7896071238244798824472) (lf 86321931657349) (lf 86321931657349)) (node (lf 101717107859607) (lf 6789068426640514777096) (lf 101717107859607) (lf 101717107859607)) (lf 1827027) (lf 3522875)) (node (node (lf 828746454143238280) (lf 8265060165114212745244) (lf 828746454143238280) (lf 828746454143238280)) (node (lf 4362575901) (lf 1212436) (lf 4362575901) (lf 4362575901)) (lf 15906676901) (lf 3441023)))) (node (node (node (node (lf 1597573) (lf 756690501989851164) (lf 1597573) (lf 1597573)) (node (lf 1288081172555022350) (lf 6715389548831227346974) (lf 1288081172555022350) (lf 1288081172555022350)) (node (lf 516127) (lf 118757322850326) (lf 516127) (lf 516127)) (lf 1908841)) (node (node (lf 92918464454789) (lf 6346364587667236257808) (lf 92918464454789) (lf 92918464454789)) (node (lf 10920940896786378440740) (lf 810742496564248620) (lf 10920940896786378440740) (lf 10920940896786378440740)) (node (lf 1925323) (lf 7969822192339821985828) (lf 1925323) (lf 1925323)) (lf 7852679221)) (node (node (lf 10671497359) (lf 131951059927056) (lf 10671497359) (lf 10671497359)) (node (lf 12148170899) (lf 131953475846196) (lf 12148170899) (lf 12148170899)) (lf 103366625961301253300994070) (lf 3244303)) (node (node (lf 100615582834835) (lf 7084261378811794538524) (lf 100615582834835) (lf 100615582834835)) (node (lf 4362543159) (lf 101164197019656) (lf 4362543159) (lf 4362543159)) (lf 6376054815) (lf 3244369))) (node (node (node (lf 2483200005) (lf 10603749406) (lf 2483200005) (lf 2483200005)) (node (lf 1466531) (lf 98966650126366) (lf 1466531) (lf 1466531)) (node (lf 12953559225) (lf 9076897045045469675542) (lf 12953559225) (lf 12953559225)) (lf 1071986469458493610)) (node (node (lf 909820592747806859) (lf 6346391609265000529936) (lf 909820592747806859) (lf 909820592747806859)) (node (lf 3154485291) (lf 11543412780) (lf 3154485291) (lf 3154485291)) (node (lf 1062970472097464460) (lf 127557845188696) (lf 1062970472097464460) (lf 1062970472097464460)) (lf 7986667575)) (node (node (lf 79724123619464) (lf 86871619387416) (lf 79724123619464) (lf 79724123619464)) (node (lf 101716973740181) (lf 131953610063926) (lf 101716973740181) (lf 101716973740181)) (lf 9076770979996205891734) (lf 3440927)) (node (node (lf 7895918115861830975622) (lf 6715389547731715719196) (lf 7895918115861830975622) (lf 7895918115861830975622)) (node (lf 106115288719529) (lf 1146892) (lf 106115288719529) (lf 106115288719529)) (lf 1925349) (lf 3408225))) (node (node (node (lf 1543626759) (lf 12215148598) (lf 1543626759) (lf 1543626759)) (node (lf 8412526040113757855906) (lf 8855401012569777553438) (lf 8412526040113757855906) (lf 8412526040113757855906)) (node (lf 15369543813) (lf 1933420) (lf 15369543813) (lf 15369543813)) (lf 1080994217999302828)) (node (node (lf 112710479093899) (lf 7895963147455695224848) (lf 112710479093899) (lf 112710479093899)) (node (lf 130303739125901) (lf 918829987132964910) (lf 130303739125901) (lf 130303739125901)) (node (lf 7583932433) (lf 8707836081472738623544) (lf 7583932433) (lf 7583932433)) (lf 7047159865)) (node (node (lf 29139004465171) (lf 6715425574329711493144) (lf 29139004465171) (lf 29139004465171)) (node (lf 65424767508503) (lf 14362001492) (lf 65424767508503) (lf 65424767508503)) (lf 14564384921) (lf 3326259)) (node (node (lf 10330573028832560988180) (lf 8855247889082935050268) (lf 10330573028832560988180) (lf 10330573028832560988180)) (node (lf 417835) (lf 7969876222341210996748) (lf 417835) (lf 417835)) (lf 7852630117) (lf 3252619))) (node (node (node (lf 1122313) (lf 1597524) (lf 1122313) (lf 1122313)) (node (lf 8486322024707362447522) (lf 864783493069537320) (lf 8486322024707362447522) (lf 8486322024707362447522)) (node (lf 15637995657) (lf 135253218738246) (lf 15637995657) (lf 15637995657)) (lf 7584211049)) (node (node (lf 7527046286980775231620) (lf 8264952072126085890064) (lf 7527046286980775231620) (lf 7527046286980775231620)) (node (lf 131403384971431) (lf 864790090139303988) (lf 131403384971431) (lf 131403384971431)) (node (lf 64327403610181) (lf 9076897081329353392216) (lf 64327403610181) (lf 64327403610181)) (lf 3162371)) (node (node (lf 6641530511650192507012) (lf 918817892505059352) (lf 6641530511650192507012) (lf 6641530511650192507012)) (node (lf 135801968418967) (lf 6789077433839769534472) (lf 135801968418967) (lf 135801968418967)) (lf 1810525) (lf 3440961)) (node (node (lf 972878684850651272) (lf 1080949679992766492) (lf 972878684850651272) (lf 972878684850651272)) (node (lf 12953559221) (lf 127553281785876) (lf 12953559221) (lf 12953559221)) (lf 9003074085041038983332) (lf 878288798419763216)))) (node (node (node (node (lf 1597575) (lf 13087506460) (lf 1597575) (lf 1597575)) (node (lf 104464276177038) (lf 6715398556030482104350) (lf 104464276177038) (lf 104464276177038)) (node (lf 12819292335) (lf 135249997512726) (lf 12819292335) (lf 12819292335)) (lf 16175145191)) (node (node (lf 11342520453) (lf 684626313834856464) (lf 11342520453) (lf 11342520453)) (node (lf 128104447402149) (lf 7084369473998944649260) (lf 128104447402149) (lf 128104447402149)) (node (lf 5167996941) (lf 118758396592166) (lf 5167996941) (lf 5167996941)) (lf 134706416615604)) (node (node (lf 11745222795) (lf 6641530511643681980440) (lf 11745222795) (lf 11745222795)) (node (lf 16308920467) (lf 8265006136212335362102) (lf 16308920467) (lf 16308920467)) (lf 119311441748167) (lf 3277079)) (node (node (lf 118208171548823) (lf 8264852999531353325596) (lf 118208171548823) (lf 118208171548823)) (node (lf 35737953542169) (lf 130851011411976) (lf 35737953542169) (lf 35737953542169)) (lf 15101321375) (lf 3424597))) (node (node (node (lf 10000343173) (lf 963877533915988008) (lf 10000343173) (lf 10000343173)) (node (lf 55528894308389) (lf 8264961087021922041886) (lf 55528894308389) (lf 55528894308389)) (node (lf 614467) (lf 107763145932836) (lf 614467) (lf 614467)) (lf 59930162339885)) (node (node (lf 42333143932939) (lf 7526983229984559317008) (lf 42333143932939) (lf 42333143932939)) (node (lf 11745468587) (lf 7084360467899201519662) (lf 11745468587) (lf 11745468587)) (node (lf 16040681615) (lf 129757942218856) (lf 16040681615) (lf 16040681615)) (lf 135805928259766)) (node (node (lf 9731948680) (lf 92369177608216) (lf 9731948680) (lf 9731948680)) (node (lf 101716973625493) (lf 1080969471202066496) (lf 101716973625493) (lf 101716973625493)) (lf 53332287348821) (lf 3309861)) (node (node (lf 7896026205551422750854) (lf 6715398554930970476572) (lf 7896026205551422750854) (lf 7896026205551422750854)) (node (lf 106115288703129) (lf 118756651761676) (lf 106115288703129) (lf 106115288703129)) (lf 1925351) (lf 3539297))) (node (node (node (lf 4765048839) (lf 963877535526600768) (lf 4765048839) (lf 4765048839)) (node (lf 1368103) (lf 7527046293573482151976) (lf 1368103) (lf 1368103)) (node (lf 1761479) (lf 107764488110136) (lf 1761479) (lf 1761479)) (lf 7449927727)) (node (node (lf 112709673787525) (lf 6715389541134645952528) (lf 112709673787525) (lf 112709673787525)) (node (lf 1062952877763674276) (lf 11677630510) (lf 1062952877763674276) (lf 1062952877763674276)) (node (lf 184725470281744) (lf 8781695115361749106744) (lf 184725470281744) (lf 184725470281744)) (lf 1693418338057388088)) (node (node (lf 46731190542357) (lf 98966247473176) (lf 46731190542357) (lf 46731190542357)) (node (lf 93696104730989123407855638) (lf 123159664394326) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (lf 761939) (lf 3408183)) (node (node (lf 101715094462613) (lf 819740899725983772) (lf 101715094462613) (lf 101715094462613)) (node (lf 1548459) (lf 9003056020057410568204) (lf 1548459) (lf 1548459)) (lf 7852564517) (lf 3449251))) (node (node (node (lf 22541666230281) (lf 14362001475) (lf 22541666230281) (lf 22541666230281)) (node (lf 1384489) (lf 963862685006069800) (lf 1384489) (lf 1384489)) (node (lf 15638143113) (lf 129757942218856) (lf 15638143113) (lf 15638143113)) (lf 16175194349)) (node (node (lf 17043571204103) (lf 8264961079325340647440) (lf 17043571204103) (lf 17043571204103)) (node (lf 855780147877691534) (lf 105565196386356) (lf 855780147877691534) (lf 855780147877691534)) (lf 102762974726248130400632900) (lf 3293443)) (node (node (lf 810733704834072708) (lf 1080947480969510936) (lf 810733704834072708) (lf 810733704834072708)) (node (lf 9076653869361651925158) (lf 91268592222216) (lf 9076653869361651925158) (lf 9076653869361651925158)) (lf 6241820749) (lf 3547567)) (node (node (lf 1279072875734867988) (lf 123155772080156) (lf 1279072875734867988) (lf 1279072875734867988)) (node (lf 12685058205) (lf 107762072190996) (lf 12685058205) (lf 12685058205)) (lf 6912794663) (lf 756694357796782104)))) (node (node (node (node (lf 1335443) (lf 819744752982736926) (lf 1335443) (lf 1335443)) (node (lf 999903581552427150) (lf 7895990176750040891422) (lf 999903581552427150) (lf 999903581552427150)) (node (lf 1581121) (lf 108861718052886) (lf 1581121) (lf 1581121)) (lf 15638241449)) (node (node (lf 11342651529) (lf 6346382602065745772560) (lf 11342651529) (lf 11342651529)) (node (lf 128105521160357) (lf 8264961094718503436332) (lf 128105521160357) (lf 128105521160357)) (node (lf 130305886871693) (lf 8560118003799113007142) (lf 130305886871693) (lf 130305886871693)) (lf 16443539636)) (node (node (lf 11745353871) (lf 7895909108658213191704) (lf 11745353871) (lf 11745353871)) (node (lf 64324987412517) (lf 112162400469046) (lf 64324987412517) (lf 64324987412517)) (lf 135804250415303) (lf 3375389)) (node (node (lf 100615985488019) (lf 6641584557038233780252) (lf 100615985488019) (lf 100615985488019)) (node (lf 3825639449) (lf 9076626821371245559816) (lf 3825639449) (lf 3825639449)) (lf 1843297) (lf 3424599))) (node (node (node (lf 11074117765) (lf 13087637548) (lf 11074117765) (lf 11074117765)) (node (lf 88255274414894044026257412) (lf 105563719991326) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (node (lf 1663171) (lf 1359910) (lf 1663171) (lf 1663171)) (lf 132507057823949)) (node (node (lf 24740957888517) (lf 86871082516496) (lf 24740957888517) (lf 24740957888517)) (node (lf 15772016811) (lf 7527091332868290822190) (lf 15772016811) (lf 15772016811)) (node (lf 130856783528134) (lf 134156391448686) (lf 130856783528134) (lf 130856783528134)) (lf 7986913369)) (node (node (lf 10134659219) (lf 774702704428941336) (lf 10134659219) (lf 10134659219)) (node (lf 134702859460773) (lf 123158187999296) (lf 134702859460773) (lf 134702859460773)) (lf 53332287348761) (lf 3375405)) (node (node (lf 48929945346069) (lf 8264925057125391384604) (lf 48929945346069) (lf 48929945346069)) (node (lf 864792845495992472) (lf 101164465455116) (lf 864792845495992472) (lf 864792845495992472)) (lf 1990891) (lf 3211625))) (node (node (node (lf 13355786375) (lf 112163272949836) (lf 13355786375) (lf 13355786375)) (node (lf 96218610196615) (lf 95668786282536) (lf 96218610196615) (lf 96218610196615)) (node (lf 14430036103) (lf 134152767569976) (lf 14430036103) (lf 14430036103)) (lf 16175194343)) (node (node (lf 95118293049477) (lf 6715398548333900709904) (lf 95118293049477) (lf 95118293049477)) (node (lf 1062952877763625100) (lf 7084369478396991160372) (lf 1062952877763625100) (lf 1062952877763625100)) (node (lf 5839167571) (lf 9003074058645175894072) (lf 5839167571) (lf 5839167571)) (lf 210014640521278)) (node (node (lf 46732801122309) (lf 8264961083723387158552) (lf 46732801122309) (lf 46732801122309)) (node (lf 101717107957911) (lf 78074452492296) (lf 101717107957911) (lf 101717107957911)) (lf 1558297154291384394) (lf 3522871)) (node (node (lf 101715094446217) (lf 7896071240443822080028) (lf 101715094446217) (lf 101715094446217)) (node (lf 104466222563498) (lf 82473304375316) (lf 104466222563498) (lf 104466222563498)) (lf 15638241477) (lf 3416479))) (node (node (node (lf 9740061028098951421956) (lf 15033172035) (lf 9740061028098951421956) (lf 9740061028098951421956)) (node (lf 31338833174537) (lf 117659019165736) (lf 31338833174537) (lf 31338833174537)) (node (lf 1044953874094915720) (lf 6789149506826970382372) (lf 1044953874094915720) (lf 1044953874094915720)) (lf 7986896947)) (node (node (lf 9961448974183116652550) (lf 105562780467216) (lf 9961448974183116652550) (lf 9961448974183116652550)) (node (lf 1071961176664227982) (lf 963869282075836468) (lf 1071961176664227982) (lf 1071961176664227982)) (lf 102762974726248130400518164) (lf 3514795)) (node (node (lf 17044108140551) (lf 117657945423896) (lf 17044108140551) (lf 17044108140551)) (node (lf 9076653868811560468630) (lf 127552476479496) (lf 9076653868811560468630) (lf 9076653868811560468630)) (lf 15101304989) (lf 3342661)) (node (node (lf 121506572181645) (lf 7084306415907579953182) (lf 121506572181645) (lf 121506572181645)) (node (lf 4362592303) (lf 129752305074196) (lf 4362592303) (lf 4362592303)) (lf 15638257831) (lf 963853888912908312))))))
set_option maxRecDepth 524288 in
private def p27769 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x8a72ac10100450b7e14c8d5c85b30b641eb82de9ca715942624e178cc619f2018c0311c2d394600c80e69c9f1584694c56509811d9620b8d288e4f1c9c1e887b50ec91ce63b487389c9b12342574e4b86ba0f7a223c02d017a111a724c489095d391e2cc869e9c8b180435a4e438c4e33ca6bcc22b06e635e2720c56b0a6538fe2ce8e3d891212fa325c5810c95388e1158e229c771ebc3cac7df0f29385e21985cb1c2d108669a84209c73050c2b6427580ce08ac1b982749c6f178c6b14e358bea11526aec22b1ab938ce08b80228f3f157c3cf87d70f4d35761b38d5c9c47182471147c38c4e191a385c70b0f861852263c4b90ad9130e2618569098d1d863f1876107a138c61fa83489c5f03940b84e2d8d021ad22d4c5a908a938ae1158d5c9c5300dc0504e278bf6188a712c56b0ad214a238ac41106ea0f542184449806213c409d844903161de43ed871486bf15ac2944335866a0cbc1ef42738912131203fc35f07bd01f61158272800301f4000807e9c470da41394d8583ae3612710c5310c8d387e08881369c3b1c843964dbf897604da3bdcdbf0ef5386e0fe81769b2317fc6c84d458c02351428ec5bf0ccd146628e85190ad9386632485318b7e1a52297c52f0ace14c270bc4f108911c2622b855286fb1eac384437b86f60f641be4e15806a04b435d470f8f9e1c3a709c00b000e06b238bc007035d0d2e3e28716868f0d2c1ea83469c2316242078e0f8dbe383668882109c17166422b85289abb01ac6ae4e0995ee06d61f183e5152906c60da80130361381e7038e0918760a1462e4e0985120a2c61a4e0796fe2dec1438b749c0b08a401f824c9c0710042c58da09c030e9c1d189508d3f122426046998d322fb462d81bd181d1a6634c8be9038a2f7a34cc1cb037e302a0b7c13f02dd193e34f85b10d31192e00c80cf1a4516be32785af0c951d0e3e687429bff1a4c59c4dfd898e12fc05681209bf70abc1754df98bda09526fbc0a501cd37d61e98df38b2e08726f8c11500452f3620b8374979304fc0d746c9979a2f1c3648bc89a3316b45ebc5af0ccd2f5668c82ea97a303c46f049e7817a279a3e1c7690f852f365e68bd50d962f425e6c6cf0d9a2f5a364c6c9179937be09f81749bdb029409046bb814a03aa35cc6b90b721aea698cd310ad909d630482749bd715f46d54de9882635aa6f2c5611bc9379e2ca85a71bcb159425f4de3887615f42284de18b3a086a6efc57f1b551d9e3f683d10eee1d9a6eec3570fce1d663eb87589bb710ec2f484509bb30b5c16f82b901d1359e20d8d669baf104c3334dd58b2e169a6cac0a501d1364e6c98d949ba708b415c80229ba3104c2184dcf821604da6e6c0150b9133be2fb8455886a1152670cce10d961b246694ce199c21b3c6774dcb887600ec2284dc9861a0f7a6e3c6c10d7e33326e2c5950981370e02c8da69b8323c434989089b7f1f7438247e18f021e2a3c9c7e10fc61e4a6dec2b705ed1e5e3eb87969b771724342856c9b7317e43114db7871e25823eac3ff08451bee37d87d49b6b10cc22347818fb61e026d9cc33189a09f461f423b844208ea6d8cda90d2936be21985cb088d36b615b83de9b5716542d34da98d0615b26d3c2b701560482078c13f02e103b6076800901e1347e20c8d1e9b4336842d04da5880e06041084da38d4e1b6a6d0c4271b3f1ecc3da87729b3b163c0c1820f1b3714440bccd590e5d05ce0b9800b02f136663708d979a1e1eb238dc7d70e3536566578ca70d8e32f26c9cd93194a1b1465a4d938d9e1b0c6564d9184560d9c14d82729b1f02ac17681209b1b0c541ef4d8b861a0dda6c4c04502e9361e00c81ae9b0b04fc0d94d838bca128422847358fba1cd26c0c14107bd35fe2be8d7d891212aa6b6c24300451cae6b6872a9af7194417e4d798c1209ca6bbc22b04e935d60a281ac9ae704fc0d64d718afe33f26b7c11f05f935b63f187ac9ad70adc17e4d698776350a6b3c59d023e08726b2c22b0c1609d26b1c6810d2935865ad864315651d562be84aa8e031c043aa4d5f8fba1dea6aec60b04e51e763f1879c9ab71c843d747418fbe1d023d0c7b50f41356637d879e9aaf16046aac3f3040d354e1f88d3899ff160467f4d518ea61f5c39147bf8ef61f743df4d4f8c4e19226a6c2b705f1352e2d686b69a93352436486cb18b5352662e86cd18e1351e62f8c730d9e31e26a2c6010d6d1f2e03b8b788dfb1bf43e54d4387e210c26a0c3bb086134fe1db8d0686030dfc1ee83009a7b03841034d3b845a08bc1ef4d39856e0b6a69bc6bf0d7a31c269ac76d0e431f7c3904d3384820fd416a4d31828e086a3a8c7df0ea134be21f84410ad934b629c84df09f534ae26f85109a530c34693c2b707ea0f7a692c3f702d20812691c20704060fdc0ba4d21860a0d5a68fc195043534763f687b988461dd638087748de31bc43dc85aa9a3334643704d1b833207b268cc7e90e8f1f343a347458fc61d1268bc13f004534563b58d138fc61caa688c7eb0e671ed43994d0f8fc61f82686c4311a170f541bb4d09876a341e1f784309a0b0fd416b4d03884e34063f087e30ed533fe0728cfd87f2081a37fc3e7084e02e43b981f908571bfc393442988560f1c2144cfb8aea0f9c0fb4cf98b1610041084cf7891612a267ac38d07fa10a2679c48f097d) (q (ReplayFast.packedGroup 6 0x1a9c7b44f9d8afe3492211c4231f37340436f4f9981b6080a137c60904dd3e5e274814a9f2303e43298f909f2b104c6a04f9388c61a7a7c8c2eb0e8e1fa47c44f8f80c609b27c6ce2b09853e2e3298f89881e164437047018e021b627c3c3e904660e741954f85892202ba7c1c16904013e062f382509eff104c69f451d8b7214727bec6a9060a1d9c36f4f7b8daa3c0c36f4f799a2208526bdc0f31af5093e2f3824e8e931ccc3a44f7784b20b9a7bac6530db93dce06d8d569ee3150c27d4f6f891212a27b6c3cd06513dae331811109893da626f85390a211c0638087d89ecf05ec2884f4589223d127b2c26717993d8e320863b0b913d8604681389ebf100c798c58d1e613d7620186de9d0310447404f5b8fa21b5a7acc11105ed3d5e77885109eab0ebc2184f5384820c3c1a04f518b123bea796c3f901b208040b08167010202646e98f2c9e9f137c3c9c5390d4e13ec3c986de9e9b15f42d34f4781aa3d1a7a5c24106813d2632986e09e8f03240114f45820a02ba7a1c30d06893d0624a84f69e7f164477d4f3d81ba04e279dc57f1ae2081401e80cd02c2008a79cc25706a93cde3ac872e9e6b18141374f2f8afe08123cdc3f91e5d0426133810905ed1ca6394879a9e671dd43ec4f318d4e1b7a797c57f1dd93cb606c820105b60b540b38f289e570b54794c5e704a53c9e1dd808703d93c9612083429e471a4c36a4f2188c2172278fc25906a93c7618286a904b20d543ac87e71df53c6e2b18daa9e3315346d54f1788c6066c2974ee58b623b9278ac64301ba0b6a789c5971a3d3bd620d8ef49e23103c36f8d1104253c3e1dd8e2a9e1b05540fb4f0b86923c261ee82d69e0f10c41ed82d69e0b1b54781c6fb0fcd3c0620982fc9dff15fc6d14efd8d5e1b7a77dc4090d521b7a77cc3e90aee030c77bc15d03f53bd60868df29de7043417e4ef18f421faa777c6fb0db13bb606c82069dd71c8438c4ee985aa3b9e15d86469dcb16fc3234ee38822341e1d48d069dc3010c1264edf82f61a841bc4edd84ba0bda76dc5e1049d3b662bf8d549daf15fc1034bc983aa2f2276ac5e11da700e41284ed1807a05d268bc0611a2d3a360318e8c9d9f0fe40bb4ecd807e04e2744c0631d11386e01e8e1b02ee34ec3e24ecb807e0942764c76b084d3b1e2cd821c9c3700f470d4ec58bda011c7524ec380ce0d9c03e4ec18bda011c2284ebf882234fa2fac76d084917362fa80270b9a146a75ec2c107bd18b631682c08e1704fc19b81748a371c2c03d45178a36145c2b64ea785960f7a14bc2971d4d131e25a84c68e0f1e3c3834ebb8bb236d275cc48b0c5d3ade18683789d6b182c1384eb387ee08022afc7970abd3ac62b0852c9d5f0fd469c4ead81ba12b2755c19102953aa62f082509d4f17fc2f08ea580fa09c4129876504a13a8e2f682529d430fc42188e9f87b60b6a74ec5ed04a13a6e02d81db01413a6601c824c9d2f16641394e958b3214a2749c1691d0b0fdc2c0820489630d9c6b28e851c5512b6256856509613a46321867c9d1f35f42448561097d3a3617a8e8b8c0a35da72ac13f1caa2f22744c2f50f653a1e011819f02413a1612e811f03613a0e275868702953a061d884309cff0b3c31580a69cfb00b424d85a89cf716843a787ae8b53135c3c6878b1abe1e042d44e79861a0d0273bc60904e139d615f85c89ce7114c2614e718b6e191a737c62d014f029c1604e6d8de6126c73447a7882a1e9a735c5f90bb619d431149058a7a150c4824e698efa135a733c5db0c4539961eb82069cc717942284e598d0a39123e7c57d09511bce01687ce81ff1bcc07f4dc78cc6130a6d1c3f30409352620a82169a8f106410b4d3d815203a2694c30f0295321e189814a8f771eec641470f8b02080a379c70f0de531f62b485a68efb1e3c3be47e38b2e08623efc48d015d0c0620b83008fbb167410c45a98b5236d23edc49109891f5e2e586148f9f126c6d747cd827e1ea22b3c5670ad613023e2c0c700451ef62bf82028f77321c1408c7c8f6b36ac2ca8e528f67181413847ab8b2a1a7a3d4c1af036610643d3c59d04391e966d585951a5111260df84488f47019c72c44478866111a3cccd491a8d1dde35e8dc6888b16346d1423f8b0234f2110c221047d08f6110823c84b710cc22242238446096a3afc7770ebd1ca63bb87288ec71ed43b147918f6a1eca3b4c7b50f311c763da871c8e971da43a546f98ed21be23a6c7ab0e991bde3d586f68e7b1f3439e47538fae1d4a3a7c7df0e9d0f463ef83d08f0f1f8c3c346f58f8a1bd23c7c7cf0f1d1c363ee870c8ddf1f6c37745ab8f7a16aa3c4c7bb0b55157e3d3855e8f0f1e8c2af47638f52157a3a7c7a50abd13963c884e4890f1e1c243474d8f12121a1e8c76307a10c2e3a6830a8e971d3c18546f58e960c2a002c6f500091bce37980048ddf1bbc00246f78dee001237cc6f9000938662f18e189cc316fc3244e5f8afe37526fcc2291bf133be02b8cee9a87104c6a14d838876360a6c7c0631b1d0b0611682c084e308ac138426f845609ba12ac22904a9094e1148252849f08a4127425184520942136c22b04d9114621d8450863308bc18c44ed888213b2126c229049935e60338d789b23019c6c84d6580d6359272ec3dd07b60dda72dc0230b7609c272cc22b036204341364e57831a) (ReplayFast.packedGroup 6 0x3cd486950dd8b22369286dc0671c81436607285811c91435e2b3852aa1ab09bc6b2826d00ce14ba869cd651f1e130a85bd0b71659284e5098351150d35be3318d6ea1a31a847fb50cf9be2087285ac65121693dd63548f74a19b1c7c81250cb84820b62864c18d1be1431e120864305b10afe15f862ea18b41b429550c388ae11ea860d091200d3d9e3508f66a17f091c1a050bd82d60d0285dc64305ad42e61f39006a16f2a0412c8adaa16b03cc13950b394ba03e450350b183ba086a857c45709853cfe79f8a9ea15b38ac2974edf9fee3b7c10850a98b3a198c85450ab874610a2854c11f04e5429e11790769af73e246bd88ca843f065c10f50538ade349279fcf3f14250d462c8905285d30d4417447b9869e1ee272bc1931cad37c608d8df0a14b102c10950a3807e1aea719c11d1c6542861878d268233153c0f641138232044a7d9c16d1f652f765ee8f8f19291d0e12c8c408e4b1d0c392509f9a761722849c3a3212542761248d94a13737b400386baa1331a541a150978d2a0d1284ac16502da008a818c6212061424e1c78a6aa12334d4213508f832a087a846cd15084d40f6310903ca11734541095089834e086a843c46d098138be01e8e2ea10b0f741eb8e74a1070f741eb83428227044c011508182c6008a83fc21b1a6206ca83ec3110d1541ee1a1834520f3010c128471d8e3a1dca317c48f0c5d41de1878022a0eb0fd46938d3b06221722839d0730e3d408602e9020a0e7344c109507182ca008a837c4dd0a2141b62b584be8917122c24682c0a0d701042415069840a41841034e759a7639d41ef5067807e3aa2832c03f1bed388e0318e22a0c7018c03e5061807a03aa82fc207040a00f435d505d84b230fa82dcf3706b141665d7812517b1415e18883dea0ab10ec21e8478a0a703e4109420d8312083216ec2dd069141461ef8d3b0576172226bc43f09ad41061fa9040a09f092c16c504d80821142825c0190365412612c904796f230fc822c05d04d9410e05582c0a0830b5c81fc32d07bd40f612e809f055140ee15d8eb8a0730fe407282daa01b0fd4120900d069140de1d084289e4b0c3479242dd87ba0b7281ac65b0cbe1722819c3f7040940c604f902784820aaa807c59909893cb622b852e8cbb197433085c88ab3407c79642ff8ab20bfa7b8c5711ee1192e004864a9e9310347a450038b0e403a11ec5d70479098e04382629fb3163c7ec4f0d87d63c32792c3f51e49173614485cc89cb10e4272430b844e0c2a3a5c2270e951bd611386f48e9b10dc3a64487886e121a7ebc3ed1fad3fde2c890269dfb102477e4ebb8b2a09ca019c0331d753bb63008ff69793016c5e44ce187f23bb2668c4151be51b1667086bd0d8a1b0c668421f8b3a087a1adc5e706b53b562f490029d3b011c74e42a185423b526fcc0471bf140b62078d131a1e40b2817c4151f8140b62c8902704221a840bd852c9faf15ec7eb502b8af6109469a8fd6a05315d41f585490b42356c7e85027881e1b7a5e6c25d17993bf62c68efc9f37163420186a71f36406a812c5791f590d3e2c88d131a1e08441a786dea00f15ec803421f8836047c10f50238b12168279dc3f91e75408602c82faa03f03647c1501d8b0e15d42d0501b874a10a26a3c1a91a8d366e6cd821086a3343c36e83510ec140661ed83d305ad405e2c78183042140560878130a0271674808c10f0439365e2d08d970dbd403e29b8d2a9dbb105c76e500d87ba0f5412082d6a0170fd47848342a00b401426250098b02081a803c0bb03f140166f68065097d0d6e01f82d304a90d661ad83cd06b1400e0228450a003016c09f81d5036538862f18e20847b0c8c11e4fff81ba191a6e6c0171b993ff633a86669ff7191c0718648911322244498157114122260ae815911113fe62f28041094a11427fbc6270cee199a7f8c03f1fe103162ed80c49feb00f40984ff383aa02827f8c5e705a60942475c8d5018623aa75ac0f3098139f602281769197164410948c19a2a109244ec06b1d691c362c88f3f1a22369226bc43d097d000e24d8002818b19ec311402d913a232c06188c0800700b426b8e7d0f1a000c38680c49fdf17fc3114f118b223c4214dc5ff0536188a7f6c5bf0c99173602685cc9fd714d42414fe98b6e19327f3ce691b691dee6da877b00f53f962c58fae9fc717fc1384fe1813a3f7e310847c9fbb10042124fdb813a0a9a7ecc183041d3b16305806b1d893f5e06181f89fab18e431f85c89fa7115c08f8dc69fa315d478641a78342069c0114fcf857a0bf27e6c43b087e12a27e5c5891ea2365c2d04fc98832166c0d4821a9f8f16e42d6869a9f8b10640ca82169f87166c0cb82189f83166c0cb821a9f7f10640d282169f7b15d47d64fbb8aea3eb47dccd5b0b413ede30b8fb588ba11e27d9c0e104113ec62b585690a593ebe109872b8e561682264cd0f1a26103c7c482130ca203cc2644e418b3239042644e118d4205ec7084fad87da02e40fc4fab8216118c2614f798c9a19f2041c083026d157626f853b09f512562078f7884c70ecc13182a285ff157424a84f885f70bfc1ed82fa9f070fdc7c14fa98222198c17e47938b1e103c26f85770d261e4a7d3c25d06f5085607982149f4b09747d1ce5d05f13e860cd81ec9f3f178412a4f238dbe3c0c1cc8f229ed3))) (q (q (ReplayFast.packedGroup 6 0x435c87c80eaa1d7188415550dd868a010c1a150d78022001c07550bd803a003c0734247848e42f21a7c409069e1c7a82ec591081e0842465c40f1195297630b845908f908861108d6714b941261fb90489f1b115c7204a5d8dd63b8c5298b2d080e3e341db89810b2243743548a5ca09305a47658f82a04b177434a85b90c453e361108eeb87de3742659c66304e51f7e15e80cf0fbd2dde22b8b758b32435a5a5c65101e60bea56acf8d05f51d7e3af87d8953f34743704a87857a3e12535c22d04560be24cbce33132d297668886de8dfb1bf43394a599952320c1628bbe948b0d048b5825084c3098417d4a378d5e1b8a510c5b70c91284e3288f88937f06940cf80229357252c03382f6932f0bec7e7826700450d4e20485911fee0d4c108495f807a00fc1a3494ba2760bf23a4c60500f908863a4822107521baa496cb7f16ee09f45ba462d892241a2110c22107de1baa110c2210dd5111e055862c84431d241db83b5150e29144968cb30e920edc1da894b0ac22ebc18d8415223e09b410d812316f21b9c74d86690016009401c803b036630cc62384570bb20884223849b0efa134a4a5cbaf040e252c52c80b9124201dc4d5494b840e10545d7838102462de46f08e9b0076252c52e8d7d137d24b63a483b7196628dc5098a21017202f4496895f1aae2cb43868996948b02c452286eb22f61d2409183b5082a29ac5bc8a87a1d6260252cc94100ee2962535cde100b6445a52ec415153e2964877905c948b1bac51bc749076e0ed45108a6b125a01dc5229049146d279e2a38b4a937f02e44f3494b937e2a1c4a58a5d15aa01dc0ab90251dd645327d9c58107ee3eca509ca13150d45ee3a48b3b876e1baa4b4c9690a822cea8bccef10a1945de274856ca17f0fdc0b690bea19f167469790cea2eb0f94213517384ae0dd28b8c72f0e36073a838c3f70b023a4c11f864b20e145be1a2916b1b6141c683890329e431314261848f1e413b2e8b58ecb068145b607986511d2d3b7e2c8840f1a26343c76f4a13881a284a8b5c3410bd60d128b4c6a10a6544a62c7853b22513e462068f90a27b0d0c2f3907aa1d701dc5404b1d854a0aac02e8d76948b03e420690eb14d61c4403b812a92bf2c743868a44925b257c89e892ca2cf1fac3999016a2cb343c7fb47258e4a0b22174c40d0e8a0ba28b1c061035945861d3807703a5457e15782c6a2bb0a8c15585ff1aed456e02c80a0a2b337b40038df68e931d243755157893200ca175c40d0ca60baa8aac4150439454e2ce8272a2a3167468f50f58d56137c29c81890a21383e30486b68e930fbc87a8748885710ac3f54b8d84ae0b9a3a4cadb081a2e348a8841122a60abc5298e0f06a2095c3a4515399662aca8a8cadb165a2e348888a529e7f1c941634a1394261ccc3f58f3ea29f105469f4bdd84b22f7264cc28719312e3607c8a52971702b42478ebc8e931d241734b8597162e141438b8ca1d7344c1a84c41a1d62dec620828318b945364a58ad50a8e074a8a5c55b0f2a13ea8a4c6ab09be366e2c78d9aa28f3bac0e9513f8af244fa8a2cded000e36528a1c1930fb945062bc83e7227f055c0fb513d81f2444289dc66500fa0bda7b2c1991ec944e635486d49eeb10147ba513788a23b0402082d4a2030fd412491009c1f1644207830d06ee4494350817b1c1d43262fd90c90d6d44d605d81f4a26715a406680aea247448c39751319be21f72897c6a71e212b1622c84c294432b14510870d129544b67b1862f8c5e1722895c489221d44a626f8d9a9c1b103c2c88e0d1f112c9e3538b26a24f198c37350fd881e43f2892c30d06e9448e38d81d0a243167488fc21b00c2087288ec3f502da037c10047838142445c01b8200844330fc6198c47189233bc2ec87830e6a088288dcc3f17b20b94628511996f204a45d75117806a028288ac6ab1959444e02d81aca167369c6f682da94d729ac8598a0722231aa4788510f88ae166425f510d87ba0b52885c695069143162cc90c4a2131f9477e510780b202840048120a20b384c02d80a0a20713b42b650ff8b1e103c77e81891c1943ee87d828504fe30c287dcb7704f22dd2875d0eb050209fc5bf50eb98860a2c5bb50e9881a3cc2864c5b10c450cc619883dea0b7167410d90c90439411e20590e89a4f016c0d94cb3a1d62cfc65983b7076a0ea44c08a8100ee349c20990469a4f43ec8758b3f19660edc1d48b2d13020e046938a530302101c87e90dd0d52095c82d4d27a1f60adc8758b3f19660edc1da8a81130201dc1fa812321fe2de4693805d01420cb4880c03505a943fe87d82b7023e0bda87dd0eb167e32cc1db83b507522a044c08077208f42dc82350f78d421b8a6c7cd8f07bd32ce65990eb1dc62cfa659ccb321ee294c8758b3f1a8643ea87ec2b705ee3534079865121ce232a805c24b201543ee5968a8115b642dc07c8bdd87222f7287cc00b036543de8758b3f07ea43d620a8430a1e70bf417b860521e3017403e50ef84da3e3c0338216996743ac59f8ee31966294c8758b3f165a1b9c3548f1101e603e456d90ed8826198c6b54cb3a1d62cfc20a8d088cd732cc657866b19613a2e02e8e8aa1d7107c37550e98ca60d44873cd111f1143962c68f489adf0adc20d8d6ea1c7037c16a50e187863112695c53b1a55437e0bd821aa1a7) (ReplayFast.packedGroup 6 0x1bac209899d2276003c00685c9023e03cc23d85351dc634fc70985530b32443c27384890a6603b435091190b12365c7888409116949ae2d087ad0f5e344c39088cb24b1498e006800f0242167425f8cf30b920c4437583ef082a2e2a4cecde502da40ca13fc27f133a493e7e588c6933b16242d087ad1a1e26747dd8a5a933b267487489a8992f16246cb4835906a206487f883280cb498c25c84b524ce0fbc1db80650cf63a0469f84150826401488c8e2b18822342032c3ef076e48ec22b8065087a19f423583b707de07bc740924f243932166428c9704f62e42934c5750ae222a27f6c5b11fd9499e2cf86ea9fcf12642e88fe6a4cb160425452638b3e1c24930c45724bf24cc625525d881e3f9292dc2750a51496692c88ae993f08a464f525991363f5c45b49878176261a92bd14d01dd035e06b8022a4ab15d44d64281989a30fc1408c44a4a716d42e1864c9d570c3c7554fe98b5a3fa2395c58b0e56083a928c5750ae627a2090c009000e0482828c3f520a143ee87d8c44a43b07bc0f68163036d44ee2ba857113e1420604e8136a09b14f44fa4f0b807a420264fc22b0545324631082ab05523b0452e8d7699033b541a14c7f87ea3c2a1afc35f097d2e9e01b8348973b04e4826847a9403313c623849914012d7e1f383e513692d765ae8b5e926715244994b5d824a049c5ae4b5f974e04a45af4b89a2762f625c3c58b0e5608425c2c0bd01722642499c53d24390cce199903e851724cc1c7893484ff09fc1458b8704fa0a245c2428b84fe0a2c1408b84970f2e1c1418c7e84ff09fc5c48279050a2e125c4cc9f04f62e7213fcc91190209fc5c4524f82d6058c6f8524d8bd21a5216ec3f50082011416e524b87ba0f5c1a452498b9229ac6e6524780c2018c892524584f230ca921c573148d49062b98b32a0ef34ec83b83de920b115c482523f8a86242291ec5b90b5a1a5291dc229247308bc84c52378c86436291ac5490a8624a25eec5431499280650d8a3117ba2802804c0db201142662e385b5213148ce5e082c5190948c62a188b8a45f0fdc2df904320ad48862a49220a45b2304109522b88163f9278fc4051e3d48a62b985711685489e2a18a40a44b036409c52238ac6052a885c251221548862a18964a43f162c2008fae97f72fd45c881c717f548762a18972a43730845c881bb17f52fd66528b8f03922fd290cc3e511b9425e8b59096a09700448254d7b9a1e344c15b84171af5485e0878fc29a6b3f5c69a91749a3b100c68e8f308d3717142d9869aa42b026409b52138832404a908c40b202d1bf637e87e89e530b6c0218f28849f3a741278e0509592f5e6dc85f917ad476e34991daa41f1504906c18322e2405a808c59d082a4042905c25d1eb1482638f8f0ca3b30c148f251d39c0a3b8410051238306448a8dcd1d3161937368ec8dcd0b91458e9009162a1c746e458642438486438a903c0df240b059c100520380720282900c019002604826ddcd2f1b7537366e6801d024147fe25d847886af101c1ab51fd823a0bea77bc3eb0af23bda8f9c58102ce47ca223c18f088d47ee68e8efca3f33c0c36b4f758e8e1fa47ba51f78312377278ec385081a3c72844c59b211147d61f58f38946f10546f049ed881228da1a8c40d06a10b260aa89ec856308cc61940b3856202cc16451f381c2080a8f8c48f0ad901b6231806ca3df010435d51ed89ce15b28a1cdf12286008a8f5c6071b7547a63588532a3cf05642ae51e5855e0fa41e850398c8640e28f1c0f3098547861f48f38a2cf103c8b38f309a9f353c3138666a3bf2d1c559863516b5477612282a4a3b70fac8be9182a3b3006c00a8120a3af1aac29c86d4a2e70f3c181917305cd47563278c528ea70fac0aa87531e19474e3498b5286331a242748318a3470e0c8c04b17962e468c5794b1787320e2458b51d184ba105c87e51cf860a0c9a729c5611ca5473612e91cb882e353254fc403153d4726275868aa38f0c5c1ef51c58032002c07451c3803203a28e0cd131a1e35ea36dc6510db546fe1f18d0c9eab10447aa4a378b1a28da8dec457090143061f390c0a3771c848c149ed82b227b28dcc383165946de114822b054945f60ae917ca36b00d407446678b5a199a6a0c4151a8146ce0c28ddca3630c4c1bc51afa3161daa686c4031a1946b63b591ab9a1e3cc279cc6a908120e2418285911fee3c447be87e701e60ab43ac8f3905ed46a60798f10a34f1f9479851a58d021ada347c68f0d2216aa194c15d0d260ca28d1c38f15cd3f1e3408fc70d6d46860aa919f82e62f9a8cec25d06013e8e20b825d075e467439987eb1fee3e2435086511f4546761d7840f0b22232c10880f302f6466e76e83dd1799461e20b91869a1b0e64212444786262f32178c2f1088d0c7612e84151a190b1e1e7831d058d46660ca87149bbb10243578ddd1df9465e0a7815b0df1465616a91898bce4622222c6510889464e15b8d3923230b5c8c7c03f231b1784129518b9a26232a8c4c03904a5461e6898d0f1dbe0f746bd51858bfe418a8c1c3eb0af205740fb518187fa10926bdc40f1af545fe39081f69e6f011c75147538e461d4c19243578312163c1ab8f3704211a5e2ee8696a2fb3544194517b8016004c050514d807e00f41a04b278d522c9a89dc12716f143e68b2876aa1df)) (q (ReplayFast.packedGroup 6 0x1947719251076e14d45c48531204e3cd486c50838802405a298d27524ee14c42c58fb89ddf3bbc48280650b3e1c242614eef8b3e2cec2cf90830dd514c69388eef1fae14c2841d083214a0aa403283ef08620cec26150a58b3e429437550d99882493a852d083120a14d40328ee31dd6130c729889d1a4a310492a8b89249d427607c90a4a1072414032846b20c5107620e83de920b019484180651712241462550838902418e33c84c29f9b16642954f799daa420a784c011000e039a4b3c5e51d82114416e89668c5f08bc3174e2f91920e94446462f87ba0c443174d799af214a26fbc5c9057644b26ecc4910981280e1ec83d3068527ee79a8fbf04e10cbe2ce80650b3e0cba19ccd9f08510cbe10e84150dd507fe00c800b01d5019619783f500ca12f432d865f097612dc33186790cee03cc93381ff22760ce477184311d420f6420a80b1014a3c2490090b300c227ec0f381ed029a14d42c4924893f70fd4717916f094611f228cc14302e10ce60ff84bd097612dc07983b7085a0ea428c9163067244ec1fa8bd10b3e12044ce85350aa6139c7bc433982420fd46ec824b067114661d483b70b3e086c28c8115090211f42a9843b089a06846fb45198436046c2cf858320fe146424041ff87ea12ec86c81ff08620f6c93e82d683ff436491484bd097612dc21683a9076a49bc88e8e8d05b23f344fd8c7f029a07fc2b684dd090211f429a84431405415e7c486e11162101445a4a039b6616242d087ad14061eba7e6cddb08f92f46114912493f744741fa926f05ae0b6463f822d02ca07fc86745e987ea0b5c84e82da865f0cbc03284bd096e198c33c867701e6499c1f78ee308623a341ec8415055231040908a45029a2f442f4913b22b227ec88c90628bd349942c08e9d068617a46d84bd1a13644644684a0389921e5427c8a02933b11f421d844b0b910cbe197806505e2196c32f84bb096e198c33c867724ce0fbc21683a9076a3a345e890571b9a3f348ac9119095a3a744ce4fcd889649925e8d09b24fd0cbe08d811500ca0bc425d84b70cf219dc93383ef076e10b41d483b520ae3a341978fcd08fa10ec226844b17a2429c8854fcd8b0249947e68e9d24da36cc41c432f865e03b493fd119133a49f6760847c865f0f7c197847d23de08024fecfcb13f949ee45f890b21fe23e293cc59909ad3c2607482491e124532507cfcb141d49de7e588b4a4eb15d42b988a6a4e72de46268283187d49c67e588d6a4df0fd419683371d4e0802936d095040949ae22085c50b761adc299526387ce07e2892c22d05ad41f6390876d20f7100c21248c3918643a4467495f8ae221ba3ebc95f0d751efe3eb87bf1b5d3aae2748eaaa0db0f94201842693f716242d087ad0f5e344c390906d119607dc1f689faa0db232c4c250638a862332821c19d2249369e83685329b2f1a5483d45319f9623ca16ec5e30a62193215fc5711f9501962cf80650c420b7412082be993f15c459c4967808a0d1a3b4c76912ca14fc59a47698a8a14dc4b346398ed21dca16ec0650c4219f4079859f05ba379423e84810a6a499c1da82ab1d82122425284bf221e16742a98d25227634fc88c83fb1fca22fa16ec0650c4219f42cf843d08b2499c1f783b5193e0aa416e86391faa0cec82b82ed20850cee20884131ac90b761da82ab05520fbc76084830e123b8c7ca8d64857f0aac1da86ea84ff011c16e406580ca0afc13f833b08fa19f47488e628677499c13f83f5057e01946f2859f0cf6185c30d833b24c6365c1ed842d08260b6c85980a501d20184244910f095211c40f6925e9b2f167c9318ee320c60fd42188d3f1a9a369c19cc3f52166005c079859f08a2376423d832d067214d42a9905109ce41f4350913b1b2d498e2ce8115082a086c26b84bf1a7e12246fb84510342154c23d4a498a7a150c52452498b421eb43d78d130e42232c0fa90759f96263219dc61b0c2e19ec933827f057e01946f280f30b3e43646928451245211ec29a85530b32443c26b8cf30ad612448198ee302ca37dc19d841322c63de67bc853286773b8c91483f501e610c483a9249067641f47bcc6a11b2d37de1fa811b082a374c83b4d978b12365c788840d0812285a42fc5730ae2217a410cfe51f96208213fc2bf00ca167c7bc8df708fa120474e853522761bac93185e51dc61144244910f0aa60edc69f84131f1e09fa931c67d1bef0afc7bc8df700ca3794079867b0c363924228847b0a6a4464933926b1a7e1054931526b87de14d4079859f0aa6166488784d70922498c08f811b082a429c5c552638b1244ec93550b1948a079c18781b6a0570fb48154f7987ee0afc0328de50b3e081c69286bb1b4f1224887848f8aa6497a15fc0650b3e001c15f83f50492123c23e84810082113c02282d507ba0f6c6d383490682167425f90b10ad6154c33e8e370d2a14cc2dc8ec3223226766d988d0891f0afc12483f500ca2674307867b05b20b5c01e804107ba31fc23d83410d1a14d41c0848e9ddf3f2c451448fa27616242d08eef0f610afe2cf8065057e11f4240844d089e011402392671ef216fc2478695221e0d1c1db8552857f167c032800d001e19ec30b861b24c60afc2e483110dd60fbc9368471008a011c1a483410d06358c1db8e0b24bd49b62cf80650cf6185c30d9263057e) (ReplayFast.packedGroup 6 0xa0c6184e55806e3fd26d8c5430ae2408a6d3c38f230133ee2cb841504350a161428c88992301741384c818c6a296a620c41521112e760c08407170d2cee18291b2957b46bc2144a8787e23a02522c40f1e611d9e15787671e91283e2c3853d0b4127f61f581f69257018c7f145138d4e144a482c40d192d01960329266918f0ec48cc431d875e0c72461c58f21e920d62bd913487670ecc81e444787ce369a106c407041908f61d98446805f00bc11e429b8bba0a6a410c3eb1fa118be08b8a86862f0c5c8e444c98b221322224c58d1e9d10ce2048f7c865f018472a42d380c23a1a167c43308910b062018f2280cb0b3c169832f00ca40447b98ee3076a10b409c8137244a031c069811102160b0433c8e6f09760ccc23e843b1bb611442da85b6858304e491280c701a604dc085862f022248bc1fb859f0cfa419c160861b173a1a5421e8d3b0b6d0b062a987090b320b04679861b09ae427a317cff124a60b7431785b787ee425485383488b071c2423e44a788122af2196c3e712090b3e2cf86eb05a601941f7901107520ed42168139026e042c2538583059e14d4169832f00ca19ec5e886170c360cb416b83dd19f614d47a3905109d624cc22b8e0b1f9a46946b98c7e859f14d4032813702223e3c085813924e6415424091bd0976116441a867d1e8e0b3c8e38f628b0701941698139094e037492883a90b0604da298c7af20450cb61968ea6894f14c42538679065e16dc244910f126516de29a82d300ca04e409b810501e60ea4808832f01de01048618c81125514c603282d3075204dc0888139094e19ec33c8105021603cc058842d20220fbc19788210b32135c160861b118e443a160c59909ae16dc29882c11c2641da410c8211cb61ebc92e8721141e365c83a44a785a60ed41d48065026e04447c780f3027210b480883ef094e19f425d8e6f207e36cc92a8a44894f3fc46d9925513fa3fe47f542d380ca129c91282d324cd12f6087813685a7129c03282d30cf2197c331832f0272373c80884bd0a6a46f449944bda04e09c462080dd24a204dc77180f313f90b4e03284a7244a167c3758065094e0fd4169867b097a0cbc59d843107b6230c06e83f5192133ee21d843d08f5324629a9137218624ca461c4a700ca324459d80dd24a23b8c2c1c0f3202249747e58a3a85a70194648811101e6404425383f50cfa409c748925116760b4c771843114063e3c1ec8c4106823b547f589fc897b177480544a7894e19e425e82a91922167c3758ee31d1912f625386790ca2019409c8137021e12dc25d84bd1d1231042c180db2452230c67d45838b12160c92a88c30b4136662c48d990b4129164fe88c38a6a12021afc59906bd129e25392668c5f16cc2e0864c894f01941f78c9102160414317867b118610f425a84b9027210c41ec833b229a0aa4522913d0bc63aac2538db09d57494c84a9256918718bc33d88c3090118be461832f24c218ba495c53d0a9224aa640c53d0a9244444ae462f91860cbc3178489097e166492f462f8cfa0fbc46186210c2e186c23d843b1d3a18bc6404e5b8aea276c4fa90ff1331391e7e589da92cf00640b848178aea205a461c8c30cf60cbc2cf870912cd27f62c489fd081e3eba4b3c55308fa443c24489669187167c375867d0c420cbc2cf870907de019464881050216043c197859f1bca2cec2188ee307b23b2c8a685531ae6230c2cc923b24d649b40774d9787da07e267dc5890b421eb42648a0a967704e403245838f5a343c7c48a0a885710ac67d432f865e19e42cf8c910b060ee41548e8d1d7e1baa2c1c59f1676324419784bd096e0194082810b0cee167c6cb86eb07ea2f4480f8d3f1d420f6406e85831a5e3c2c8b74d9799220194082810b0b3e1bac1f78d3f02720f648a68ecb02c648ec01185c50b66365a6d3c3ed154d324609b80649717004400380ee940308ac72d432f8b3e0cbc3754905884207e2467c1631d55231e3178b8a8a6316642fe85fb1b4d0cbe03283ef076e404409c8ee3026e0294085832f03de487491d92791e150cbe1f7806502720edc21883d9229a04dc08583db014a3b8c8088f7f065e3c5491d85311aee153c461867b094a0aa423e90b1087a3c2a461c4890cfa11c42358de5095120862c485a10aea16e47888998865f0fbc0328139076e10c41ec914d026e042c7718f7f065e05a480f8c9114890cbe29a83ef00ca04e41db843107b2453409b810b07f6029477190111efe494419780ee8b73276c35589f48a6348ec2dc85bb1e16425a197d23b229a03cc05288211e1645ac1a0845105a609047f28a0080cb167c37588c70a623bbc3318679120a0cbc032859f11861c2472385529187194429a88cf075248a45c488c2919f167c4674c8199020d02467c3f708621c24727847d20663b0476a8a02918f3bbc3318651120a14d419780650b3e2e243758ee324d2230e2c485a10f5a343c82b45318b3e1bac29881691dde198c33c8905065e01941db8d251dc6079c7278d650a4231041548b890b12231c45688cd119e230c77890f48a633bbc32f86630cf219444828535065e01942cf853121b2166434f86eb2276118c1db8ee31aee310415489fd2217162c2d087ad1a1e3e2286cc59f0dd60cbc771927b00ca2e22852c0f9245514c62cf86eb1dde198c33c8905065e)))) (q (q (q (ReplayFast.packedGroup 6 0x10f4421882b098603cc21f910f0d3a1fc40078811105220dc418c3a31579209e26b88810ae22044413482590221a9c41448238a1631a240bc3e71b4d2046421843d087e167425f480d8d4e0b02405c10d1f89003e0078855101a208c20784d7110215c40078843087a150c7f28b87192e03cc0bd86a10d4e202a406c00f0d3a422442b84d7110215c429b90230f5a343c77e91511095202e72088568d3b1a74007885d101636c4437480b8f6e1dd480d880a90070e94400c5752046367c34d47fd821a106c6b547f587c60e5c21247ef88363bca3b3c59b1fe51a7626b88808d370f9c83d45c581e6446a2e0c4110b8116ee1d48d8a895316247a444418826353200ec5431f95003e2dd85c5003a0fc40078e810d6e110420a902f1a7e213434d880c8883007400783f11d021104421843d087e12fc2cc869c888303cc421843d0985005e06c82d4801f005c3b3800f088200741f8841108620ebc050883b0952202c03b87f489533b8c34d88491705110626b85bb0b8a1adc2548881088214d470588008953135c421843f221e12a23ddc5491f9512a62dd85c50d6e154c254476789ae22044af87fd18de135c4408843087a103c8f18fe48e570fb489f45c187523ada142cca9050a2e522d9c40f202d12a64268c7488770ec476f427d8f7609e613e82791931094629e8fba83c710343b3402182220bea00ec5bb0b6610f40108017001e171421d801d104a1cac2e08f73013611ec29a854f0952392c34a86b504a204dc07981e310061fbc50088c7109a20364248cc283c70fbc89e81e29007135c44088170042003c0bb869d0762079c0bd8c948d3b213478888308b831cac41288430b8216ec2d9843d0b8a10ec34e911d0b020fcc10290f503c211f43118f95182d1a76421843b104a10f434e90bd1d1d1a7639584d71102209421f843b0b020fcc9328d250d3a08123f8c43d0876188404f847c8d3b21bc42485b30b8a1a7421e843b0a8631cc33d81e108f91cae395883e8fdf04348408415108616ec08682fd1a920bec1eb8ec308611cae421843d1bca10ec4128f6f098603cc21f8e3f221e1fbc26b88810fe2214c41888791016060c29a872b0aae1a9c6ce47f1908610f4412843f1c7e443c40147ef9016209426b8881108610f421f84d1101a41d48878e3f0fe2459c3f7480d904a19a482a911d0162210c21e843b101a221c23d480d887e135c4408843087a14d48878e3f098603cc86c85751022459c40650d9a1b2365c92e880ca1b31c842984c17982e130a254c8250b8216cc21f843b21b2192425450d9908610f46f25055887644942564c958e5620c2443c12d0985219e2a485a090c30fcc740485f8b123eea412c843087a10fc25f859d106210f442184c301e6209429a84d71102217c92e4825887610f423d84d71102210c21f885f097e443c261859d01e6219c412886124b9219e421843f221e135c44088871895214e33d905489af135c421c82b108622043728c9510862204433885d1016100c2a5886f10f216343538f310fce1fac6ac87331a5643640bd81851062214c2cb84190435325642188810aa2219a13ecc9504fa329a8b5c4df02ae0bfc3c3513788060e941964843a26e217c4214c6f98de20c28a6c3b11a85221e29a8887100144f61ec8d3ea26f10fc21d9137227a12a27f9c10d1fe544f62b78843905619444378663108610342a18d98a26f19dc4155135893612645dd512d880245d2892c5c10b661922697c3bb222121c61ff84269057449469786e6900720ac401916710e12136354884c8f0b026c09b422384461e1241ac157106943d621e843b21e9449643386e6a23b17042d9843b217a1924256511187e610c287ac47b0b7616cc21e843b08f2027c3114be5838e2f92841d0831a2a3f7286cc80b210621e2858cd9f08491ff62a485430ff920062a4853d1001427e2bb8448a11310f42cd81971f9249aa696c5790d2634b283ed07d03ed41de8c1872909f541d621f843b0b02036c255506b89de2fb2686c4031a1941461f790509f3316047cc4d0d87c646b46864ca1872209646505057813607ba828c30d07520d1281fc30d075210441ba4feb881a36620f1c34903c60d0a7bec403192d221e21e843b1ef9219e4338feb20a9219e81f8dab0afa221c3fa84cf10cd40fe82a85bb0b6610f421d8623013a11ea81ec6351775303e2798c0ea04f164c2954ec7882a3b1a805c3db086136f62098dbc9feb1584102484990de1a4c4244ff3883608727f5c67909af165426b4fe38b2a15b27f0c15717d93f4618683f51e953ebe1d690429efb026c23d4e4b887a10ec7f04d2f8b4a168c6974c6f887a10fc2ce810f0981319624e8c6490c314f42a488611002133404d87f0904b1fbc2668824982f38fc6e64c0d806a41aa1b1c3631c9518ae313862b05f9269e0ac8155134d267e531899f02ae24c25f5c1db1a4d13ce2798c0d0a0e31ba279c5050a06305a277c4f317d613bc5f944f389e613c46334f4f989a0a1c62246678c4e199c3234f238b3e1b9a78ac0dd1d8138d602d8ff280a7014c71a4739a2f605d2111c73904453bbe30486b48e17010c3854ecb86b604e224acff70b2212520ecc13f03b206ca755c43d23d52b0e3538ac2909b1a9c4264e87921e18d44814e5b87e60802618c5f90c0a0a9a141c92d0512) (ReplayFast.packedGroup 6 0x20a259dc15d1a590e1e1c38b3a93f73a244fd4e35806e38d2296c59b0a5916ee20885ba8e17075c385420f8b22083a443c3db110d18f631e903a94d7447c83f43cd879a45ca4cbca6b132d3f8682590ee933f16644cf4c9587ee32524fdc60513f531d64b48c74858f0f2416342478772091a799c57114f538c615b90389c3742c42d04c9b8712326a69dc67b085a46da00bc3f9002d326e1828ddc9917105c905422d8b8616d4116822905aa3ffc5e84c27860a47da025c5d900952d2e2bd832c90d73f84006486387ce10042c58427024a422a427c4131fc1211e1f29074907b0194110482d8806430240ec3eb200d204e2a58daa900f1aa421146fd87ce15ec0fb46d78dfa3e2234ac3a31a3908be1178807074a100c40987f910d517d62bc81571ced08be43585b50b8e1a5440e882d102617d41d686d7070215342c983e70af210943b6872103ee05341178f4d10791b5e1fd8fc10dad17d61c0886b07ce211c8c191db0e420f342fa482d905a204c423839908060f9c212876d0e42213a416c81d10260f9c115923b07a6410c7e086d7105a109c3b5827d22c908be11782291c61213e8c1886a907b20f48158862908b165c10d481d9026213c20185c70b7a1ad4115822f16960e041cc837b06ee05ec1e98419247620744228f311a2241725a5c4031695213e4098403109e2d2e34d876b1a1e3cc443a484f871e213a419c57d1ba9207e08787a8858b33b45dd82c5175d206e0c4907c90330f9c39347f987ce386a3fbc8cb16963e22393c58b0aea1094196876b0162344c10980f302651b5e20083fd103d1a5e2c486e0803f15146a74015884a3ccc36b400d8b8e003420885bd0d6e1c9c34b8413082a005400f8833076a0edc0d687f70d5208ac64e8c2704b2206c0c087f88fef20643fb88838d5206046134833845200341e992390d2d1c9e34b800d08220f4c11782290e4e20cc1da90988e4f10b466f4697801a1054416800d08262104006841107f61a5c427883d23b2211a34bc22b001a16443f283fb0e5a084c1fd86e10ca21712324c7271df10b3e157843284fb1aa4427400d801a10bc69d400d907a10c41f78229001a211c119839d1905006e2de85b50c45003613e864907e620e48db86210c62003400d88830c6a218c04e847501ce12b213ec22d045e0f7c21783ef0456171c11490a704fa1a5c114822b059e2e666458c9b04f62e6285ec10d05ed192669d90bd045208ac6d985c30c9142f641c842f0b8646dc324c649189d429e1158229107210bc1514fe1845a08bc1f883de987715147f04283850624b4621827b187542562e185b519fe0fe43238bd0a11b163c0c18e56a113137427c508587a217d266fccdf18893a6e0e28b7c99db313c162c2c518650b3e423869310d501561158c3f045230cc1158db304ee003400a827b16f23a6c23b80a108de11d46048c4b03be312462380550a0a2f9c2ec82ce99bf08ac1149245187d333e6768ccf0d7e337a676c6c10d8e33b2743ce8711b9420e715844081d3004400380e89a4306241c486ab080e348283ec5392291230646082109ac700440038d62a0f715ec05d832ca0ef0ffc69a50758802423484e5071830614fc5c3505b821e1f7282ac41b021a085a822c41b1ce940d65ba84c3202f05ec3288e0c9fe71a4c2244d638b2e2e5408382188bbb17746b14fd58a86353a7e2c7ad10cd3e162cc84570d3d3d8e29f85a09e970fcc2bf8ed71e1608127a3c5871a9d14b627481a10a593cee29f901c9e43100c1d28f311a021a6a785ccfb1b3e3342779c58b2139374e2ae8dd3202d3ade22b8fcc8feb100c3fa4eaf856e033408b8f849d471eb4747cd0f148939de1f3907c8e3b074c38e84249ceb165c6f9800f0435395e2008e4ba2e20842719c3e7074a386e210913e9bef15e40ae90769be3060c8944dd38f2e1cba6d3cd9105be11e2168c36720890b3616682d107bd1dee04a80890045012e014804b0ef5367e052803d001d362e10e8d6d87a6081a301c6270c0617226a7c5710b4134c62c88d168957113407084aa9a2f103c6898d0f11961b8407986511d75338e26f85870a1d32660c7819901ad003e0078d169883003c6204c95801e49b22dbc00f0b6d31d60078df698df003c8534c17801e3c2a5e9c00f212926fe00789be979f003c8a14b95801e395a500c00f2261265e0078996934f003c838499f801e3c824b4c00f2069257e007905a926b003c7194931801e37c2089c00f0225231e0078e74910f003c8424881801e3cea43cc00f1ec51976007865c834f003c0d3486f801e3f5242ec00f1c35215e0078f468ab3003c2ac432f801e0cba169c00f05a521560078dd28b93003c2e44023801e008a429ce7706f209b2426cafd152a18d4587484b8bb6191a324c5db0cf61922424c6771a9d210e3498aae907f16b435a483b828634c41e98204906f10041f38575212207e2415c397210520a60ab81f4904f003c16d82d7014a35b2412c0471d3a3abc75140d7801e032c06b47c5801e034c3e2481198162dec0dd8be88fe31fc449a839912611fc61cf83a514c11da64d3899e8e2f1da44b4469d80161c5a26bc4d7093a12645e744d797a6126c671443f82d23d2a21ec3c90849003e421843d098603cc34e912f0d3a210c21f910f001e100c26b8881104a209c29e8c968d3b)) (q (ReplayFast.packedGroup 6 0x218c41b5169891e2d5a8a4c90b09a22d628a1c5491f7544f62a98c4aa26f007c5a6513594a22b648238b58a26311b42615129a24a0e9c7d18a7ea24b1c345954a358d5228d2380c6131f0e0e7438050d19a1e43426f9c57f1dae081401e8bcd88322f340528df29a7316f469c511d88220ebc888511b8806340c7a450cf819e21f284ac3a51c3542168c187210f5e3f521a9c40f1a26343c1a98760a08b47043b550358466474c619500f8d7243621a7c57b081e2d2c1a792629dbf0f6c76f4fdb8f8a4812099c09902653e9629a8fa49f63167408782729f4f2e8c10e432d88020cb221bc3ff218110d621b843498cb160424485991f0a12ac2b68105021613a400d486d882a166c6328ec6886f21b421b4fa59f62403a7a5c0cf01c2006a755c4631f9921b62a1886c9adb01046ed45699f32036c2c091f302c215a2694c169119e3e0c3e2819b010207a221cc4391f86059c0b08ba286bf1b7c37086a10ca20d7a41cc2af0b8d10e60cb8fc11f8620e41ec83d3020e081491187c4886f10d42c48439086e21b42b88e7a89fb0f8c34984fd08493196006821a97a713a40d081651a512e965d18d6c8ad3081c1e98ba3042e362c0c9856910f92e8e083810100352e8620a885690ff106c089821690ef041c7df48658832378231cc6a70c7115a62b48c64886b10d443f485190a211942348467174921464288ba108e22e8a428c47308ea33921acc25906b120be0ac882e8c730e7c36a45238a46315227ec63909f920be34984fc902b0fe46b880cd040a037c5e948098d2631ca3f9c17b20b51e7e1a68da48abf1ae462a44f98abe13e2287c161110110d63cf8435021e143c28ac54b0a27115c3d2450f8a26100c21a905b02f621dc2c68f311de2145221ac50f086a1fcc4178e5f10291fce287882f0fe6144c21a880910662192404c0bb0af642e4390876d226e205c4048f1310a137de3498df69b4b1ae46d244358a26100c2a5853510ee10e421a8eaa9e171a9c8bc8f309d571a9c798858d22f139d622b8fcd218a2dd427384e90cf247fc42c844f0b9139a63a791a6910b37540cb885b8ac63ada289c5130fe61e7c808885a8f3f143c41745138a1e216c4178b9519f620540bd886d0af22214287882f0b2e10e421a84370afa3d34409853510ee16343cf8512910b216c3728865099e221228ac439086a1a9c28a4e65874a1a6a6ebc7ff142703cc1098f110e661a843f58a1306bf115c1af4dcd8afe169a287cdcd10da143c29c88768a1f143c6d5856308ae382c3d286a1235137366e688770a1e10d46eb4131813604c26ebc45718d11ffe22b90348a1f14d42a585510a1e1ffc6e6c58f087210d43538dcd0a19143e2a588770a6a163c2878dcd9ab21f9c5224dbb9a621daa287c439086a060c28744ff80ee0e6c0e944fd89fa155c27f4245848a18741554d9f844224326b1c403055e0f948424d39856e0f5418982d71a7200fc00d4d3b88a61eaa677c4171f49337e1c7839307122542632c7c51cca02ba5d9cc65176532e60b087c4993300f48e18170979b165c498821a8db710445e68fa704ba0f7435086db05f120ee2ce84890b02172441d856c9853190c6a945038a0e140c61442a1868e0a840f74c95821a0bea111c5951c79015e02b822319dd31d66148c2d0a0630aa620c12d222d00360068d9e982f00346b1477b801a1dea5eac00d1931180e006860297a700348224bd1801a39d25e7c00d1e152e560068f4a904f003441347c5801a1f1206bc00d01ad003e006800e9403003462049bf801a32522dbc00d0b6d269e0068c74933b00344ce499f801a36ea4b4c00d182d257e0068bd2926b00347554931801a26fa440c00d179d21f60068b9490f300345004875801a269a437c00d133d2166006896890af00344af484f801a433a32ec00d1269172600689308227003408945bd801a21e2197c00d0cb9069e00681a685a70034437427d801a215a115c00d110108a6006832e80ab00341694023801a172200dc023001b003442c827d069a0154115800d04ee16f40628229003619e40918c33109e313c62884751cd2311a435c66d0ce232e242cccdf001908ae006822b045236ca427c00d045608a4420cc33187e09ec5bc48398402080c1e985b58ac2086a116c1bf03922db2006c839045a16d400692668b8f10345ea45c38c423f6a2dac22d10fa15fc4098874854b1884152422f8f5a007a006c00d212a00341f88bd11a7621aa116c8390b8616f42da822b0b8e08a4117800d07e22f44435884f082a10b4152867b045a375c6e6911b108108be375822f10b136963558c549a2b0fdc8044cf59b4a345467a42eb855e0baa5d9d135176543d606d85810b3a043c6c54c65a26a3192877c39d1c0143663548c5484fb16f42e386b704fa315243ac5bd0b8e21d435a90b18d4e3152853c17b22d142662a88daaa11707140e08b7ca0ff097c8fe4d799c5635e2752c6a71e6215048fc45eb80ba00e42f58ea4a0fb0dc41b683de8ddf04ec02786ee81ff013c05180fe9feb3fd410d4f9786263e5a821c06b052d39a624c91570cda39a281dc3b10d7135b610c82170ac235b281cc00b000e06ca7ffc8211ab63cea696c3e71b41300660081bb1735144e2c68512932f105c4cb4ce38a6e338a255c5810955206e203881a90570f8c41548298af2) (ReplayFast.packedGroup 6 0x150c2a48896a08b0c341bf503d8ae2242223fd18d1e6e11fa253c403081a129a437c0cd207912ce27483171f4215b429984b310dd40f606f81a6a03715940574243856e090a7facfcb15d51a2e273868a9f43131c299424387f2090a7c8c0cd1b613e361f191a29b63066c6d847dd819a1f727bac599081e162c2cf8cfd1eea168464b8b870f5a1a840bd902d0e1214ca7bac53508ae384278fcc971b322e1c7f286a10ca205ec0798f8c9c2316647e68e110a513906350865101e639025bac52f0d423c440798b7499fb0fe42b184e919fa081406f81749dcf0e5c2a28e1a9d7b0f6c88f88549cc30e4478f4e3183363c9a6d8c191003534c606682d49a2f117c23d4cd18d2632f67a886a907123c12594c19102c207aa4f3c54f00361dec7d0497b9bfa066c862487f85aa0b642ed8ee6887f0fe421f48498826444239cc0370e71211e00c81411d7920b649989e712f5205e34986d88c5b18b426242c78e820b1a27ec3970a8e056427e463d8c7a008a401c54910051f7606f801a86971e447ea418b83160d2c00246ff880615d437f46858d2605647b845ff8d0a051c27641d180ee0e6c0e8443ba1f2205a174c6a9165108ae182838923b505f63548a6881ef106c15b83f90f9203dc43f811310fa44cc10e40f7831a05847fa401384560ba437282e90456004c55880f712162cf421d8a51219e27d42ff817d15b117fe2c88846887708ac71880f685d308ac0098ab101ee242c5ac843b13ea0ba459e85ff14a216443ee8d17219a2d3a3eec90b087627d40098ab116b202e481e8b448bff45e415785ff1f2229422ffccd11e2603cc5958f7505d50ba60098ab1087627d41f6822b01ee242c2018d3522ea2d143b58d3105d110ee07b90cf04550ba65ac8ad9226a0abc3298f1305d22caa115c013156203dc4858b57045639843ee89f51f7a1c7c6898d0f0bfe104c8b88a51119603cc33182fd07ba3d4421d8b2a8bff2ac44fa8fbd0e3e344c56c8ef30bfe29423eec22b01ee218476445ffa2a23b22115cb5700262ac459e840322ea1dcc3c88db1169d004e42480130dca03dc00983f116b2406c7bf8d43229a3e5481d8b2b14fe1aa43098cbd2326031473585ff0881004e42480f712162cf4892904515b2004c4fa8d6f14a205f6416817d1689004e11587c90026198c08e87dd132e2b52822ce3114a216441a88d130ed641147ce91bf1615449659e884901ee242c80d8403219e27d41f390c1084e2d143b58d319ace34c452850cf8afe426280dc84901ee242c89a8e319e263b22424c90b16ae3984718884908260adc8b88a510b12470480d507f87d607e2424ce3116ae03dc4858ad9109229442c58ef31a26406e3d68fd5169d21261f8841510923a0469f8a7f16562c2c2c48f1c9c6339845ab890b167a406c6b78a51099a2d14718883713e9406e80d8b3ca08b27d41f39074a0372b641ff8b5720362d1467f89f50aea0f9c2c48dbb9b76368280dcb57099a242a404c543101139868a48b569b77150c5a74d418b62398267ac05b036d0a4635c829118a92b0e2a88f4c90930fc46a046898d1213b23eed07f04551f261fc92068e773d2c6ab4711819a158c440887d02951bbe37b87888ce71054888430b8b3a47cc2c0883b0fba433c6c54301a3724752148c6a9158508d62b0905e8303059c06f8e5a82fb100c6dd842722ea0f9c5588e3113e903de0c08b3d22d225fc0be80f7046a2944200859119ea2cac68b876b22ea10a455883a123a229fa11acd6702f906068b486e5121645a407b897f02fa2d646b38a510afa16442ca8d170f9208d40798ebb0d3e19442298e0d03022cac7d18a7f00ee184c33986311ede21442a38b4e846b164468b873b0e22232c39987eb1f12194489491251f4629fc03b861302560a4405882571db211044fa80b9156105f656c890b046a294407c817d238e25fa11ac17d15b203dc8b4890b07fe25fc37783a513ea1fe45a7417d967a45a40be91b7121505f68b480f712fe1b945ac8b9513ea33ec56c8ec90ca6067c5a7815719a215f42e4844d1ede35fc5e780e310922fc207bd1b3167a406c528840112fe242c5a28873218227d48f1859119ea2cac20b904515620f948ba876b0ee2344c687873d119641747c48ff701e603dc07a817b02fa19443508301233a095c53f807707420a34119823516161bdc1fb830d07be1a8c156830b0ec141164bf859119ea2cac20b82b723a229fc1d090450851478e5288ad9239303e48e3c3a51579406e485916912fe2d148d98b3d22f2165c21b89f51cbe14d41d2901b0ede1c6c76484191be6086c1fb817b1616073c0ac8b4ea07b03b42d7903ca36f1b9489a51b3968a45a448586e5099e2d624aed00f12b946be2258f6ea35b090468251a98296006a40ac57f10291bbe24485971cbe12ac41d869f08da2e2221ac4350ddd03fe21a80fe8d1f10d43475197886a465a002c43500091be621a86f88f1310d43c445ab886a16aa378c4350de11bde21a86f6a1131c843b68e649ca339440d7407f88260fc415b807f1a8530360aa815715fd110e2448f6f0ada110c84447db981a03ac35d87daa34f0fdc6f94d899b1235fa8d2c3051e3d46663278c72a28716248a15181a24221d28bccd6715b145ce2b88b4ea2e313348548b44a2df3b8c764d00f1655218e8e08ec8906f))) (q (q (ReplayFast.packedGroup 6 0x87610e83db2036362a301cd190c050a5e22381f88493104c15b8eab1f9a31844a541dda4ce09242cf8f23052e077218ac2b706290a5e1f882b70c860b5c61480e30cc61814220867d023a0a5a0eed267049220f47918413056e0fc40ee83b1033a21846c686b30b7a35dc87641dda4ce3c8c124883d0b3e198c0ee8de8907b499c79182491ade286a2e2c09f0c4234e214ecd651ffa3f32124cf23053a19e49338d4b04910a76933824907e23a0414e902f0b1240f45ba843107f62c742d087ad1a2622fc1098d99107a3f2c328833b0b8a237a5bad26704920a7481783bb163a2dd40f28c4a96eb499c12483f11d0240bc14e903d163a09b4939924e963b115c5ba483d881e499c124902f053a40f45ba8b871b32325c7f2817b1c81092614e92671e4640f42cf90c5163a44d412485890b421eb46878ee31f2e449c48280650ca21a8488291451e59092689a8b1d24ce3c8c14e83f10b3610547638fc90436447c2188f8f0342234441e867b20823af41248065222e0b6241ec83d24e545162cc87091bfa443c8578de500c23e862b58fa0963b499c79183f1226a0ed41208d091dc60f6c50182d7247a19ec58e5135853a193c6e08c52a24f36647c4840d116133a63628ce8a1674754294819d2191420e3298fea9ffb359492d4f979162237c38688909ef30fc47aa4f75921e3e2c45f4f35856e0d8a358c6b10a5d3a2e6d891d48bf3189c2fc8ffc8693178c1a44dd9882a3762707c4111b1937b622b85329a730eec154431584ce0c541ef4605a24e37a214ec29d0c0a499c8a68d388c0b499c14e8d390b3e18140eec3f11f2a350c7bf82b708260c642cc86e70cc611047158e230a660774294460587e23e546f48dbd0c0a43c45c446b384d21aca6e1c2b707e237a46de867705260b5a6bbc2b707e244d269cc29d1ace499c2cf86e71437198c50d81171bd1286e22b859908260adc1f886631bca443c6f484410ad604741ef83151aea286c3438fa0862b0c541348d38943735d470785329403099c6de499d8d2629324bdc33305a920f69018db288bb11742fd852e8c3b0f740a58854853b0a749338a010c3a3c8c41e805912f6310490182d90c8619ec6d98d76907b499c791829d1402187422b83f10b3e20f488c8827024248046f68061133a45146bb92730cf237946a581751b45267622b85990c8644ac32d86790cbe11f4240899d23ba153c27391e9078118762cc8f8f1f921872500c4570b320a749338f85112e130c2b38ec70ca241645c48a011b4638d45bb85330a6a48a435084cd1b3224142078a1a9aef133453a497b8b320fc4817897b0cee42ca6a5c599205e25ea55fcec11ef1209e20a902f1f920f04218461d913a3a240318dfc896716c46a5429da4ce0fc414e8431082a0f6c2cc84571e46188425992011e6a209c33b8dfc8967499c22b859907e210c420884151f0a41645c488970982280404f808b0c3a124410287dd0b6226fc6b992290c9e12cc8c88abe8d671acc1bd4cfd9d1a0aa2358c4e70d6d0aee1ee82bb06f21ac40114abfa4521a842668fcb120a2afa30ec4c31d16187442c4c318b32130c2b38d450a65225e22b8e4e8347068c7cb45ef854e30c46bb458382b22fca14ed2670776167c44b8f230c4210b41f885ef1b8637642c1808b053a33f22c1c4570b32188488c85831bda3fe4031867d054e12dc32d865f1d82267425191ec9b87025c88c80410b0517be93383bb112e115c2cc83b51e46193c31083f10a6a3b1c82c8b891f0a130c727808b012e0a742398a01245219dc10287dd0bde37bc25986a11eea24145114cfd9bda370c16a4a018b323e1426084912369225e9338f2319fa10b42cc926707e218845008457090211e40458097112e190c8598f849c27384c07490829bb3166410d81a10b9128061f8859b1d8e086c0d08dd91d8e44640528a010082430a6ecc097053a3af40d380a505a933f693383b5077633f47918621076a0ebc1dd84571d6e120404b8dd91bde458c7278da2a3233dd491a5163a2c63ada89acd53226a0b5a86dd19105b5420e8e181aca0d700ec6ed4f3580c601641544bfb856e0fc47958d5297eb2fec5fa81cd03962d92738c5ad1ce1318625d908296db2e440e28b6c89eb41ac63984f518c118ae20982b707e2354c8f1862b0c8d3ba677482d8925b01dc496426f8ae625c2136cd651f1e3cd4136826f21b547ae900812102e9478e16d85e705a90c6618c83dea3bb0fc421882a907b63cdc16b461d8c3a47728eac54f1d6d3ede7db85bca38f11e401d8480a36f45dc32e455b8ab63f528d9c59f0dd9468e7a88b24a33b13445aa518d8a8627c28bcc663225545c629a835ea293150c70d512582ba39da5bac5990a6a43149189125202e2dd289ac03f1b2925ee2a7897a912f3b0422886411c2e0b648a288969bb3115c2cc8e75034e04546ec50b59a26343c46590b51f112296452918311d13a7e1e98e9e9a7b00ec02281e8912f34f42604889911222a444b815511d940c61dc9030a267120423d91298bbe1142892c53512f508261fc87dd10aa059c1044cdf9b82317a56fc3f90409253e4a78ade92f7115c4bd494f99be253a0d5c1ab0346006a4a7c3a50732253a56fccdf12b20e7c56f4dff9bfe2bda533c39314cd43362a488948f73100c3d687b90f6d3ac62b18eb0a18b) (ReplayFast.packedGroup 6 0xffc8368d350ed6248c909905b1a1e397c4b090e90d52148c4bf4421a3060e542104211930225c4108896d12862534497895708020f942c884271a6a1dac4918d0f0afe0fdc87486e120663b5c4bf865102da05940638fab003508464b6892f1a1a16448df897f04221daa79fc0c31e7e3f5a1c1c383060a358a8c8c57b07fe0e6468691bf169639dc3b580c1016e344c6878f28a2d71314261849108b6257a877c57b24c5218e20083d307c20f5c4314f29a0ba232c7fb813b01fa1aa40c54eab821e04d26f4c54b218510ee354843a89e32f9c2788c4a9b87246c4b2815d12a130c624185fd08f518ae87787f08a3f2604374897113063aac4c189711b86147c808892e8a3f25c43cd89230af6260c315894d0ca63e2c70687e50fd605ec3908733119603cc09a80b120fe255c771896121fe1aa44bf8c5516ee147c618462b8f36248c20982b721fa470438f81111bd218ac09b89790cca02c404e90f11dee3ca44ab5163a30625e21a4cee907ba0d22755c5af1d56313a6e1c4cf1131155e29f858908121abc54c8557192d366e2ba885c9a57101c3558d9a95333bf40c28dc291e71f9c6ac8d2a89f323cc05c8a98892f126c24b84f8a26b1c7c89a8722a28b06143578d2a932f198c4cb51358f2e45aa856c10f1ca533be3288ceea0c741b45584f638b0e3d8a7e9c3ab1e853d061d48e788ec73d043b148b5830a060c45a4c0d981a272c0ac89ea9f8b0af43844f57883e499a78fc3e3224d370e3578f569af71abc64b49ab821a26ac82a4c95a0aa1fbc64a83d706ce374246bc56b091d223e35c90b08cc3042c856448f8b3e123a03fd055021a106c6a18dbd1ad601fc6e180670cc201f242ec40f20e11e0e35389048ad7499c299cf23099225c42998d670f0613242b585711af515ae264856b1e3d1e0e91490630b1221742a487830b4121762998fd324a214cc2648fc510ba07744478aa911ae15ae207856a9f8b494478f870d163d3c7e3dd8a3090bb494478f858910ba3f126bdd2430e1a2c6a3c1c7ad099214cc4818783148d21762c48f291af62172264c5331ace132236dc3af0db5449e2c4840317a5441604e8138a1db08cc64450ad810a04da84acf8f0f59098633082609e8f343c689905d0fee05ec85644c9a12a43b426490951b93133445f44c98992499a384c4171b9113267a3909507e614cc20987ad1a26343c0ee859f20ba3fdc8e0817b0d420af426487091d6241a23c1cd0f1a26232c07987f707e63e8c1338783171143de38484c8915f226c06188ae9147228c05e89ae9e8f42547a390ed8b1215cc2d084cd21893d1e84a81dd0f5e1c847a384cd24b143365af8bd29e8f162c7a34dc78222371a857cd8102e931862c4840318c22852853c3e7133138063f8839b1c0142568318f22802f0adc00b50639ea614ca827c0d912f5406e088866315a93e868148a2e9ea7044433190ae9e530ea47754f1f882604443318fcf1aef04d409b803501dd068620a859b0436068488f915507e61acc5d187c5104e023c09c4d5b885e0f7a392cfd701861c9200bc3f301b2005c7948e5a908f10348ec4533908e2b4491488470a6625c246cc7eb06bd14ce2a488470a6642945238fc91f962c7a299c8470a66240a453c01f1ab61caa447c8d9219a229c2c485a10f5e1c8444749019a321c7a46bd1431321234e0d485c0911f1cac4804533908e2b449338847245240442998a4690bb289c81489908a6725c42068532908f211c26688e5108e13342b9889908ae16642068549163a241478f8fcb0ca21a8445f8fa111f1211e4238d7724cd211e933888f2022166420682c30ae6413c1f988d3246a115c7e58d99147619442088ee31f5637946798da3040e211c42e48d3a02210342b5c56b1e3d223e26685731ea60774469888f081a166422b81dd0a922c744828f1f1f96194435088af11ae3e86857910f1bca06a47d04f53a4ce406c6bbd0110ae635dc2078533129935de6bb8fcb1ea6285a80dd2670ae61034808904f2036250c2998a14a03733842b2901aa09f413c2b5c5890ad5413e2c485a10f5e1c847e590411476266449788211dc628ba820c40d1e3d406e2c4856b1ffb36647edc651221d3e962a48543127d3e5e7e58aa0930f02f44c34f8f88ae13227a9cfc914453d1e10887ac9d7b19048274eab8c6a250a720c635142915ae29a92350ffe103c50944c99a1e344c2cc84c920ba3fdc2b590a69aef1524492460387ca2aa228ec00b1fb5143e0b3850e809709ec025433d8a3a180a198c33d0661352e1fa8f52887f0ee421f4d338a6e3d1a417c547105d015e2fb80568f3f14043cf45eb852a17aa620c1dd0025016602c8c4085a30a64168497b9a860adc20983f112f5230620088c08ed306e43b44d199a1e0d7a46cc1dd11b131861f28bd298530f9c4f44bd38a9242525d2c57507ce386a5bac39707c6386a2b3c58b0fca1cb43d78ff71f12417446585a10d4219440bd80f31f49084620782108a67152478f421188ae16646898d0f04260844079817b215e159c32890f70a652c762a48d988c930abc3244a1b82ae2bba4a5c38f1ea21f5668087d491bf069c10d47d587ca1f5241ec27d1a651ace2cd8bd30d66034c0638ba3034e0862359c59b17a61acc5d281a717460872324c3ed060a1922359c3f702da0802302d063238d)) (q (ReplayFast.packedGroup 6 0x24062ce889d13f638f2436c3b5068904f6436813c91a7077468848818aea320a436d14f24cd1e0e2a189dc89cb223c009413d9eae04f4272901111ae34544f044e5827a13923a5c39322711bd65c6837e89cb139493345338b92454a272c3ef09ca1bd429981f912451bd620a80130dea1d2c44c84150b1243a43f38d59099a25bc2ce90df1ed11d2e20a91808deb004c20685891e621f9c6ac859d043605ec7b4891c8d4707e429944e5882a235c8c084e48cab10541d492471f7d13962cf848722d2152446b840d091244ec7fe4487881a2f8489d8f6283f316046d1886d040d04f646b813d1eae07e4808896c83f304f420685751f62194458e413d91ae04f4009853d0aea1e0a09ecf5703ba04f47d28575120a3f2c3508aa711a62a8209ec493055e0fb428085750b1210344408d99120a3f2c2d08fbb0caa1a8c3d687af0ec21c840fc81f7016a04f437a874b090e39ec272872b113122062c48535218a24047de442b880610ac3288fb08a3b14f43c14193821e1674809905b07a606340c987c50a3a087444046efa0260f6c82d90151e8a1bba731c09b00c9395635c8c5505d31a9c1744db787ca457a2e3c6510b8d04c6087905b031a064c09841079a4a3e0c06980c7020d04c606b8130885715d42c48d99153e1a5c0e5842a827b04f43b04d518ae22b5a69ac57513a134b62b88b04913f49a41848da107ca227a68bc53d0025278e26689e29a23004c641ca0f17c346ac3d6401d9212007447c4b4b8f2240f45074abd8d5e3bf477890028ebf3bf447a46e396be44ec6d046578ae225e2184c5751a590c1e328912a82df39540b740fb8b22102c15783e91fae1c7c6898d0f0ec241741818309060e05ec1bc86a10dc6195c32a80fa8ea734843af91d6879f0fa42bd8f3f079e1d4a4f6c3f323a526ae04681df235125a60c791b080c7227413880630985245e731847c90a7002c00381b68e4b01a40d746378122021400d43758c6e3bc44f6422da43608b45f081c316c90aee15c801a84db214c1ba418b8372062a135c0810a9e345a10cc3db075a06744678faf057609ac42a406d919e01b4040827c80db03244678db104da01b413e414b813604e2083c87d0ac6158410d821907b2041c5d1896902951bbe046887c8c6f16348a24239a2ca1c7a07ec40f0d4e37c2010c663004103ee15783e90e4a3cfc4658637047203f407d86ee92270f443ab8e608d3743e434d467f8af2449210bc41910ee085c33f813490631a4c2ac48179c0a3a6409747898c260e7410647718a8e205a381c11121011bde42387e48d1f184c752467f833e035a041c1390106035a2d5c69302ba460c6a88f86841b329c76d8c8283171504416415182a2062a0bcc8c302f2083208cc09b023115663538f0521d110d635c8b2718a910861d68830846f08dc08780d5011a04ba193d1970b561a3c184832682670adc09942e581b20fe410081610f92156409782b90216006a171c1110f0908de809905b07b606340c9887d04fa3d12060c40323f502de8688f4680f30f9c210400587ce164420184271a6a1dac3b6877121de1bf46898d0f0e7a02dc060905d04263e247fb813b009e10d432b865505c60b9437b80050e060f441a9867f0f121bd411b839500f20a321eec3dd1dbd237e00781ec86530fac194480b87d63bdc349917c8e533bdc3948b3a82674154405841b021a06340c989ab04fa04ca460c081003520c6186904887931aac46185390f3a3d6a036c10b00d9058e0b1816b00350ae615c8f4486af153c5bb422786ae0f244604225844a089c3b0480596761ca477c476388ae379440947439a22083228fc57f0b2e404c82d810f24260f4c6c5820501a6031c09f81a71a4e12f221ec54b08f110de2c7853909be1d8a1e5c5771fe50d562cd88de8107042c041421184222604372851e854b439c10942578d4e25fa108c51f04220a9412b896c85f7244c1ca891684af35bc4978663056e095c4b0841723a2470449b82e78ed642aa12bc59108021aa41c78f111eba03cc3f387ed05f61d643ba8257087a0d52152c97112da260428f8211100a0a944a682e70806226449789370746430449183f91be60f0c4b090d30e850b9e4a68899126e03e441842a5854a253444c892f086e248c2bf83f91be625843cf881300250a964a685910806226407c8351157a1cc483a838107321d1c1e5895705ce090412b82a4900b2604108879b16962014491892f126e0f9c1d18c451a3a0f0c7e4897e900b25344028923126e218e1d18862969739dc201879b124624bc75580b101aa2d2c5e68db69cef1e6c4a68805124646441f3895707ea09044318381071e25841868341029a1bf469ac4032121218e2bd84031696030405b869b1cee1dac6898d0f069f43a479442119302147c1088971069e25b2316c3d7057a41a21a7c943069e100c69a8922869f100c1a78fab1e62004c2018fab22ea1dac6898d67125e164c2bf886311963e2407986510c593eae3f6877522e90d3e4b8896d12863eac77a8403124624bc7eb80c320560d3c38f8381230e25828e1c3f7206605943e282069cd3137c7344fab8afe198c0888dab098611b409b4211930208444b8894d12da3eac44c843712453eae4a1857f20da1dac6d58d0f21d2152c00945238ed641b2108c981042225b44a1894d12e2) (ReplayFast.packedGroup 6 0x45fc3d74b1d894a04d2518c59d0d3d287e01c8ba69427365c55743438a02223a14ac2950685241602e80a08c3f0fb42ba81f68c33186430f802291bf3da44eb48d9a38e456a358c6b10a55230618d8d67091d21ce4af820090d315d4491448f800a140424748639a6625e241ccbe516e1200687f8b248e632b6428e472b92c613262b98c8286a715c46414245874a316a10cc7330fd643a200ed0e5166d0016002801d22dd01b67b98012803b001410c8493099221d401f8f23048a007475f806d092613241db8ebf0b7615cc1a986fd963a3e5a1a9c58b055e1bf47eb83ed0e3e1c841a987af1faa2c9237ec573231a391a00ec573099a3b8c00e46e388ae180e31084808b8f3ee47eb42458926132475f824480db233c032808d0102026403642458ae628ec5ee8fca843309147918e6304310aee09b81350102035a10cc24510ea086415d860324a2171a301cd250ade171e481840b0b16171a15dce93227607742cc86030576159c3908b1d1f7a48fa301d13b0816162c45585c7a13a4294399853511b116ee46781691f06031c06987c51b6202040f34245843209142b580051ee621d420582a50ad644ec2cc82bb8b160aea298c58b227616843d78721173a2c94550872b13b50e3e24485991c7a4014230835785a63922122c56b10ea102c2c58599048a40f415282bb95fa1682122c56b03ba102c2c5909d01f21cc468987470f5a09146a78aaf060e37ea152c5350ad6162c5098f84848b07742b5858b218a3e9407c912b055e171a10cc005007e091410c4263811a2302122c24504c6490c7718a31244e3f2a123c00d03d909165238e9315de077445f8a1513323ef43908bdd0a610866002803f043215ac7b98aef125e1eec7718a3a843300fc497803f10ea15ac2a483ef15b21eec4828feb14761a843288411061a16ec6c78e96800b086400982a5236621d401f8245048e235c528858b02460aec1ab89f5037221cc002903114fd0d5e2c582bb156241dc4fa42bba03e2ac41ff857307ca36ea123c2191679091610c82a5168901b603682ba84330e3c4008875054a15ac8d986030dc60d5c6208573037241042a1918d048a0864434886314f5091621d8b2484330eb418683f5119e090404c8245048e08621abc56b06ae102c2c58b8d143d0d5e2b9840b06ad1b8e2b586e30ad6233c37e8573099a486491f8e028c070e3c4008875054a180c2c58875081620e429a8dd6907349446148e028c0715ac371856b02d2102c2c588cf0c0648a483a89031a523e0c29a87c51c3602040cd838103cd20061528875071e4904205856b1672150c1abcfe506ae2e1a371d01f18810e3e01f8875054a1b8c1c746fd9a4a3e0c3e2810b08c6393a371ca4724861b8c4cc9077142a0fd45ee90231f9620043d78a3b07020e8c3908a0b10721bf2371ca470ad6237c6e4438f807e28fa152c2a50dc646cc43a8c6519f2004c205858b10e62d3c4fa8e330a860e3c5d28ab10746190c06e90cb14fd33e62c5859f1d2620b48b985a10f6e1dd491b906298cb0a9459e4be1855e3dda5c6cd130ed641b458ec543155d0a9643a86e30816162c7c2912b01e619441524afda16a1eb2371d1b310ea00fc3718a508107026404146e3963a233c57e8bdd0dc52bf6620883d8a9e20f2371cafd147e16241ff86e2963b2b6451f83ff246a0c1c6cc4afd98ca12242cc858107ee081c2b6900509ce197c42c82d3235d2bbe2ba857113252bb62b88b5495b315c452648a7954e25b459c88a713c12ade2b89082943f084c67c835781e605ec1ab496f820a130241ec45701363e1423d810b020a20f2480c5991f25237e2a78d2890eb04f455d438f880215d42c585431faa487c5d28b870f5e013c1c78721016921067518a0e907b113400d430988ae430c894848084c7026c1db824f1f0a153c0b5810511bd093e2a79056827b04f401f824f1446162c75f8ac71ea21fac3c88fd515ad093e131813d007e093c1848acd15b21004641856f0aea34944e043099432287c2018c830ae22872127c13d007e288c2c58acd0802093c18489c0849f10042c588cf02d2093c7c1901f1aa2031c06987c5151236c404083e503ce0e0470d424f83ba2a241f28d511c0505462ba824e816b0fb46cb80b503ee00ac0a848398482053473c46559d464072243c1891a55098e2a18ad684330864131883c827b2aec01f813d24cd0f1e885916d1fc904f64a68a230e1a3b8c563403f807e3d5c09e83c7156e40bc148d15105210f1e8a78acc849f15c44dd413d849e404409e424f807e04f455d88d70b3e093c8b4894d0aae2b1c24389c10aea3cec64187af078e1c8489f8ad6890f195443a424f87de07740fc88e5138225348a18a88827b00fc7ab8acc8127194c41c403f807e404409e8f5715ed00fe01f8c41090e07748a8888e807f00fc09e88f0807f2bb4243896f205e004c01f92510a3900fe243896f17424544003824f0776024c88c803f22b9093e4b78487027a2e84532824f120202544204aed827a2bb42668afc95db0c2c2434a8d817602e4546496f890e04f47ab858912de1334576496f861625bc545c54315dd25be5458fbb1389121e09e896f163a31042438956963b33fc46b496f827a25bc47889570a9216244fdc9d11f762a524b7cf57027a2bdc46b891d8b3a0fcc11f883b22a9))))) (q (q (q (q (ReplayFast.packedGroup 6 0x4f4098813b09ee057c3c3857313ea27c421bc693148a1f943f58795086d13de933813b0ae604c409e84f710c216243fb85a08b5329346688a3a89ef1e1c4cc8a4d100a29420c3c6930e9a15644db415f8b1615cc2e3413b8246499c098813d02763dcc791866910c21e0c5238b452452057c5a1413b826204f43c3813b043e2d3c89d85870ebe293209dc9f113ea04f4098813b0f0e19a489d81230f8e057e26f85870d26103c52286a708921f943f3815f0f2a356427b8f690a1a061c2d447c7826226623c3d13b1616161c517875f9d46168209dc13d024604c43af87870f8e087c09d8b548f8f27c44fa8131027a1d7c1a98787949a087c4cc475f945e048c3af478395c2289c57c891915f50d4e20783528ebf274409d8b0e89c727244e589191385054e34984e302a63dc23a9c9170cf91d3634983890ea5146e144851a8def0fa411986f68ab715c4200858b0ab5196607987848c4b189432c874d0f8d1cfe8968e8f0ed51c9e2c484031c351bde1c291ce8ddf462c38f46499062277230fcfad1f761c842b38d168b0b13444e7455b8732452209dc58b0aea168484180bf8f5a344c82e87af0e4215d41f6861f1b2e02fc09d85319a26103c11285308a5b0e6404d8726894f14f457f4427a3062ce2212c98f230628f217fd0a9007d094647f82ff11f104c612881311ace00fc9338415205e004c2ce9151043605ec0cacc9b164904c6128859f0262359c0ca8013069740bc3754195807e14dc8a88195099a0afe5688a11163d065647c8efd0fce1bec0ca4131861604c2128c1930261087e8c187210f5e150c2ad8df6832b1a4c5244131843e0afc128902f1ace00fc1f581310b120d2c5518ac91f7a3eec20681950e3d0d2e2c4857508061bfc54288710ed606546d041319ace0944817821f0262238446d88fb081a41b42c4876b032a227a128c2bf043e04c41a5801322a209443cf8a9a84a31624128434b9ace00fc10f813111c2242c3af88da857f087c09889b111520afc81789dd13c6100c8ba876b1a1e0c1c34b42bf843e26c409e89c913d6359c4dd915113ae1bdc77e421f843e1624842895c843f454410f834b205e274c3c182be8697167410f8d670ae204c42c4834b082a413410d85a102f61eb4687879d00263bf446f434b8ae2274c00984a70a6e35ea10fc5891ace00fc20183e3084e0d2c3b941958a6a3462098d213043e359c0ca9011242e00fc098842516422aac56983831669109632482ff15362b0483b8b1a85ff3bf46808f8c843f359c01f81952426275c10f921713d5087e77e87ed0eea3e3417f41958ae2359c01f86ef23060fac38f87211a1e1db43d78131043e34cc01f85710a5a100c39f84251a3e06541c085850b4214d43c3452d9f820fec0cb8fc3084a0e042c48f5d20461a8429a852d03da02345d14787813607b239fcf8d20da2a72377d0111ace485c90986ef13be26f44d9894b13b119266b3921315922c4c423910885ff40444ee421fa02204f417f821f1ace404c90b921307f62cc45528acb0c922c5210fc03f043e2bc217fc5870a6e137c4ae815d2426416c0bd8abd16222a5c77c871f0e461e1c3cb82fe8ddf2574087901320b60fec0bd8aa10e7e1bbc0588abd135e26dc4e99215134208cc6db4aa19a1e1e7434b8ce30ca239ca3afd15111ea1bdc3af4a498712475a508c69307121562423caa3108e2c4a4c3c391222925766b3803e92b7035c7b0801a9233062455e46098c1222fa246d0ff163104f618d848d007e00142c3891915b21404524813d0b412466081891920a644ea49ec0f9225d04f63d68d0f21d204f248cc31b091a0014453813c918315d4453c40b19051fee59e818916311fde3d68d0f14763bf4528423d87720fdc186823d1f8a3d9485f801a8fbf15c455747b9948a242a304cfbb133114c682e80ff119513e64c38b8514211236081848d076e499a246c59f1dd61baa03ece2b0c1201f2152cefd1649099e05d84f8809f013c18d848f0eca013c1a18c408207235c027831b091e0adc2cf8f230c86341437582b708260ccc775404f809e235a05ad2431905013e02788c1246a0a94499404f820623040278657125e103c12b8c96809f1404081865711820c6c247892f0b1616843d68d131a1e41744658ff702f603cc350848d12da013c74287df12be099c32b8fcb12c1013e32b858b0b421eb4689905d1196013c20787af0e422d7c70d87b90702461c05a448d8206230449786570636123c2c585a10f5a343c689841323821fdc17782ed1d2d02d648c895b0ff602d449e41038a9212343868f230636123c08185311f663a140a68165114e15c44cb895c914f162c1d28e5702f63ecc386840f1fca325c5e980f30d420f943ef801b04ce2a82298c48d2276103c2c590cc820712340818531193e3a140b28fb3081e0c6c2478b871fca325c0bd80f30d421f7c00d8b1904cf105c13390448a6312342c58103114d12364608ad9020623046308a3e854b103c152410382061234771831b091e25742b885450a6125763868b248a63162c20985a10f5a344c68791c122ce232c3fb806d01e60bbc74b448d9dc6040c2a48530820723047718a3b15b21eea065c34312b902be15e8103091a032c05746098c1214ba5d3c0f11e852e968798136971b04447c24b719f0a166424491b6966f) (ReplayFast.packedGroup 6 0x207648d881d12c520662b581dd016d1fde45288fa8f8f34dc62a4753988202da388c4cb12111bbe7b980fe843f244410f8928809f013c44945c98b920584287821d00221f722e4c7c910ae0f641fc82010e22081210ec59d02ce058428785c904391b8e390907e84d7016c0d7426784ce09aa1c2c3852349080e7028ee10405192626f853d1bed17166e18a1b0b0f05540ac89dc8a5b26d44e882331359129e80884a68a3b043410b44a7a3660d3e1a784a70a3a187c07f852d1ee6161c8b38a248b0f0d3c253851d0c3e100c641857122ce28a2296c34f094e147430f8a2f1b36274228ec0ff094e0bfa271c39f0ab1132e2c3801f0ae21a4c71d91e6894f0d3c7ff80ff24ce3dcc8b39011133111168b38a3e869f129c00280ff069e3dcc434853d1906283c7e5840f0f5a25844978d0f088a3252253c00501fe0d3c7b9848790d214744a6434f800a040c4ab80051a1a25b2112d2130685061e87a80fe8267248c10f897881ff001446b40c987c6446a051c0ff10790016171800480cb18848c7402b8032217a002c0b701462a1c01580c910ea102c0328575016e320c00282b90f721e1400580f3100a3c443548ae4805700ac2c580650aea103c3c2814b01e602c41098e1d20fd03fe0058804805700ac05b80a301fe0ae480887b90296002c06e88051486132c527402b80ca02dc0518a8701fe06e4091853d005602dc0518a87026610342049011142d04ce05b80a300ca03fc04d8f310fca1e5459d813901ba404452584cb1481028e07f80650aea03240518875026600140c38af51516420a0c3c3e70b16446c58740a38192103c0c380a300c9061e03283eb0a5904ce207813281ff026c0328575016e03242c580ff150e04e409b80b101e6061c43a840b04263f94399853d0fd600147a88aea830f1bbc83f40ff8192019420780ff030e22040028af6830f032407f840f0136019440c83a31102001403283e7013615d470185350a86129c3718a628267220403240ff8192103c03280b7013615d410f80ff19062cd42a784572186384424085df09ce185c4d340ff87322062064c0650aea02dc07f813310ea032451740ff816e019410f82371499032620687c68147087c59c402b8b1215d42078b871fca3f2c2d08c830f5a1ebc0028721005621d48418ae88057343c689857507d641fc4fe8225014600ac0a7834f01fd019605b82e5016e026c09c80d501921ee4402823701ba1e140798065132244bc4f240658ae602dc791809b0272035406487b9100a203411b878501e6121c0c385c513c22a1c03284e28b8b01944c541878ae602dc791809b0272035406e8785030e18849338a870b8a35a419d8e8d0ea5061e791809b016e1e140798237101a04e406a80c90f72201424385890fee19245438187137a26a478e89d8830f103c29e8f310fce1d6469089a1073a061c4eb46499372277c4d1853d073a19223fbc989108e3c744c244879136266490f87f7090d226e201858907c60e6491689950f0e264a42fc3b902c6352a423c98f150e2632418cda9062d203615b866302223ea490a8809882e2b52402c4e91d151fde29e80048f8f320c00247b98296198413e47878a722032133c12304cd1dc61cf87708f07163454c4405880a2f82351c3f30d451dee2c68f68802f413c00b41f987e607e237ec10b120109be13782108d6321d455c461f8372040a247c31b091d001618d80048573032415c46098372235a099c133007d121e89789ca87670ecc4d643538ef6346c00d42cf999e31ea05bc0b7155e02dc9338571059e218437e42cf827a2a5410f89b482bf057c6e8413b87d61e1a05bc13d24ce02dc09d8353160a162c243886107d22b5c1678b24890f0fa420988611e722c921a9c0b70262293209dc0b7027604c45268353086f44ec2c5861f13e10d4e09d8909016f499c098813d0c9e0d4c21b8487016e153c40440b78a9e02da2d4c5990d6102de1f98571145e162c2a18fd5214a1eb443a8f9510c202da243c13d24ce04ec21b88f1247e1f1a21bc3530f0610dc2a7813d0c9e202221bc131027a28bc2c5854313f50d4e09d9267026204f4009843709be14dc24383530a6e16a2243ca2f090e21845754437827604f493381310f72004c2c385371f7615c44e886091a66429421b87ac8f7304f4478821f11551e0e09d87830b163f543d68d0f212a1ee23c1c13b026204f43c145a990c216a23e3cdc1197a218447c4437938210dc1d891868f0f15c40ae84f68ebf1d7c4c547839166087c44d475f90be22ca135c8a313a906569198cb08277499c09e813b0a6a3c8c3af8f73032a026c3c2826b0272129c12383bb13da0ac429e8a768ebf499c09d8535026204f40ca809b0f0a04e407980b1048e0ec41dd8e050ebe0ac453d475fa27627245148ae30b16101c8398a12848f026c123905682bf0f5c0af41958a8604ee933813b1e4606547b9826b8136153c3c28139014a034c6d881e9197209ac22f84510c36120227bc58b166e16820cad267032a04ec0ce83b102310656098819509ee44ec09e8ff48b8f1a4c5a144f78b1644ec21b85a1043e1eb468791a2886f27c466889da832b04f42d48a2e82bf0444780413ba4ce04f409d84f702be21842e38195169e33445954195886e2c940c48194886f15cc21b45c7960a2c2c48c8aea82bf)) (q (ReplayFast.packedGroup 6 0x162408d801f09121674206803f0fbe327c15783e920da0e0c1cb84ab0ed62c9454f8d631a1e1d1420c865106061b7c13985330d4203cc0cf86f4830f02d42c4811b003e46740a8411b8b1210343d68d0f0dc2194400e80b50c1216740a88123030e09cc08d8213036a004a109ce3d0b0212248bb84610ada3d2c2738356836b103405a801d007e1edc3ba87f5193e320a0c3c7ad1a1e007401f80b50f6e1dd43fa84a91681054605a8609081a162400e803f0912054448e9011030e242c45588210e3e343c7ed86e0830f007405a815120221c4401f4151816a18242068589003a00fc0c381511f62194434b87e50fd61fb439087910eea208400f87f513b9054605a840d0b12007401f854902a1061e05a8609037210342c4801d007e43d4862815191fe40f45ba40b582a202d400e8133007d054600e8151016e45440c38123188240bc447418782a200748088899016a054400e901124d218920a8c151030e007401f86ad0eda1c8405a818da2c6248a0c3c96d02a302d40a88123016e310400e803f1a1a048c05b8c41003a00fc4f086491671054605a81510b12007401f818712da0f8c44c8fb10ca20e6454f4187881a03fc40c8437121505462068005042602da05ac0b5024600740a880c9002610342e4891d04de320a0a8c151003a02d4091840d0b1200fc0c68013030e0f8c438876b1a1e0c1c370418d803a172401f818707c621c43b9879110c5061e2e4896c82a300742e480b5007e048c40c8013081a343439540c9a05e1a8a05ac01d0b3a061c05a841522aa086c88f81151132063400d8181016d02d600e8187016a31040988898816b007401f822504a2454444c401d816a001400e80c910ea24942c48151205226220a8c01d0192162405a8005124a21d43778a190fea1dcc3c8801f143904ee4cc8fff14a1032609d801d016a001424780c9133228bc2c488210e421ebc00f8a4c819304ec00e80b5000a123c51786ef081a162456c8a3f0192293209dc01d016a0014497401d803a21d42c5813b205202d400e813b1aa2103c0a8858b01fe06d44dd89bd0a8a0f1a0dac8750dde2b340648ad682a321d4838882b0ae205443778ac88277007405a8005036a245443a8005128e04ec8c189491f1e1c7a0dac005128e21d400286ef0432251200ec0b5003a06d41178005091e0ce4002834f01fe162c1c78b0b117a2c121c7c57507d620840aa84f70e42159c4994339869e001419c422f8aea001424788c1067208bc2b387211e1a2c142ad8b0e867315d44bf897912ae46ec2b3422f8aea30341178aff0ab62c22117c57507d6208427b871f0a8a343c7c58b4c836b007405a81b5000a03fc1a789230b1627c445e89f4836b007405a81b513e244ec2ad89f8836b001449140c987c63b9a00ec58b081602d400e8005091e032411781b501fe48dc2cc90b50ed641b43fa8a94836b02d41a780ff000a123c91b81b5169e45cc7738b0a845f001400e80c9069e03fc4bf92370b32250c85a852281930d3c377838f167a162c07f8599167242d4117401d8dde162c002848f003a194c06483390e2e2c3c002848f09521fac3c8801f16091c5e205858b01fe0f8c1cb8a9f22da48b219cc33915fe2c242b8855a8673162c1f1839722360ce489b40c98b1600144c180c910ad194e377838f16822ce464f855b8a8a420a1c7c6ef000a25b200ec005003a0e3c42e882b030615c4706865316050e3e002838f07c6255a1c7c58b223625dc2b885371c050076280859f0e2e0e3c42e92110ae21ccc3f5801c871f25ac55b896484330f8c2ad40b5816a086451140b5871e123c05a82190b1226647d0892e871f02dc3988c4084271ffc62040b5843202d446b8731002648d410c8ad90b02084c2068d990ca20e3a398c2190e6102d610c80b719fe02dc20680b51881132667f8608886f182426488948433086444988691136222c21b8a849117103c4458c409137226c6208013016e234c40c489b90ea04ec4e048699126086489d858b08163bcc85287330fd621a4454913b214a14044994869a276102c434489391ca0864207889b016e227c4518892913744ec4538c408433084c44d88a5043222c456b84930cd203d400988d38b16253445ec01f0b322bf2458c84711490866109889b081e22942c0858b1de61ccc3f586e10ca20864009838f891216648f6838e8433086477948a9a2e2004a452c819002648a4420489b8426226c423840f246e227c451c90b081e40f486283c6913f02dc81e90711131226e81e88191082004a449c6091131222e0a88c82910338b48584625881a21a2109c2130c4a2952434c8d3016d189626886248d5b0f8c43846258b12084c45e88b11e921fac3c88625188202dc445801f117118961098589117a22c47a487eb0f2234cc45c435f8fd63cc2109c35f04262b7207ac40f0b1615c429b84df192e3f946cc8e7b0d5a03d4312421389a2084a1afc213208e2bb410990a50a6a3bcc39987eb208e344c3d6840b0b1621a44408893003e0d7c5a6489386be25f2440cd330a7e25da434c0b70a7a3102109c21311c91ffe9348c82842721a481e890f0b16102c7a487eb0e66084c841853501e61ffc48548699eea2d2c3f5485f91e220dc4e84857800a255a09dc53702750386070883a8b93172405b484799fe02da41ec14302e9) (ReplayFast.packedGroup 6 0x13e0388575007e21740028b0a807f001442b801f8b12013c01f8005003e01b44ab854913f501b600288f0809f007c002804f00da007469a8c41007e255c46b885d0aae190c51780e315d5013e038803f00da001403a804f0166182405b88370dfe0bfc50640b7800a2bda059c9510dfe24ea027c071007e0014027880311d101c600f800513a100fe05b803f03ba01c405b807580da001400f801d15ee217c6b78a2e80e30fc4740888e80db0014036807111da13445814071800a151429b803f00e901b60368005003e01c405980bf042605cc2cf875f1452283461d81dd0aa502fe059801f00e205cc03685750b1216843d6800510ba310405f8fbb151e2a4461d859f21ed02fe002801d05c202fc46a40b380e2001403ac95509a2013a038c00500da15d42c485a10f5a343c01f8efd00e20074847865511661344516407191ce1344574406d803e00142c288a0800b00140368549003e04ca036c0050a7a00fa002c0b30aea16242d087af0e42460c41087ad07d601c403a806d000a007407a8409060a36643b08651055a1fbc06440f5924e1d9c06540b380da01d4038801f003a03d408180b30ece2bba059d00f0165040e00e801f0f7602ce4c68767111e2762038c07500da007c89d8123020602cc00f8b9d10ba01c44ec40b38246040c00280b28207162c00e82e10aea0fac27b85a102b6053c3d687af0a621b8a03ac06d003a0b84091858900ea15d41f585a10f5a1ebc390907f230627f40ad814f0a62208400280c9094e1d9c4b940c9800a24a203ac06d00ea032207ac005003e007448884a70ece247a064c0ff003a147400f899880eb007c036807513ea44ec03840b3803e248a03ac005003e459c4914071881e0f1c07f406d803e44ec03685890b421eb43d78d0f0e4201c403a9183054901c600f913b1c8e01b600f913b0b1216843d7872100da20840c6801f227616242d087af0e4201b48c183eb003a02dc064807108061c9c6cc83950ca2473453d4071803e44ec2c485a10f5e1c84213806d803e27c407a8c41003e44ec05981030b1216843d886fb0e361ebc3ca87410e421eb4687806d09260634455807113c103d600f913b0166040c07a89f081c7105c15b83f11aa60f7c07180d10626044c500801a81eb1404059801f227616242d087b10e361ebc39087ad0f3a343c689801d09be063445589e10b66056409d84ff01ea1b6c7b3831c8167007c89d801d016e02cc1f184030e4e36641ca8651239a03d2059c0b7003e00748a689e080eb310401f801f0aea16843d78721104227f48c188891f7624fa038c15909fe162400f801d073e1dc43498685105e054c0e781d30daa17cc2e584e102f601c403a87bf0db636bc407899b0ef21dfc37c83e90de218cc059410388060f8c00f801d1efa1c9c6cc86a107020e5c67782fa81eb007c4d6406d81ea343403680f5807e235a036c06d1032223a036c06d0192007c92885890b421eb468782130c12007c522821e819300748a680b680db007c92885890b421ebc39087ad1a1e182400e87f7103a423c5228424803f040c064806d0dde007c30f8d2d01ea3824893410380da1bbc00f80c90c3e2bda05acaeb223a2992036c2130192007c30f8a2f016a0324304801d22ce01b205ac0b5003e032430f84d1161d02d600f80c90c3e23c2036c0b50025007e00e801f0192182405a926701921bbc009853f0372167c89e401f8192152400e8d67003e29542688102803f040c93380c90c12046c036858901923e3c3d6801f2339046e00e838710ba16cc0c1857109a21cbc591871b1f46074453c4103803a359c93386ef0192182400e810300da160424484ab16e1040e2659167117103d626480c9830e040c0648956816b198c05a40c9819208640c3811b024600741a1801322f215aa064c2250192100c2c481870236048c4a191750ed6343c7ae86e1099a19444b88489221e004c0c3850104ad032611281870206046c091801d12da250c1f980f5002603244978fa3206a24da07ac18704320074334811b05c213344b890a9125e03d44bc4225803a054410cc1871306134408d42139ace00720dac3af2335061e0c38f23003a02dc07b803f036a1e7c51d41b5816e054400e4187908e00fc0c385730ae243fc58d8187003a02dc15b841723a23ccc0da91c105cd06d64309241030f210401f415187f20542098c2b7082e3634197813082a33abc3318131882e0c546a6411b8236001408189570dde00142c4865712da0f8c20183991c36150c4bc411b9132007405b80f7007e22fc207903d190502d62cc8e97023a084a01fc0b7000a310200ec01d007e046c2c49029043202d44e0411b816a00740da811b20223104098894c8237086405a801d0236048c6208186823702d40a8811a836b06d410cc01d0432182448e80b5007e354478f8acc843302d400e85c9129906d605a801d0a020a442434187826224e448a86ff12890546002894c823702d43a98890816b02d42a4811b016a0074304891d22760544091840d1b3219440c3912b0025061e89d8c82823702d408d8589003a00fc89d88670f5e1edc390877510421fd44f0411b816a162408d8151024618240dc840d003a00fc0c381b50b423d8c00982190ca21a5c3f687750fea488210cc59d1c7e118c10941b5816a182400e8187246e))) (q (q (ReplayFast.packedGroup 6 0xcbc44382fc8023053c59c821d167a004451f9213215a089c58c865106ea25b2008c005029e087459e8b3f0b2a15947b58acd167200444f0840b045e25b40ab81d8843b00142b18b3f112e152c75b8e0b01e6043c0bd86a1092a28fa0eccb390ade163c0c1853b1be2374c3608e4a829f001459f88131b56426459e8535167225b426f87831632484c2224011800a2cfc2bf8009102628fc59e840f029e0d7a004c005167e397c2bf8251167a099c59c84df00120874008820507a60fe480981ff109d00460028b3f043a2f34128853504de004400c81d910f109be0028b3f043a2f3458c8251167a143c3c1896c843b165c2bf8d8b0f7a3b5c08a83d317a100260028b3904a22cf459f8d67159a397c29a857f0012001c4df8af71bfe193c13787bd043a138c4b6426f800a2cfc2bf8009000e26fc57b80d3007a013c2c1896c84cf0c2c244857f095620ec3f18df5146201a43e6820484a3001459f82498afe204a11ec5db0f85053e3d08b39029e25b40c1877a829f001459c8b3f0f42026c2a8877b1672103c2c6850102f61fec0f683ad070237fc353814e845f001459f86a70b1e2ce426f85390136154486789e11fee1f943f387951ab22cec461851115ee2c640bd83ad03d9089e0028b3f167214e426f8f1316321aac2c682270fce35643f98510844f001459f8f131dfa2c62112c225133602f44d24225817202ec52b41698246099a043c12301ee013c1dc843f02d2004c1878f830f9203343ee8db1010e079a110c4b50a2d087e2bf9032841f00fc09dc13b041e2c2a09dc13b08063eac798421989e6208c62a408d811a078a09dc13b041200145ab80050b1a1e1c5a94213800a27da104c005161904ee1048b0b042627442018f310fce35642c686a702762c14517859509be15e4734850d090a3c442298eb4842708dc54a42098412343455842098412083e4fa83990cfe2d3a104c2370b1a1e1c4f8858d0f0e1a9c1cc869b1499078e13e8138819f013c0098fc3019e3f020eec99d145d074e2c98f4c83a3074467486c519b21b1c67841d18d1a1ddc3628ceb0d9a336a0cccc73033231e20e7c005060106663618c54830f00145594181971e04a45df40f7817e0604027801307f203dc15b84131f2a218418c8bfb019a36c40cc824881ef433c07b415b94f61a4c53240f7800a073c0cc815b017e060467f804f002621847e390d50966114412991b90dce07440c083f9085a061c07b81d302c20644741861d1f6e0b5a0e9c3f910aa1f7416a41d183020fe4594911113ce0f6c6984187800a061c0448b991501073e0cc815b017e013c009911d077638c47e38b290fba3a84373867b0f31056e05f8181009e004c1fc864f0332056c0b081cf03a21f7442a8d551d62075c7958ea083a306640278f170025073e027801302b6058469783bb07b21b9c3458e310fba355475085630ac216f423085288333013c2a78012831b19ec86d418788be022423f415b8f920fe410282011f223ac20a9c00521c503de1fc856309d2082418c40e3800a243205fc6eb0afe02de0278f190025013e0278d67000a02fc7ce8221017e3e74071804f016e08f421040e3800a02fc7ce83f7009e0adc07b8709044202de18d80b701c502fe86780be827b2c3c5178b0514ca2bac30983c8827714e458240bf800a02fc09d8ae70d56013c6b38a2b0b1e101c09e83f31ba22c048dc8381029f14e47bd413d800a2b9c51581890b1e1aac5798b17044d04ee00280bf10c22bcc00280bf009e359c515813b0e7e2a4a09dc04f02a21b9a05fc0bf0a0204ce0028434817f218405f411b8d4e103c7bd41138806108a05fc0051a1a2cfa027c04f017e3e7455d81130a0202fc789888e8227044c05f8f9d009e24f45174113817e3e7402788f0820700146cf40bf800a013c05f86b101ea238a05fc103000a02fa081c04f000a367c00288ef127a28aa07fc00516a503d6002822081c7001448340c9800a2c0205bc0b7000a088445d881b11ed02de0028ae7103628aa027c04f016e0322067c3d320bd0326002804f017f14048a88434816f3c4c1a1406d8b1a01b203ac58d0f0d01c60028b2680db1e1c484404f9a1a0014027806d00e21b9456d4071809e01b43728005121a294c07c800516a605e44308b2c80db013c03685811aae33fc8f98da3019e05340b0801b016e01c456e8ad714462a2429c86930e9a1c045638a5f033215447934071809e01b46ab80b119fe16340388a55149a01d450a4071809e01b46ab80b119fe01c407c840d009e01b467f8a450fca1f9c3f487eb0eb21d1c3998d21041e05ec8238b2f156a10441d883cd23c901c62c6831b1212243c46e8f7507d21f946e0853900e102de002806d19fe16344868b5b14a62b6c55980f9012502ce34184ec80eb3d2429c869307d21f94038c1e3058e1562036c04f00da3bfc0a6807115ae288c3c98ad080e3013c0368eff029a10340388a4707962932038c071009e01b477f814d00ea411c5aa4075881a14e434984490ab215dc1ce82bf223a29d2038c04f00da3bfc0a68909117e1e4c481406d800a2d1c48684cf16b5013e00290cf167d00fe0028b3e803f0f4c10d401d8c721f443e98d0f0ea23db436f4005827a007c00e9011007e0074038801f01fe001457b83e7085500760028a2f009e007c07f8b8d0039) (ReplayFast.packedGroup 6 0x31540cc8c4b0d7e11bc5cc425784ae0af41778a50857b459c58582b11561095e4ab894304ae0af2177ca2f142a1a9c15ec2331919093633485af145e093450a42858212098e1d78ee3021b0fc479a82f680ff0434131807f042e0af46bb4263882e04346a48367217909360c890ec82df04446f587ab08da387a0afc40f0d1d00e61268e05007204e2097c10907623b8c7b982111ea60352084c15f05de042420b91111dc637441ea83f106ee0de412e82f5102e0a140578437025e05bc148826304120e6c61a8be90466109a131c2e705620d3a097cbd512d2098c0974437826a0b3e06b8147050f15f42448fe2850b3b8c20b8dd107aa0ddc17a83f104ba205c21b84450dca0b3c22f8285050e11bc23b87a488bf19446e883d507e2105c22286e51dea0de40bd845f1c1a295222fd01703210b3e20b837704ba0b3c224ca83190229d2167c41722223b8c2ca8137026a35dc05484c108da193c1674287995232241438cb6888b1b9c6e883f11dc6105c1ea837705ea097440b8679052210fe7a78c328213105c08442ef85de397221bc6770b5d10d6210826680f301e407f442b8b8a161c4e2442782aa26d211fcb0f02aa08fa212c8ab02ae24221c6c76306290d2e3278173111237046014315862a0d2608a86ea862b084c18a8349057e468410440c982ae032205ec0bb017a26d218ac1030d6640440918315021e351c201834904260c0c15f838d0ff203fa1a4d02f069215343754349910a0d2a18ac01106290b561fa82d906920b52211c3ab1fa1108680886690dd9107661886228817102c66e867119ad102e336866f19a90f2e1e283ca879b0e9453343cb9c0220421e4c5031995089e0b98226872f1a744084359982206ec5f74355982606ec5f84341868230f42ea8c36868317642eb8c66867b1ae419acc5502fb1a9c0be42fb998a126c5e542e5913a24ac24042e1827637fa160c56518f90a967588f18853b42248a04235846a3cc2137c53909be3c2a12cc41f0dd10306060916714a908fe587815913dd0306487921304b208fc59789ef071a243c3cd8aad07ca030212cc26f047f14ec3538237047e05ec5978419108a0c720bfc54702b21a4c1cb840107c616448df82c11c961db43b784fd0e3a1a940bf87510df600a419587710bb2146a0b3cc170b2e15fc65c81671746362a128c6690dd108fe26f8782841f14ec10742378b1a23cc7ae42359de21dea10ac54b04a1083e1cb81592119081e62a86a7002507e6244859503f1080628b84ec83f31eac19e84c4839716b451041c98afa3dba0d0c81116d6071c5ef419b833620e40e681cb16c1066e5b78c2b03922f8a0c8ce41148d058e0c18185147104565ca816301c6068408a4163822a3b1c0b1819b1bb1058e08a8ec70b36105488f8b950ce6058c0e7895f01560cd20b1c11507e62e540b180f5104d058e08a8ec703f208040918e5b0d76010420a859b043619cc10381630a423f7c0c84207882a04542cd821b1d8e07e438590a31cb5058e0c882070c4204541f98163104d081e10083f3022a07e40918ec720be158c8178211082a166c10d8fc9172a083c1f9811503f2048c763820120be158c2cd8fc9040d083e6bc892d0521081e1538d670539080608a84150b36086c4379118833700dc01a8e5a83232e543734163972a03d208ad0110026013c08a8a372096058c10383f3123a16747f081910401058e20a83f308620fcc20a8115033640445ca816301c5081e08a90110026013c20a83f3207208fc6a482350435069629c83008337081c0cd8561223d045620a8de12022004c027819f034a1ea48088013009e067c0d2873b04222e5408a8e5b0fba38542a98bf50752035208ac1a52022004c027819f0e7608445ca811512be03520cdc201040e36142da4191882a4554007821a82c70394066841501be0d540918013009e084407a80d58aa6062c1ca9198811b10644988de080e30fc485d402b805601c4172820f07ea08dc04d802b01aa0ae43c286610f72052c0888163061e079c1a0818f05961072038c0d502320ae4046402b857200ac038808d833636c40c8808c80e300ac06a811880570fc406a8dd1150e01c435c802b04ee434c1818ca1067100ae543830301aa2a1c03886b9195a40441c48215026e03cc08581e304b20a9401582fa84b30e242c8825905c21d0c77d425980560a4210ac0990521035606a823707921bac54383bb2076434c14880710606099c17f8591081e062419c838104b20d6460d875d03b61ccc10a81368793203437342f7856e04446de82f7082e0ef206ac09b057204e409b80d50216201400d43c787aa44321ccc1db13550b2614c8904800b00141644211800a08421cac00523710e3e00291de87070014849435f800a42da1abc0051ac10d3e00289408687001443d4339800a2b6a197c00509a90c760028b5a863300145a34315800a23f2185c00509b50c1e00284d8860700145964301800a25d217fc00516ad0bee0028a2a85cf00144a942e1800a2c1a163c00512410afe0028980854b00145034291800a2a0213ec005139909ce00284d284df00145a84267800a294a128c5911bad06663e38198845f278405d8b32844f0f143f8876917d10876052812d2369074e2a581d283b3055c2bc853b09be163c89a84971051004600886e8829f)) (q (ReplayFast.packedGroup 6 0x101c01f8185057e0eec04186a90b221b7c3f5873300e60d4419c407388263bac888820923ea084a038c03f030a0afc1dd8303205e105417f8d3f0d56082435c8389195900fe041812302060c740418185057e00fc14883030722048c104830500f20b0c1f880f7042601c415b824d101603fa038c209024601e407b821307d600fc18186a908120c14148834306720d7c73089130eae1d6c15682b3056a1c843a8873d00e608c40389007063101ce1f583050722473c192828f051a1a443088073064d01e618182090d5210241828291030e0fa403c8339055e244a03cc03f0606104c03c82ff205e099c10491e1030d01e61488209030e08cc18186a90246140402786b90426323405c8e05178500fe1488303024600fc1fe80f5041202fc03c82128107020c0718185057e054c171830303f6041c1338239077216ec17f80ff0cb205e211cc03f067207ec80f8187020e099c1818291071600fc2c886a90faa3d720fdc03f0606084c123803f07ce485c17f810f242a0e0c68e4153810600fc0718303030a0afc104815303f60bfc11c8213060a476c07f42478876099a11cc03f02a60c0c21c82670b22082401f83e307fa201a0fdc303010600fc0718185057e140409d820903f6064c13341fb9a421d743d082468107038c1818185057e020c10481fb05fe0e241828ddd184e05ec82d826683f7061415f830301c6020c18e81fb07760c0c3548209060600ac0c3829104721d5c3a8824e84730a4411c8302849f0e5437b4239870a08e20fdd02f04ce101c041820907120c14015818707d2164435486df08661f94157875106722124109832901fd020e01581871efe34fc8a7833907f6099c2c886a90dbe1f943f387e90e4235643a3824f05fe233c0fd82bb010603cc2028290849f453c1338247918603fa0fdc319076e061c2dd821307da030c2bd81fb029a093a11bc54119a5083618a8132830b091c1068267060600fc18a82ff030a1abc11b80fe848f083418182672022040c1048387048d09360c380b101760b6c1ab8318848f0c5417f4239a0360ce2106c70d060507ce5fe867117fd01fe03f821082131c0c15b810883cf02041cc408f811e3b320c6cc7b0cda3302084c017082604445d240b58d2627c2010c5b1107d005e209801708620f5c645802080ff05cc5fa40218042005c0f380b51dc61b9432780c515060e7462f401780fe3b8c1d7836905ee079c00b81091569005e05a83e90042079c03f80171dea1a840f9818d0dca2d244fc823914a907ce1d882850041079e0c68413004207cc21883d71a86005c05a8ef500fe1a847718c8b048e079c5058a7514b63fdc3f287211df229ea0f3cee30826008405a81f31a8601fc3508ef508620f5c6458613073a083450a8ff70fce1bec42181e6841b08cc1064247935a14b43c441f3802e02d40108ef500fe1a841d783b1042207cc4d68a0b14ea0fac11cc1550af608e20f9c0170762084405a80211dea01fc350861303e626647fb87e70df61dc44f841f38762084403f8369075e19a405a84130d423b8c1f58155048e3fdc11c87e51e2243f42bd872101e616bc55481f3102e33b2123c613075e19a40108ef51dc6098c2d7824d03223b6c65b42399fee45fc3f241e78c260e74369418d82de0082086ccbb0cde32fa00bc10d223a005c01083f31dc6474c7b98ef503ce06341268a0a83cf0924010418d80fe1a847fb87e70df61f94207807f00420fcc209911106d206341568381223a005c77191d3016a1a846ef8c3303ce14d41e883210da9079e20991110702447400b802107e63b8c8e980b500fe1a846ef8c330a6a0c7c36a418d88260be47078e44821b008477f814d082644441c0911d002e1b9405a8ef500fe1a845418ab514aa0fa41198ff70fca1d4419580c58d262d5205acee302122c3c062841300423bd41a68a2f13a23dcc43091110afe02d410883811026057a084c6e50041031677180c500423bd451740c5821a0ec4771895700fe1a8477181091fee343c1f680c482133b8c08482b71529042603f810d06d20422086c2e3021904be2a8814b0136091c09b410d9dc6008477a8a2f1dc6255c771841308620f5c1f091c1018b1c7c89f8b048043008414883af04ba01fc35084131eaa1c541eb817b1dba42f4079849504cd0086771820900420fc40c380c5056104262098f58818b00841f882771dc6082403f8edb1dc23a64939837306d2079c15f839b1021008613b802104263b8c104807f08263a0421882bf06d20dac1b0815520aa099c062810924e636b474c41099db6178415b818d1c4d031613b820907d61a846d985fb018a464c0c38ced047207ca010cee3041201fc2098f7307e6444488e801723a60da41488021025d01fe7718109075e095c104829100fe04341098f7307e6005c8e9812f8b5e0e3c8768186821b095c08483af1dc604bc0868186825f0a4410485ab01fd01fe12b810907620afc7718209070204bc03f821304ce0554207920f057904be12b812e857b3d4c17f42858dca260a12bcef502120ec41d78ee304ae24dc5058a65081e0a144d6916714fe152c40985931e3640b42b79208850b3dcc77f857f14ea0534409815b14f6427c53f425782123bd477183b1050a0ebc01c825682bf057c585425784ae152c40985931e363ac4327852906ce) (ReplayFast.packedGroup 6 0x51c0d981af082237544278473006a35fa167c2110afa36ac16d8661059d0bb615b84170eca42ba173c0e5050e052434441f98b2a15f434f81f908ca3dba16dcd7d08e604e2164c1472225094e01e8deb1b29013e0278012814b02943aa41e7824644648ac8b8883cb048c27241db813e01f20dfc7e1065d06f663a81bd1992142c66941bd8a0a0f2209ec1bd16f5029e34e8f091ca1022624580a7095d01c61488209073601c2041c457087900fe21a803e80fb0b2404181bf027a026c1db81db0762079403e903b19f6004c327808918e630942838cc281130774349880080fb0b240418089012a0edc0ed83b103ca01f478d82a5204e12cc23782531b6506fe0ed82c9010633ec505813d0592020c04d81db076207941c08a6d184e0bac009413d81060b241db86e5161e020c0ed82c903ca04f4175903a827b19a404d8083076e076c16483b1070233ec152813d0025041e1ed91951d3d020e0df81e50592026c16d808303b611a4173801303121ae41d6864f020d06fe04d808305b6077c0f282c903ce37ac0df83ad0c9e0bbc52641bf870206fc4c98a3d05da28ca177c4ef09e90bb61fe88bf20f6291a083c1dd18e6041c60a408383ce0b240f2809b05da004c37482ef0f3e0e0404189db1a1a0eb44e842ef80260a4c89780f301f21ed43318acc85db0b240ed81e505d7216c6d542e78b2611a478d852a85bf16544b741e7859202fc0ef857f040a0f543de81e5018e3c6c0f342db83be07940ed82c9012a165c10d83d91b56488c43c42c985920ec437542c98592026c07142d18cd200fa164c2c9076e073a164c0f507790b1e1f28d1c854b1534152426f880609ba117c22f05250af615b862c849b09346e142bb87ee21ca014c0291fcd08d6201823482cf06e4700416182c2059a004c115001108f633a823c856b048c05f4293802223fa142c5250bfd09d62bf87bd006e348a10ccca90ce2329a0c8c5e120f1062610c8c0e81cb0adc1f8841307bd02ae1a686b9022a06e40d8888280af015c76c821101b604542bf8deb0a6a204c0098efd0fce356449786af0b220624837828680af25842088ed90422036c2bf8813002637ac29a828519fe04541f989790d4e16342ca821109be24bc4a18a450fce1fa46ac87470a1a114c34f822301e60bc41758d8d129a015c72282f51939021e0c88a54800300040438469015604dc07140ab8bda011c2ca8de308ca169a000c0010bda011c04382f501560bb47608eb90c16039401141539bc6204a072c65d022213ac14380e280030004055cff91d8a441476280871d82039425c84650b4e038a000c04720863b1414980871d8202ac072849308ca09dc23480010972169a072c57d09460af2000c4bb0cfa0c7420580e5051a0002055cd651d82124c043804708ca3b14149827708d2410c0a982bb0156051c25d82b5050e128433e831d01ca2fd4000c32f0e0e0002055c0471aca054c1b682751d82021c2328ec5052601ac821801b015641f41638df9067e0742163c0a5059a39342be82bda20a038a15dc0470bda04fc00780ab20fa0cc47678254856b051c263408788d2021c88c415385e60dc46b240e5972619bc5cb408782a6048c76280470c1601ac2f682b5014a006c04384a301ca419426384eb097618f2072c0471d8a054c15a8087094601ac05280e5137e37e2043c12304221aec0438d94856b11a45c441539d8a0a4c0a98c44837b32940e18c1c82a711a45c4846502a60734625415382a611a488c415388ca3b14149846917ea422c0068b6a829f053c0a941a183de2fd4108419b833606f40d042b383d2044a157c35517010ab611987651c01083e1078c4c853311747da41bf89e2311a0cdc19b180206fc0e18b66851f1074241428d96da0a2e0e681c1184102ce2638221016507164ff80fd14dd06f60de81c503822da213ec40f2419098e5d98b4904c3313c3388c4c84bb313c3368c5084af21ac62740818102373a127c0070016207c0d7402b8056038a126c1b90855091e353890a84733c340aa9146846708cc1d383a307222562119c3cd051508c617d8499178908ae2c686a70a823dea08dc58f0235083e3378c50803b0e7c2a086a70b1a00720bcc40902f107ee0c9851e835b19441c641a7818a004a0c2c3371b6505e61c986a90e963dec3e985552295054e45080bd138d053e54688ea826713e445788b6822708b410840c9915a2334462820f1191001600282c705ce05741804005800a032413e41078a0a31b2062c58d0d4e0e9408940af8f3602fa033c067018a36448de4067818a0d9c03381db05320b4476180af1af2166c8898d751ae60f041e185ad0532104c1f790a107be3b4c91e924a815f076c1b38067028e06b406282991d8616b416882df1b22471c6d381a7059202bc22840c5820e0b7c6c88483026603141b38d651aba359c0d883bb0dd103162ca83671aca364470b85e5018a359c561885308a103161b38d651aba06c425890a91ade3fb4062413386ce04ca083cd91090236441b3806703b60a645f590f105a206c48bd87490f461ff477a847908420c7433e8b1d1fd1031620d8261029d020e353869a80f30fbc7a04073818a2c3a038c18704260c641488233079d00fe0418123030a0afc01f807102060822038c123060602fc109822b01fd00fe181807104ce)))) (q (q (q (ReplayFast.packedGroup 6 0x1f209ec13d041e063c09e8260831f0014108857d031e35f4102813882031a9c0804205800a16542398f4c831f084409e84a5037e063c0f2cdbf08f9074e49a8830837f37ac002404b824630cc6238b79009630fa0dec1d30009068e239818f88da00142be8d7d025a1eaa09ec005042215f46d5813d026e044400282110afa11c42358f6f0bf2088a0c3c0051bd6084209ec0050422165423b8f4c826b12b41314119876a1ba2063c247018d03de41e856c81eb36ac00240af815e001202bcf2f0009003e00280ff00ae003c3cd80f70a96004c1df894f01e903fe6ef800481f700141fc8f2e81eb1ae43538cac81c7004c0d886b90379038635388b518590366332860c80af00141fc857f00ae0812067c21b0279030e6b8800480af001402b80df1ae1015e002879b01ee0fe4176400f800a0fe415b8eff1db2104c06680df00ae383c06191cb1b7a003c06a8e4506fe0c4c32e40c387f20adc02b83631a85015e00284131db203346a18eff0f3603dc1fc82b70782030c0028815019e28ec0028815088203543cd80130ca203dc067805706ea293206ac2490009033e0028d430f3603dc1e0841321fa001476c80cd08263bfc1fc82b7018736040df40a78822342c74040a38b5e313a040ce711ccd001600286e680bb01743d940719d960a9a002c2d10dd63b8c07080f50dd6038c00b83390822001406a8213041202041338343030e0c6406180a3042203ec1d7807081470ec405182ff0e5203fa051c0f50232038a040c0d50146029c375841101ea038c00b80050762020421883d5019e04144ad800b031e25a4136802104aa0bda067d215026a2f5413640a381aa03d407186fd014605cc7c281a3020a033a051c0f50146038a06ac6eb000a0fcc88e91d304120a441588186800b001477186ea80571a846f6400580561bac002841101ea038c01582c30cd23dcc8888ce101b204e410885630c9e0e5406a845702de2ef463684730006319a08cc19d0231028e7c28105014500ae07a802a81c303841064161807605820e7c89d1256130a09ecb6b1d3604f205bc0b701eb03d40e7404385460aa40218f9e838704a45e081c3175902de091857f03ca02dc02b41e58afe204c0f280771db23bfc01e812307e604542088ddf0a96004c21881b9075e0ea4327815b1bde282c120c1831829086e037828b027906fe121825f003502b60df8454814b02b40524217977a126c633420b8bca372a0d2cec105b217943e141938582005c7b586e88317065426b8aa882c3010409c41278d72091c62a4103920622ac06188dc81ef3e7407b41018b1a100c6818f5c81c3049c1a491511f92029a065c5510a9625fc2a882110a96038406581010aa224bc108912f01e604dc23687aa8203106443b8217108a04040cf80cf8c6e033a070c54b0aa214d402a8013019603842cb8419043605ec4bc823512d903864bc801309be24bc207858d04221a9c798912f0fce03cc6ac8d3b0a19029e1ca8553014e062c0d2882c819f035c09c40c79d0e16bc63d40af8a2647fc3b1403f822a22fc0718f9d042200fc2bf80fd1026242a055c3ef076a34241208a031c423c1a01fc0e31f3a084408a88b9007e3b8c47a403f8afe204c055401f8692007c08a803f017e04540578df307860bea057c01f1bea03842cb83d304360fdc00f870f027e362201fc0db201215a47cc813907a6192c01b8bd0803f045401f8103015e165c2bf80cf02c21ef410280d3018e21f400f4103807e045415a819301c500fe10582f5007e040a17ac20b234e0bd408a82fb8466311217ac20b234e0bd2105c211022a0f14622811502cd00fe1059213007d0bd608a83c284a33fe423e41fb8afa39320f0c6cd18d905fe05e8aa88283103c752410b85f615fc6708ab103f60bd42bf8ce102fe19a412885af0b2a35540698da30c9e0504096810b0f8a050c58581e114fe447435c831704f20c048f88618860317bc12b42799bf23e7c263847c83c309dc4f682b0828304dc04281fb0afe368c6ef813703c2015c17a8ce102fe19a412885af07e640446aa87c50282420423b89ed04ae30cc3d98e6f07be10442168279140a02ac53442f59bbe15fc6d18e1f1092005c08881e10cc2420417883c084a309447b9801084a3107c0fdc25102ff05fc5ac86e5002105fe17d82f502462d3c585817f03f6294217dc66105e10be625d847c85ef027487542f5a19e25fa179c9e90ff22d0a178c57f23850bbe5378a7113461ca453042e78d4e3cc478186d0816b02d44e842cf827e39f215fc07317e508c617d849d046107e60ab8159131505564f88155036b2c140ab89d082f30b1446e416f9c160dac75b4127a426040a068c54702f10016002839502e6193c5f940a78c9e0014049c173180d015615f82110afa1b940688dab00aa05bc0fc4055842203442be8dab05b6037402a85910dca260c07981111286024c4a640558dca015405340d180261b9402a89830d4e029c788821101e63aec32887ab08a643fc2be889912c2411c4a681b5126e184c36b81270c623dbc4bc853910a1029e67d892e80ab0afc10884890b2a15f402a81b1082a29aa02ac2110afa36ac17782cf00ae0bc434e88992232029c06882e700aa07e2178c4110afa067c42782870afa11342768d7f1ede16c42df8ffa85df08442be805b050e) (ReplayFast.packedGroup 6 0xce0a088ac805f08c455440298c521932013c24904be313c013809d08ee00a4327802f0ce232ea017c13d02b600bc1cd8033202207741cd86130d2605045a7402f82b600bc09e4033878a0862017c3a70cd21ba4808815f03b900a60138473013a313c12f8249019600a4106821b0c9e0f14315802f195637fc5828b0b1e4203f405a801f145d00be31583c50c9e048c01781590d26300c6638173093200cc1768203192500be327802f1bfe2d3c4158a4d1e42007c05a402f8246331c2e8849906161df412d402981962c3c1cf824904be009c037809d019600a4039864f08e602140488c4f005e0f0401c8b4900920bb40b9823f009901260248b0e809b1264602404996922d542bb853504ce012404380fd021608e44f9404984da28da01cc017082208142568ead19ee035c04483131ab500be0918cc7068a12646498b491d5a00e2014c2590021009e12482f7031e313c12f8139026e009c017802902e600f4114820902160bb406d801f040601246198449010e09ec0c18c191d1219b46114049849205cc00f864f00e609040434029805e009c12482f7031e313c12f8123009a012411f802902462fdc23284711e6e31245fe85cd18650136013813705ee313c338825d054a3132017c02704920bdc0c78c4f04be01ec026808f05f604dc12e82a5005d023e1e2833880f7009c09b813904920bdc0c78c4f04be05cc01e82290412042c17680db003e01ec3278073010e060c5b9407b8cda058c5cb4027804e2de2026c049047e2d8a017cb65172619c411f40278492009c047802f026e05cc0ba814304120bb413c402f804e092417b818f04be2f9c0e38c45053e0984024823e804f09dc12482f7031e313c12f8c33005e009c024823f17cd009e2e98027026e048c12e84bb1892013403d87051abe1cd411d86351b6a09842388c46809730240dd8be6805f00bc09b813904920bdc0c7825f02e600f411480db018207c40e08c4518a6098414d8d6d009507c6124825f0452193c612416384ce0b52060c24902e6097c08581f103fa063c09180c10c9e00447aa82ff02c60ba435c8c2e8093048c0f8810b05f60304008402f84ee04dc09c824905ee313c12f804905ee313c619802f161e0c8c5f3402f804e04dc091825d09763124026807b0e0a357c39a802f03e6455c2388bf6809309dc0918173007a08a40ba814304120bb406d884d00e630cc013834f0e6e0df403d8049009a131c60f434f8b9e08ec31a85c6868b126401943398c562dea17bcb790492086c3348c4f02460bdc2388621078a18ac0148ca285ef0bdc1248173026e04e4133803d04120b5433e42f78cd2313c091833916ca00a45fb846508e22fe45fe85cd18660bdc93e4339989e2de4065821b0cd2092409181bb038e30246228029078a0efc1b38c470b863b0417bcf3d1bf10b5625b80f6854b04445eb40fb852203d201ac0351b2a03ec70a42a1878a41141e140bf8d52276a054c03d03fe02a405f817484ff2f24800803704db10640cf8fa68417390c425847c82273ba421783f50779026604c811283d70f4c08341e18436065c04a80af08a6098c13683270a5606740efc26d04260c9c23c8291096614a20cbc09f015e114c131826d064e42ca057c09f04c609b40cb832700fa02bc23785290bba31a40f08c5883ab19e41904197832e11a403e8c58832f11d42348c6b0d9e09b4131846908ea3394181906b0d96339a0c5c2d9031502a607380ed01520ce2025c04b188e1264627403386161df4019416b88ae065c131826d064e0bdc29482050bba05ac23a8ec102a60584020827f02f344640bc416b84da098c193852903be12cc1368263064e14a42ee85fb02d6077c0cb86b70d0e075423d807d068e0d141fa8ed283ab0ee480682a082d7098c136816b064e14ac0ea847b02a7177c0a941df84c606741938fcc832f098c17b820503be0d240cb80a52185077e17b8197014a098c24181df03aa0a9471b82630f3102be13180ae832f0bdc1028197069207ac131819703b638dc6c941eb832e076c13181eb05ee0814105834905aa11e21a4c67b1ce2027c73342d58a4e07420cbc263237a0d2417b8d8302c217947fc82051d82098c0f7838103d2065c193826d0c1e119c33d85290b5e1a8471382d50776446443f88ff1b820f8436987d90eea3f7445f434984c6430a052c0451b05001605280048327064c00241fb83f600120e4c1c90009042e085800485e30bc4002408381060012065c0cb00090d0e28a800485d70bac002425384a6001219fc51300090b7e16f800484eb09d400243398f9e0012198cde700090cbe6e28004850f0a1c002412f825e0012152c2a50009085610a80048657469c00243299b9a00120a9c15300090c9e78d800485830b04002421f843e0012192c83300090c863b18004863f37a4002431da132001218ccbcd00090c566f980048447088c00243058f560012181cf4d00090c06409800485ff2f3c00242fb9dfe001217bcf1900090bd676b800485db1e6c00242d18f6a0012158c7bd00090a8e3d280048523378c002428b9afe0012136c5930009099e2d1800484c71534002425f8a96001212ac595000909262a880048487165c002421b8dca0012109c5a7000908362d28004841315fc00242058afa00120c7c13d130502660f581e90132)) (q (ReplayFast.packedGroup 6 0x30608b8fce815302f412a8de50426381c13b90fb017a130c8c281cf1bca371c10d867b00ca000410880a9011e1d940768178811f09dc315808f00ee0d2a054c11d023e045c6e38065042205444df862b018e0304017831f01520e5a063c6bb08e200ba05ec6791c0d012e0258b78814f048c04f8292814b1d3c389409f8bea27d2044cb5f002101ae11f898280d30d9404483c2804b1a9c5cf401984aa0064012820508ca084a012c01904aa0814012846d04250096012800104ee01a41414025840a006412a846b0425006613b822302be00940e48e6b003100960df8471037e11cc000927280330c141028d7d00b211f2000c20504aa084c13b809f08ca09dc04f860b014a38ac1ae889d082e095410281c904260064000821b01ca10bc6a088c6800309dc04f860b0392000416986e8800309dc1028255013e0294109824903920a1c1e2889d1c561d940008489092613ac6d483411a8219a44cb8273004a1e346af8db5188d00660e486450bc618fc2d882051afa09dc04f80a5113a01ac71580010492029c00c800b050e050c05e80e7002e1ba205ec2fb0b6e0f12053c277040a027c2448201050d029613b80a5013e11ac0df40a584ee0004703809f08da06fa000c09f000201a204fc3051d12088a04dc09b004205cc4ab808717cd026e5828115145e08240108957060203f406d4073973201cc3e58dc080e701cc13b813724e6026c152825c813702047338f3d039502560b9815b0ed22fca042c255041501f611e82f880d307247f8828a809f008403286e880871a9c51a4021849204ec021809b00ca004c010804f1d020fc40df85af1d0e0214658404f8086026c010813b00261ae41238085196900860df80210276010c04d807d0026013c8e280ed043a0fc43d38e810d7233d40c4846f1b25008602180950041011e1f881eb08610086021809f027601f40108047014a1ae403440a5808601f40328ee30c9e1b247138fef014d011e09d8043013601f40278065017a0fc47508e810692388435c81d08043010c04f813b013601f4009804f0042011c03480a502d2261c01640a587e2402c8f1406997862f043638bbe808f04ec021807d004216b404f841112d2029c1a9862f1921010e023804307623b8c43081ef059e07b2021c043014a01a42408f0f01f5029609d86b880d3010c2408047037e01a40f48ed51a7a010c69c80fb076e3cdc09d806501ea0824052812f02ed01a602380431a7203ec1db8f37037e04ec03281d705f601a48088ba10082031c227811280d303ec0eb82fb00d2011c0218d39076e3cdc09d8065036e214c07a8d830c9e04be09784bb04ae0ba40aa412f837e011c09d80650f0a0b448e281a5018d03ee023813b03de07b4022813f00d22e840db40478906010e02180fb0276011c1dd812e808f06fc0b58065008603ec09d808101ea0824899828f02c2010402382d9018d05ae02185df08f503ee09d8021207611ec0f7804501f5010e09d806508ce05ac81d86b9004207bc0f68373051e2a1c771804282d704ec0b5812f825e081a0b5c46700ca0eec1d89025051e38ac2f0813b18aa05f45cc86bf190905560c6807317322a0a063c0c7029703b488c413b80ca052c0aa83bb032e04ec1904155829601940cb826302a901f61dd807c8297098c0f091bc8207103c3fc40c78436031a05ec103029602f405c89e8829705fc081400f937e003a017c2d9005d04ee6dc85df063d00be52c802e81a703bc5c58d86801b2dfc10d813b02e6082409c8137001a095407a80d3004e12d4128413b8272049415582a7077e0d9c1ac412586b6009c2418f151bf1034e06580d302e60d62069c20901a603dc1ac40af88da11cc23b825f0a6a0194334862b0276004c39c917b04d602ec0658bb118b20ac45f48c0b024a142c0578183149904ee23984770cd2048c05d410180ca0844065830281f33fa47f686b481772ec462e8e6d18ad02be26f815702b236744c54065815e086c0808a3f02be040410d813b16660194353816b017615ec0a580f301f2019410d8acd0cc63fdc24687e5082e1c846b58296829744bc032413b80ca086c0b582b513c2040610d806502d60ad409d8f5f020244bc87f87ed07ce03e43ba89c113b642ac1d9413b843601940b582b5015e429c08040af815e45444478065815e004c09d80af002604bc0a583ad00c9052e057821b0026052c058812f0702036c528817513ea004c2bc832d002105d606d8b35164210ec4f5416b82ea019409783ad015e223a09dc09b097901960b5814b016209243c2809b043602bc327831d0412081409d82e105c60bbc1728b9900ca3b04241416b8296092404d87850c4205ac24184bb1ff219f20bac17502d6114c10d82930b1a09bc484417584360a4c057804f11560f9c34a88d082d7092404f860282830b640a041639206040c45588bf052615ec196415f849206fa0a0c19511b900b6112802c815f09240a080af02ab07bc0a9c457090211ec0228152815f09241938095015e114c7e6819d03aa077a0a0c24905d6076c124819d237a086c310816b077904f60fc8a4c8217055c4c540db8216004a046c08d063207ea060c041008a0ac2044c4150361021e0da831b02b20552042c539121101362ed821b009901ee3538ec8809b39c4311404984aa12fa01cc3a71c5d) (ReplayFast.packedGroup 6 0x194883802308da095434f84730006130c33b8bb320b2240a011c00300ca008c22d9117220e41640018065004611a422d91170516441c1688003120619dc5d940238006019488382a28037000c032917b00b609ac050845704be181200bc25f16ed005639282b28023084400c888c801b025c045801a8017103c10a40038016005c001820900d200c410d820d005e00440278211074a459c0538b4e8017011c00b83210cf2020a001c01704aa084c001846b0062013c0348211043611dc330867b004e0bc40088403001a002c00d861b0c2e19e46798023026e03cc307853500920e84025868d062e1a8400a8f11214d012e10883a10db21f643ba90368093198412a8213001a002c00d80170006186c30b867908d633cc011867b004e0bc423b8139016204dc07986210c1e14d410d830100d200c453a8a0b081e3c4446586a10e5a0c5c390868d002243bc17389a880170954109800308ee04e4180804f00d20844127803d0095000e12a8213001a005c180804700d21984001800b0122078c0f2804901f6440a006c255020a124484381368007005c12a8213001a012404e846d1b8e000c073867700ba005c3348123060e1e2c3c08047009a2f6c63b8c63188631ac24c8050809b2f640298c488007005c12a8213001a0124236804700d212dc096867d00ce013400182dc80cf005c00684b70cfa0954024812d042611b46e3809d0602011c034806701f23e047f48c55192236cc53a86bd018d019e02380038586311c00b866902460c1c3c68d5f175e000c3798c6a809b005c334812304aa084c2368047009a0b0c6338c6d00062ef2026c01704aa084c2368dc7013a011c0348f811fd232446d9821714e901260238137096a11f2006c6610036005c12a821300d20134024867d08da116409c806701de470c12a8213009211b409c8125002e19f4034845900ce0b7410d804f042215b407b8147079609dc0068047002e19a402780690422048c1a082af0be218543e0878f060d019e2de86410c76074a026c255002e3dac330801b0436084c1808047009e01a410881230cee009c1788c6f03ca0274033804d01de02245d98a7505260e9c34a809f169d013633b821b04aa013c1fa856d0a32051c2758e59212e216412590190541011e00b806904aa19840b08ec11bb611442ef85e50cfa011c1098473004e04dc09c82f1020a12dc00d80ef1c7231fa023c16100d211442ef8565041a011c22b82eb05be06ac0ef404782c201a422885b10b5a1ad410685df1bb6066200bc01704be115c19082eb067e0c9c160813b1d2a0b7c08880910356351200bc6e9009e01a43308031008e06c40d781450822005c02685af1ce2199c1668f7904e2399c6d98ee30c9e013c0348211006204bc0ad810c809b00c4027804703623b8c3278661035e10440a2869d00e201a41088027009a04dc09c815500fe034c258842f075e0f7c16580730129019e44e805d00910136018804f0362005c77180270582013404e8661035e10440a2806900d6019c7608e99026a0fc4753406b809e01a4108803102b1019e21f80671b65013604e846f17ae0122023c071009e01a412a804d013a011c06b8173004e0c9c160806b0782064c643863705720b7c05184491d3211bc44e8db280d705cc34c8210808f013404e806904aa16bc7108e711dca020408482b919221ad4333863701ce04b40238ee3061e039416685e7085a191c721846d03a1011e1f8809d009e041c023918907820f1c1bf404d80e201a40278137027201ac0658ff90b5e01f4042820f08d6013404c80ab02e5032e06580d79dc601ee35c807b18a9032e034804f02e6009c04c406b80e201ac3278ee31ca901c6034866104aa08241768329238616bc013406b809e3954771817300d60afa034c2550cc200c41028303037a0b6c00c80cb01ae068c09b811100d2119423584bb08b23dbc73f80dd05a60a1c0a3814900e2083c09740718d6a1ba408782a7055201c42168332821f359419d83af06f10376275828680d3095418181a3026e0444330820505b6035c06e8489009201a4225810f0cbe196c42c899f1061043e33082550606081416d80d70912012406e81a3026e04440348ff9019611c40188019037a043c0acc261025f282453c80fd14f9043e12a8303040a0b6c06e866101ae068c09b8111091201240348ff9004e11c437481191dc633f2034c2051ede11f433b8e191dda189c73583170c3100c680881590aca013c1218123097a416c909810f20260d0c260809d08de11a413f8069025e11b43748be90cd20c1c3c68d5f189631740188c5682b3013c18084bd20b6484c0879013013a01a40978c4482ab0554027815d027704ec240847b0bbe05640b0829082b305641808155009e057634e913282b30a14143415588f60c940b0913282770c9c74a412f84661e9c0d841138032084207dcfed0cf9039e09b913105a1039635c8db30669031e631849b177101560108054815b00f44b380e680a317dc02880ac8183448c7ec40458076011405ec69d045902a60ac815d122100be10d801101fe01944978403133238cc52640019c0e02a423580bd21f609dc70381cf015238ac20b80c10cf6000403280ff005e0b646b5811104a60682017ce0708ce43ec0008211074e0844017845701da03bc01e824f0335))) (q (q (ReplayFast.packedGroup 6 0xc00f8209000e006c08b811f0002086c03282110022016435d91ef20c211f400b800303fe02cc3eb401f8412001c00d811d022e086c03289bf0789006e00386630022130c2368003000e00446b380650cc6095426284910436084400d906101da03ac10f8017802e0f2a00dc003000e359c3318e530436006c17a82bd07a60bf200dc00300ca08445ae801502c5000600880070cc6000423584c2800300440038117023a086c000801f0006019423b8211041a446400d89bf01d9007e00180010436001c08e811700ca004423b83c5041a26fc0a5400180060044003821b023a045c03288dd120600041e28003000e083433d89bf01da0b144128bb28003000c032821b0422240c003811f0cf6000c0328011002a11dc307825f08e2004c118803320ce000200bc25f0d3900460038d670006086c00880070cc6019400b82b7003e408490180a1222e440416c83c50cf616f43cc86811b25007e00f80070cc6115c198401f802e001c3318255003e19ec01181c908ce38f2011c003002e007c33d801300ca08442a08023002e086c003806502a20f0c0d880ce8047000c10d8007002e019410882ad056e198c1688c5b0bd20f1200fc0070cc60194748867d0906084407a80451b05005e0df8003003e008c003866304aa019410880270fb6005a013c0030a8246f40094017803e005c22b80070c5e0194108801f0046120c74e821b004e047401682bb02ce00a2016c00309063a745be8bb718e230e4144802c8053000c0098065078a33345cd8c8f178e0a2409480c8804f001c33182d08047000c032801f002e11a402f91170516084422b8013000e385c07c85410d4e32d200bc003000e198c0328016803f001c331833108de000c032867b08ce072410884570026150401780650422062c7548191017900460038663002217f419840118006001c33180650022181c00bc48111b2130a008c00304360044003866304aa019422c80d9097e09a471283c30466038a008cd67000f086c0328011002e08441928006802300440148007002e29cc52f83a51cca340401840118022008c01490370eda1c8485c8007074e007c201802680733c8400940238052001c008801f1672151c0114031800601942068f31002639d40d490e08053000c0038031083200a41d284290ed6343c201801700ca3e6c00981a900721a842978047113a0a82023c37b113a14ba018c029000e0e94214876b1a1e007c201801700ca0f0c01880bf007306b436e40318006004c35c85b9046d00a6003801f13c1005e003801f0052005c4f04029802e29cc0328113002e14d40038011003e2ce4011c15722c21c643908829003208ba00bc0170022001c01183a50bea29ec01883ff005100c600b801100460e942fa842907ce1db4390900714f600645674029874a10a41f3876d0e42401c00f802780320bca011c065126e01940894017800601247cd8007003e019449140118526000c003801f1156000c008840300ca00543fc8908802b000c01c4011800601940084007800e06fc001800704aa006410d80310201001e10d802300ca005c1088047009a012c00a8027000e19e413880288097000c04782268053000c01480650422005c025404d8006011c0148015004e01941088023002e0f1400382710cf2012e93980318062012612f8012800f000c003845b01d2446475e890308a211f42fc8bb2808f000c0148535002a01941088023002e095410480c315be037c066814d0cf2011c1c083c5137e059422d847d08a2097c2d8801309da15b413e84b717120122023c0150cee19e401180c3019a082456f83f900ca084400b8047137e116c23e8ec1157e0b5a023c003002e0194327816723d62e2466f40298006005400b80650cf2120444e8211237a004c9398030802b000c032801700520c8407a833105a20824090920102e20052012c003078608cc35c81b1004a01dc07040298006086c032821104be004c01880170052009c03192728053000c12f801300ca084412a846b098637f40308029008e012600188be8053000c23584c304aa37f4030825f0052282c001801300ca0844023c183181100a60328211002e1f2a013c0030cbe16b400b8ac514ba048422840238046197c0138fe90c2e19f2013c0230cbe095422c8e3c8047086c001801704aa009c011867b0cee011c24185e50052114409084c4808f000c0328211002e0834025825f0026011c0f38909117e240c0ec88aa808f000c12a821f07ee417c8b540238006005c013806504220954023820d0092435c076909b04e2012c4df8491200a19e45c492730045012e1e2801a8093000c88c8903189e12745d74047800601941088017008e012c02481e716f2312c0e681628093000c03282111d6601240b68165002644cc392828d188a0cdc2a080031722070c0a0404b800601941e2864f02ce32ac0c08dc080933acc0b68308808f000c017c0ff01d9009e03280270032282c0118a5f239224da013c01914e5008e00188d08037000c327816719562e3c0ad80771b81005e0018065220e006c00b821b0026008c23684c300ba095434f8211004e00bc018cf9b038900be23b8280804f000c032910704aa008c236869f0436006c00b8013042211dc261832f0922017401391b51812060c03283c5043e061450540278006) (ReplayFast.packedGroup 6 0x97c015805f0b5218040df800b000629342a38005001219aa00bc003037200a401f803d006e0124025903f0686006a003c007002e1774340924d0105005e01480070d721a0432780171dde40fa00bc029000e193c1f786b90d02000c1b78bc906d6425a003c003005206e400b801b08220074135800717920c4c1d7837704ca17ac03c864e803b00a40018017003617043274017803a097c796800303720b2400b401d80521044683864e8037157c0058042801b447444780da800b002c00e8003800600a408a801b0051000e01487a70372000c002804900b20132002c003000a00a451b81b9037a349c0a38286800b00a451b87a7033e06fc00684730009000e0018029082a3424028400380521e9c08a821d082a448451b81b9007a0124017803b00a6008c012803900062eea012c0290f4e06e451b803d00921054890802f007601e481c8d670049014e0148a37037201444bd80792072009604180250641014604d8028809f0c3486e8ba68017002c014404d889a0a2a005c04d00160152026d1670016004a008c0b70021000e001814e8097000c4824009801239c2024c00322b5011e0018e12808b000c8e2403f80061ce2009c003002500f60018e34807300244264035a2320042019c00322f500be0019202805b000c6ca402b80060282011c0090b5d00760048a548023000c01680330042084401c800304aa00cc016802104222424008811505f60fcc01f802f013622fc6e0813f02860e7c207859101fa3dec015890a8023000c0198909005a008410880350022008c346864f01a200f2008c003006622ac0168021042200d412f801112163b8c6e0809b07d60072011c003006600b40108211006a0114771802321b223e2022c003006600846e080928047000c019802d0042084477188f90726316c004800300663b8c259890f0232008c4688613195d004612f8010807b3b8c47c403380660a4a01cc547121100d600184248067002412c402d801200b43748003037a01544858541004200d41c083a91b82193c08d8033022a22fa019c003006500d6001841100423b8c8888dc10c9e00ce0b9888917e500b600181bd024d00a600486e880030004864402784be0a62012c00117ad008e0008e26803f097c75b401784be382a004c003003e005c013821b00122ce451f80fd0026035400bc065004e086c4b6802704362784013821b002e055c59c40178006095400b821b004e008c0128b19000201940148b390756108c2bc854717d2111c5538bed03ee02e43918ba9041a1e5c076802d093e19ec2b68bef09ba1b2c27d402d84aa110a00bc023004e086c58c800100ca00a41d580030436009c0118b19000201940148b390af200d400b80b1015a00f40fa8643235a023438f83dd147d005e01a8065004e086c01480250002005c05c90c7154d005e10d80271672151c016857903ea2ec439187970006005c12f8032806b000c10d80271672151c0168579004a0194599822f193220d45d88723002e097c3cb80339772004c365855c805b0954001821b004e0194181822f19322eda014c173049a193c6ff8bf2804f095408080270c9e00a4032802d041202d40b9808717e500b6180802c806307745c1402f80ae3b4417a4027804e00b4014800107560c0410489f104be151c122402d8006004c0148027005a459c52680c507c20c544f8402d80060e9400980270002100c03a82c701fa08ac11a868d02f621945178a1507563c92014c00304aa0f9c080802904be069a014c255000604041f381a704aa0c0c0138101074a00947e480290a8e2934200907b168500a6193816f18b5009e011802713b609540808023053a2c92013c2550412084c12f807a804b000c01188f904360a4c01288ab004e22fc1958fc911e201b4009402780060094455820900ca22648b383010025009600180651132008c47c821b05260e940128fc91212040c45f40258006086c149806500722262011c003069a008c6d2801280470d3412f8457002e471c0ef401f84aa040200dc31b0033021c010919e802f1884000401587de21b2008c003024d003e054810a800f000c8bd826a8003000400382551966198c71e8205002208840038001215200640328027126d000600386630002003c4048d6a801f000c0038001056e086c03282110022045c08e801508ee003c33d85e90035003e0038209001d0056003811d022e000410d8d6f00ca08440088e17041a190412f8015001e001c032801702620fd400dc3c50095005e001801300ca009419e40158006001c15b8065042245ec71480a1220200d413a83c5003d000600180650422004429a80070cc6095400d80f3023e005c076801507020004037917b08da097c13584bf0026121406088bf026629345da8bab0256291c2bb84df0a120292000c003000e004400080150036047c011825f002649cc71190b0804701940148210802b000c003801b023e000410d8065002e03b4108801100460054014c25f004d005603286691c0e3a7488c80150175009e001801322ce282a011c0030022019410880070cc6000410d801b023e005c076801f023a480c714834705ba19f200fc065015e012a00bc003000e006c08e8117023e000410d80650022007c00b82bb056238a4770800300ca08440b3825f0302381c0648012802f)) (q (ReplayFast.packedGroup 4 0x6fc0238034800f06fc014841522421e9c0008003045a001417d81b9006a01140168041063e06ca002c0050052000c17d8018800b3b8c014400380020014014800700063b8c00d40038052000c008800b000e00043278030800f00a40dc811502e600a451b81b9027e1e9c030800703660ea400983ef022a013c91e8880800f0004002c25f02a5000e0dc81728003001406a80010006001404b81b901e2146400f4003800a097c0018001011600a400381b900120fbc00a8fd3076a35d434c40058016000c0008029000e001400781dd17e6002c0148003000e0004002800f001a04f2007c3ef1fa6006a002c02900060004006800703722f24007817307de001400d400f800200a40dc83b5001a05ca002c30d052a40fa000c1b9006600a40038003002e000400290510036444c12f8f2c800b002c0018007002e00140ee800908ee31e43098a0a8003002c0018007002e0014000801d08ee003c0ee80230c2632ea011c00b0006282a007c0170002000c003800f00510076003802900060024007d05100350026005802905f6000c5268547000e06e40044001801600a400b82fb000629342a380070372097c000800983ba003c6034001837200cc0018029002e001c828911307de000401d8a1f0622009c35b40018002000c0dc80332226) (ReplayFast.packedGroup 1 0x290002015412f80010042061a000c00104be004c002888e800300a400182fb000a06e40038001045a))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok27769 : (runProg 6 (evenMask 217) (s27769,get4 s27769 0) p27769).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H3_R1_H1_R1_H2_R1.H1 := by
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
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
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
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z147 := (m.upC 3 0 [2, 7, 19] (by decide))
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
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
  have Z256 := (m.upC 5 0 [4, 13, 37] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z264 := (m.upC 5 0 [1, 13, 21] (by decide))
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
  have Z302 := (m.upC 6 0 [7, 4, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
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
  have Z357 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z360 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z465 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z466 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z469 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z476 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z479 := (m.upC 9 0 [1, 25, 41] (by decide))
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
  have Z517 := (m.upC 10 0 [11, 14, 2] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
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
  have Z569 := (m.upC 11 0 [10, 9, 43] (by decide))
  have Z573 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z574 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z575 := (m.upC 11 0 [10, 27, 43] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z580 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z581 := (m.upC 11 0 [9, 27, 43] (by decide))
  have Z585 := (m.upC 11 0 [3, 27, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z601 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z607 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z611 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z671 := (m.sepC 13 (by decide))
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
  have Z724 := (m.sepC 14 (by decide))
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
  have Z895 := (m.upC 17 0 [19, 21, 1] (by decide))
  have Z898 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z900 := (m.upC 17 0 [21, 25, 1] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z968 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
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
  have Z1010 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1017 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1023 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1024 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1029 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1030 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1050 := (m.upC 20 0 [21, 28, 4] (by decide))
  have Z1056 := (m.upC 20 0 [22, 28, 4] (by decide))
  have Z1057 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1076 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1082 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1083 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1116 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1119 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1127 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1128 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1131 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1139 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1142 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1143 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1144 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1145 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1146 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1164 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1169 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1170 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1172 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1186 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1187 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1190 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1191 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1197 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1200 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1260 := (m.upC 24 0 [25, 28, 8] (by decide))
  have Z1261 := (m.upC 24 0 [25, 28, 56] (by decide))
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
  have Z1316 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1325 := (m.upC 25 0 [29, 17, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1328 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1333 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1335 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1336 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1341 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1344 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1345 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1347 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1348 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1349 := (m.upC 25 1 [27, 9, 57] (by decide))
  have Z1350 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1351 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1354 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1356 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1357 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1358 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1359 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1370 := (m.upC 26 0 [27, 10, 58] (by decide))
  have Z1375 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1376 := (m.upC 26 0 [24, 10, 58] (by decide))
  have Z1382 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1384 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1385 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1388 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1389 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1390 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1391 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1392 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1394 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1395 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1396 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1400 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1402 := (m.upC 26 1 [24, 10, 58] (by decide))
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
  have Z1417 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1418 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1419 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1420 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1422 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1423 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1424 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1425 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1426 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1427 := (m.upC 27 0 [25, 19, 11] (by decide))
  have Z1428 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1429 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1430 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1431 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1432 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1433 := (m.upC 27 0 [19, 11, 59] (by decide))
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
  have Z1473 := (m.upC 28 0 [30, 24] (by decide))
  have Z1477 := (m.upC 28 0 [24, 20] (by decide))
  have Z1483 := (m.lowC 28 0 [29, 30, 24, 20, 12, 60] (by decide))
  have Z1484 := (m.upC 28 1 [29, 30] (by decide))
  have Z1485 := (m.upC 28 1 [29, 24] (by decide))
  have Z1486 := (m.upC 28 1 [29, 20] (by decide))
  have Z1489 := (m.upC 28 1 [30, 24] (by decide))
  have Z1490 := (m.upC 28 1 [30, 20] (by decide))
  have Z1493 := (m.upC 28 1 [24, 20] (by decide))
  have Z1499 := (m.lowC 28 1 [29, 30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1502 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1505 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1508 := (m.upC 29 0 [28, 21, 13] (by decide))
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
  have Z1639 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1645 := (m.upC 31 1 [29, 27, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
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
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1798 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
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
  have Z1871 := (m.sepC 36 (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1912 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1936 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1940 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1967 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1970 := (m.upC 37 1 [45, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z2015 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2021 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2023 := (m.upC 38 1 [46, 54, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2026 := (m.lowC 38 1 [39, 36, 34, 54, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2045 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2046 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2051 := (m.lowC 39 0 [38, 37, 35, 47, 55] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2090 := (m.upC 40 0 [41, 44, 8] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2150 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2152 := (m.upC 41 0 [43, 57, 9] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2158 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2160 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2197 := (m.upC 42 0 [43, 34, 58] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2199 := (m.upC 42 0 [43, 58, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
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
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2231 := (m.upC 42 1 [40, 58, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2246 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2252 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2255 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2258 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2261 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2277 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2286 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2297 := (m.upC 44 0 [45, 46] (by decide))
  have Z2298 := (m.upC 44 0 [45, 40] (by decide))
  have Z2299 := (m.upC 44 0 [45, 36] (by decide))
  have Z2302 := (m.upC 44 0 [46, 40] (by decide))
  have Z2306 := (m.upC 44 0 [40, 36] (by decide))
  have Z2312 := (m.lowC 44 0 [45, 46, 40, 36, 60, 12] (by decide))
  have Z2313 := (m.upC 44 1 [45, 46] (by decide))
  have Z2314 := (m.upC 44 1 [45, 40] (by decide))
  have Z2315 := (m.upC 44 1 [45, 36] (by decide))
  have Z2318 := (m.upC 44 1 [46, 40] (by decide))
  have Z2319 := (m.upC 44 1 [46, 36] (by decide))
  have Z2322 := (m.upC 44 1 [40, 36] (by decide))
  have Z2328 := (m.lowC 44 1 [45, 46, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2331 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2334 := (m.upC 45 0 [44, 41, 37] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2338 := (m.upC 45 0 [44, 37, 13] (by decide))
  have Z2357 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2364 := (m.upC 45 1 [44, 37, 13] (by decide))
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
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2467 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2473 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50] (by decide))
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
  have Z2576 := (m.upC 50 0 [51, 48, 54] (by decide))
  have Z2577 := (m.upC 50 0 [51, 48, 58] (by decide))
  have Z2578 := (m.upC 50 0 [51, 48, 34] (by decide))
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
  have Z2637 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2646 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2660 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2664 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2666 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2667 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2670 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2673 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2676 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2693 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2713 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2714 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2720 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2738 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2753 := (m.upC 53 0 [49, 37, 21] (by decide))
  have Z2763 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2764 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2770 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2772 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2773 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2776 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2779 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2781 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2782 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2784 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2785 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2786 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2796 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2802 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2805 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2816 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2817 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2819 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2820 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2823 := (m.upC 54 1 [55, 38, 22] (by decide))
  have Z2832 := (m.upC 54 1 [50, 38, 22] (by decide))
  have Z2835 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2840 := (m.sepC 55 (by decide))
  have Z2841 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2843 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2846 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2852 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2862 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2867 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2868 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2871 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2877 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2889 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2908 := (m.upC 56 0 [58, 48, 24] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2927 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2933 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2939 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2950 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2961 := (m.upC 57 0 [59, 49, 25] (by decide))
  have Z2962 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2993 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z2994 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z2995 := (m.lowC 57 1 [56, 59, 61, 41, 25] (by decide))
  have Z2996 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z2997 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3000 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3004 := (m.upC 58 0 [59, 62, 50] (by decide))
  have Z3005 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3006 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3009 := (m.upC 58 0 [59, 42, 26] (by decide))
  have Z3016 := (m.upC 58 0 [62, 50, 42] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3045 := (m.upC 58 1 [50, 42, 26] (by decide))
  have Z3046 := (m.lowC 58 1 [59, 56, 62, 50, 42] (by decide))
  have Z3047 := (m.lowC 58 1 [59, 56, 62, 50, 26] (by decide))
  have Z3048 := (m.lowC 58 1 [59, 56, 62, 42, 26] (by decide))
  have Z3050 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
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
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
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
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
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
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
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
  have Z3984 := (m.poolC true [7, 14] [32] 0 1 (by decide))
  have Z4028 := (m.poolC true [7, 42] [32] 0 1 (by decide))
  have Z4043 := (m.poolC true [7, 61] [32] 0 0 (by decide))
  have Z4044 := (m.poolC true [7, 61] [32] 0 1 (by decide))
  have Z4058 := (m.poolC true [11, 19] [16] 1 0 (by decide))
  have Z4066 := (m.poolC true [11, 22] [16] 1 0 (by decide))
  have Z4073 := (m.poolC true [11, 26] [16] 0 0 (by decide))
  have Z4096 := (m.poolC true [11, 41] [32] 0 1 (by decide))
  have Z4099 := (m.poolC true [11, 42] [32] 0 0 (by decide))
  have Z4100 := (m.poolC true [11, 42] [32] 0 1 (by decide))
  have Z4108 := (m.poolC true [11, 55] [32] 0 1 (by decide))
  have Z4113 := (m.poolC true [11, 61] [16] 0 0 (by decide))
  have Z4114 := (m.poolC true [11, 61] [16] 1 0 (by decide))
  have Z4115 := (m.poolC true [11, 61] [32] 0 0 (by decide))
  have Z4116 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4124 := (m.poolC true [13, 14] [32] 0 1 (by decide))
  have Z4125 := (m.poolC true [13, 19] [16] 0 0 (by decide))
  have Z4168 := (m.poolC true [13, 42] [32] 0 1 (by decide))
  have Z4182 := (m.poolC true [13, 61] [16] 1 0 (by decide))
  have Z4183 := (m.poolC true [13, 61] [32] 0 0 (by decide))
  have Z4184 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4190 := (m.poolC true [14, 19] [16] 1 0 (by decide))
  have Z4198 := (m.poolC true [14, 22] [16] 1 0 (by decide))
  have Z4202 := (m.poolC true [14, 25] [16] 1 0 (by decide))
  have Z4206 := (m.poolC true [14, 26] [16] 1 0 (by decide))
  have Z4208 := (m.poolC true [14, 26] [32] 0 1 (by decide))
  have Z4212 := (m.poolC true [14, 31] [32] 0 1 (by decide))
  have Z4220 := (m.poolC true [14, 37] [32] 0 1 (by decide))
  have Z4228 := (m.poolC true [14, 41] [32] 0 1 (by decide))
  have Z4232 := (m.poolC true [14, 42] [32] 0 1 (by decide))
  have Z4240 := (m.poolC true [14, 55] [32] 0 1 (by decide))
  have Z4246 := (m.poolC true [14, 61] [16] 1 0 (by decide))
  have Z4247 := (m.poolC true [14, 61] [32] 0 0 (by decide))
  have Z4248 := (m.poolC true [14, 61] [32] 0 1 (by decide))
  have Z4266 := (m.poolC true [19, 26] [16] 1 0 (by decide))
  have Z4290 := (m.poolC true [19, 42] [16] 1 0 (by decide))
  have Z4292 := (m.poolC true [19, 42] [32] 0 1 (by decide))
  have Z4306 := (m.poolC true [19, 61] [16] 1 0 (by decide))
  have Z4308 := (m.poolC true [19, 61] [32] 0 1 (by decide))
  have Z4362 := (m.poolC true [21, 61] [16] 1 0 (by decide))
  have Z4364 := (m.poolC true [21, 61] [32] 0 1 (by decide))
  have Z4414 := (m.poolC true [22, 61] [16] 1 0 (by decide))
  have Z4416 := (m.poolC true [22, 61] [32] 0 1 (by decide))
  have Z4446 := (m.poolC true [25, 42] [16] 1 0 (by decide))
  have Z4462 := (m.poolC true [25, 61] [16] 1 0 (by decide))
  have Z4464 := (m.poolC true [25, 61] [32] 0 1 (by decide))
  have Z4472 := (m.poolC true [26, 31] [32] 0 1 (by decide))
  have Z4492 := (m.poolC true [26, 42] [32] 0 1 (by decide))
  have Z4506 := (m.poolC true [26, 61] [16] 1 0 (by decide))
  have Z4507 := (m.poolC true [26, 61] [32] 0 0 (by decide))
  have Z4508 := (m.poolC true [26, 61] [32] 0 1 (by decide))
  have Z4528 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4532 := (m.poolC true [31, 42] [32] 0 1 (by decide))
  have Z4546 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4547 := (m.poolC true [31, 61] [32] 0 0 (by decide))
  have Z4548 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4596 := (m.poolC true [37, 41] [32] 0 1 (by decide))
  have Z4600 := (m.poolC true [37, 42] [32] 0 1 (by decide))
  have Z4614 := (m.poolC true [37, 61] [16] 1 0 (by decide))
  have Z4615 := (m.poolC true [37, 61] [32] 0 0 (by decide))
  have Z4616 := (m.poolC true [37, 61] [32] 0 1 (by decide))
  have Z4665 := (m.poolC true [41, 61] [16] 0 0 (by decide))
  have Z4666 := (m.poolC true [41, 61] [16] 1 0 (by decide))
  have Z4667 := (m.poolC true [41, 61] [32] 0 0 (by decide))
  have Z4668 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4680 := (m.poolC true [42, 55] [32] 0 1 (by decide))
  have Z4685 := (m.poolC true [42, 61] [16] 0 0 (by decide))
  have Z4686 := (m.poolC true [42, 61] [16] 1 0 (by decide))
  have Z4687 := (m.poolC true [42, 61] [32] 0 0 (by decide))
  have Z4688 := (m.poolC true [42, 61] [32] 0 1 (by decide))
  have Z4701 := (m.poolC true [47, 61] [16] 0 0 (by decide))
  have Z4702 := (m.poolC true [47, 61] [16] 1 0 (by decide))
  have Z4703 := (m.poolC true [47, 61] [32] 0 0 (by decide))
  have Z4704 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4714 := (m.poolC true [55, 61] [16] 1 0 (by decide))
  have Z4715 := (m.poolC true [55, 61] [32] 0 0 (by decide))
  have Z4716 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [7, 11, 14] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [7, 11, 19] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [7, 11, 22] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [7, 11, 25] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [7, 11, 37] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [7, 11, 41] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 61] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [7, 13, 26] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [7, 13, 37] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 14, 19] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 14, 21] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [7, 14, 22] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [7, 14, 25] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [7, 14, 26] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 14, 37] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 14, 41] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 14, 47] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 14, 55] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 14, 61] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [7, 19, 21] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [7, 19, 22] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [7, 19, 25] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [7, 19, 26] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [7, 19, 37] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [7, 19, 41] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [7, 19, 42] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [7, 19, 61] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [7, 21, 26] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 21, 37] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 21, 41] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [7, 22, 26] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [7, 22, 41] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [7, 22, 47] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [7, 22, 61] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [7, 25, 26] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [7, 25, 37] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 25, 41] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [7, 25, 47] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [7, 26, 37] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [7, 26, 41] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [7, 26, 47] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [7, 26, 61] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [7, 37, 41] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 37, 61] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [7, 41, 42] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [7, 41, 47] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [7, 42, 61] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 14] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [11, 13, 22] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [11, 13, 61] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [11, 14, 22] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [11, 14, 26] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [11, 14, 41] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [11, 14, 42] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 14, 47] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 14, 61] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [11, 19, 61] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [11, 21, 22] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [11, 21, 61] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [11, 22, 31] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [11, 22, 41] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [11, 22, 42] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [11, 22, 47] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [11, 22, 61] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [11, 25, 61] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [11, 26, 42] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [11, 26, 61] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [11, 37, 61] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [11, 41, 61] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [11, 42, 61] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [11, 47, 61] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [11, 55, 61] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [13, 14, 19] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [13, 14, 22] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 14, 25] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 14, 26] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 14, 31] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 14, 37] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 14, 41] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 14, 42] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 14, 61] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [13, 19, 22] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [13, 19, 42] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [13, 22, 26] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [13, 22, 41] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [13, 22, 42] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 26, 61] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [13, 42, 61] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [14, 19, 21] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [14, 19, 26] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [14, 19, 31] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [14, 19, 37] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [14, 19, 41] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [14, 19, 42] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 47] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [14, 19, 55] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [14, 19, 61] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [14, 21, 25] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [14, 21, 26] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [14, 21, 61] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [14, 22, 26] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [14, 22, 31] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [14, 22, 37] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [14, 22, 41] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [14, 22, 42] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 47] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [14, 22, 61] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [14, 25, 31] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [14, 25, 37] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [14, 25, 41] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 47] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [14, 25, 55] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [14, 25, 61] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [14, 26, 37] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [14, 26, 41] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [14, 26, 42] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 47] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [14, 26, 55] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [14, 26, 61] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [14, 31, 41] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [14, 31, 61] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [14, 37, 41] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [14, 37, 42] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [14, 37, 47] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [14, 37, 61] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [14, 41, 42] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [14, 41, 55] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [14, 41, 61] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [14, 42, 55] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [14, 42, 61] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [14, 47, 61] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [14, 55, 61] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [19, 21, 61] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [19, 22, 61] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [19, 25, 61] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [19, 26, 42] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [19, 26, 61] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [19, 31, 42] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [19, 37, 61] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [19, 41, 61] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [19, 42, 55] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [19, 42, 61] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [21, 22, 41] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [21, 26, 61] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [21, 42, 61] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [22, 25, 31] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [22, 25, 61] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [22, 26, 37] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [22, 26, 41] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [22, 26, 61] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [22, 31, 42] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [22, 37, 41] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [22, 37, 61] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [22, 41, 42] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [22, 41, 61] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [22, 42, 61] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [25, 26, 61] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [25, 41, 61] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [25, 42, 61] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [26, 37, 61] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [26, 41, 42] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [26, 41, 61] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [26, 42, 61] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [26, 55, 61] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [31, 42, 61] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [37, 42, 61] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [37, 55, 61] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [41, 42, 61] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [42, 55, 61] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z6301 := (m.poolC false [15, 23] [12] 0 0 (by decide))
  have Z6302 := (m.poolC false [15, 23] [12] 1 0 (by decide))
  have Z6304 := (m.poolC false [15, 23] [60] 0 1 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 6, 15] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 10, 23] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 10, 57] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 54] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 15, 57] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 23, 53] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 23, 54] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 23, 57] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 27, 58] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 10, 15] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 10, 23] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 15, 53] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 15, 57] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 23, 58] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 27, 57] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 43, 53] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [5, 43, 57] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 51, 57] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [6, 15, 51] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [6, 23, 27] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [9, 10, 23] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [9, 15, 54] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [9, 15, 57] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [9, 23, 33] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [9, 23, 34] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [9, 23, 53] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [9, 33, 57] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [9, 43, 57] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [10, 15, 23] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [10, 15, 54] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [10, 15, 57] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [10, 15, 58] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [10, 18, 23] [] 0 0 (by decide))
  have Z7330 := (m.poolC false [10, 18, 58] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [10, 23, 27] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [10, 23, 34] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [10, 23, 54] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [10, 23, 57] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [10, 23, 58] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [10, 27, 58] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [10, 57, 58] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [15, 17, 33] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [15, 17, 43] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [15, 17, 57] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [15, 23, 33] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [15, 23, 43] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [15, 23, 53] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [15, 23, 54] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [15, 23, 57] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [15, 23, 58] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [15, 23, 63] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [15, 27, 57] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 33, 43] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 33, 53] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 33, 57] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [15, 34, 57] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 34, 58] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [15, 43, 51] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [15, 43, 57] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 43, 58] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 51, 53] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [15, 51, 57] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 53, 58] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [17, 23, 57] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 23, 58] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [18, 23, 57] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 23, 58] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 27, 58] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [23, 27, 53] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [23, 27, 57] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 27, 58] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [23, 43, 53] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [23, 43, 54] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [23, 43, 58] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [23, 51, 53] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [23, 51, 54] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [23, 51, 57] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [23, 51, 58] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [23, 54, 57] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [23, 54, 58] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [23, 57, 58] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [27, 33, 53] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [27, 33, 57] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [27, 34, 58] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [27, 43, 53] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [27, 43, 57] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [27, 43, 58] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [27, 51, 54] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [27, 51, 57] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [27, 51, 58] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [27, 53, 54] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [27, 53, 57] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [27, 57, 58] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [33, 43, 53] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [34, 43, 57] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [43, 51, 57] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [43, 51, 58] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [43, 53, 57] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [43, 57, 58] [] 0 0 (by decide))
  have Z7840 := (m.poolC false [51, 57, 58] [] 0 0 (by decide))
  intro h16 h24 h60 h62 h63 h64 h80 h88 h100 h103 h104 h106 h124 h126 h127
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u24 := negOk (f:=f) (i:=24) (fun eq => h24 ((cell (p:=z) (x:=23) (s:=0) (by decide) (by decide)).mp eq))
  have u60 := posOk (f:=f) (i:=60) ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mpr h60)
  have u62 := negOk (f:=f) (i:=62) (fun eq => h62 ((cell (p:=z) (x:=61) (s:=0) (by decide) (by decide)).mp eq))
  have u63 := posOk (f:=f) (i:=63) ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mpr h63)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := posOk (f:=f) (i:=100) ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mpr h100)
  have u103 := posOk (f:=f) (i:=103) ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mpr h103)
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u126 := negOk (f:=f) (i:=126) (fun eq => h126 ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u29 := Z1466
  have u93 := Z1467
  have u36 := (R u100 Z1818 100)
  have u39 := (R u103 Z1977 103)
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have u61 := (R u63 (R u45 (R u29 Z3121 29) 45) 63)
  have u13 := (R (R (R (R Z6301 u16 16) u24 24) u80 80) u88 88)
  have u77 := (R (R (R (R Z6302 u16 16) u24 24) u80 80) u88 88)
  have u125 := (R (R (R (R Z6304 u16 16) u24 24) u80 80) u88 88)
  have u40 := (R (R (R (R (R Z7426 u16 16) u24 24) u80 80) u88 88) u104 104)
  have u128 := (R (R (R (R (R Z7433 u16 16) u24 24) u64 64) u80 80) u88 88)
  have good : Claims4 f s27769 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z4100,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨(R (R Z718 u77 77) u80 80),Z5199,(R (R Z718 u77 77) u80 80),(R (R Z718 u77 77) u80 80)⟩,⟨(R u29 Z1556 29),Z7241,(R u29 Z1556 29),(R u29 Z1556 29)⟩,(R u113 Z2612 113)⟩,⟨⟨Z172,(R (R Z4704 u62 62) u126 126),Z172,Z172⟩,⟨Z998,(R (R Z5410 u62 62) u126 126),Z998,Z998⟩,⟨(R (R u100 Z1869 100) u104 104),Z7495,(R (R u100 Z1869 100) u104 104),(R (R u100 Z1869 100) u104 104)⟩,(R u113 Z2921 113)⟩,⟨⟨Z328,(R Z4869 u106 106),Z328,Z328⟩,⟨Z1200,(R Z5633 u106 106),Z1200,Z1200⟩,Z2189,Z3339⟩,⟨⟨Z518,(R (R Z5049 u62 62) u126 126),Z518,Z518⟩,⟨Z1413,(R (R Z6789 u16 16) u80 80),Z1413,Z1413⟩,(R u109 Z2364 109),Z3642⟩⟩,⟨⟨⟨(R u65 Z32 65),Z4208,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R u49 (R u1 Z840 1) 49),Z5230,(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨(R (R Z1627 u16 16) u24 24),(R (R Z7336 u24 24) u88 88),(R (R Z1627 u16 16) u24 24),(R (R Z1627 u16 16) u24 24)⟩,(R u100 Z2673 100)⟩,⟨⟨Z188,Z4755,Z188,Z188⟩,⟨Z1031,(R (R Z5452 u62 62) u126 126),Z1031,Z1031⟩,⟨Z1967,Z7586,Z1967,Z1967⟩,Z2999⟩,⟨⟨Z347,Z4916,Z347,Z347⟩,⟨Z1325,(R Z5687 u106 106),Z1325,Z1325⟩,Z2224,Z3452⟩,⟨⟨Z551,Z5076,Z551,Z551⟩,⟨Z1430,Z6849,Z1430,Z1430⟩,(R (R Z2458 u16 16) u64 64),Z3722⟩⟩,⟨⟨⟨(R u65 Z68 65),(R (R Z4414 u62 62) u126 126),(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z920,(R Z5278 u106 106),Z920,Z920⟩,⟨(R u113 (R u65 Z1705 65) 113),(R (R Z7412 u16 16) u80 80),(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,Z2773⟩,⟨⟨Z265,Z4784,Z265,Z265⟩,⟨Z1091,(R Z5525 u106 106),Z1091,Z1091⟩,⟨(R (R u103 Z2025 103) u104 104),(R (R Z7683 u24 24) u88 88),(R (R u103 Z2025 103) u104 104),(R (R u103 Z2025 103) u104 104)⟩,(R u60 Z3056 60)⟩,⟨⟨(R u65 Z440 65),Z4961,(R u65 Z440 65),(R u65 Z440 65)⟩,⟨Z1354,(R (R Z5748 u62 62) u126 126),Z1354,Z1354⟩,(R u60 Z2252 60),Z3528⟩,⟨⟨Z573,(R (R Z5113 u62 62) u126 126),Z573,Z573⟩,⟨(R Z1463 u124 124),(R (R Z6975 u24 24) u88 88),(R Z1463 u124 124),(R Z1463 u124 124)⟩,(R u113 Z2516 113),Z3795⟩⟩,⟨⟨⟨(R u65 Z125 65),Z4600,(R u65 Z125 65),(R u65 Z125 65)⟩,⟨Z969,Z5341,Z969,Z969⟩,⟨(R u103 Z1808 103),(R (R Z7446 u16 16) u80 80),(R u103 Z1808 103),(R u103 Z1808 103)⟩,Z2820⟩,⟨⟨Z291,(R Z4819 u106 106),Z291,Z291⟩,⟨Z1148,Z5589,Z1148,Z1148⟩,⟨(R u45 Z2089 45),Z7730,(R u45 Z2089 45),(R u45 Z2089 45)⟩,(R (R u63 (R Z3235 u61 61) 63) u64 64)⟩,⟨⟨Z486,(R (R Z5000 u62 62) u126 126),Z486,Z486⟩,⟨Z1390,Z6748,Z1390,Z1390⟩,(R u109 Z2313 109),Z3589⟩,⟨⟨Z606,(R (R Z5146 u62 62) u126 126),Z606,Z606⟩,⟨Z1500,(R (R Z7176 u24 24) u88 88),Z1500,Z1500⟩,(R u113 Z2552 113),Z3880⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R (R Z4115 u62 62) u126 126),(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R Z722 u77 77),Z5204,(R Z722 u77 77),(R Z722 u77 77)⟩,⟨(R u63 (R u29 Z1566 29) 63),(R (R (R (R Z7295 u16 16) u24 24) u80 80) u88 88),(R u63 (R u29 Z1566 29) 63),(R u63 (R u29 Z1566 29) 63)⟩,(R u113 Z2616 113)⟩,⟨⟨(R u100 Z176 100),Z4733,(R u100 Z176 100),(R u100 Z176 100)⟩,⟨Z1005,(R (R Z5429 u62 62) u126 126),Z1005,Z1005⟩,⟨(R u109 (R u103 Z1899 103) 109),(R (R Z7507 u24 24) u88 88),(R u109 (R u103 Z1899 103) 109),(R u109 (R u103 Z1899 103) 109)⟩,(R u113 Z2939 113)⟩,⟨⟨Z332,(R (R (R Z4887 u62 62) u106 106) u126 126),Z332,Z332⟩,⟨(R u29 Z1261 29),Z5639,(R u29 Z1261 29),(R u29 Z1261 29)⟩,Z2207,Z3357⟩,⟨⟨Z531,Z5059,Z531,Z531⟩,⟨(R u60 Z1417 60),Z6800,(R u60 Z1417 60),(R u60 Z1417 60)⟩,(R u63 (R u45 Z2385 45) 63),Z3668⟩⟩,⟨⟨⟨(R u1 Z39 1),Z4232,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R u113 (R u65 Z866 65) 113),(R Z5240 u106 106),(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨(R (R (R Z1631 u16 16) u24 24) u64 64),Z7344,(R (R (R Z1631 u16 16) u24 24) u64 64),(R (R (R Z1631 u16 16) u24 24) u64 64)⟩,(R u113 Z2713 113)⟩,⟨⟨(R u65 Z227 65),(R Z4761 u106 106),(R u65 Z227 65),(R u65 Z227 65)⟩,⟨(R Z1040 u88 88),(R (R Z5479 u62 62) u126 126),(R Z1040 u88 88),(R Z1040 u88 88)⟩,⟨(R Z1971 u104 104),(R (R Z7638 u24 24) u88 88),(R Z1971 u104 104),(R Z1971 u104 104)⟩,(R u63 (R u60 Z3006 60) 63)⟩,⟨⟨(R u40 Z366 40),(R Z4930 u106 106),(R u40 Z366 40),(R u40 Z366 40)⟩,⟨Z1330,Z5694,Z1330,Z1330⟩,Z2236,Z3458⟩,⟨⟨Z557,Z5082,Z557,Z557⟩,⟨Z1440,(R (R Z6902 u16 16) u80 80),Z1440,Z1440⟩,(R u49 Z2490 49),Z3739⟩⟩,⟨⟨⟨(R u1 Z90 1),(R (R Z4464 u62 62) u126 126),(R u1 Z90 1),(R u1 Z90 1)⟩,⟨Z926,(R Z5292 u106 106),Z926,Z926⟩,⟨(R Z1736 u36 36),(R (R (R (R Z7425 u16 16) u24 24) u80 80) u88 88),(R Z1736 u36 36),(R Z1736 u36 36)⟩,(R Z2782 u126 126)⟩,⟨⟨Z276,Z4788,Z276,Z276⟩,⟨(R Z1119 u24 24),(R Z5535 u106 106),(R Z1119 u24 24),(R Z1119 u24 24)⟩,⟨(R u103 Z2029 103),Z7698,(R u103 Z2029 103),(R u103 Z2029 103)⟩,(R u60 Z3066 60)⟩,⟨⟨(R u65 Z452 65),Z4973,(R u65 Z452 65),(R u65 Z452 65)⟩,⟨Z1358,(R (R Z5812 u62 62) u126 126),Z1358,Z1358⟩,(R u60 Z2261 60),Z3542⟩,⟨⟨Z580,(R Z5120 u106 106),Z580,Z580⟩,⟨(R u29 Z1469 29),Z6986,(R u29 Z1469 29),(R u29 Z1469 29)⟩,(R u113 Z2521 113),Z3826⟩⟩,⟨⟨⟨(R u65 Z129 65),(R (R (R Z4665 u62 62) u106 106) u126 126),(R u65 Z129 65),(R u65 Z129 65)⟩,⟨Z980,Z5357,Z980,Z980⟩,⟨(R u100 Z1848 100),(R (R Z7454 u16 16) u80 80),(R u100 Z1848 100),(R u100 Z1848 100)⟩,Z2840⟩,⟨⟨Z295,Z4827,Z295,Z295⟩,⟨(R Z1170 u24 24),Z5594,(R Z1170 u24 24),(R Z1170 u24 24)⟩,⟨(R u109 Z2122 109),Z7820,(R u109 Z2122 109),(R u109 Z2122 109)⟩,(R u128 (R (R (R Z3312 u124 124) u126 126) u127 127) 128)⟩,⟨⟨Z497,Z5007,Z497,Z497⟩,⟨Z1395,Z6757,Z1395,Z1395⟩,(R u109 Z2319 109),Z3613⟩,⟨⟨(R Z613 u80 80),(R (R Z5163 u62 62) u126 126),(R Z613 u80 80),(R Z613 u80 80)⟩,⟨(R u29 Z1505 29),(R (R Z7191 u16 16) u80 80),(R u29 Z1505 29),(R u29 Z1505 29)⟩,(R u113 Z2556 113),Z3884⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z4168,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R (R Z747 u13 13) u16 16),Z5213,(R (R Z747 u13 13) u16 16),(R (R Z747 u13 13) u16 16)⟩,⟨(R u93 Z1580 93),(R (R Z7301 u16 16) u80 80),(R u93 Z1580 93),(R u93 Z1580 93)⟩,(R u60 Z2637 60)⟩,⟨⟨(R u100 Z180 100),Z4737,(R u100 Z180 100),(R u100 Z180 100)⟩,⟨(R Z1014 u24 24),Z5437,(R Z1014 u24 24),(R Z1014 u24 24)⟩,⟨(R u109 (R u103 Z1912 103) 109),Z7516,(R u109 (R u103 Z1912 103) 109),(R u109 (R u103 Z1912 103) 109)⟩,(R u60 Z2961 60)⟩,⟨⟨(R u103 Z336 103),Z4904,(R u103 Z336 103),(R u103 Z336 103)⟩,⟨(R u93 Z1287 93),Z5654,(R u93 Z1287 93),(R u93 Z1287 93)⟩,Z2212,Z3392⟩,⟨⟨Z542,Z5064,Z542,Z542⟩,⟨(R u60 Z1422 60),(R (R Z6822 u24 24) u88 88),(R u60 Z1422 60),(R u60 Z1422 60)⟩,(R u63 (R u45 Z2398 45) 63),Z3706⟩⟩,⟨⟨⟨(R u1 Z44 1),(R (R Z4248 u62 62) u126 126),(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z883,Z5249,Z883,Z883⟩,⟨(R (R Z1653 u80 80) u88 88),(R (R Z7398 u16 16) u80 80),(R (R Z1653 u80 80) u88 88),(R (R Z1653 u80 80) u88 88)⟩,Z2734⟩,⟨⟨Z247,Z4770,Z247,Z247⟩,⟨(R u29 Z1050 29),(R (R Z5497 u62 62) u126 126),(R u29 Z1050 29),(R u29 Z1050 29)⟩,⟨(R Z1976 u104 104),(R (R Z7668 u24 24) u88 88),(R Z1976 u104 104),(R Z1976 u104 104)⟩,Z3041⟩,⟨⟨(R (R Z401 u80 80) u104 104),Z4939,(R (R Z401 u80 80) u104 104),(R (R Z401 u80 80) u104 104)⟩,⟨Z1341,Z5719,Z1341,Z1341⟩,Z2240,Z3464⟩,⟨⟨Z561,(R Z5095 u106 106),Z561,Z561⟩,⟨Z1445,(R (R Z6935 u16 16) u80 80),Z1445,Z1445⟩,(R u113 Z2508 113),Z3760⟩⟩,⟨⟨⟨(R u1 Z100 1),(R (R Z4507 u62 62) u126 126),(R u1 Z100 1),(R u1 Z100 1)⟩,⟨Z932,(R (R Z5301 u62 62) u126 126),Z932,Z932⟩,⟨(R Z1763 u106 106),(R (R (R (R Z7430 u16 16) u24 24) u80 80) u88 88),(R Z1763 u106 106),(R Z1763 u106 106)⟩,Z2787⟩,⟨⟨Z283,(R (R Z4797 u62 62) u126 126),Z283,Z283⟩,⟨Z1139,(R (R Z5557 u62 62) u126 126),Z1139,Z1139⟩,⟨(R u40 Z2050 40),Z7715,(R u40 Z2050 40),(R u40 Z2050 40)⟩,(R (R u60 Z3073 60) u64 64)⟩,⟨⟨Z466,Z4980,Z466,Z466⟩,⟨Z1375,(R Z5843 u106 106),Z1375,Z1375⟩,(R u100 Z2286 100),Z3564⟩,⟨⟨(R Z590 u16 16),(R (R Z5125 u62 62) u126 126),(R Z590 u16 16),(R Z590 u16 16)⟩,⟨(R (R u29 (R Z1483 u13 13) 29) u61 61),Z7016,(R (R u29 (R Z1483 u13 13) 29) u61 61),(R (R u29 (R Z1483 u13 13) 29) u61 61)⟩,(R u49 Z2528 49),Z3858⟩⟩,⟨⟨⟨Z146,Z4680,Z146,Z146⟩,⟨Z985,Z5367,Z985,Z985⟩,⟨(R u100 Z1858 100),(R (R Z7468 u16 16) u80 80),(R u100 Z1858 100),(R u100 Z1858 100)⟩,(R u40 Z2852 40)⟩,⟨⟨Z299,(R (R Z4836 u62 62) u126 126),Z299,Z299⟩,⟨Z1190,Z5602,Z1190,Z1190⟩,⟨Z2151,Z7840,Z2151,Z2151⟩,Z3318⟩,⟨⟨(R Z507 u106 106),(R (R Z5027 u62 62) u126 126),(R Z507 u106 106),(R Z507 u106 106)⟩,⟨Z1403,Z6772,Z1403,Z1403⟩,(R u45 Z2330 45),Z3617⟩,⟨⟨Z671,(R (R (R Z5176 u62 62) u106 106) u126 126),Z671,Z671⟩,⟨(R u93 Z1528 93),(R (R Z7198 u16 16) u80 80),(R u93 Z1528 93),(R u93 Z1528 93)⟩,(R u49 Z2576 49),Z4028⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z4190,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R (R Z772 u77 77) u80 80),Z5224,(R (R Z772 u77 77) u80 80),(R (R Z772 u77 77) u80 80)⟩,⟨(R u93 Z1591 93),(R (R Z7320 u24 24) u88 88),(R u93 Z1591 93),(R u93 Z1591 93)⟩,(R u100 Z2664 100)⟩,⟨⟨Z184,(R (R Z4749 u62 62) u126 126),Z184,Z184⟩,⟨Z1023,Z5445,Z1023,Z1023⟩,⟨(R u40 Z1936 40),(R (R Z7572 u24 24) u88 88),(R u40 Z1936 40),(R u40 Z1936 40)⟩,(R (R (R Z2995 u106 106) u124 124) u126 126)⟩,⟨⟨Z343,Z4909,Z343,Z343⟩,⟨Z1304,(R (R Z5661 u62 62) u126 126),Z1304,Z1304⟩,Z2219,Z3433⟩,⟨⟨Z546,(R (R Z5071 u62 62) u126 126),Z546,Z546⟩,⟨(R u60 Z1426 60),(R (R Z6826 u24 24) u88 88),(R u60 Z1426 60),(R u60 Z1426 60)⟩,(R u109 (R u103 Z2419 103) 109),Z3713⟩⟩,⟨⟨⟨(R u65 Z64 65),(R (R Z4306 u62 62) u126 126),(R u65 Z64 65),(R u65 Z64 65)⟩,⟨Z900,Z5254,Z900,Z900⟩,⟨(R u49 (R u1 Z1679 1) 49),(R (R Z7404 u16 16) u80 80),(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,Z2763⟩,⟨⟨Z261,(R Z4777 u106 106),Z261,Z261⟩,⟨(R u93 Z1076 93),Z5516,(R u93 Z1076 93),(R u93 Z1076 93)⟩,⟨(R u103 Z2021 103),(R (R Z7674 u24 24) u88 88),(R u103 Z2021 103),(R u103 Z2021 103)⟩,(R (R Z3048 u124 124) u127 127)⟩,⟨⟨(R (R (R Z405 u80 80) u88 88) u104 104),Z4952,(R (R (R Z405 u80 80) u88 88) u104 104),(R (R (R Z405 u80 80) u88 88) u104 104)⟩,⟨Z1348,(R (R (R Z5736 u62 62) u106 106) u126 126),Z1348,Z1348⟩,(R u60 Z2245 60),Z3506⟩,⟨⟨Z565,Z5104,Z565,Z565⟩,⟨Z1453,(R (R Z6940 u16 16) u80 80),Z1453,Z1453⟩,(R u113 Z2512 113),Z3765⟩⟩,⟨⟨⟨(R u65 Z115 65),(R (R Z4546 u62 62) u126 126),(R u65 Z115 65),(R u65 Z115 65)⟩,⟨Z941,Z5322,Z941,Z941⟩,⟨(R u103 (R u100 Z1797 100) 103),(R (R Z7435 u16 16) u80 80),(R u103 (R u100 Z1797 100) 103),(R u103 (R u100 Z1797 100) 103)⟩,(R Z2810 u39 39)⟩,⟨⟨Z287,Z4804,Z287,Z287⟩,⟨(R Z1144 u88 88),(R (R Z5575 u62 62) u126 126),(R Z1144 u88 88),(R Z1144 u88 88)⟩,⟨(R u40 (R (R Z2055 u36 36) u39 39) 40),Z7720,(R u40 (R (R Z2055 u36 36) u39 39) 40),(R u40 (R (R Z2055 u36 36) u39 39) 40)⟩,(R (R u60 Z3078 60) u64 64)⟩,⟨⟨Z475,Z4991,Z475,Z475⟩,⟨Z1384,(R (R Z5858 u62 62) u126 126),Z1384,Z1384⟩,(R u45 Z2299 45),Z3575⟩,⟨⟨Z595,Z5132,Z595,Z595⟩,⟨(R u93 Z1489 93),(R (R (R (R Z7070 u16 16) u24 24) u80 80) u88 88),(R u93 Z1489 93),(R u93 Z1489 93)⟩,(R u49 Z2532 49),Z3864⟩⟩,⟨⟨⟨(R Z163 u36 36),(R (R Z4688 u62 62) u126 126),(R Z163 u36 36),(R Z163 u36 36)⟩,⟨Z991,(R Z5399 u106 106),Z991,Z991⟩,⟨(R (R u100 Z1865 100) u104 104),(R (R Z7476 u16 16) u80 80),(R (R u100 Z1865 100) u104 104),(R (R u100 Z1865 100) u104 104)⟩,(R u128 Z2871 128)⟩,⟨⟨Z308,(R (R Z4847 u62 62) u126 126),Z308,Z308⟩,⟨(R Z1196 u88 88),(R Z5618 u106 106),(R Z1196 u88 88),(R Z1196 u88 88)⟩,Z2158,Z3327⟩,⟨⟨(R Z511 u106 106),(R (R (R Z5040 u62 62) u106 106) u126 126),(R Z511 u106 106),(R Z511 u106 106)⟩,⟨Z1409,(R (R (R (R Z6781 u16 16) u24 24) u80 80) u88 88),Z1409,Z1409⟩,(R u45 Z2336 45),Z3632⟩,⟨⟨(R (R Z695 u13 13) u16 16),(R (R Z5188 u62 62) u126 126),(R (R Z695 u13 13) u16 16),(R (R Z695 u13 13) u16 16)⟩,⟨(R u93 Z1534 93),(R (R Z7229 u24 24) u88 88),(R u93 Z1534 93),(R u93 Z1534 93)⟩,(R u113 Z2602 113),Z4066⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z4108,(R u1 Z8 1),(R u1 Z8 1)⟩,⟨(R (R Z719 u77 77) u80 80),(R Z5201 u106 106),(R (R Z719 u77 77) u80 80),(R (R Z719 u77 77) u80 80)⟩,⟨(R u63 (R u29 Z1557 29) 63),Z7245,(R u63 (R u29 Z1557 29) 63),(R u63 (R u29 Z1557 29) 63)⟩,(R u113 Z2613 113)⟩,⟨⟨Z173,(R (R Z4714 u62 62) u126 126),Z173,Z173⟩,⟨Z999,(R (R Z5413 u62 62) u126 126),Z999,Z999⟩,⟨(R (R u100 Z1870 100) u104 104),(R (R Z7501 u24 24) u88 88),(R (R u100 Z1870 100) u104 104),(R (R u100 Z1870 100) u104 104)⟩,(R u113 Z2927 113)⟩,⟨⟨Z329,(R (R Z4874 u62 62) u126 126),Z329,Z329⟩,⟨Z1254,(R Z5634 u106 106),Z1254,Z1254⟩,Z2197,Z3351⟩,⟨⟨Z519,(R (R Z5052 u62 62) u126 126),Z519,Z519⟩,⟨Z1414,(R (R Z6790 u16 16) u80 80),Z1414,Z1414⟩,(R (R Z2381 u106 106) u126 126),Z3644⟩⟩,⟨⟨⟨(R u65 Z34 65),Z4212,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R u49 (R u1 Z846 1) 49),(R (R Z5233 u62 62) u126 126),(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨(R (R Z1628 u24 24) u64 64),(R (R Z7339 u24 24) u88 88),(R (R Z1628 u24 24) u64 64),(R (R Z1628 u24 24) u64 64)⟩,(R Z2676 u124 124)⟩,⟨⟨(R u1 Z195 1),Z4756,(R u1 Z195 1),(R u1 Z195 1)⟩,⟨(R Z1036 u88 88),(R Z5457 u106 106),(R Z1036 u88 88),(R Z1036 u88 88)⟩,⟨Z1968,(R (R Z7633 u24 24) u88 88),Z1968,Z1968⟩,(R u63 (R u60 Z3000 60) 63)⟩,⟨⟨Z353,(R (R Z4919 u62 62) u126 126),Z353,Z353⟩,⟨Z1327,(R Z5689 u106 106),Z1327,Z1327⟩,Z2225,Z3454⟩,⟨⟨Z554,Z5077,Z554,Z554⟩,⟨(R u60 Z1431 60),Z6850,(R u60 Z1431 60),(R u60 Z1431 60)⟩,(R u128 Z2467 128),Z3733⟩⟩,⟨⟨⟨(R u65 Z69 65),(R (R Z4416 u62 62) u126 126),(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z921,Z5279,Z921,Z921⟩,⟨Z1712,(R (R Z7417 u16 16) u80 80),Z1712,Z1712⟩,Z2776⟩,⟨⟨Z267,Z4785,Z267,Z267⟩,⟨Z1095,Z5526,Z1095,Z1095⟩,⟨(R (R u103 Z2026 103) u104 104),(R (R Z7685 u24 24) u88 88),(R (R u103 Z2026 103) u104 104),(R (R u103 Z2026 103) u104 104)⟩,(R u60 Z3060 60)⟩,⟨⟨(R u65 Z441 65),(R (R Z4964 u62 62) u126 126),(R u65 Z441 65),(R u65 Z441 65)⟩,⟨Z1355,(R (R (R Z5800 u62 62) u106 106) u126 126),Z1355,Z1355⟩,(R u60 Z2254 60),Z3531⟩,⟨⟨Z574,Z5115,Z574,Z574⟩,⟨(R Z1464 u124 124),(R (R Z6980 u24 24) u88 88),(R Z1464 u124 124),(R Z1464 u124 124)⟩,(R u113 Z2517 113),Z3800⟩⟩,⟨⟨⟨(R u65 Z126 65),(R (R Z4614 u62 62) u126 126),(R u65 Z126 65),(R u65 Z126 65)⟩,⟨Z970,(R Z5345 u106 106),Z970,Z970⟩,⟨(R u103 Z1809 103),(R (R Z7447 u16 16) u80 80),(R u103 Z1809 103),(R u103 Z1809 103)⟩,(R u103 Z2823 103)⟩,⟨⟨Z292,Z4821,Z292,Z292⟩,⟨Z1164,(R Z5591 u106 106),Z1164,Z1164⟩,⟨(R u45 Z2090 45),Z7749,(R u45 Z2090 45),(R u45 Z2090 45)⟩,(R u63 (R Z3237 u61 61) 63)⟩,⟨⟨Z488,Z5003,Z488,Z488⟩,⟨Z1391,(R (R Z6749 u16 16) u80 80),Z1391,Z1391⟩,(R u109 Z2314 109),Z3591⟩,⟨⟨Z607,(R Z5158 u106 106),Z607,Z607⟩,⟨(R u29 Z1501 29),Z7177,(R u29 Z1501 29),(R u29 Z1501 29)⟩,(R u113 Z2553 113),Z3881⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R (R Z4116 u62 62) u126 126),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z724,(R (R Z5206 u62 62) u126 126),Z724,Z724⟩,⟨(R u29 Z1567 29),(R (R Z7296 u16 16) u80 80),(R u29 Z1567 29),(R u29 Z1567 29)⟩,(R u113 Z2617 113)⟩,⟨⟨(R u100 Z177 100),Z4734,(R u100 Z177 100),(R u100 Z177 100)⟩,⟨Z1009,Z5432,Z1009,Z1009⟩,⟨(R u109 Z1905 109),(R (R Z7509 u24 24) u88 88),(R u109 Z1905 109),(R u109 Z1905 109)⟩,(R Z2942 u125 125)⟩,⟨⟨(R u103 Z333 103),(R (R Z4892 u62 62) u126 126),(R u103 Z333 103),(R u103 Z333 103)⟩,⟨Z1278,(R (R Z5641 u62 62) u126 126),Z1278,Z1278⟩,Z2209,Z3359⟩,⟨⟨Z536,Z5060,Z536,Z536⟩,⟨Z1418,Z6807,Z1418,Z1418⟩,(R u45 Z2386 45),Z3689⟩⟩,⟨⟨⟨(R u1 Z40 1),Z4240,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R u113 (R u65 Z872 65) 113),Z5242,(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨(R (R (R Z1632 u16 16) u24 24) u64 64),Z7346,(R (R (R Z1632 u16 16) u24 24) u64 64),(R (R (R Z1632 u16 16) u24 24) u64 64)⟩,(R u113 Z2714 113)⟩,⟨⟨(R u65 Z232 65),(R (R Z4766 u62 62) u126 126),(R u65 Z232 65),(R u65 Z232 65)⟩,⟨(R Z1041 u88 88),(R Z5488 u106 106),(R Z1041 u88 88),(R Z1041 u88 88)⟩,⟨(R Z1972 u104 104),(R (R Z7640 u24 24) u88 88),(R Z1972 u104 104),(R Z1972 u104 104)⟩,(R u60 Z3009 60)⟩,⟨⟨(R (R Z374 u16 16) u24 24),Z4931,(R (R Z374 u16 16) u24 24),(R (R Z374 u16 16) u24 24)⟩,⟨Z1333,(R (R Z5696 u62 62) u126 126),Z1333,Z1333⟩,Z2237,Z3460⟩,⟨⟨Z558,Z5083,Z558,Z558⟩,⟨Z1441,(R (R Z6917 u16 16) u80 80),Z1441,Z1441⟩,(R u49 Z2505 49),Z3756⟩⟩,⟨⟨⟨(R u1 Z91 1),Z4472,(R u1 Z91 1),(R u1 Z91 1)⟩,⟨Z927,(R Z5294 u106 106),Z927,Z927⟩,⟨(R u100 Z1750 100),(R (R (R (R Z7427 u16 16) u24 24) u80 80) u88 88),(R u100 Z1750 100),(R u100 Z1750 100)⟩,(R Z2784 u126 126)⟩,⟨⟨Z277,Z4790,Z277,Z277⟩,⟨Z1127,Z5536,Z1127,Z1127⟩,⟨(R u40 Z2044 40),Z7703,(R u40 Z2044 40),(R u40 Z2044 40)⟩,(R u60 Z3067 60)⟩,⟨⟨(R Z455 u77 77),Z4974,(R Z455 u77 77),(R Z455 u77 77)⟩,⟨Z1359,(R Z5838 u106 106),Z1359,Z1359⟩,(R u100 Z2273 100),Z3559⟩,⟨⟨Z581,Z5121,Z581,Z581⟩,⟨(R u29 Z1470 29),Z6987,(R u29 Z1470 29),(R u29 Z1470 29)⟩,(R u49 Z2525 49),Z3829⟩⟩,⟨⟨⟨(R u65 Z130 65),(R (R (R Z4666 u62 62) u106 106) u126 126),(R u65 Z130 65),(R u65 Z130 65)⟩,⟨Z982,Z5358,Z982,Z982⟩,⟨(R u100 Z1852 100),(R (R Z7455 u16 16) u80 80),(R u100 Z1852 100),(R u100 Z1852 100)⟩,Z2841⟩,⟨⟨Z296,Z4829,Z296,Z296⟩,⟨(R Z1172 u24 24),(R (R Z5596 u62 62) u126 126),(R Z1172 u24 24),(R Z1172 u24 24)⟩,⟨(R u109 Z2128 109),Z7821,(R u109 Z2128 109),(R u109 Z2128 109)⟩,(R u128 (R (R (R Z3313 u124 124) u126 126) u127 127) 128)⟩,⟨⟨Z499,Z5008,Z499,Z499⟩,⟨Z1396,(R (R Z6764 u16 16) u80 80),Z1396,Z1396⟩,(R u109 Z2322 109),Z3614⟩,⟨⟨(R Z614 u80 80),(R Z5172 u106 106),(R Z614 u80 80),(R Z614 u80 80)⟩,⟨(R u29 Z1506 29),(R (R Z7192 u16 16) u80 80),(R u29 Z1506 29),(R u29 Z1506 29)⟩,(R u113 Z2557 113),Z3885⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R (R Z4182 u62 62) u126 126),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R (R Z748 u13 13) u16 16),Z5217,(R (R Z748 u13 13) u16 16),(R (R Z748 u13 13) u16 16)⟩,⟨(R u93 Z1581 93),(R (R Z7303 u16 16) u80 80),(R u93 Z1581 93),(R u93 Z1581 93)⟩,(R u60 Z2646 60)⟩,⟨⟨Z181,Z4738,Z181,Z181⟩,⟨Z1017,Z5438,Z1017,Z1017⟩,⟨Z1924,Z7519,Z1924,Z1924⟩,(R u60 Z2962 60)⟩,⟨⟨Z340,Z4905,Z340,Z340⟩,⟨(R u93 Z1292 93),(R Z5656 u106 106),(R u93 Z1292 93),(R u93 Z1292 93)⟩,Z2214,Z3393⟩,⟨⟨Z543,(R Z5066 u106 106),Z543,Z543⟩,⟨(R u60 Z1423 60),(R (R Z6823 u24 24) u88 88),(R u60 Z1423 60),(R u60 Z1423 60)⟩,(R u109 Z2409 109),Z3707⟩⟩,⟨⟨⟨(R u1 Z45 1),Z4266,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z894,(R Z5251 u106 106),Z894,Z894⟩,⟨(R u49 (R u1 Z1669 1) 49),(R (R (R (R Z7399 u16 16) u24 24) u80 80) u88 88),(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,Z2738⟩,⟨⟨Z250,Z4771,Z250,Z250⟩,⟨(R u29 Z1056 29),(R (R Z5501 u62 62) u126 126),(R u29 Z1056 29),(R u29 Z1056 29)⟩,⟨(R u103 Z2015 103),(R (R Z7669 u24 24) u88 88),(R u103 Z2015 103),(R u103 Z2015 103)⟩,Z3045⟩,⟨⟨(R (R Z402 u88 88) u104 104),Z4940,(R (R Z402 u88 88) u104 104),(R (R Z402 u88 88) u104 104)⟩,⟨Z1344,(R (R Z5723 u62 62) u126 126),Z1344,Z1344⟩,Z2241,Z3465⟩,⟨⟨Z562,Z5096,Z562,Z562⟩,⟨Z1447,(R (R Z6936 u16 16) u80 80),Z1447,Z1447⟩,(R u113 Z2509 113),Z3762⟩⟩,⟨⟨⟨(R u1 Z101 1),(R (R Z4508 u62 62) u126 126),(R u1 Z101 1),(R u1 Z101 1)⟩,⟨Z933,(R (R Z5305 u62 62) u126 126),Z933,Z933⟩,⟨Z1765,(R (R (R (R Z7431 u16 16) u24 24) u80 80) u88 88),Z1765,Z1765⟩,(R u63 Z2796 63)⟩,⟨⟨Z284,Z4799,Z284,Z284⟩,⟨Z1140,(R Z5566 u106 106),Z1140,Z1140⟩,⟨(R u40 (R (R Z2051 u36 36) u39 39) 40),Z7716,(R u40 (R (R Z2051 u36 36) u39 39) 40),(R u40 (R (R Z2051 u36 36) u39 39) 40)⟩,(R (R u60 Z3074 60) u64 64)⟩,⟨⟨Z469,Z4986,Z469,Z469⟩,⟨Z1376,(R (R (R Z5845 u62 62) u106 106) u126 126),Z1376,Z1376⟩,(R (R Z2291 u106 106) u124 124),Z3566⟩,⟨⟨(R Z591 u16 16),Z5127,(R Z591 u16 16),(R Z591 u16 16)⟩,⟨(R u93 Z1484 93),Z7017,(R u93 Z1484 93),(R u93 Z1484 93)⟩,(R u49 Z2529 49),Z3859⟩⟩,⟨⟨⟨Z147,(R (R Z4685 u62 62) u126 126),Z147,Z147⟩,⟨Z986,(R (R Z5371 u62 62) u126 126),Z986,Z986⟩,⟨(R u100 Z1859 100),(R (R Z7471 u16 16) u80 80),(R u100 Z1859 100),(R u100 Z1859 100)⟩,(R (R Z2862 u24 24) u64 64)⟩,⟨⟨Z300,Z4840,Z300,Z300⟩,⟨Z1191,Z5603,Z1191,Z1191⟩,Z2152,Z3321⟩,⟨⟨(R Z508 u106 106),(R Z5036 u106 106),(R Z508 u106 106),(R Z508 u106 106)⟩,⟨Z1406,Z6776,Z1406,Z1406⟩,(R u45 Z2331 45),Z3618⟩,⟨⟨(R (R Z692 u13 13) u16 16),Z5179,(R (R Z692 u13 13) u16 16),(R (R Z692 u13 13) u16 16)⟩,⟨(R u93 Z1529 93),(R (R Z7199 u16 16) u80 80),(R u93 Z1529 93),(R u93 Z1529 93)⟩,(R u49 Z2577 49),(R (R Z4043 u62 62) u126 126)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z4198,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R (R Z773 u77 77) u80 80),Z5226,(R (R Z773 u77 77) u80 80),(R (R Z773 u77 77) u80 80)⟩,⟨(R u93 Z1593 93),Z7330,(R u93 Z1593 93),(R u93 Z1593 93)⟩,(R u100 Z2666 100)⟩,⟨⟨(R u100 Z185 100),Z4751,(R u100 Z185 100),(R u100 Z185 100)⟩,⟨Z1024,(R Z5447 u106 106),Z1024,Z1024⟩,⟨(R u40 Z1937 40),(R (R Z7575 u24 24) u88 88),(R u40 Z1937 40),(R u40 Z1937 40)⟩,(R (R Z2996 u106 106) u124 124)⟩,⟨⟨(R u103 Z344 103),Z4910,(R u103 Z344 103),(R u103 Z344 103)⟩,⟨Z1307,(R Z5673 u106 106),Z1307,Z1307⟩,Z2220,Z3434⟩,⟨⟨Z547,Z5073,Z547,Z547⟩,⟨Z1427,Z6832,Z1427,Z1427⟩,(R u109 Z2421 109),Z3715⟩⟩,⟨⟨⟨(R u65 Z65 65),(R (R Z4308 u62 62) u126 126),(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z906,(R (R Z5256 u62 62) u126 126),Z906,Z906⟩,⟨(R u113 (R u65 Z1695 65) 113),(R (R Z7405 u16 16) u80 80),(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,Z2764⟩,⟨⟨Z262,Z4779,Z262,Z262⟩,⟨(R u93 Z1077 93),(R (R Z5519 u62 62) u126 126),(R u93 Z1077 93),(R u93 Z1077 93)⟩,⟨(R u103 Z2022 103),(R (R Z7675 u24 24) u88 88),(R u103 Z2022 103),(R u103 Z2022 103)⟩,(R (R Z3050 u124 124) u127 127)⟩,⟨⟨(R u1 Z408 1),Z4953,(R u1 Z408 1),(R u1 Z408 1)⟩,⟨Z1349,Z5738,Z1349,Z1349⟩,Z2246,Z3508⟩,⟨⟨Z567,(R Z5108 u106 106),Z567,Z567⟩,⟨Z1456,(R (R Z6941 u16 16) u80 80),Z1456,Z1456⟩,(R u113 Z2513 113),Z3773⟩⟩,⟨⟨⟨(R u65 Z116 65),(R (R Z4547 u62 62) u126 126),(R u65 Z116 65),(R u65 Z116 65)⟩,⟨Z962,(R (R Z5325 u62 62) u126 126),Z962,Z962⟩,⟨(R u103 (R u100 Z1798 100) 103),(R (R Z7437 u16 16) u80 80),(R u103 (R u100 Z1798 100) 103),(R u103 (R u100 Z1798 100) 103)⟩,(R u103 Z2816 103)⟩,⟨⟨Z288,(R Z4806 u106 106),Z288,Z288⟩,⟨(R Z1145 u88 88),(R (R Z5579 u62 62) u126 126),(R Z1145 u88 88),(R Z1145 u88 88)⟩,⟨(R u40 (R Z2056 u36 36) 40),Z7721,(R u40 (R Z2056 u36 36) 40),(R u40 (R Z2056 u36 36) 40)⟩,(R (R u63 (R Z3232 u61 61) 63) u64 64)⟩,⟨⟨Z476,(R Z4995 u106 106),Z476,Z476⟩,⟨Z1385,(R (R Z5864 u62 62) u126 126),Z1385,Z1385⟩,(R u45 Z2302 45),Z3577⟩,⟨⟨Z599,(R (R Z5136 u62 62) u126 126),Z599,Z599⟩,⟨(R u93 Z1490 93),(R (R Z7076 u16 16) u80 80),(R u93 Z1490 93),(R u93 Z1490 93)⟩,(R u113 Z2549 113),Z3866⟩⟩,⟨⟨⟨(R Z164 u36 36),(R (R Z4701 u62 62) u126 126),(R Z164 u36 36),(R Z164 u36 36)⟩,⟨Z992,(R (R (R Z5401 u62 62) u106 106) u126 126),Z992,Z992⟩,⟨(R (R u100 Z1866 100) u104 104),(R (R Z7481 u16 16) u80 80),(R (R u100 Z1866 100) u104 104),(R (R u100 Z1866 100) u104 104)⟩,(R u128 Z2877 128)⟩,⟨⟨Z314,(R Z4852 u106 106),Z314,Z314⟩,⟨(R Z1197 u88 88),Z5619,(R Z1197 u88 88),(R Z1197 u88 88)⟩,Z2159,Z3333⟩,⟨⟨Z512,Z5042,Z512,Z512⟩,⟨Z1410,(R (R Z6782 u16 16) u80 80),Z1410,Z1410⟩,(R u45 Z2338 45),Z3633⟩,⟨⟨(R Z696 u13 13),Z5193,(R Z696 u13 13),(R Z696 u13 13)⟩,⟨Z1553,(R (R Z7231 u24 24) u88 88),Z1553,Z1553⟩,(R u113 Z2603 113),Z4073⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z18 1),(R (R Z4113 u62 62) u126 126),(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R (R Z720 u77 77) u80 80),Z5202,(R (R Z720 u77 77) u80 80),(R (R Z720 u77 77) u80 80)⟩,⟨(R u29 Z1564 29),Z7254,(R u29 Z1564 29),(R u29 Z1564 29)⟩,(R u113 Z2614 113)⟩,⟨⟨(R u100 Z174 100),(R (R Z4715 u62 62) u126 126),(R u100 Z174 100),(R u100 Z174 100)⟩,⟨Z1003,(R Z5424 u106 106),Z1003,Z1003⟩,⟨Z1871,(R (R Z7505 u24 24) u88 88),Z1871,Z1871⟩,(R u113 Z2933 113)⟩,⟨⟨(R u103 Z330 103),(R Z4883 u106 106),(R u103 Z330 103),(R u103 Z330 103)⟩,⟨(R u29 Z1255 29),(R (R (R Z5636 u62 62) u106 106) u126 126),(R u29 Z1255 29),(R u29 Z1255 29)⟩,Z2198,Z3352⟩,⟨⟨Z522,Z5057,Z522,Z522⟩,⟨Z1415,Z6793,Z1415,Z1415⟩,Z2382,Z3651⟩⟩,⟨⟨⟨Z35,Z4220,Z35,Z35⟩,⟨(R u49 (R u1 Z849 1) 49),Z5236,(R u49 (R u1 Z849 1) 49),(R u49 (R u1 Z849 1) 49)⟩,⟨(R (R Z1629 u16 16) u64 64),(R (R Z7340 u24 24) u88 88),(R (R Z1629 u16 16) u64 64),(R (R Z1629 u16 16) u64 64)⟩,(R u49 Z2693 49)⟩,⟨⟨(R u65 Z221 65),Z4757,(R u65 Z221 65),(R u65 Z221 65)⟩,⟨(R Z1037 u88 88),Z5458,(R Z1037 u88 88),(R Z1037 u88 88)⟩,⟨Z1969,(R (R Z7636 u24 24) u88 88),Z1969,Z1969⟩,(R u63 (R u60 Z3004 60) 63)⟩,⟨⟨(R u40 Z357 40),Z4923,(R u40 Z357 40),(R u40 Z357 40)⟩,⟨Z1328,(R (R (R Z5691 u62 62) u106 106) u126 126),Z1328,Z1328⟩,Z2231,Z3455⟩,⟨⟨Z555,Z5079,Z555,Z555⟩,⟨(R u60 Z1432 60),Z6863,(R u60 Z1432 60),(R u60 Z1432 60)⟩,(R u128 Z2473 128),Z3735⟩⟩,⟨⟨⟨(R u65 Z70 65),Z4446,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z922,Z5280,Z922,Z922⟩,⟨(R Z1733 u36 36),(R (R (R (R Z7423 u16 16) u24 24) u80 80) u88 88),(R Z1733 u36 36),(R Z1733 u36 36)⟩,Z2779⟩,⟨⟨Z270,Z4786,Z270,Z270⟩,⟨Z1114,Z5527,Z1114,Z1114⟩,⟨(R (R u103 Z2027 103) u104 104),Z7692,(R (R u103 Z2027 103) u104 104),(R (R u103 Z2027 103) u104 104)⟩,(R u60 Z3061 60)⟩,⟨⟨(R u65 Z446 65),Z4968,(R u65 Z446 65),(R u65 Z446 65)⟩,⟨Z1356,(R (R Z5805 u62 62) u126 126),Z1356,Z1356⟩,Z2255,Z3536⟩,⟨⟨Z575,Z5116,Z575,Z575⟩,⟨(R Z1465 u124 124),Z6982,(R Z1465 u124 124),(R Z1465 u124 124)⟩,(R u113 Z2518 113),Z3823⟩⟩,⟨⟨⟨(R u65 Z127 65),(R (R Z4615 u62 62) u126 126),(R u65 Z127 65),(R u65 Z127 65)⟩,⟨Z971,(R (R Z5350 u62 62) u126 126),Z971,Z971⟩,⟨(R u100 Z1846 100),(R (R Z7448 u16 16) u80 80),(R u100 Z1846 100),(R u100 Z1846 100)⟩,(R u103 Z2832 103)⟩,⟨⟨Z293,(R (R Z4824 u62 62) u126 126),Z293,Z293⟩,⟨Z1167,Z5592,Z1167,Z1167⟩,⟨Z2107,Z7776,Z2107,Z2107⟩,(R u128 Z3310 128)⟩,⟨⟨Z491,(R Z5005 u106 106),Z491,Z491⟩,⟨Z1392,(R (R Z6752 u24 24) u88 88),Z1392,Z1392⟩,(R u109 Z2315 109),Z3595⟩,⟨⟨Z611,Z5159,Z611,Z611⟩,⟨(R u29 Z1502 29),Z7181,(R u29 Z1502 29),(R u29 Z1502 29)⟩,(R u113 Z2554 113),Z3882⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z4124,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R (R Z745 u13 13) u16 16),Z5209,(R (R Z745 u13 13) u16 16),(R (R Z745 u13 13) u16 16)⟩,⟨(R u63 (R u29 Z1568 29) 63),(R (R Z7298 u16 16) u80 80),(R u63 (R u29 Z1568 29) 63),(R u63 (R u29 Z1568 29) 63)⟩,Z2626⟩,⟨⟨Z178,Z4735,Z178,Z178⟩,⟨(R Z1010 u24 24),Z5434,(R Z1010 u24 24),(R Z1010 u24 24)⟩,⟨(R u109 Z1906 109),(R (R Z7510 u24 24) u88 88),(R u109 Z1906 109),(R u109 Z1906 109)⟩,Z2946⟩,⟨⟨Z334,(R (R Z4896 u62 62) u126 126),Z334,Z334⟩,⟨(R u93 Z1281 93),(R (R Z5645 u62 62) u126 126),(R u93 Z1281 93),(R u93 Z1281 93)⟩,Z2210,Z3373⟩,⟨⟨Z539,Z5061,Z539,Z539⟩,⟨Z1419,Z6812,Z1419,Z1419⟩,(R u63 (R u45 Z2394 45) 63),Z3690⟩⟩,⟨⟨⟨(R u1 Z42 1),(R (R Z4246 u62 62) u126 126),(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R u113 (R u65 Z875 65) 113),Z5243,(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨(R u128 Z1639 128),Z7351,(R u128 Z1639 128),(R u128 Z1639 128)⟩,(R u113 Z2720 113)⟩,⟨⟨(R u65 Z233 65),Z4768,(R u65 Z233 65),(R u65 Z233 65)⟩,⟨Z1042,(R Z5490 u106 106),Z1042,Z1042⟩,⟨(R Z1973 u104 104),(R (R Z7641 u24 24) u88 88),(R Z1973 u104 104),(R Z1973 u104 104)⟩,(R u63 Z3016 63)⟩,⟨⟨Z380,Z4932,Z380,Z380⟩,⟨Z1335,(R (R Z5700 u62 62) u126 126),Z1335,Z1335⟩,Z2238,Z3462⟩,⟨⟨Z559,(R (R Z5086 u62 62) u126 126),Z559,Z559⟩,⟨Z1442,(R (R Z6920 u24 24) u88 88),Z1442,Z1442⟩,(R u113 Z2506 113),Z3758⟩⟩,⟨⟨⟨(R u1 Z92 1),Z4492,(R u1 Z92 1),(R u1 Z92 1)⟩,⟨Z930,(R (R (R Z5296 u62 62) u106 106) u126 126),Z930,Z930⟩,⟨(R u100 Z1751 100),(R (R (R (R Z7428 u16 16) u24 24) u80 80) u88 88),(R u100 Z1751 100),(R u100 Z1751 100)⟩,(R Z2785 u126 126)⟩,⟨⟨Z281,(R Z4792 u106 106),Z281,Z281⟩,⟨Z1128,(R (R Z5540 u62 62) u126 126),Z1128,Z1128⟩,⟨(R u40 Z2045 40),Z7712,(R u40 Z2045 40),(R u40 Z2045 40)⟩,(R u60 Z3068 60)⟩,⟨⟨Z459,(R (R Z4977 u62 62) u126 126),Z459,Z459⟩,⟨Z1360,(R Z5839 u106 106),Z1360,Z1360⟩,Z2275,Z3560⟩,⟨⟨Z585,Z5122,Z585,Z585⟩,⟨(R u29 Z1473 29),Z6989,(R u29 Z1473 29),(R u29 Z1473 29)⟩,(R u49 Z2526 49),Z3830⟩⟩,⟨⟨⟨Z139,(R (R (R Z4667 u62 62) u106 106) u126 126),Z139,Z139⟩,⟨Z983,(R (R Z5361 u62 62) u126 126),Z983,Z983⟩,⟨(R u100 Z1853 100),(R (R Z7458 u16 16) u80 80),(R u100 Z1853 100),(R u100 Z1853 100)⟩,(R u40 Z2843 40)⟩,⟨⟨Z297,(R Z4831 u106 106),Z297,Z297⟩,⟨Z1186,Z5599,Z1186,Z1186⟩,⟨(R Z2133 u106 106),Z7824,(R Z2133 u106 106),(R Z2133 u106 106)⟩,(R u128 (R (R Z3314 u126 126) u127 127) 128)⟩,⟨⟨Z502,(R (R Z5010 u62 62) u126 126),Z502,Z502⟩,⟨Z1400,(R (R Z6767 u24 24) u88 88),Z1400,Z1400⟩,(R (R u109 (R Z2328 u77 77) 109) u125 125),Z3615⟩,⟨⟨(R Z616 u80 80),(R Z5173 u106 106),(R Z616 u80 80),(R Z616 u80 80)⟩,⟨(R u29 Z1508 29),(R (R Z7195 u16 16) u80 80),(R u29 Z1508 29),(R u29 Z1508 29)⟩,(R u113 Z2558 113),Z3886⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R (R Z4183 u62 62) u126 126),(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R Z750 u13 13),(R (R Z5220 u62 62) u126 126),(R Z750 u13 13),(R Z750 u13 13)⟩,⟨(R u93 Z1582 93),(R (R Z7304 u16 16) u80 80),(R u93 Z1582 93),(R u93 Z1582 93)⟩,(R Z2651 u36 36)⟩,⟨⟨(R u100 Z182 100),Z4742,(R u100 Z182 100),(R u100 Z182 100)⟩,⟨Z1018,(R (R Z5441 u62 62) u126 126),Z1018,Z1018⟩,⟨(R u40 Z1925 40),(R (R Z7567 u24 24) u88 88),(R u40 Z1925 40),(R u40 Z1925 40)⟩,(R (R (R Z2993 u106 106) u124 124) u126 126)⟩,⟨⟨(R u103 Z341 103),Z4907,(R u103 Z341 103),(R u103 Z341 103)⟩,⟨(R u93 Z1293 93),Z5657,(R u93 Z1293 93),(R u93 Z1293 93)⟩,Z2215,Z3422⟩,⟨⟨Z544,Z5067,Z544,Z544⟩,⟨Z1424,(R (R Z6824 u24 24) u88 88),Z1424,Z1424⟩,(R u109 (R u103 Z2410 103) 109),Z3708⟩⟩,⟨⟨⟨(R u65 Z62 65),Z4290,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z895,Z5252,Z895,Z895⟩,⟨(R u49 (R u1 Z1675 1) 49),(R (R Z7400 u16 16) u80 80),(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,Z2750⟩,⟨⟨Z255,Z4772,Z255,Z255⟩,⟨(R u29 Z1057 29),(R (R Z5504 u62 62) u126 126),(R u29 Z1057 29),(R u29 Z1057 29)⟩,⟨(R u103 Z2016 103),(R (R Z7671 u24 24) u88 88),(R u103 Z2016 103),(R u103 Z2016 103)⟩,(R (R Z3046 u124 124) u127 127)⟩,⟨⟨(R (R (R Z403 u80 80) u88 88) u104 104),Z4941,(R (R (R Z403 u80 80) u88 88) u104 104),(R (R (R Z403 u80 80) u88 88) u104 104)⟩,⟨Z1345,(R Z5732 u106 106),Z1345,Z1345⟩,Z2242,Z3489⟩,⟨⟨Z563,(R (R Z5100 u62 62) u126 126),Z563,Z563⟩,⟨Z1450,(R (R Z6937 u16 16) u80 80),Z1450,Z1450⟩,(R u113 Z2510 113),Z3763⟩⟩,⟨⟨⟨(R u1 Z102 1),(R Z4528 u106 106),(R u1 Z102 1),(R u1 Z102 1)⟩,⟨Z934,(R (R Z5308 u62 62) u126 126),Z934,Z934⟩,⟨(R (R Z1788 u36 36) u39 39),(R (R (R (R Z7432 u16 16) u24 24) u80 80) u88 88),(R (R Z1788 u36 36) u39 39),(R (R Z1788 u36 36) u39 39)⟩,(R u63 Z2802 63)⟩,⟨⟨Z285,Z4800,Z285,Z285⟩,⟨(R Z1142 u88 88),(R Z5567 u106 106),(R Z1142 u88 88),(R Z1142 u88 88)⟩,⟨(R u40 (R (R Z2052 u36 36) u39 39) 40),Z7718,(R u40 (R (R Z2052 u36 36) u39 39) 40),(R u40 (R (R Z2052 u36 36) u39 39) 40)⟩,(R (R u60 Z3075 60) u64 64)⟩,⟨⟨Z471,Z4987,Z471,Z471⟩,⟨Z1382,(R (R (R Z5848 u62 62) u106 106) u126 126),Z1382,Z1382⟩,(R u45 Z2297 45),Z3570⟩,⟨⟨Z593,Z5129,Z593,Z593⟩,⟨(R u93 Z1485 93),Z7019,(R u93 Z1485 93),(R u93 Z1485 93)⟩,(R u49 Z2530 49),Z3860⟩⟩,⟨⟨⟨Z152,(R (R Z4686 u62 62) u126 126),Z152,Z152⟩,⟨Z988,(R (R Z5388 u62 62) u126 126),Z988,Z988⟩,⟨(R u100 Z1860 100),(R (R Z7472 u16 16) u80 80),(R u100 Z1860 100),(R u100 Z1860 100)⟩,Z2867⟩,⟨⟨Z302,(R Z4842 u106 106),Z302,Z302⟩,⟨Z1193,Z5604,Z1193,Z1193⟩,Z2156,Z3323⟩,⟨⟨(R Z509 u106 106),(R Z5037 u106 106),(R Z509 u106 106),(R Z509 u106 106)⟩,⟨Z1407,(R (R Z6779 u16 16) u80 80),Z1407,Z1407⟩,(R u45 Z2333 45),Z3619⟩,⟨⟨(R (R Z693 u13 13) u16 16),(R (R Z5181 u62 62) u126 126),(R (R Z693 u13 13) u16 16),(R (R Z693 u13 13) u16 16)⟩,⟨(R u93 Z1531 93),(R (R Z7227 u24 24) u88 88),(R u93 Z1531 93),(R u93 Z1531 93)⟩,(R u49 Z2578 49),(R (R Z4044 u62 62) u126 126)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),Z4202,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R (R Z774 u77 77) u80 80),(R Z5228 u106 106),(R (R Z774 u77 77) u80 80),(R (R Z774 u77 77) u80 80)⟩,⟨(R Z1604 u127 127),(R (R Z7332 u24 24) u88 88),(R Z1604 u127 127),(R Z1604 u127 127)⟩,Z2667⟩,⟨⟨(R u100 Z186 100),Z4752,(R u100 Z186 100),(R u100 Z186 100)⟩,⟨Z1029,Z5448,Z1029,Z1029⟩,⟨(R u40 Z1940 40),(R (R Z7576 u24 24) u88 88),(R u40 Z1940 40),(R u40 Z1940 40)⟩,(R (R Z2997 u106 106) u126 126)⟩,⟨⟨(R u103 Z345 103),(R Z4914 u106 106),(R u103 Z345 103),(R u103 Z345 103)⟩,⟨Z1309,Z5675,Z1309,Z1309⟩,Z2222,Z3437⟩,⟨⟨Z548,Z5074,Z548,Z548⟩,⟨(R u60 Z1428 60),Z6833,(R u60 Z1428 60),(R u60 Z1428 60)⟩,(R u109 (R u103 Z2423 103) 109),Z3716⟩⟩,⟨⟨⟨(R u65 Z66 65),(R (R Z4362 u62 62) u126 126),(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z907,(R Z5261 u106 106),Z907,Z907⟩,⟨(R u113 (R u65 Z1701 65) 113),(R (R Z7408 u16 16) u80 80),(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,Z2770⟩,⟨⟨Z263,Z4780,Z263,Z263⟩,⟨(R u93 Z1082 93),Z5521,(R u93 Z1082 93),(R u93 Z1082 93)⟩,⟨(R u103 Z2023 103),(R (R Z7676 u24 24) u88 88),(R u103 Z2023 103),(R u103 Z2023 103)⟩,(R u60 Z3054 60)⟩,⟨⟨(R u1 Z414 1),Z4954,(R u1 Z414 1),(R u1 Z414 1)⟩,⟨Z1350,(R (R Z5741 u62 62) u126 126),Z1350,Z1350⟩,(R u60 Z2248 60),Z3512⟩,⟨⟨Z568,Z5109,Z568,Z568⟩,⟨(R Z1461 u124 124),(R (R Z6943 u16 16) u80 80),(R Z1461 u124 124),(R Z1461 u124 124)⟩,(R u113 Z2514 113),Z3774⟩⟩,⟨⟨⟨(R u65 Z117 65),(R (R Z4548 u62 62) u126 126),(R u65 Z117 65),(R u65 Z117 65)⟩,⟨Z967,Z5335,Z967,Z967⟩,⟨(R u100 Z1799 100),(R (R Z7438 u16 16) u80 80),(R u100 Z1799 100),(R u100 Z1799 100)⟩,Z2817⟩,⟨⟨Z289,(R (R Z4811 u62 62) u126 126),Z289,Z289⟩,⟨Z1146,(R (R Z5582 u62 62) u126 126),Z1146,Z1146⟩,⟨Z2083,Z7723,Z2083,Z2083⟩,(R (R u63 (R Z3233 u61 61) 63) u64 64)⟩,⟨⟨Z478,Z4996,Z478,Z478⟩,⟨Z1388,(R (R Z6716 u16 16) u80 80),Z1388,Z1388⟩,(R u45 Z2306 45),Z3578⟩,⟨⟨Z601,(R Z5141 u106 106),Z601,Z601⟩,⟨(R u93 Z1493 93),(R (R Z7107 u24 24) u88 88),(R u93 Z1493 93),(R u93 Z1493 93)⟩,(R u113 Z2550 113),Z3868⟩⟩,⟨⟨⟨(R Z166 u36 36),(R (R Z4702 u62 62) u126 126),(R Z166 u36 36),(R Z166 u36 36)⟩,⟨Z993,Z5404,Z993,Z993⟩,⟨(R (R u100 Z1867 100) u104 104),(R (R Z7489 u24 24) u88 88),(R (R u100 Z1867 100) u104 104),(R (R u100 Z1867 100) u104 104)⟩,(R (R Z2889 u88 88) u104 104)⟩,⟨⟨Z317,Z4854,Z317,Z317⟩,⟨(R Z1198 u88 88),(R (R Z5623 u62 62) u126 126),(R Z1198 u88 88),(R Z1198 u88 88)⟩,Z2160,Z3335⟩,⟨⟨Z513,Z5043,Z513,Z513⟩,⟨Z1411,(R (R Z6786 u16 16) u80 80),Z1411,Z1411⟩,(R u109 Z2357 109),Z3635⟩,⟨⟨Z714,Z5196,Z714,Z714⟩,⟨(R u29 Z1554 29),(R (R Z7232 u24 24) u88 88),(R u29 Z1554 29),(R u29 Z1554 29)⟩,(R u113 Z2604 113),(R Z4096 u106 106)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z19 65),(R (R Z4114 u62 62) u126 126),(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R (R Z721 u77 77) u80 80),Z5203,(R (R Z721 u77 77) u80 80),(R (R Z721 u77 77) u80 80)⟩,⟨(R u29 Z1565 29),Z7275,(R u29 Z1565 29),(R u29 Z1565 29)⟩,(R u113 Z2615 113)⟩,⟨⟨Z175,(R (R Z4716 u62 62) u126 126),Z175,Z175⟩,⟨Z1004,Z5426,Z1004,Z1004⟩,⟨(R Z1894 u39 39),(R (R Z7506 u24 24) u88 88),(R Z1894 u39 39),(R Z1894 u39 39)⟩,(R u113 Z2934 113)⟩,⟨⟨Z331,(R Z4884 u106 106),Z331,Z331⟩,⟨(R u29 Z1260 29),Z5638,(R u29 Z1260 29),(R u29 Z1260 29)⟩,Z2199,Z3353⟩,⟨⟨Z530,Z5058,Z530,Z530⟩,⟨Z1416,Z6795,Z1416,Z1416⟩,(R u45 Z2383 45),Z3666⟩⟩,⟨⟨⟨(R u1 Z38 1),(R Z4228 u106 106),(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R u49 (R u1 Z850 1) 49),Z5238,(R u49 (R u1 Z850 1) 49),(R u49 (R u1 Z850 1) 49)⟩,⟨(R (R (R Z1630 u16 16) u24 24) u64 64),(R (R Z7341 u24 24) u88 88),(R (R (R Z1630 u16 16) u24 24) u64 64),(R (R (R Z1630 u16 16) u24 24) u64 64)⟩,(R u113 Z2708 113)⟩,⟨⟨(R u65 Z226 65),Z4759,(R u65 Z226 65),(R u65 Z226 65)⟩,⟨(R Z1038 u88 88),(R (R Z5462 u62 62) u126 126),(R Z1038 u88 88),(R Z1038 u88 88)⟩,⟨Z1970,(R (R Z7637 u24 24) u88 88),Z1970,Z1970⟩,(R u63 (R u60 Z3005 60) 63)⟩,⟨⟨(R u40 Z360 40),Z4925,(R u40 Z360 40),(R u40 Z360 40)⟩,⟨Z1329,Z5693,Z1329,Z1329⟩,Z2235,Z3456⟩,⟨⟨Z556,(R Z5081 u106 106),Z556,Z556⟩,⟨(R u60 Z1433 60),(R (R Z6886 u16 16) u80 80),(R u60 Z1433 60),(R u60 Z1433 60)⟩,(R (R Z2483 u80 80) u104 104),Z3737⟩⟩,⟨⟨⟨(R u65 Z71 65),(R (R Z4462 u62 62) u126 126),(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z923,(R (R Z5283 u62 62) u126 126),Z923,Z923⟩,⟨(R Z1735 u36 36),(R (R (R (R Z7424 u16 16) u24 24) u80 80) u88 88),(R Z1735 u36 36),(R Z1735 u36 36)⟩,(R Z2781 u126 126)⟩,⟨⟨Z275,Z4787,Z275,Z275⟩,⟨(R Z1116 u24 24),(R (R Z5530 u62 62) u126 126),(R Z1116 u24 24),(R Z1116 u24 24)⟩,⟨(R (R u103 Z2028 103) u104 104),Z7694,(R (R u103 Z2028 103) u104 104),(R (R u103 Z2028 103) u104 104)⟩,(R u60 Z3062 60)⟩,⟨⟨(R u65 Z447 65),(R Z4972 u106 106),(R u65 Z447 65),(R u65 Z447 65)⟩,⟨Z1357,(R (R Z5809 u62 62) u126 126),Z1357,Z1357⟩,(R u60 Z2258 60),Z3540⟩,⟨⟨Z579,Z5118,Z579,Z579⟩,⟨(R u29 Z1468 29),Z6985,(R u29 Z1468 29),(R u29 Z1468 29)⟩,(R u113 Z2519 113),Z3824⟩⟩,⟨⟨⟨(R u65 Z128 65),(R (R Z4616 u62 62) u126 126),(R u65 Z128 65),(R u65 Z128 65)⟩,⟨Z979,Z5352,Z979,Z979⟩,⟨(R u100 Z1847 100),(R (R Z7450 u16 16) u80 80),(R u100 Z1847 100),(R u100 Z1847 100)⟩,(R Z2835 u127 127)⟩,⟨⟨Z294,Z4826,Z294,Z294⟩,⟨(R Z1169 u24 24),Z5593,(R Z1169 u24 24),(R Z1169 u24 24)⟩,⟨(R u109 Z2121 109),Z7779,(R u109 Z2121 109),(R u109 Z2121 109)⟩,(R u128 (R (R (R Z3311 u124 124) u126 126) u127 127) 128)⟩,⟨⟨Z496,Z5006,Z496,Z496⟩,⟨Z1394,Z6753,Z1394,Z1394⟩,(R u109 Z2318 109),Z3596⟩,⟨⟨(R Z612 u80 80),Z5160,(R Z612 u80 80),(R Z612 u80 80)⟩,⟨(R u29 Z1503 29),(R (R (R (R Z7190 u16 16) u24 24) u80 80) u88 88),(R u29 Z1503 29),(R u29 Z1503 29)⟩,(R u113 Z2555 113),Z3883⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z4125,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R (R Z746 u13 13) u16 16),Z5210,(R (R Z746 u13 13) u16 16),(R (R Z746 u13 13) u16 16)⟩,⟨(R u63 (R u29 Z1569 29) 63),(R (R Z7300 u16 16) u80 80),(R u63 (R u29 Z1569 29) 63),(R u63 (R u29 Z1569 29) 63)⟩,Z2628⟩,⟨⟨Z179,Z4736,Z179,Z179⟩,⟨(R Z1011 u24 24),(R Z5436 u106 106),(R Z1011 u24 24),(R Z1011 u24 24)⟩,⟨(R u109 (R u103 Z1911 103) 109),Z7515,(R u109 (R u103 Z1911 103) 109),(R u109 (R u103 Z1911 103) 109)⟩,(R u60 Z2950 60)⟩,⟨⟨(R u103 Z335 103),(R (R Z4899 u62 62) u126 126),(R u103 Z335 103),(R u103 Z335 103)⟩,⟨(R u93 Z1286 93),(R (R Z5648 u62 62) u126 126),(R u93 Z1286 93),(R u93 Z1286 93)⟩,Z2211,Z3385⟩,⟨⟨Z541,Z5062,Z541,Z541⟩,⟨(R u60 Z1420 60),(R (R Z6818 u24 24) u88 88),(R u60 Z1420 60),(R u60 Z1420 60)⟩,(R u45 Z2395 45),Z3691⟩⟩,⟨⟨⟨(R u1 Z43 1),(R (R Z4247 u62 62) u126 126),(R u1 Z43 1),(R u1 Z43 1)⟩,⟨(R u113 (R u65 Z876 65) 113),(R (R Z5245 u62 62) u126 126),(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨(R u128 Z1645 128),Z7395,(R u128 Z1645 128),(R u128 Z1645 128)⟩,(R Z2731 u125 125)⟩,⟨⟨(R Z244 u77 77),Z4769,(R Z244 u77 77),(R Z244 u77 77)⟩,⟨(R u29 Z1044 29),(R (R (R Z5492 u62 62) u106 106) u126 126),(R u29 Z1044 29),(R u29 Z1044 29)⟩,⟨(R Z1974 u104 104),(R (R Z7667 u24 24) u88 88),(R Z1974 u104 104),(R Z1974 u104 104)⟩,(R u63 Z3018 63)⟩,⟨⟨(R (R Z400 u80 80) u88 88),(R (R Z4935 u62 62) u126 126),(R (R Z400 u80 80) u88 88),(R (R Z400 u80 80) u88 88)⟩,⟨Z1336,(R (R Z5703 u62 62) u126 126),Z1336,Z1336⟩,Z2239,Z3463⟩,⟨⟨Z560,Z5090,Z560,Z560⟩,⟨Z1444,(R (R (R (R Z6934 u16 16) u24 24) u80 80) u88 88),Z1444,Z1444⟩,(R u113 Z2507 113),Z3759⟩⟩,⟨⟨⟨(R u1 Z99 1),(R (R Z4506 u62 62) u126 126),(R u1 Z99 1),(R u1 Z99 1)⟩,⟨Z931,Z5299,Z931,Z931⟩,⟨(R u100 Z1754 100),(R (R (R (R Z7429 u16 16) u24 24) u80 80) u88 88),(R u100 Z1754 100),(R u100 Z1754 100)⟩,(R Z2786 u126 126)⟩,⟨⟨Z282,Z4793,Z282,Z282⟩,⟨Z1131,(R Z5552 u106 106),Z1131,Z1131⟩,⟨(R u40 Z2046 40),Z7713,(R u40 Z2046 40),(R u40 Z2046 40)⟩,(R u60 Z3072 60)⟩,⟨⟨Z465,Z4979,Z465,Z465⟩,⟨Z1370,(R (R (R Z5841 u62 62) u106 106) u126 126),Z1370,Z1370⟩,(R u100 Z2277 100),Z3561⟩,⟨⟨(R Z588 u16 16),Z5123,(R Z588 u16 16),(R Z588 u16 16)⟩,⟨(R u29 Z1477 29),Z6994,(R u29 Z1477 29),(R u29 Z1477 29)⟩,(R u49 Z2527 49),Z3854⟩⟩,⟨⟨⟨Z141,(R (R (R Z4668 u62 62) u106 106) u126 126),Z141,Z141⟩,⟨Z984,(R Z5366 u106 106),Z984,Z984⟩,⟨(R u100 Z1854 100),(R (R Z7459 u16 16) u80 80),(R u100 Z1854 100),(R u100 Z1854 100)⟩,(R u40 Z2846 40)⟩,⟨⟨Z298,Z4833,Z298,Z298⟩,⟨Z1187,(R Z5601 u106 106),Z1187,Z1187⟩,⟨Z2150,Z7830,Z2150,Z2150⟩,Z3317⟩,⟨⟨Z506,(R Z5022 u106 106),Z506,Z506⟩,⟨Z1402,Z6768,Z1402,Z1402⟩,Z2329,Z3616⟩,⟨⟨(R Z617 u80 80),(R Z5174 u106 106),(R Z617 u80 80),(R Z617 u80 80)⟩,⟨(R u93 Z1527 93),(R (R Z7196 u16 16) u80 80),(R u93 Z1527 93),(R u93 Z1527 93)⟩,Z2574,Z3984⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),(R (R Z4184 u62 62) u126 126),(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R (R Z771 u77 77) u80 80),Z5223,(R (R Z771 u77 77) u80 80),(R (R Z771 u77 77) u80 80)⟩,⟨(R u93 Z1590 93),(R (R Z7305 u16 16) u80 80),(R u93 Z1590 93),(R u93 Z1590 93)⟩,(R u100 Z2660 100)⟩,⟨⟨(R u100 Z183 100),(R Z4744 u106 106),(R u100 Z183 100),(R u100 Z183 100)⟩,⟨Z1019,Z5443,Z1019,Z1019⟩,⟨(R u40 Z1928 40),(R (R Z7571 u24 24) u88 88),(R u40 Z1928 40),(R u40 Z1928 40)⟩,(R (R Z2994 u124 124) u126 126)⟩,⟨⟨(R u103 Z342 103),Z4908,(R u103 Z342 103),(R u103 Z342 103)⟩,⟨(R u93 Z1299 93),Z5658,(R u93 Z1299 93),(R u93 Z1299 93)⟩,Z2217,Z3427⟩,⟨⟨Z545,Z5068,Z545,Z545⟩,⟨Z1425,(R (R Z6825 u24 24) u88 88),Z1425,Z1425⟩,(R u109 Z2412 109),Z3710⟩⟩,⟨⟨⟨(R u65 Z63 65),Z4292,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨Z898,Z5253,Z898,Z898⟩,⟨(R u49 (R u1 Z1678 1) 49),(R (R Z7401 u16 16) u80 80),(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,Z2753⟩,⟨⟨Z256,Z4775,Z256,Z256⟩,⟨(R u93 Z1070 93),Z5510,(R u93 Z1070 93),(R u93 Z1070 93)⟩,⟨(R u103 Z2019 103),(R (R Z7673 u24 24) u88 88),(R u103 Z2019 103),(R u103 Z2019 103)⟩,(R (R Z3047 u124 124) u127 127)⟩,⟨⟨(R (R (R Z404 u80 80) u88 88) u104 104),(R (R Z4950 u62 62) u126 126),(R (R (R Z404 u80 80) u88 88) u104 104),(R (R (R Z404 u80 80) u88 88) u104 104)⟩,⟨Z1347,(R Z5734 u106 106),Z1347,Z1347⟩,Z2243,Z3495⟩,⟨⟨Z564,Z5103,Z564,Z564⟩,⟨Z1451,(R (R Z6939 u16 16) u80 80),Z1451,Z1451⟩,(R u113 Z2511 113),Z3764⟩⟩,⟨⟨⟨(R u1 Z104 1),Z4532,(R u1 Z104 1),(R u1 Z104 1)⟩,⟨Z936,Z5318,Z936,Z936⟩,⟨(R u103 (R u100 Z1796 100) 103),(R (R Z7434 u16 16) u80 80),(R u103 (R u100 Z1796 100) 103),(R u103 (R u100 Z1796 100) 103)⟩,(R u63 Z2805 63)⟩,⟨⟨Z286,Z4801,Z286,Z286⟩,⟨(R Z1143 u88 88),(R (R (R Z5570 u62 62) u106 106) u126 126),(R Z1143 u88 88),(R Z1143 u88 88)⟩,⟨(R u40 (R (R Z2053 u36 36) u39 39) 40),Z7719,(R u40 (R (R Z2053 u36 36) u39 39) 40),(R u40 (R (R Z2053 u36 36) u39 39) 40)⟩,(R (R u60 Z3077 60) u64 64)⟩,⟨⟨Z472,(R (R Z4989 u62 62) u126 126),Z472,Z472⟩,⟨Z1383,(R (R Z5855 u62 62) u126 126),Z1383,Z1383⟩,(R u45 Z2298 45),Z3574⟩,⟨⟨Z594,(R Z5131 u106 106),Z594,Z594⟩,⟨(R u93 Z1486 93),Z7024,(R u93 Z1486 93),(R u93 Z1486 93)⟩,(R u49 Z2531 49),Z3861⟩⟩,⟨⟨⟨Z158,(R (R Z4687 u62 62) u126 126),Z158,Z158⟩,⟨Z989,(R Z5397 u106 106),Z989,Z989⟩,⟨(R u100 Z1864 100),(R (R Z7474 u16 16) u80 80),(R u100 Z1864 100),(R u100 Z1864 100)⟩,(R u128 Z2868 128)⟩,⟨⟨Z305,Z4844,Z305,Z305⟩,⟨(R Z1195 u88 88),(R (R Z5606 u62 62) u126 126),(R Z1195 u88 88),(R Z1195 u88 88)⟩,Z2157,Z3325⟩,⟨⟨(R Z510 u106 106),(R Z5038 u106 106),(R Z510 u106 106),(R Z510 u106 106)⟩,⟨Z1408,(R (R Z6780 u16 16) u80 80),Z1408,Z1408⟩,(R u45 Z2334 45),Z3620⟩,⟨⟨(R (R Z694 u13 13) u16 16),(R (R Z5185 u62 62) u126 126),(R (R Z694 u13 13) u16 16),(R (R Z694 u13 13) u16 16)⟩,⟨(R u93 Z1532 93),(R (R Z7228 u24 24) u88 88),(R u93 Z1532 93),(R u93 Z1532 93)⟩,(R u49 Z2591 49),Z4058⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z4206,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R Z776 u77 77),Z5229,(R Z776 u77 77),(R Z776 u77 77)⟩,⟨Z1606,(R (R Z7334 u24 24) u88 88),Z1606,Z1606⟩,(R u100 Z2670 100)⟩,⟨⟨(R u100 Z187 100),Z4753,(R u100 Z187 100),(R u100 Z187 100)⟩,⟨Z1030,Z5449,Z1030,Z1030⟩,⟨Z1960,Z7582,Z1960,Z1960⟩,(R (R (R Z2998 u106 106) u124 124) u126 126)⟩,⟨⟨(R u103 Z346 103),Z4915,(R u103 Z346 103),(R u103 Z346 103)⟩,⟨Z1316,(R (R Z5678 u62 62) u126 126),Z1316,Z1316⟩,Z2223,Z3451⟩,⟨⟨Z550,Z5075,Z550,Z550⟩,⟨(R u60 Z1429 60),Z6837,(R u60 Z1429 60),(R u60 Z1429 60)⟩,Z2435,Z3719⟩⟩,⟨⟨⟨(R u65 Z67 65),(R (R Z4364 u62 62) u126 126),(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z908,(R (R Z5266 u62 62) u126 126),Z908,Z908⟩,⟨(R u113 (R u65 Z1704 65) 113),(R (R (R (R Z7411 u16 16) u24 24) u80 80) u88 88),(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,Z2772⟩,⟨⟨Z264,(R (R Z4782 u62 62) u126 126),Z264,Z264⟩,⟨(R u93 Z1083 93),Z5523,(R u93 Z1083 93),(R u93 Z1083 93)⟩,⟨(R (R u103 Z2024 103) u104 104),(R (R Z7682 u24 24) u88 88),(R (R u103 Z2024 103) u104 104),(R (R u103 Z2024 103) u104 104)⟩,(R u60 Z3055 60)⟩,⟨⟨(R u65 Z434 65),(R Z4959 u106 106),(R u65 Z434 65),(R u65 Z434 65)⟩,⟨Z1351,(R (R Z5745 u62 62) u126 126),Z1351,Z1351⟩,Z2249,Z3527⟩,⟨⟨Z569,Z5110,Z569,Z569⟩,⟨(R Z1462 u124 124),(R (R Z6971 u24 24) u88 88),(R Z1462 u124 124),(R Z1462 u124 124)⟩,(R u113 Z2515 113),Z3794⟩⟩,⟨⟨⟨(R u65 Z118 65),(R Z4596 u106 106),(R u65 Z118 65),(R u65 Z118 65)⟩,⟨Z968,(R (R Z5338 u62 62) u126 126),Z968,Z968⟩,⟨(R u100 Z1800 100),(R (R Z7441 u16 16) u80 80),(R u100 Z1800 100),(R u100 Z1800 100)⟩,(R u103 Z2819 103)⟩,⟨⟨Z290,Z4814,Z290,Z290⟩,⟨(R Z1147 u88 88),Z5587,(R Z1147 u88 88),(R Z1147 u88 88)⟩,⟨(R u45 Z2084 45),Z7724,(R u45 Z2084 45),(R u45 Z2084 45)⟩,(R (R u63 (R Z3234 u61 61) 63) u64 64)⟩,⟨⟨Z479,Z4997,Z479,Z479⟩,⟨Z1389,(R (R Z6733 u16 16) u80 80),Z1389,Z1389⟩,(R (R u45 (R Z2312 u13 13) 45) u61 61),Z3579⟩,⟨⟨Z605,Z5142,Z605,Z605⟩,⟨(R (R u93 (R Z1499 u77 77) 93) u125 125),(R (R Z7173 u16 16) u80 80),(R (R u93 (R Z1499 u77 77) 93) u125 125),(R (R u93 (R Z1499 u77 77) 93) u125 125)⟩,(R u113 Z2551 113),Z3875⟩⟩,⟨⟨⟨(R Z167 u36 36),(R (R Z4703 u62 62) u126 126),(R Z167 u36 36),(R Z167 u36 36)⟩,⟨Z997,(R (R Z5406 u62 62) u126 126),Z997,Z997⟩,⟨(R u100 Z1868 100),Z7490,(R u100 Z1868 100),(R u100 Z1868 100)⟩,(R u49 Z2908 49)⟩,⟨⟨(R Z323 u39 39),(R (R Z4857 u62 62) u126 126),(R Z323 u39 39),(R Z323 u39 39)⟩,⟨(R Z1199 u88 88),(R Z5632 u106 106),(R Z1199 u88 88),(R Z1199 u88 88)⟩,Z2162,Z3337⟩,⟨⟨Z517,(R (R Z5045 u62 62) u126 126),Z517,Z517⟩,⟨Z1412,(R (R Z6787 u16 16) u80 80),Z1412,Z1412⟩,(R u109 Z2359 109),Z3641⟩,⟨⟨Z715,Z5197,Z715,Z715⟩,⟨(R u29 Z1555 29),(R (R Z7233 u24 24) u88 88),(R u29 Z1555 29),(R u29 Z1555 29)⟩,(R u113 Z2605 113),Z4099⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p27769 ok27769)
