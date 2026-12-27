import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H3_R1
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
private def s38406 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3408215) (lf 8781388847497343172622) (lf 57349)) (node (lf 8412526040113556504708) (lf 12214992950) (lf 9076870059731589120088) (lf 8412526040113556504708)) (node (lf 1613893) (lf 8264952087519248678956) (lf 1613893) (lf 1613893)) (node (lf 7986798631) (lf 1130538755796418572) (lf 7986798631) (lf 7986798631))) (node (node (lf 13356032135) (lf 107213927612460) (lf 7969822184643240591382) (lf 13356032135)) (node (lf 1433647) (lf 7895990175650529263644) (lf 1433647) (lf 1433647)) (node (lf 1513271053890756686) (lf 8855446057362144362542) (lf 1513271053890756686) (lf 1513271053890756686)) (node (lf 1080995317913796782) (lf 16846225512) (lf 1080995317913796782) (lf 1080995317913796782))) (node (node (lf 9731948684) (lf 1597480) (lf 130855172161606) (lf 9731948684)) (node (lf 134702859460757) (lf 6641602572536254922782) (lf 134702859460757) (lf 134702859460757)) (node (lf 6510288983) (lf 131953610063926) (lf 6510288983) (lf 6510288983)) (node (lf 1112522164304265398) (lf 1107994370387132486) (lf 1112522164304265398) (lf 1112522164304265398))) (node (node (lf 5972860937) (lf 16107724912) (lf 9076770953051996094502) (lf 5972860937)) (node (lf 1466539) (lf 11543085096) (lf 1466539) (lf 1466539)) (node (lf 1585320401457348688) (lf 138552827412566) (lf 1585320401457348688) (lf 1585320401457348688)) (node (lf 3391773) (lf 6789149491433807593480) (lf 3391773) (lf 3391773)))) (node (node (node (lf 1204363) (lf 3195235) (lf 1153040261392826382) (lf 1204363)) (node (lf 2751782949) (lf 14228258900) (lf 2751782949) (lf 2751782949)) (node (lf 15503909063) (lf 1080958476085739564) (lf 15503909063) (lf 15503909063)) (node (lf 13282160193960349040680) (lf 1071941932995690510) (lf 13282160193960349040680) (lf 13282160193960349040680))) (node (node (lf 7453250302387237781643) (lf 1597584) (lf 9076843001849941131286) (lf 7453250302387237781643)) (node (lf 1071952929991475342) (lf 819740899323330588) (lf 1071952929991475342) (lf 1071952929991475342)) (node (lf 48933972254741) (lf 7896071253637961613364) (lf 48933972254741) (lf 48933972254741)) (node (lf 141303419363565) (lf 1130512369127571492) (lf 141303419363565) (lf 141303419363565))) (node (node (lf 29139004465171) (lf 1008905283517022260) (lf 129757942218856) (lf 29139004465171)) (node (lf 93696104730989123407757334) (lf 8264952079822667284510) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 2056413) (lf 8265105220901695832128) (lf 2056413) (lf 2056413)) (node (lf 9445872513900345000124) (lf 1130534363923857512) (lf 9445872513900345000124) (lf 9445872513900345000124))) (node (node (lf 1269899) (lf 85771571281948) (lf 1098979471933440056) (lf 1269899)) (node (lf 8389107757) (lf 98964502642728) (lf 8389107757) (lf 8389107757)) (node (lf 106994141370981130044981282) (lf 698140414741495816) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 3211559) (lf 1153029265873731592) (lf 3211559) (lf 3211559)))) (node (node (node (lf 4630814725) (lf 3482023) (lf 135249863294996) (lf 4630814725)) (node (lf 3825541129) (lf 711654508266242076) (lf 3825541129) (lf 3825541129)) (node (lf 118760544960648) (lf 98967723868206) (lf 118760544960648) (lf 118760544960648)) (node (lf 68727060930605) (lf 1130533258775068692) (lf 68727060930605) (lf 68727060930605))) (node (node (lf 95118293049477) (lf 954848888547205148) (lf 108862791794726) (lf 95118293049477)) (node (lf 1369155863667114024) (lf 85770363322396) (lf 1369155863667114024) (lf 1369155863667114024)) (node (lf 9003002017000365523092) (lf 8855401024664405458996) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 68727329415253) (lf 1130533259983028262) (lf 68727329415253) (lf 68727329415253))) (node (node (lf 810733704834072708) (lf 963875879145463872) (lf 8560036937906308562980) (lf 810733704834072708)) (node (lf 9076626847213796245654) (lf 105563719991326) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 8389369941) (lf 1080980466318344270) (lf 8389369941) (lf 8389369941)) (node (lf 1157563658807279808) (lf 8559928836122088685576) (lf 1157563658807279808) (lf 1157563658807279808))) (node (node (lf 10551960982613777399830) (lf 95667175669800) (lf 1071964470836330564) (lf 10551960982613777399830)) (node (lf 8523358271) (lf 639016) (lf 8523358271) (lf 8523358271)) (node (lf 8929278100447367282850) (lf 1044920334828765192) (lf 8929278100447367282850) (lf 8929278100447367282850)) (node (lf 3375425) (lf 118756651761676) (lf 3375425) (lf 3375425)))) (node (node (node (lf 4764803079) (lf 3441021) (lf 101165136543766) (lf 4764803079)) (node (lf 59926403964941) (lf 1134992876326158364) (lf 59926403964941) (lf 59926403964941)) (node (lf 120959836651660) (lf 963865983540903982) (lf 120959836651660) (lf 120959836651660)) (node (lf 16175177901) (lf 16845668388) (lf 16175177901) (lf 16175177901))) (node (node (lf 96216999387275) (lf 1134996726899245086) (lf 134152767569976) (lf 96216999387275)) (node (lf 93091568025198314593337380) (lf 1080949680932519964) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 122610110881943) (lf 105565330604086) (lf 122610110881943) (lf 122610110881943)) (node (lf 1103514964915290292) (lf 891820488761327684) (lf 1103514964915290292) (lf 1103514964915290292))) (node (node (lf 100615985488007) (lf 14227767331) (lf 8781695104366632828964) (lf 100615985488007)) (node (lf 12416630964) (lf 9298122870339612098590) (lf 12416630964) (lf 12416630964)) (node (lf 8523620447) (lf 138546921832526) (lf 8523620447) (lf 8523620447)) (node (lf 3293449) (lf 127552476479496) (lf 3293449) (lf 3293449))) (node (node (lf 1351843) (lf 1135001673762045996) (lf 1044953867785797712) (lf 1351843)) (node (lf 141300197744825) (lf 1135039055815114792) (lf 141300197744825) (lf 141300197744825)) (node (lf 16443613413) (lf 747682759690207244) (lf 16443613413) (lf 16443613413)) (node (lf 3293511) (lf 9076473702282449567758) (lf 3293511) (lf 3293511))))) (node (node (node (node (lf 90119) (lf 3359067) (lf 8781397854696597929998) (lf 90119)) (node (lf 88859811120685952419553314) (lf 954868683783176256) (lf 8781713156148537688168) (lf 88859811120685952419553314)) (node (lf 11953940565910645915652) (lf 810742499382820908) (lf 11953940565910645915652) (lf 11953940565910645915652)) (node (lf 15638257863) (lf 16845488142) (lf 15638257863) (lf 15638257863))) (node (node (lf 1188972292462395396) (lf 105564056191040) (lf 882787995705966614) (lf 1188972292462395396)) (node (lf 7449468943) (lf 9297942725255005323292) (lf 7449468943) (lf 7449468943)) (node (lf 5839167571) (lf 1080959576537169966) (lf 5839167571) (lf 5839167571)) (node (lf 1974385) (lf 16846274670) (lf 1974385) (lf 1974385))) (node (node (lf 1543675923) (lf 963877534184423468) (lf 15570108496) (lf 1543675923)) (node (lf 9002857885867424759956) (lf 94568603549726) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 15101272279) (lf 954868679756595264) (lf 15101272279) (lf 15101272279)) (node (lf 1007723) (lf 127553751547984) (lf 1007723) (lf 1007723))) (node (node (lf 1261056275651919880) (lf 16912449603) (lf 1153052357631524902) (lf 1261056275651919880)) (node (lf 2056363) (lf 963865983540641832) (lf 2056363) (lf 2056363)) (node (lf 141302345474265) (lf 1080987064327864416) (lf 141302345474265) (lf 141302345474265)) (node (lf 3359007) (lf 8560036922513145774088) (lf 3359007) (lf 3359007)))) (node (node (node (lf 1597587) (lf 3211625) (lf 82473304375316) (lf 1597587)) (node (lf 3825541159) (lf 15033565280) (lf 3825541159) (lf 3825541159)) (node (lf 1035945575395639430) (lf 7896161321232462676012) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 16175145191) (lf 698140415546802196) (lf 16175145191) (lf 16175145191))) (node (node (lf 1206988891270258692) (lf 10939924606) (lf 107763145932836) (lf 1206988891270258692)) (node (lf 3154485289) (lf 9297978754052024352796) (lf 3154485289) (lf 3154485289)) (node (lf 102762974726248130400632852) (lf 864790092957876276) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 140753663541484) (lf 1130534359360454692) (lf 140753663541484) (lf 140753663541484))) (node (node (lf 5704425477) (lf 13087703092) (lf 130857722298476) (lf 5704425477)) (node (lf 105015777091751) (lf 810734802801426462) (lf 105015777091751) (lf 105015777091751)) (node (lf 2056415) (lf 963875881829974080) (lf 2056415) (lf 2056415)) (node (lf 14093884496544902398014) (lf 1130534364192292972) (lf 14093884496544902398014) (lf 14093884496544902398014))) (node (node (lf 10478164980977407000588) (lf 1134992877669023772) (lf 8781623057767711047736) (lf 10478164980977407000588)) (node (lf 12953559197) (lf 1080963973643681832) (lf 12953559197) (lf 12953559197)) (node (lf 1876163) (lf 738675560167014408) (lf 1876163) (lf 1876163)) (node (lf 3457327) (lf 1044909887320621064) (lf 3457327) (lf 3457327)))) (node (node (node (lf 13221568645) (lf 3309941) (lf 9002749779680795328532) (lf 13221568645)) (node (lf 1400875) (lf 8855148809891132719132) (lf 1400875) (lf 1400875)) (node (lf 127557845942408) (lf 100067235512366) (lf 127557845942408) (lf 127557845942408)) (node (lf 13429788193594314407980) (lf 16845553686) (lf 13429788193594314407980) (lf 13429788193594314407980))) (node (node (lf 6346382602072256233604) (lf 10940022812) (lf 129753513033766) (lf 6346382602072256233604)) (node (lf 92487031301390908245950482) (lf 116558702215196) (lf 92487031301390908245950482) (lf 92487031301390908245950482)) (node (lf 65426915254343) (lf 123157382692916) (lf 65426915254343) (lf 65426915254343)) (node (lf 13724904574675183108148) (lf 1130537658029604902) (lf 13724904574675183108148) (lf 13724904574675183108148))) (node (node (lf 7822230220957683957892) (lf 105561572532288) (lf 1153012775078117412) (lf 7822230220957683957892)) (node (lf 35737953558581) (lf 963857187447881758) (lf 35737953558581) (lf 35737953558581)) (node (lf 1843421) (lf 1080981565829988430) (lf 1843421) (lf 1843421)) (node (lf 3227907) (lf 82472499068936) (lf 3227907) (lf 3227907))) (node (node (lf 122606218043535) (lf 116557896908840) (lf 8781695121958818873412) (lf 122606218043535)) (node (lf 8523341871) (lf 1080980466318344232) (lf 8523341871) (lf 8523341871)) (node (lf 7047258181) (lf 1130534357481406472) (lf 7047258181) (lf 7047258181)) (node (lf 3522881) (lf 135249326424076) (lf 3522881) (lf 3522881)))) (node (node (node (lf 2617434119) (lf 3383707) (lf 118757322850326) (lf 2617434119)) (node (lf 95119232770189) (lf 6715389547731715719196) (lf 95119232770189) (lf 95119232770189)) (node (lf 129757137633420) (lf 95665967972398) (lf 129757137633420) (lf 129757137633420)) (node (lf 9298240007368016167084) (lf 13153894427) (lf 9298240007368016167084) (lf 9298240007368016167084))) (node (node (lf 96217938911371) (lf 107213926793256) (lf 13153992772) (lf 96217938911371)) (node (lf 101716973740181) (lf 774706000279437342) (lf 101716973740181) (lf 101716973740181)) (node (lf 118211661586583) (lf 963870381587415094) (lf 118211661586583) (lf 118211661586583)) (node (lf 69826975260759) (lf 1071964473856475204) (lf 69826975260759) (lf 69826975260759))) (node (node (lf 819742003734659206) (lf 1135023665269669972) (lf 8560118003799113007142) (lf 819742003734659206)) (node (lf 516147) (lf 1008893186406088734) (lf 516147) (lf 516147)) (node (lf 6376054815) (lf 963886876946251860) (lf 6376054815) (lf 6376054815)) (node (lf 3195149) (lf 135249057988616) (lf 3195149) (lf 3195149))) (node (node (lf 1351717) (lf 95667175931950) (lf 1108004263508508752) (lf 1351717)) (node (lf 1153027620231151800) (lf 6641611587432091074604) (lf 1153027620231151800) (lf 1153027620231151800)) (node (lf 16443547813) (lf 882790748511567884) (lf 16443547813) (lf 16443547813)) (node (lf 3539279) (lf 101164599672846) (lf 3539279) (lf 3539279))))) (node (node (node (node (lf 1138821) (lf 3539291) (lf 8707691943194918322190) (lf 1138821)) (node (lf 100617059360903) (lf 105562780975168) (lf 100617059360903) (lf 100617059360903)) (node (lf 14295801989) (lf 819749698637578284) (lf 14295801989) (lf 14295801989)) (node (lf 16040911015) (lf 882790748645785614) (lf 16040911015) (lf 16040911015))) (node (node (lf 1138699) (lf 13087408206) (lf 7969885235038023893014) (lf 1138699)) (node (lf 131403384971431) (lf 810733700068573212) (lf 131403384971431) (lf 131403384971431)) (node (lf 14295916691) (lf 819754093462863924) (lf 14295916691) (lf 14295916691)) (node (lf 62129856913489) (lf 16846340214) (lf 62129856913489) (lf 62129856913489))) (node (node (lf 14161191059) (lf 1135014320024813612) (lf 16509747280) (lf 14161191059)) (node (lf 1499191) (lf 7895990176750040891422) (lf 1499191) (lf 1499191)) (node (lf 761939) (lf 1135012667535769664) (lf 761939) (lf 761939)) (node (lf 2072701) (lf 138004682096720) (lf 2072701) (lf 2072701))) (node (node (lf 1261056277933621256) (lf 1597566) (lf 8560181064089500958776) (lf 1261056277933621256)) (node (lf 4362575925) (lf 1135002771930857512) (lf 4362575925) (lf 4362575925)) (node (lf 140752589668572) (lf 16107159664) (lf 140752589668572) (lf 140752589668572)) (node (lf 3490079) (lf 9076545756577952743432) (lf 3490079) (lf 3490079)))) (node (node (node (lf 1409359877) (lf 3457387) (lf 107762072190996) (lf 1409359877)) (node (lf 57728185999399) (lf 16912613500) (lf 57728185999399) (lf 57728185999399)) (node (lf 15638143175) (lf 8855401020266358947884) (lf 15638143175) (lf 15638143175)) (node (lf 109412288176133265261412394) (lf 1130494775867523092) (lf 109412288176133265261412394) (lf 109412288176133265261412394))) (node (node (lf 10537246859) (lf 878296495806578716) (lf 127554355527716) (lf 10537246859)) (node (lf 7583686697) (lf 105563585773596) (lf 7583686697) (lf 7583686697)) (node (lf 134704738771141) (lf 12080234548) (lf 134704738771141) (lf 134704738771141)) (node (lf 7986896979) (lf 882796796832153638) (lf 7986896979) (lf 7986896979))) (node (node (lf 83418980840616371454885892) (lf 864791188308672547) (lf 135255903092846) (lf 83418980840616371454885892)) (node (lf 135802102669479) (lf 8855256897381701435422) (lf 135802102669479) (lf 135802102669479)) (node (lf 1728667) (lf 131954281152576) (lf 1728667) (lf 1728667)) (node (lf 141304224686273) (lf 1130538762373087342) (lf 141304224686273) (lf 141304224686273))) (node (node (lf 103914386137229) (lf 783713206245113886) (lf 8707908139066776682552) (lf 103914386137229)) (node (lf 16980091061) (lf 954868679756480552) (lf 16980091061) (lf 16980091061)) (node (lf 1892547) (lf 828747552714588168) (lf 1892547) (lf 1892547)) (node (lf 3277107) (lf 8781695088973470040072) (lf 3277107) (lf 3277107)))) (node (node (node (lf 11074183301) (lf 3277175) (lf 9002893894868871446548) (lf 11074183301)) (node (lf 11611234443) (lf 774704900767809564) (lf 11611234443) (lf 11611234443)) (node (lf 15906463941) (lf 7822284274044454305838) (lf 15906463941) (lf 15906463941)) (node (lf 132507057873069) (lf 882790749182656534) (lf 132507057873069) (lf 132507057873069))) (node (node (lf 43433863536651) (lf 1135014318951071772) (lf 17181229094) (lf 43433863536651)) (node (lf 12282388627) (lf 8855401011470265925660) (lf 12282388627) (lf 12282388627)) (node (lf 65427317907527) (lf 1080962875072053300) (lf 65427317907527) (lf 65427317907527)) (node (lf 134706483601589) (lf 891813891691561016) (lf 134706483601589) (lf 134706483601589))) (node (node (lf 3691241495) (lf 123156241842254) (lf 8707691955289546227748) (lf 3691241495)) (node (lf 3825655849) (lf 86869874950174) (lf 3825655849) (lf 3825655849)) (node (lf 16980353237) (lf 1080987063388209230) (lf 16980353237) (lf 16980353237)) (node (lf 3416479) (lf 8707538817509052563464) (lf 3416479) (lf 3416479))) (node (node (lf 999903581552459926) (lf 138548129792040) (lf 8560262136579375169606) (lf 999903581552459926)) (node (lf 12953575583) (lf 14362001448) (lf 12953575583) (lf 12953575583)) (node (lf 7315693605) (lf 1130538755527983112) (lf 7315693605) (lf 7315693605)) (node (lf 3227973) (lf 1062926485121794060) (lf 3227973) (lf 3227973)))) (node (node (node (lf 10134560903) (lf 3506559) (lf 135249997512726) (lf 10134560903)) (node (lf 130304812884133) (lf 8855211860285916020764) (lf 130304812884133) (lf 130304812884133)) (node (lf 44535523106831) (lf 116559910174766) (lf 44535523106831) (lf 44535523106831)) (node (lf 62129856700463) (lf 13288824902) (lf 62129856700463) (lf 62129856700463))) (node (node (lf 783705509597364358) (lf 10939383848) (lf 130855037943876) (lf 783705509597364358)) (node (lf 134702322573461) (lf 86866653413406) (lf 134702322573461) (lf 134702322573461)) (node (lf 8191327264458147414166) (lf 1135007169977630774) (lf 8191327264458147414166) (lf 8191327264458147414166)) (node (lf 13798700558169410289718) (lf 138001997496390) (lf 13798700558169410289718) (lf 13798700558169410289718))) (node (node (lf 963870386419851398) (lf 14362001475) (lf 1153030367398641702) (lf 963870386419851398)) (node (lf 1548467) (lf 138549069316126) (lf 1548467) (lf 1548467)) (node (lf 15101321431) (lf 1080980467258097748) (lf 15101321431) (lf 15101321431)) (node (lf 3244303) (lf 7305649318299359805448) (lf 3244303) (lf 3244303))) (node (node (lf 88255274414891845003001860) (lf 95667176325166) (lf 1099005860212703312) (lf 88255274414891845003001860)) (node (lf 565315) (lf 8264925065921484406828) (lf 565315) (lf 565315)) (node (lf 7449944167) (lf 972862741059141644) (lf 7449944167) (lf 7449944167)) (node (lf 3293521) (lf 118756785979406) (lf 3293521) (lf 3293521))))) (node (node (node (node (lf 1138823) (lf 3440993) (lf 7969885230639977381902) (lf 1138823)) (node (lf 1035927981531652258) (lf 1179726) (lf 1035927981531652258) (lf 1035927981531652258)) (node (lf 12027736550504854511682) (lf 9298023798844391161900) (lf 12027736550504854511682) (lf 12027736550504854511682)) (node (lf 9076870068535266164902) (lf 972862741193359374) (lf 9076870068535266164902) (lf 9076870068535266164902))) (node (node (lf 11476770955) (lf 131951059927107) (lf 1062931982679932950) (lf 11476770955)) (node (lf 131403384938639) (lf 98966515908636) (lf 131403384938639) (lf 131403384938639)) (node (lf 8929188018558074372242) (lf 9297978767246163886132) (lf 8929188018558074372242) (lf 8929188018558074372242)) (node (lf 7584194665) (lf 1130494776941264932) (lf 7584194665) (lf 7584194665))) (node (node (lf 7748434236364146507923) (lf 1135002774548742190) (lf 130856380121176) (lf 7748434236364146507923)) (node (lf 65424633258007) (lf 7084360459103108497438) (lf 65424633258007) (lf 65424633258007)) (node (lf 104576584825608356753915930) (lf 8855392024062220468288) (lf 104576584825608356753915930) (lf 104576584825608356753915930)) (node (lf 114852565098911132447113276) (lf 1071975468972752984) (lf 114852565098911132447113276) (lf 114852565098911132447113276))) (node (node (lf 221195) (lf 85771570970652) (lf 972878680488017976) (lf 221195)) (node (lf 4094074925) (lf 1008905279020367912) (lf 4094074925) (lf 4094074925)) (node (lf 876645) (lf 698136016694919176) (lf 876645) (lf 876645)) (node (lf 3227941) (lf 828737103596027912) (lf 3227941) (lf 3227941)))) (node (node (node (lf 2483134469) (lf 3162479) (lf 127553281785876) (lf 2483134469)) (node (lf 7046766629) (lf 6420178592157042720796) (lf 7046766629) (lf 7046766629)) (node (lf 14564237449) (lf 131952938975276) (lf 14564237449) (lf 14564237449)) (node (lf 16040943787) (lf 1130512368053829652) (lf 16040943787) (lf 16040943787))) (node (node (lf 9731940485) (lf 864776894858919964) (lf 135250937036836) (lf 9731940485)) (node (lf 7583834157) (lf 963856087936253980) (lf 7583834157) (lf 7583834157)) (node (lf 9003002018649834406084) (lf 8265096207105371308084) (lf 9003002018649834406084) (lf 9003002018649834406084)) (node (lf 16577880275) (lf 972868789379727398) (lf 16577880275) (lf 16577880275))) (node (node (lf 99516339626117) (lf 12214362166) (lf 17181884534) (lf 99516339626117)) (node (lf 135801968320663) (lf 7822284265248361283614) (lf 135801968320663) (lf 135801968320663)) (node (lf 1810525) (lf 12885934144) (lf 1810525) (lf 1810525)) (node (lf 141304157569216) (lf 78074452492296) (lf 141304157569216) (lf 141304157569216))) (node (node (lf 990895282651873420) (lf 1080950781652107294) (lf 1153056756886061112) (lf 990895282651873420)) (node (lf 1564735) (lf 12885426216) (lf 1564735) (lf 1564735)) (node (lf 1925283) (lf 1130512367248523272) (lf 1925283) (lf 1925283)) (node (lf 3424567) (lf 666609716033650700) (lf 3424567) (lf 3424567)))) (node (node (node (lf 1105927) (lf 3219847) (lf 9002983966861419020308) (lf 1105927)) (node (lf 8633859947400709554314) (lf 963856087935942684) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 14832672909) (lf 105564793733166) (lf 14832672909) (lf 14832672909)) (node (lf 16175177957) (lf 1044920335768289302) (lf 16175177957) (lf 16175177957))) (node (node (lf 9961448981879698046982) (lf 954852741804097566) (lf 118759604551736) (lf 9961448981879698046982)) (node (lf 31339638464533) (lf 123155772080156) (lf 31339638464533) (lf 31339638464533)) (node (lf 119311441748167) (lf 864791189248278582) (lf 119311441748167) (lf 119311441748167)) (node (lf 134705544077493) (lf 1130531062167699512) (lf 134705544077493) (lf 134705544077493))) (node (node (lf 47832447049751) (lf 1597518) (lf 8781541981979301953572) (lf 47832447049751)) (node (lf 4362543145) (lf 9298113863140357341214) (lf 4362543145) (lf 4362543145)) (node (lf 16980353181) (lf 1135039055815114830) (lf 16980353181) (lf 16980353181)) (node (lf 3547567) (lf 107761266884616) (lf 3547567) (lf 3547567))) (node (node (lf 303139) (lf 864785696119324716) (lf 8707908146763358076998) (lf 303139)) (node (lf 864796144030826654) (lf 15033172008) (lf 864796144030826654) (lf 864796144030826654)) (node (lf 15906709733) (lf 1130484879725854732) (lf 15906709733) (lf 15906709733)) (node (lf 3162439) (lf 82472901722126) (lf 3162439) (lf 3162439)))) (node (node (node (lf 11208351879) (lf 86871082819614) (lf 7305658333195195957270) (lf 11208351879)) (node (lf 1062944631225090188) (lf 6715398554930970476572) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 61028197556239) (lf 8855401021365870575662) (lf 61028197556239) (lf 61028197556239)) (node (lf 132507192090799) (lf 14496235547) (lf 132507192090799) (lf 132507192090799))) (node (node (lf 79724190736521) (lf 131952334995496) (lf 13288210502) (lf 79724190736521)) (node (lf 101716973625493) (lf 10603528222) (lf 101716973625493) (lf 101716973625493)) (node (lf 9076798001593970114710) (lf 8855401025763917086774) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 135805928259766) (lf 1130533262130511942) (lf 135805928259766) (lf 135805928259766))) (node (node (lf 3825393673) (lf 1135030262339436640) (lf 1107976775717748774) (lf 3825393673)) (node (lf 1564851) (lf 810742494416699432) (lf 1564851) (lf 1564851)) (node (lf 1843297) (lf 123159664394326) (lf 1843297) (lf 1843297)) (node (lf 3424537) (lf 8781388844198808289288) (lf 3424537) (lf 3424537))) (node (node (lf 810742502000967812) (lf 864791193677463606) (lf 140753326932048) (lf 810742502000967812)) (node (lf 1614019) (lf 7084360466799689891884) (lf 1614019) (lf 1614019)) (node (lf 7986864231) (lf 1130534357749841932) (lf 7986864231) (lf 7986864231)) (node (lf 3375445) (lf 135249460641806) (lf 3375445) (lf 3375445)))))) (node (node (node (node (node (lf 90117) (lf 3424599) (lf 7305658328797149446158) (lf 90117)) (node (lf 1368103) (lf 1135007171320184886) (lf 1153052360986968152) (lf 1368103)) (node (lf 1459221260487139394) (lf 8855247897879028072492) (lf 1459221260487139394) (lf 1459221260487139394)) (node (lf 6912794663) (lf 698140415144149006) (lf 6912794663) (lf 6912794663))) (node (node (lf 7305658333200028598407) (lf 95668451541038) (lf 8560117995003019984918) (lf 7305658333200028598407)) (node (lf 3154468903) (lf 8264925057125391384604) (lf 3154468903) (lf 3154468903)) (node (lf 184724396580942) (lf 123156980039726) (lf 184724396580942) (lf 184724396580942)) (node (lf 131957436268718) (lf 15838961772) (lf 131957436268718) (lf 131957436268718))) (node (node (lf 9731948680) (lf 864785690951942188) (lf 135253218738246) (lf 9731948680)) (node (lf 134702322458773) (lf 7084324430306089467934) (lf 134702322458773) (lf 134702322458773)) (node (lf 6510288981) (lf 1080963974583681078) (lf 6510288981) (lf 6510288981)) (node (lf 2056315) (lf 1130538759688732742) (lf 2056315) (lf 2056315))) (node (node (lf 5973155861) (lf 1135039058432458864) (lf 1153040263003439142) (lf 5973155861)) (node (lf 1466523) (lf 94566456066088) (lf 1466523) (lf 1466523)) (node (lf 1585320401457315920) (lf 14362329174) (lf 1585320401457315920) (lf 1585320401457315920)) (node (lf 3440925) (lf 7305658325498614562824) (lf 3440925) (lf 3440925)))) (node (node (node (lf 1335435) (lf 3260771) (lf 8707908115977032499214) (lf 1335435)) (node (lf 31338833174565) (lf 1135023663994601556) (lf 31338833174565) (lf 31338833174565)) (node (lf 14430036103) (lf 11543363628) (lf 14430036103) (lf 14430036103)) (node (lf 1621353597059760168) (lf 1130534357884059662) (lf 1621353597059760168) (lf 1621353597059760168))) (node (node (lf 1155085) (lf 138549405024380) (lf 9076870023447705403414) (lf 1155085)) (node (lf 1071961176664260750) (lf 7896026204447548293148) (lf 1071961176664260750) (lf 1071961176664260750)) (node (lf 64327403610133) (lf 8265006135112823734324) (lf 64327403610133) (lf 64327403610133)) (node (lf 141303419363561) (lf 1044925283906158628) (lf 141303419363561) (lf 141303419363561))) (node (node (lf 1946329093) (lf 12080021539) (lf 130857453863016) (lf 1946329093)) (node (lf 101717107957927) (lf 8855247890182446678046) (lf 101717107957927) (lf 101717107957927)) (node (lf 1810587) (lf 8855401031261475225664) (lf 1810587) (lf 1810587)) (node (lf 9445872513899808129212) (lf 1130537662458789992) (lf 9445872513899808129212) (lf 9445872513899808129212))) (node (node (lf 1286173) (lf 954848892573876252) (lf 1107986671322398776) (lf 1286173)) (node (lf 8389107741) (lf 864791188308672552) (lf 8389107741) (lf 8389107741)) (node (lf 1892581) (lf 1130485978969063432) (lf 1892581) (lf 1892581)) (node (lf 3227943) (lf 7969885227341442498568) (lf 3227943) (lf 3227943)))) (node (node (node (lf 9463472261) (lf 3195253) (lf 17181081620) (lf 9463472261)) (node (lf 7046897705) (lf 7822131141761518780444) (lf 7046897705) (lf 7046897705)) (node (lf 127556637982856) (lf 819750794927980590) (lf 127556637982856) (lf 127556637982856)) (node (lf 68726792429613) (lf 1071941933398343700) (lf 68726792429613) (lf 68726792429613))) (node (node (lf 10537246853) (lf 954870333855924252) (lf 11140726822) (lf 10537246853)) (node (lf 1466419) (lf 7896161312436369653788) (lf 1466419) (lf 1466419)) (node (lf 9003002018649834291348) (lf 117659824472116) (lf 9003002018649834291348) (lf 9003002018649834291348)) (node (lf 68727329169461) (lf 1071947981182058534) (lf 68727329169461) (lf 68727329169461))) (node (node (lf 954848892909928580) (lf 12886237248) (lf 8707610890496253411364) (lf 954848892909928580)) (node (lf 9076653869361651826838) (lf 9298023791147809767454) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 6241820701) (lf 14227767374) (lf 6241820701) (lf 6241820701)) (node (lf 3162371) (lf 81372987424776) (lf 3162371) (lf 3162371))) (node (node (lf 10551960982613777399822) (lf 100065222246440) (lf 1098986069003206724) (lf 10551960982613777399822)) (node (lf 4228309023) (lf 8456355880) (lf 4228309023) (lf 4228309023)) (node (lf 1876069) (lf 1130531058946473992) (lf 1876069) (lf 1876069)) (node (lf 3408193) (lf 127552744914956) (lf 3408193) (lf 3408193)))) (node (node (node (lf 1543626759) (lf 3506557) (lf 107762206408726) (lf 1543626759)) (node (lf 3020201997) (lf 85770363011100) (lf 3020201997) (lf 3020201997)) (node (lf 129755929673868) (lf 1008901980485697582) (lf 129755929673868) (lf 129755929673868)) (node (lf 16980484325) (lf 11141341222) (lf 16980484325) (lf 16980484325))) (node (node (lf 87420906365063) (lf 1135014319085289502) (lf 135252279214136) (lf 87420906365063)) (node (lf 93091568025198314593337364) (lf 138548935098396) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 135804250415303) (lf 9298023804341949300790) (lf 135804250415303) (lf 135804250415303)) (node (lf 9298262528114529304756) (lf 107762542051396) (lf 9298262528114529304756) (lf 9298262528114529304756))) (node (node (lf 118208171532423) (lf 14228414548) (lf 9003056033251550101540) (lf 118208171532423)) (node (lf 12886417590) (lf 963857190132301854) (lf 12886417590) (lf 12886417590)) (node (lf 6510338079) (lf 8855401042256591503444) (lf 6510338079) (lf 6510338079)) (node (lf 3326217) (lf 129751499767816) (lf 3326217) (lf 3326217))) (node (node (lf 1368227) (lf 94567664697388) (lf 1062968266563715152) (lf 1368227)) (node (lf 141300197728441) (lf 131949851967528) (lf 141300197728441) (lf 141300197728441)) (node (lf 15906676933) (lf 1130494775330652172) (lf 15906676933) (lf 15906676933)) (node (lf 3342663) (lf 1153003977508569102) (lf 3342663) (lf 3342663))))) (node (node (node (node (lf 548883) (lf 3391835) (lf 1153012773601722382) (lf 548883)) (node (lf 88859811084653856798556166) (lf 1080969473349779520) (lf 9003074085033454960744) (lf 88859811084653856798556166)) (node (lf 1745093) (lf 7084369473998944649260) (lf 1745093) (lf 1745093)) (node (lf 15638257831) (lf 738675560569667598) (lf 15638257831) (lf 15638257831))) (node (node (lf 9731907719) (lf 105562780491840) (lf 7969876227838769135638) (lf 9731907719)) (node (lf 61026049777679) (lf 783712105525526556) (lf 61026049777679) (lf 61026049777679)) (node (lf 102158438002440724053245970) (lf 138550143057966) (lf 102158438002440724053245970) (lf 102158438002440724053245970)) (node (lf 62129856946281) (lf 16509747227) (lf 62129856946281) (lf 62129856946281))) (node (node (lf 82814444134824463330082835) (lf 11544059948) (lf 15838576720) (lf 82814444134824463330082835)) (node (lf 9002839869819446395028) (lf 774706005782396958) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 15101272277) (lf 963875879145553984) (lf 15101272277) (lf 15101272277)) (node (lf 2072827) (lf 138004279394384) (lf 2072827) (lf 2072827))) (node (node (lf 1261056277933637652) (lf 16913031292) (lf 8707746009480191049784) (lf 1261056277933637652)) (node (lf 2056347) (lf 1008901980485435432) (lf 2056347) (lf 2056347)) (node (lf 1153045214564942040) (lf 138553498501216) (lf 1153045214564942040) (lf 1153045214564942040)) (node (lf 3408159) (lf 8707610875103090622472) (lf 3408159) (lf 3408159)))) (node (node (node (lf 7158066364012550996100) (lf 3228009) (lf 90169885884436) (lf 7158066364012550996100)) (node (lf 2751782921) (lf 16107307120) (lf 2751782921) (lf 2751782921)) (node (lf 14564253893) (lf 116559775957036) (lf 14564253893) (lf 14564253893)) (node (lf 16175145189) (lf 10403086356) (lf 16175145189) (lf 16175145189))) (node (node (lf 86321394720907) (lf 13087408254) (lf 108862657576996) (lf 86321394720907)) (node (lf 4362461229) (lf 819740902544556060) (lf 4362461229) (lf 4362461229)) (node (lf 119311307530389) (lf 954862082686828596) (lf 119311307530389) (lf 119311307530389)) (node (lf 140753663541480) (lf 1107975678689460260) (lf 140753663541480) (lf 140753663541480))) (node (node (lf 5704687637) (lf 1135006073083625524) (lf 134156257230956) (lf 5704687637)) (node (lf 105015777091735) (lf 7084369466302363254814) (lf 105015777091735) (lf 105015777091735)) (node (lf 1826971) (lf 8855446067257749012544) (lf 1826971) (lf 1826971)) (node (lf 14093884496544365527102) (lf 1130537662727225452) (lf 14093884496544365527102) (lf 14093884496544365527102))) (node (node (lf 10478164998020038606868) (lf 85771571675164) (lf 9002983986652628320312) (lf 10478164998020038606868)) (node (lf 16980123837) (lf 12214255656) (lf 16980123837) (lf 16980123837)) (node (lf 1876131) (lf 1130493675550572552) (lf 1876131) (lf 1876131)) (node (lf 3178801) (lf 1071931485487497224) (lf 3178801) (lf 3178801)))) (node (node (node (lf 10000375941) (lf 3162487) (lf 8707691946493453205524) (lf 10000375941)) (node (lf 3154485291) (lf 86871887822876) (lf 3154485291) (lf 3154485291)) (node (lf 5302214667) (lf 9297978763947629002798) (lf 5302214667) (lf 5302214667)) (node (lf 13429788193594314358828) (lf 738675561106538518) (lf 13429788193594314358828) (lf 13429788193594314358828))) (node (node (lf 1171471) (lf 10469531676) (lf 130853024677926) (lf 1171471)) (node (lf 12282405043) (lf 9298113862040845713436) (lf 12282405043) (lf 12282405043)) (node (lf 48934106488855) (lf 1008905281033994292) (lf 48934106488855) (lf 48934106488855)) (node (lf 13724936101521842143284) (lf 1107976778201088038) (lf 13724936101521842143284) (lf 13724936101521842143284))) (node (node (lf 954862087519248516) (lf 116559171977294) (lf 7231952429390097743908) (lf 954862087519248516)) (node (lf 3825655861) (lf 1080950779504345118) (lf 3825655861) (lf 3825655861)) (node (lf 16980386013) (lf 14362001486) (lf 16980386013) (lf 16980386013)) (node (lf 3318163) (lf 6124994647185017716744) (lf 3318163) (lf 3318163))) (node (node (lf 122608365592727) (lf 117657408553000) (lf 1153049061109858372) (lf 122608365592727)) (node (lf 8523341855) (lf 14227767336) (lf 8523341855) (lf 8523341855)) (node (lf 7047258149) (lf 1098963530357309448) (lf 7047258149) (lf 7047258149)) (node (lf 3547567) (lf 17181016076) (lf 3547567) (lf 3547567)))) (node (node (node (lf 4764917767) (lf 3408255) (lf 127553416003606) (lf 4764917767)) (node (lf 130303739125925) (lf 774704903049543708) (lf 130303739125925) (lf 130303739125925)) (node (lf 44535523139655) (lf 7896161322331974303790) (lf 44535523139655) (lf 44535523139655)) (node (lf 1957999) (lf 13154607172) (lf 1957999) (lf 1957999))) (node (node (lf 96217938911367) (lf 95668450738216) (lf 118760409858116) (lf 96217938911367)) (node (lf 134702591025331) (lf 783713199668396062) (lf 134702591025331) (lf 134702591025331)) (node (lf 122609976533143) (lf 1008906378532208694) (lf 122609976533143) (lf 122609976533143)) (node (lf 69826975260727) (lf 1098986071620747332) (lf 69826975260727) (lf 69826975260727))) (node (node (lf 963857191810515078) (lf 1135023667417153620) (lf 8781478932684030279718) (lf 963857191810515078)) (node (lf 1007679) (lf 131951999451166) (lf 1007679) (lf 1007679)) (node (lf 8523604047) (lf 123159530176596) (lf 8523604047) (lf 8523604047)) (node (lf 3244301) (lf 17180983304) (lf 3244301) (lf 3244301))) (node (node (lf 29140078370853) (lf 1080959577745129518) (lf 140751984590928) (lf 29140078370853)) (node (lf 140750441922748) (lf 6715398563727063498796) (lf 140750441922748) (lf 140750441922748)) (node (lf 15369543845) (lf 891797947766325260) (lf 15369543845) (lf 15369543845)) (node (lf 3178833) (lf 107761669537806) (lf 3178833) (lf 3178833))))) (node (node (node (node (lf 1204357) (lf 3318163) (lf 8781478919489890746382) (lf 1204357)) (node (lf 127005875364007) (lf 116557896908878) (lf 127005875364007) (lf 127005875364007)) (node (lf 15369674949) (lf 7822284272944942678060) (lf 15369674949) (lf 15369674949)) (node (lf 16577781959) (lf 891797947900542990) (lf 16577781959) (lf 16577781959))) (node (node (lf 1006739467) (lf 116557896908867) (lf 8560181045397803286550) (lf 1006739467)) (node (lf 131403384971407) (lf 7822230220953321111580) (lf 131403384971407) (lf 131403384971407)) (node (lf 16309215443) (lf 8264961099116549947444) (lf 16309215443) (lf 16309215443)) (node (lf 7584211049) (lf 2097307) (lf 7584211049) (lf 7584211049))) (node (node (lf 12013723795) (lf 95668451000366) (lf 2097232) (lf 12013723795)) (node (lf 31339772698647) (lf 8855220868584682405918) (lf 31339772698647) (lf 31339772698647)) (node (lf 761931) (lf 105561572622400) (lf 761931) (lf 761931)) (node (lf 14020088513050675347516) (lf 138005084799056) (lf 14020088513050675347516) (lf 14020088513050675347516))) (node (node (lf 237595) (lf 138549404876924) (lf 8707755016679445807160) (lf 237595)) (node (lf 4362575917) (lf 95665967710248) (lf 4362575917) (lf 4362575917)) (node (lf 140752589668568) (lf 16912466044) (lf 140752589668568) (lf 140752589668568)) (node (lf 3522847) (lf 1153012773199069192) (lf 3522847) (lf 3522847)))) (node (node (node (lf 2483101701) (lf 3195245) (lf 108861583835156) (lf 2483101701)) (node (lf 57727112241161) (lf 1179774) (lf 57727112241161) (lf 57727112241161)) (node (lf 14564253833) (lf 117659287601196) (lf 14564253833) (lf 14564253833)) (node (lf 16040960235) (lf 828747553519894548) (lf 16040960235) (lf 16040960235))) (node (node (lf 11610988683) (lf 783715955829489692) (lf 129753378816036) (lf 11610988683)) (node (lf 7583834159) (lf 9298023790048298139676) (lf 7583834159) (lf 7583834159)) (node (lf 119311307415701) (lf 1135006070466002996) (lf 119311307415701) (lf 119311307415701)) (node (lf 16577896691) (lf 891803996086911014) (lf 16577896691) (lf 16577896691))) (node (node (lf 99516339626131) (lf 100060793061411) (lf 17181818990) (lf 99516339626131)) (node (lf 135802102669463) (lf 100066161770526) (lf 135802102669463) (lf 135802102669463)) (node (lf 2056395) (lf 9298239982621621616704) (lf 2056395) (lf 2056395)) (node (lf 141304224555201) (lf 140753461534830) (lf 141304224555201) (lf 141304224555201))) (node (node (lf 846763051944411276) (lf 819742003264143390) (lf 8781695115361749106744) (lf 846763051944411276)) (node (lf 12684992669) (lf 963875879145439272) (lf 12684992669) (lf 12684992669)) (node (lf 1892515) (lf 1130504670667014152) (lf 1892515) (lf 1892515)) (node (lf 3375413) (lf 9003056017858387312648) (lf 3375413) (lf 3375413)))) (node (node (node (lf 13221666949) (lf 3309943) (lf 7969885233938512265236) (lf 13221666949)) (node (lf 15772000427) (lf 783712100156768284) (lf 15772000427) (lf 15772000427)) (node (lf 13624713357) (lf 7896071250339426730030) (lf 13624713357) (lf 13624713357)) (node (lf 16980484331) (lf 891797948437413910) (lf 16980484331) (lf 16980484331))) (node (node (lf 43432789794823) (lf 107212853723164) (lf 107764488110136) (lf 43432789794823)) (node (lf 16308953267) (lf 117658213859356) (lf 16308953267) (lf 16308953267)) (node (lf 65426780905495) (lf 138550545711156) (lf 65426780905495) (lf 65426780905495)) (node (lf 139104664461525) (lf 1130512370469748792) (lf 139104664461525) (lf 139104664461525))) (node (node (lf 5838725143) (lf 131948912164899) (lf 8781478931584518651940) (lf 5838725143)) (node (lf 35737953542185) (lf 7896161313535881281566) (lf 35737953542185) (lf 35737953542185)) (node (lf 14832803997) (lf 15033172046) (lf 14832803997) (lf 14832803997)) (node (lf 3449251) (lf 90169080578056) (lf 3449251) (lf 3449251))) (node (node (lf 999903581552459918) (lf 9664708648) (lf 8781623065464292442182) (lf 999903581552459918)) (node (lf 12819292335) (lf 1135024762163740712) (lf 12819292335) (lf 12819292335)) (node (lf 7852564549) (lf 140747891343368) (lf 7852564549) (lf 7852564549)) (node (lf 3260741) (lf 1153040261258608652) (lf 3260741) (lf 3260741)))) (node (node (node (lf 11208302727) (lf 3539327) (lf 17181098006) (lf 11208302727)) (node (lf 130303739076749) (lf 94568469331996) (lf 130303739076749) (lf 130303739076749)) (node (lf 61028331806735) (lf 9298113871936450363438) (lf 61028331806735) (lf 61028331806735)) (node (lf 69826438324303) (lf 16845946950) (lf 69826438324303) (lf 69826438324303))) (node (node (lf 783713206245908618) (lf 13086867496) (lf 134153572876356) (lf 783713206245908618)) (node (lf 103916265447589) (lf 963857187447570462) (lf 103916265447589) (lf 103916265447589)) (node (lf 9076798002144061571222) (lf 100064014483510) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 135805995245751) (lf 1130522267014070342) (lf 135805995245751) (lf 135805995245751))) (node (node (lf 1543675913) (lf 14362894422) (lf 972868784883367974) (lf 1543675913)) (node (lf 1548459) (lf 10604232734) (lf 1548459) (lf 1548459)) (node (lf 15101321375) (lf 138552693194836) (lf 15101321375) (lf 15101321375)) (node (lf 3391763) (lf 7969732104954111623176) (lf 3391763) (lf 3391763))) (node (node (lf 88255274414894044026257412) (lf 954862086713409588) (lf 140753058463824) (lf 88255274414894044026257412)) (node (lf 581699) (lf 8855220876281263800364) (lf 581699) (lf 581699)) (node (lf 7986815079) (lf 1044920335097200652) (lf 7986815079) (lf 7986815079)) (node (lf 3195219) (lf 127552879132686) (lf 3195219) (lf 3195219))))) (node (node (node (node (lf 1204359) (lf 3490145) (lf 9076689875064563744782) (lf 1204359)) (node (lf 1035923583015338118) (lf 138548129792078) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 12027664488512300269574) (lf 954857684640317484) (lf 12027664488512300269574) (lf 12027664488512300269574)) (node (lf 1908841) (lf 1130522263255973902) (lf 1908841) (lf 1908841))) (node (node (lf 13624254603) (lf 131954482741360) (lf 1098960780235767830) (lf 13624254603)) (node (lf 131404458745999) (lf 9297969746852769595420) (lf 131404458745999) (lf 131404458745999)) (node (lf 1744981) (lf 819754096684089396) (lf 1744981) (lf 1744981)) (node (lf 7584194641) (lf 828752501791981604) (lf 7584194641) (lf 7584194641))) (node (node (lf 1220629) (lf 1135014320159031342) (lf 134154915053656) (lf 1220629)) (node (lf 65424633159703) (lf 810734799580200990) (lf 65424633159703) (lf 65424633159703)) (node (lf 1827037) (lf 116561118134336) (lf 1827037) (lf 1827037)) (node (lf 141304224719085) (lf 1130534362850115672) (lf 141304224719085) (lf 141304224719085))) (node (node (lf 1286299) (lf 774704907478728732) (lf 1044936275599687736) (lf 1286299)) (node (lf 4094074909) (lf 1080962874132037672) (lf 4094074909) (lf 4094074909)) (node (lf 942181) (lf 1130481580922486792) (lf 942181) (lf 942181)) (node (lf 3309861) (lf 8560117987306438590472) (lf 3309861) (lf 3309861)))) (node (node (node (lf 4630618117) (lf 3244399) (lf 129752305074196) (lf 4630618117)) (node (lf 31338833158153) (lf 6641539521041959993372) (lf 31338833158153) (lf 31338833158153)) (node (lf 15637979273) (lf 9298239971626505338924) (lf 15637979273) (lf 15637979273)) (node (lf 9224444023324234301610) (lf 85222083919892) (lf 9224444023324234301610) (lf 9224444023324234301610))) (node (node (lf 95118293082253) (lf 878307490923020316) (lf 17181212708) (lf 95118293082253)) (node (lf 7583834153) (lf 1080949679992717340) (lf 7583834153) (lf 7583834153)) (node (lf 8117540287063797563540) (lf 116560312827956) (lf 8117540287063797563540) (lf 8117540287063797563540)) (node (lf 16577880243) (lf 1130522264866586662) (lf 16577880243) (lf 16577880243))) (node (node (lf 117108525670533) (lf 13087719478) (lf 6789149506826970382372) (lf 117108525670533)) (node (lf 7010591510958326464662) (lf 7896071241543333707806) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 6510321749) (lf 1135012667670364224) (lf 6510321749) (lf 6510321749)) (node (lf 141304157438144) (lf 6051171642093026263048) (lf 141304157438144) (lf 141304157438144))) (node (node (lf 8117414155484147122316) (lf 10604380190) (lf 7969885260326791331908) (lf 8117414155484147122316)) (node (lf 4362592311) (lf 105561572507688) (lf 4362592311) (lf 4362592311)) (node (lf 1990851) (lf 85221278613512) (lf 1990851) (lf 1990851)) (node (lf 3359035) (lf 90169349013516) (lf 3359035) (lf 3359035)))) (node (node (node (lf 1006706695) (lf 3375485) (lf 9003074038853966594068) (lf 1006706695)) (node (lf 1417261) (lf 1008892084880736284) (lf 1417261) (lf 1417261)) (node (lf 15906414733) (lf 9298023799943902789678) (lf 15906414733) (lf 15906414733)) (node (lf 132507057823917) (lf 1071941933532561430) (lf 132507057823917) (lf 132507057823917))) (node (node (lf 9961593105863866925062) (lf 1008895937332641822) (lf 127555697705016) (lf 9961593105863866925062)) (node (lf 64325255864357) (lf 1008892086894460956) (lf 64325255864357) (lf 64325255864357)) (node (lf 119311441748119) (lf 7822284278442500816950) (lf 119311441748119) (lf 119311441748119)) (node (lf 1135041812513980628) (lf 1130533261190987832) (lf 1135041812513980628) (lf 1135041812513980628))) (node (node (lf 100615985488019) (lf 138551552344142) (lf 8560262117887677497380) (lf 100615985488019)) (node (lf 106115288719541) (lf 954849990877544478) (lf 106115288719541) (lf 106115288719541)) (node (lf 1826911) (lf 131949851967566) (lf 1826911) (lf 1826911)) (node (lf 3178761) (lf 108860778528776) (lf 3178761) (lf 3178761))) (node (node (lf 319523) (lf 954857688666898476) (lf 9076843028238220197958) (lf 319523)) (node (lf 1581121) (lf 1135030259721961512) (lf 1581121) (lf 1581121)) (node (lf 16443580645) (lf 698140415009931276) (lf 16443580645) (lf 16443580645)) (node (lf 3211591) (lf 6789077437138304417806) (lf 3211591) (lf 3211591)))) (node (node (node (lf 13355835527) (lf 107212988088350) (lf 747680006884605974) (lf 13355835527)) (node (lf 1062952877763674252) (lf 7084333436405832597532) (lf 1062952877763674252) (lf 1062952877763674252)) (node (lf 61028197523471) (lf 117659421818926) (lf 61028197523471) (lf 61028197523471)) (node (lf 132507192058031) (lf 14496784472) (lf 132507192058031) (lf 132507192058031))) (node (node (lf 79724123619464) (lf 131954482479144) (lf 118760544075846) (lf 79724123619464)) (node (lf 134702591025317) (lf 1134993975837786142) (lf 134702591025317) (lf 134702591025317)) (node (lf 1777753) (lf 117659958689846) (lf 1777753) (lf 1777753)) (node (lf 135805928128694) (lf 1071965573368102982) (lf 135805928128694) (lf 135805928128694))) (node (node (lf 5972877321) (lf 123156242088032) (lf 140748629082150) (lf 5972877321)) (node (lf 1564843) (lf 864785690750451752) (lf 1564843) (lf 1564843)) (node (lf 53332555800657) (lf 131955757547606) (lf 53332555800657) (lf 53332555800657)) (node (lf 3490073) (lf 9002749773083725561864) (lf 3490073) (lf 3490073))) (node (node (lf 1026919682631049378) (lf 100065222443062) (lf 1108016358136594512) (lf 1026919682631049378)) (node (lf 1630403) (lf 810742496161595436) (lf 1630403) (lf 1630403)) (node (lf 7449927751) (lf 1098963530625744908) (lf 7449927751) (lf 7449927751)) (node (lf 3391829) (lf 17181032462) (lf 3391829) (lf 3391829)))))) (node (node (node (node (node (lf 286725) (lf 3490135) (lf 747675608838094862) (lf 286725)) (node (lf 30239724216359) (lf 100065222836278) (lf 1153055659521900632) (lf 30239724216359)) (node (lf 1459212463387459588) (lf 98967589650476) (lf 1459212463387459588) (lf 1459212463387459588)) (node (lf 16040927463) (lf 1130485979371716622) (lf 16040927463) (lf 16040927463))) (node (node (lf 1122313) (lf 107214061830190) (lf 9076626829067826954262) (lf 1122313)) (node (lf 3154436111) (lf 8855220867485170778140) (lf 3154436111) (lf 3154436111)) (node (lf 184725470322766) (lf 1008901982499110958) (lf 184725470322766) (lf 184725470322766)) (node (lf 131957436235950) (lf 16846258284) (lf 131957436235950) (lf 131957436235950))) (node (node (lf 9731932296) (lf 878307491996762156) (lf 17181491270) (lf 9731932296)) (node (lf 6936804533563976614036) (lf 774706002561171486) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 123709622509781) (lf 138550679928886) (lf 123709622509781) (lf 123709622509781)) (node (lf 1024123) (lf 118757658394704) (lf 1024123) (lf 1024123))) (node (node (lf 5973155849) (lf 1135039060579942512) (lf 8707908129171172032550) (lf 5973155849)) (node (lf 2056371) (lf 819750793317302312) (lf 2056371) (lf 2056371)) (node (lf 1585320401323098192) (lf 1135024762298269782) (lf 1585320401323098192) (lf 1585320401323098192)) (node (lf 3490077) (lf 747672310303211528) (lf 3490077) (lf 3490077)))) (node (node (node (lf 1597579) (lf 3309923) (lf 9003074035555431710734) (lf 1597579)) (node (lf 22542605918217) (lf 116557897252948) (lf 22542605918217) (lf 22542605918217)) (node (lf 15503777927) (lf 1135001672419491884) (lf 15503777927) (lf 15503777927)) (node (lf 1621357445551800360) (lf 1107970730014720014) (lf 1621357445551800360) (lf 1621357445551800360))) (node (node (lf 1206980094170578948) (lf 138548129792067) (lf 91270471270436) (lf 1206980094170578948)) (node (lf 1071961176664227982) (lf 8264961085922410414108) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 64327135043605) (lf 105565196386356) (lf 64327135043605) (lf 64327135043605)) (node (lf 141303419347177) (lf 1130531060825522212) (lf 141303419347177) (lf 141303419347177))) (node (node (lf 3557007381) (lf 12080930868) (lf 135255500439656) (lf 3557007381)) (node (lf 101717107957911) (lf 98966650126366) (lf 101717107957911) (lf 101717107957911)) (node (lf 1827027) (lf 117660629778496) (lf 1827027) (lf 1827027)) (node (lf 9335178535360133824700) (lf 1108013062084804712) (lf 9335178535360133824700) (lf 9335178535360133824700))) (node (node (lf 33537050976269) (lf 1080949682140479516) (lf 140749837041720) (lf 33537050976269)) (node (lf 12953559221) (lf 963870381587218472) (lf 12953559221) (lf 12953559221)) (node (lf 1925349) (lf 10402988040) (lf 1925349) (lf 1925349)) (node (lf 3309863) (lf 1153030365385375752) (lf 3309863) (lf 3309863)))) (node (node (node (lf 10000343173) (lf 3228021) (lf 6789140490831622602772) (lf 10000343173)) (node (lf 7046766601) (lf 7895918118056491204636) (lf 7046766601) (lf 7046766601)) (node (lf 1044953874094915720) (lf 8264961095818015064110) (lf 1044953874094915720) (lf 1044953874094915720)) (node (lf 13429788193594314408036) (lf 1130538756333289492) (lf 13429788193594314408036) (lf 13429788193594314408036))) (node (node (lf 11610988677) (lf 1008895937198424092) (lf 118758396592166) (lf 11610988677)) (node (lf 3691421747) (lf 8265096193911231774748) (lf 3691421747) (lf 3691421747)) (node (lf 1761367) (lf 9298122882434240004148) (lf 1761367) (lf 1761367)) (node (lf 13724936101522781798452) (lf 1130534359494672422) (lf 13724936101522781798452) (lf 13724936101522781798452))) (node (node (lf 954862087519248530) (lf 12885450816) (lf 9002758795676143108132) (lf 954862087519248530)) (node (lf 9076653868811560468630) (lf 864777998329970718) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 8389369885) (lf 1135023662652096590) (lf 8389369885) (lf 8389369885)) (node (lf 3195139) (lf 7969660047360073564168) (lf 3195139) (lf 3195139))) (node (node (lf 86441664369572064459407374) (lf 105562780467240) (lf 9076770969544670511172) (lf 86441664369572064459407374)) (node (lf 8523341879) (lf 963886874261880872) (lf 8523341879) (lf 8523341879)) (node (lf 7315726437) (lf 1130533257969762312) (lf 7315726437) (lf 7315726437)) (node (lf 3440961) (lf 129751768203276) (lf 3440961) (lf 3440961)))) (node (node (node (lf 2617368583) (lf 3539325) (lf 108861718052886) (lf 2617368583)) (node (lf 7315234853) (lf 6420241642551826022428) (lf 7315234853) (lf 7315234853)) (node (lf 129757137682572) (lf 1080959575597367342) (lf 129757137682572) (lf 129757137682572)) (node (lf 15906676909) (lf 16845684774) (lf 15906676909) (lf 15906676909))) (node (node (lf 96216999387271) (lf 89620801896478) (lf 17181376568) (lf 96216999387271)) (node (lf 93091568025198314593222676) (lf 10470015004) (lf 93091568025198314593222676) (lf 93091568025198314593222676)) (node (lf 119311441649815) (lf 864791192469504054) (lf 119311441649815) (lf 119311441649815)) (node (lf 1135041811574325428) (lf 972885282054144068) (lf 1135041811574325428) (lf 1135041811574325428))) (node (node (lf 118209782210711) (lf 14227767363) (lf 1153049058962374692) (lf 118209782210711)) (node (lf 12886417588) (lf 123155906297886) (lf 12886417588) (lf 12886417588)) (node (lf 6376054863) (lf 117661971955796) (lf 6376054863) (lf 6376054863)) (node (lf 3522827) (lf 130851011411976) (lf 3522827) (lf 3522827))) (node (node (lf 1400995) (lf 819750799357165614) (lf 1071975465952673872) (lf 1400995)) (node (lf 106115624304824) (lf 16912449576) (lf 106115624304824) (lf 106115624304824)) (node (lf 15906676901) (lf 828747552983023628) (lf 15906676901) (lf 15906676901)) (node (lf 3457359) (lf 90169483231246) (lf 3457359) (lf 3457359))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3473755) (lf 828740402130911246) (lf 77978150488493595035746308)) (node (lf 88859811120682653817520134) (lf 12886081600) (lf 1153051262549065832) (lf 88859811120682653817520134)) (node (lf 1876165) (lf 100067101294636) (lf 1876165) (lf 1876165)) (node (lf 16577847527) (lf 747682759824424974) (lf 16577847527) (lf 16577847527))) (node (node (lf 9731907717) (lf 107215269789760) (lf 9076680872263355498518) (lf 9731907717)) (node (lf 91277957943849737030778894) (lf 6715425576528734748700) (lf 91277957943849737030778894) (lf 91277957943849737030778894)) (node (lf 14430150867) (lf 11677974574) (lf 14430150867) (lf 14430150867)) (node (lf 62129856946257) (lf 16510050422) (lf 62129856946257) (lf 62129856946257))) (node (node (lf 10134659219) (lf 11543273516) (lf 15972810832) (lf 10134659219)) (node (lf 9002857884217955877012) (lf 7084333437505344225310) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 123159866687700) (lf 1080969471202017344) (lf 123159866687700) (lf 123159866687700)) (node (lf 2056435) (lf 138004547862608) (lf 2056435) (lf 2056435))) (node (node (lf 10330573028832359645192) (lf 1335422) (lf 9002893914660080746552) (lf 10330573028832359645192)) (node (lf 9224227824150015983770) (lf 1080959575597105192) (lf 9224227824150015983770) (lf 9224227824150015983770)) (node (lf 123709958095064) (lf 15033417824) (lf 123709958095064) (lf 123709958095064)) (node (lf 3440927) (lf 8781397851398063046664) (lf 3440927) (lf 3440927)))) (node (node (node (lf 1089541) (lf 3309929) (lf 91269397528596) (lf 1089541)) (node (lf 7046766631) (lf 1135039057157390448) (lf 7046766631) (lf 7046766631)) (node (lf 15637995717) (lf 9298113870836938735660) (lf 15637995717) (lf 15637995717)) (node (lf 131957033582820) (lf 738675560972320788) (lf 131957033582820) (lf 131957033582820))) (node (node (lf 95117487743115) (lf 878288799225069596) (lf 11006509092) (lf 95117487743115)) (node (lf 7583686701) (lf 7822284264148849655836) (lf 7583686701) (lf 7583686701)) (node (lf 117112149942421) (lf 963869282075787316) (lf 117112149942421) (lf 117112149942421)) (node (lf 140753663525096) (lf 140748495478820) (lf 140753663525096) (lf 140753663525096))) (node (node (lf 29139004465157) (lf 1135006070465912884) (lf 135255768875116) (lf 29139004465157)) (node (lf 135802505339063) (lf 819741998834958366) (lf 135802505339063) (lf 135802505339063)) (node (lf 1728715) (lf 123158187999296) (lf 1728715) (lf 1728715)) (node (lf 115457101795695841518534718) (lf 1099009161364930670) (lf 115457101795695841518534718) (lf 115457101795695841518534718))) (node (node (lf 10478164998020038606860) (lf 86871082598430) (lf 9076770962947600744504) (lf 10478164998020038606860)) (node (lf 12685058221) (lf 100064014286888) (lf 12685058221) (lf 12685058221)) (node (lf 1925351) (lf 747682759421771784) (lf 1925351) (lf 1925351)) (node (lf 3211569) (lf 140746615816200) (lf 3211569) (lf 3211569)))) (node (node (node (lf 11074117765) (lf 3211639) (lf 9002839851673342902292) (lf 11074117765)) (node (lf 3154468875) (lf 9297870667660967264284) (lf 3154468875) (lf 3154468875)) (node (lf 1925323) (lf 819750798149206062) (lf 1925323) (lf 1925323)) (node (lf 139104396091627) (lf 747682760361295894) (lf 139104396091627) (lf 139104396091627))) (node (node (lf 25840603750411) (lf 13087506460) (lf 134151559610406) (lf 25840603750411)) (node (lf 12148170899) (lf 954848891365916700) (lf 12148170899) (lf 12148170899)) (node (lf 65426915254295) (lf 131953475846196) (lf 65426915254295) (lf 65426915254295)) (node (lf 139104664576213) (lf 1130538757541249062) (lf 139104664576213) (lf 139104664576213))) (node (node (lf 1237015) (lf 117653516173347) (lf 7305739405685070168100) (lf 1237015)) (node (lf 35737953558569) (lf 10603839518) (lf 35737953558569) (lf 35737953558569)) (node (lf 15101304989) (lf 1135024762163740750) (lf 15101304989) (lf 15101304989)) (node (lf 3326211) (lf 7305586267904576503816) (lf 3326211) (lf 3326211))) (node (node (lf 855771350710796430) (lf 131951059927080) (lf 972886377069412422) (lf 855771350710796430)) (node (lf 12953575607) (lf 1008923970718318632) (lf 12953575607) (lf 12953575607)) (node (lf 7852630117) (lf 1130537656016338952) (lf 7852630117) (lf 7852630117)) (node (lf 3178821) (lf 9002839847275296391180) (lf 3178821) (lf 3178821)))) (node (node (node (lf 4765048839) (lf 3441023) (lf 129752439291926) (lf 4765048839)) (node (lf 130303739125901) (lf 7822194192156302082076) (lf 130303739125901) (lf 130303739125901)) (node (lf 61028331806795) (lf 8265096203806836424750) (lf 61028331806795) (lf 61028331806795)) (node (lf 69826572574799) (lf 16845930564) (lf 69826572574799) (lf 69826572574799))) (node (node (lf 6420178585566483398790) (lf 107214061027368) (lf 127556503011396) (lf 6420178585566483398790)) (node (lf 99517816152213) (lf 819741997224230942) (lf 99517816152213) (lf 99517816152213)) (node (lf 135804116066455) (lf 1080963973643878454) (lf 135804116066455) (lf 135804116066455)) (node (lf 69826975162455) (lf 1107993270875504708) (lf 69826975162455) (lf 69826975162455))) (node (node (lf 963870386419851410) (lf 116559172321364) (lf 8560172046994641551398) (lf 963870386419851410)) (node (lf 94905178124558540946620442) (lf 9298239963929923944478) (lf 94905178124558540946620442) (lf 94905178124558540946620442)) (node (lf 6375989279) (lf 1008922873220038740) (lf 6375989279) (lf 6375989279)) (node (lf 3162383) (lf 6125057697579801018376) (lf 3162383) (lf 3162383))) (node (node (lf 88255274414894044227608610) (lf 11678122030) (lf 1062977062656868432) (lf 88255274414894044227608610)) (node (lf 140750441922744) (lf 7822203208151649861676) (lf 140750441922744) (lf 140750441922744)) (node (lf 9003074085041038983332) (lf 1130512367516958732) (lf 9003074085041038983332) (lf 9003074085041038983332)) (node (lf 3211601) (lf 108861181181966) (lf 3211601) (lf 3211601))))) (node (node (node (node (lf 1335429) (lf 3375457) (lf 9002839848374808018958) (lf 1335429)) (node (lf 127005338427527) (lf 117657408553038) (lf 127005338427527) (lf 127005338427527)) (node (lf 14295801989) (lf 8265006130714777223212) (lf 14295801989) (lf 14295801989)) (node (lf 16577781927) (lf 1130512367651176462) (lf 16577781927) (lf 16577781927))) (node (node (lf 80396297311661228071944203) (lf 117657408553027) (lf 9076689879462610255894) (lf 80396297311661228071944203)) (node (lf 105015105872015) (lf 7896017197248293535772) (lf 105015105872015) (lf 105015105872015)) (node (lf 14430134419) (lf 8855256909476329340980) (lf 14430134419) (lf 14430134419)) (node (lf 7584211025) (lf 2097403) (lf 7584211025) (lf 7584211025))) (node (node (lf 14161207443) (lf 1008901984982138926) (lf 127557845188696) (lf 14161207443)) (node (lf 65424767508519) (lf 95668115193886) (lf 65424767508519) (lf 65424767508519)) (node (lf 761883) (lf 7896161332227578953792) (lf 761883) (lf 761883)) (node (lf 14020088513050675216444) (lf 135250333057104) (lf 14020088513050675216444) (lf 14020088513050675216444))) (node (node (lf 253979) (lf 138546921832515) (lf 9002902921859335503928) (lf 253979)) (node (lf 4362575901) (lf 98961281417256) (lf 4362575901) (lf 4362575901)) (node (lf 140752589652184) (lf 137997836312584) (lf 140752589652184) (lf 140752589652184)) (node (lf 3178789) (lf 7231952413996934955016) (lf 3178789) (lf 3178789)))) (node (node (node (lf 4630585349) (lf 3244397) (lf 9932767252) (lf 4630585349)) (node (lf 3825541157) (lf 138548129808508) (lf 3825541157) (lf 3825541157)) (node (lf 15637995657) (lf 123156845821996) (lf 15637995657) (lf 15637995657)) (node (lf 15906726059) (lf 882790749048438804) (lf 15906726059) (lf 15906726059))) (node (node (lf 86321394720901) (lf 878297595318222876) (lf 130852890460196) (lf 86321394720901)) (node (lf 4362444841) (lf 864776898818342940) (lf 4362444841) (lf 4362444841)) (node (lf 134704738771093) (lf 98964502855732) (lf 134704738771093) (lf 134704738771093)) (node (lf 16443662547) (lf 1130512369261789222) (lf 16443662547) (lf 16443662547))) (node (node (lf 117108525670547) (lf 954863187500105782) (lf 135256305746036) (lf 117108525670547)) (node (lf 100617327796375) (lf 819742002056183838) (lf 100617327796375) (lf 100617327796375)) (node (lf 1663131) (lf 1080969472141819968) (lf 1663131) (lf 1663131)) (node (lf 141303419248833) (lf 1130538762775740532) (lf 141303419248833) (lf 141303419248833))) (node (node (lf 990878240020267148) (lf 864777999537930270) (lf 9003056044246666379320) (lf 990878240020267148)) (node (lf 16980091053) (lf 1008911876090232872) (lf 16980091053) (lf 16980091053)) (node (lf 1990891) (lf 882790748243132424) (lf 1990891) (lf 1990891)) (node (lf 3391797) (lf 1153049057083326472) (lf 3391797) (lf 3391797)))) (node (node (node (lf 13221798021) (lf 3449251) (lf 972858889278717972) (lf 13221798021)) (node (lf 11745452171) (lf 810733698323644444) (lf 11745452171) (lf 11745452171)) (node (lf 15906463885) (lf 8265006131814288850990) (lf 15906463885) (lf 15906463885)) (node (lf 15906726061) (lf 1130512368188047382) (lf 15906726061) (lf 15906726061))) (node (node (lf 43433863536647) (lf 864777994370547742) (lf 108863999754296) (lf 43433863536647)) (node (lf 16308920467) (lf 9298122869240100470812) (lf 16308920467) (lf 16308920467)) (node (lf 103366625961301253300994070) (lf 12080627764) (lf 103366625961301253300994070) (lf 103366625961301253300994070)) (node (lf 139104664461493) (lf 972878684984377400) (lf 139104664461493) (lf 139104664461493))) (node (node (lf 5838921751) (lf 131954482479182) (lf 9002839860469435924516) (lf 5838921751)) (node (lf 4362543157) (lf 8855392005370522796062) (lf 4362543157) (lf 4362543157)) (node (lf 2072797) (lf 123153758814286) (lf 2072797) (lf 2072797)) (node (lf 3482023) (lf 91268592222216) (lf 3482023) (lf 3482023))) (node (node (lf 8191210140077751713934) (lf 783720902826508332) (lf 9076770970644182138950) (lf 8191210140077751713934)) (node (lf 12819292319) (lf 117656200593448) (lf 12819292319) (lf 12819292319)) (node (lf 7852564517) (lf 698136016963354636) (lf 7852564517) (lf 7852564517)) (node (lf 3293509) (lf 81373390077966) (lf 3293509) (lf 3293509)))) (node (node (node (lf 13355786375) (lf 1335363) (lf 6125057705276382412822) (lf 13355786375)) (node (lf 846771849111306380) (lf 9297933718055750565916) (lf 846771849111306380) (lf 846771849111306380)) (node (lf 61028197556295) (lf 954858786970566702) (lf 61028197556295) (lf 61028197556295)) (node (lf 69826438094895) (lf 1269840) (lf 69826438094895) (lf 69826438094895))) (node (node (lf 783713206245908614) (lf 117653515862051) (lf 135253084520516) (lf 783713206245908614)) (node (lf 103916265447573) (lf 1008893184392364062) (lf 103916265447573) (lf 103916265447573)) (node (lf 9076770979996205891734) (lf 116560447045686) (lf 9076770979996205891734) (lf 9076770979996205891734)) (node (lf 135805189939383) (lf 1044943975603830854) (lf 135805189939383) (lf 135805189939383))) (node (node (lf 3825393685) (lf 15033172035) (lf 1044926379995037734) (lf 3825393685)) (node (lf 1548443) (lf 1134993975972691998) (lf 1548443) (lf 1548443)) (node (lf 14967038111) (lf 14228111444) (lf 14967038111) (lf 14967038111)) (node (lf 3178773) (lf 8560027915313891016712) (lf 3178773) (lf 3178773))) (node (node (lf 99517413499013) (lf 12080775220) (lf 1071986461069115472) (lf 99517413499013)) (node (lf 614467) (lf 9297942734051098345516) (lf 614467) (lf 614467)) (node (lf 7047274567) (lf 1130531059214909452) (lf 7047274567) (lf 7047274567)) (node (lf 3293523) (lf 129751902421006) (lf 3293523) (lf 3293523))))) (node (node (node (node (lf 1335431) (lf 3514795) (lf 8781623034677966864398) (lf 1335431)) (node (lf 1035927981061849222) (lf 9664708686) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 12027736546106338197510) (lf 963864884029276204) (lf 12027736546106338197510) (lf 12027736546106338197510)) (node (lf 1621357445551800420) (lf 1044920335231418382) (lf 1621357445551800420) (lf 1621357445551800420))) (node (node (lf 11476787339) (lf 1335440) (lf 1107967979624726550) (lf 11476787339)) (node (lf 855780147877691534) (lf 810733703289798684) (lf 855780147877691534) (lf 855780147877691534)) (node (lf 64327135158293) (lf 864790089736650804) (lf 64327135158293) (lf 64327135158293)) (node (lf 7584161873) (lf 882795697320525860) (lf 7584161873) (lf 7584161873))) (node (node (lf 1946329107) (lf 954862087988478004) (lf 135254426697816) (lf 1946329107)) (node (lf 93696104730989123407855638) (lf 7822230222052832739358) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 1810643) (lf 9298113881832055013440) (lf 1810643) (lf 1810643)) (node (lf 141304224653501) (lf 1130533264412213352) (lf 141304224653501) (lf 141304224653501))) (node (node (lf 1302683) (lf 783712106733486108) (lf 1062950674377605176) (lf 1302683)) (node (lf 8389107765) (lf 12080021544) (lf 8389107765) (lf 8389107765)) (node (lf 843843) (lf 698139315229851656) (lf 843843) (lf 843843)) (node (lf 3326245) (lf 8707691939896383438856) (lf 3326245) (lf 3326245)))) (node (node (node (lf 2483200005) (lf 3285391) (lf 130851816718356) (lf 2483200005)) (node (lf 57728185999397) (lf 6715326497336932417564) (lf 57728185999397) (lf 57728185999397)) (node (lf 15638143113) (lf 138550008840236) (lf 15638143113) (lf 15638143113)) (node (lf 1941613) (lf 972862741596012564) (lf 1941613) (lf 1941613))) (node (node (lf 10537279629) (lf 107212853329948) (lf 101166210285606) (lf 10537279629)) (node (lf 1369155862459154472) (lf 10469621788) (lf 1369155862459154472) (lf 1369155862459154472)) (node (lf 9003002018649834406036) (lf 9298113875234985246772) (lf 9003002018649834406036) (lf 9003002018649834406036)) (node (lf 9224480056519836713138) (lf 1044926383417786406) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 117110136348821) (lf 100064014393398) (lf 7305658340891777351716) (lf 117110136348821)) (node (lf 9076653869361651925158) (lf 8265006123018195828766) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 8389402717) (lf 963886874261880910) (lf 8389402717) (lf 8389402717)) (node (lf 1157563658807279808) (lf 6124958618387998687240) (lf 1157563658807279808) (lf 1157563658807279808))) (node (node (lf 1302559) (lf 86871083302942) (lf 9076689904751377694788) (lf 1302559)) (node (lf 4362592303) (lf 117653516173352) (lf 4362592303) (lf 4362592303)) (node (lf 1990819) (lf 137997836746760) (lf 1990819) (lf 1990819)) (node (lf 3391803) (lf 101164465455116) (lf 3391803) (lf 3391803)))) (node (node (node (lf 1543577607) (lf 3391869) (lf 90170020102166) (lf 1543577607)) (node (lf 3020251173) (lf 1080949679992406044) (lf 3020251173) (lf 3020251173)) (node (lf 15906611341) (lf 864786794422992942) (lf 15906611341) (lf 15906611341)) (node (lf 16980517101) (lf 1098963531296833558) (lf 16980517101) (lf 16980517101))) (node (node (lf 9961593105864873598982) (lf 10603487262) (lf 129754720993336) (lf 9961593105864873598982)) (node (lf 64324987297813) (lf 131951865233436) (lf 64324987297813) (lf 64324987297813)) (node (lf 122610110881991) (lf 7896071254737473241142) (lf 122610110881991) (lf 122610110881991)) (node (lf 1135041812513980596) (lf 1071957876786708536) (lf 1135041812513980596) (lf 1135041812513980596))) (node (node (lf 118208171532435) (lf 8456355907) (lf 1153040262869221412) (lf 118208171532435)) (node (lf 105565532897460) (lf 8855401012569777553438) (lf 105565532897460) (lf 105565532897460)) (node (lf 6510338135) (lf 16912449614) (lf 6510338135) (lf 6510338135)) (node (lf 3211529) (lf 9127460872) (lf 3211529) (lf 3211529))) (node (node (lf 352291) (lf 1080958478233501740) (lf 9003074066341757288518) (lf 352291)) (node (lf 4362592313) (lf 123153758814248) (lf 4362592313) (lf 4362592313)) (node (lf 15638241477) (lf 10403020812) (lf 15638241477) (lf 15638241477)) (node (lf 3227975) (lf 7305586271203111387150) (lf 3227975) (lf 3227975)))) (node (node (node (lf 11208417415) (lf 13087408168) (lf 7305739397988488773654) (lf 11208417415)) (node (lf 8707709974640019669132) (lf 783712102304301084) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 100949364644900102929465358) (lf 9298122879135705120814) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 131957436268774) (lf 16846094424) (lf 131957436268774) (lf 131957436268774))) (node (node (lf 79724123619464) (lf 1335336) (lf 127556637229126) (lf 79724123619464)) (node (lf 134702591025301) (lf 86869874638878) (lf 134702591025301) (lf 134702591025301)) (node (lf 53332287348821) (lf 123157516910646) (lf 53332287348821) (lf 53332287348821)) (node (lf 1112522164304265398) (lf 1130534361642156102) (lf 1112522164304265398) (lf 1112522164304265398))) (node (node (lf 5973155863) (lf 16107462768) (lf 8560262118987189125158) (lf 5973155863)) (node (lf 1564827) (lf 94563234840616) (lf 1564827) (lf 1564827)) (node (lf 12986944728738600517712) (lf 9298239994716249522262) (lf 12986944728738600517712) (lf 12986944728738600517712)) (node (lf 3522841) (lf 9076536749378697986056) (lf 3522841) (lf 3522841))) (node (node (lf 1026915284114751620) (lf 954863186225037366) (lf 140753461166160) (lf 1026915284114751620)) (node (lf 1663171) (lf 7822230229749414133804) (lf 1663171) (lf 1663171)) (node (lf 7449927719) (lf 1130537656284774412) (lf 7449927719) (lf 7449927719)) (node (lf 3424597) (lf 6125057700878335901710) (lf 3424597) (lf 3424597)))))) (node (node (node (node (node (lf 548869) (lf 3539287) (lf 8560036925811680657422) (lf 548869)) (node (lf 88858040197222780681601030) (lf 105562780581952) (lf 1153056759033544792) (lf 88858040197222780681601030)) (node (lf 1459221259480481796) (lf 9297969755648862617644) (lf 1459221259480481796) (lf 1459221259480481796)) (node (lf 16577798375) (lf 10403037198) (lf 16577798375) (lf 16577798375))) (node (node (lf 2751537159) (lf 98965710725172) (lf 7305793441184017317910) (lf 2751537159)) (node (lf 7449468967) (lf 95667980976156) (lf 7449468967) (lf 7449468967)) (node (lf 184725470445649) (lf 131953073193006) (lf 184725470445649) (lf 184725470445649)) (node (lf 131407344877742) (lf 15973179502) (lf 131407344877742) (lf 131407344877742))) (node (node (lf 1204243) (lf 954857689941966892) (lf 14496235600) (lf 1204243)) (node (lf 9002857885867424759972) (lf 8855211861385427648542) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 14564384981) (lf 12214845494) (lf 14564384981) (lf 14564384981)) (node (lf 1040507) (lf 138003205521488) (lf 1040507) (lf 1040507))) (node (node (lf 1261038683465875464) (lf 16912769148) (lf 1153049059096592422) (lf 1261038683465875464)) (node (lf 1400987) (lf 864786790262095912) (lf 1400987) (lf 1400987)) (node (lf 141302345490649) (lf 131956428636256) (lf 141302345490649) (lf 141302345490649)) (node (lf 3522845) (lf 7969741112153366380552) (lf 3522845) (lf 3522845)))) (node (node (node (lf 1335443) (lf 3178857) (lf 1153052356020912142) (lf 1335443)) (node (lf 57727112241189) (lf 14362476630) (lf 57727112241189) (lf 57727112241189)) (node (lf 127008023044231) (lf 94566456344620) (lf 127008023044231) (lf 127008023044231)) (node (lf 1621357445551783976) (lf 1130538755930636302) (lf 1621357445551783976) (lf 1621357445551783976))) (node (node (lf 1206988890263601156) (lf 138551552508028) (lf 101166076067876) (lf 1206988890263601156)) (node (lf 8781505959233624260750) (lf 100066027552796) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 102762089264516544363790356) (lf 9298023803242437673012) (lf 102762089264516544363790356) (lf 102762089264516544363790356)) (node (lf 132507124990184) (lf 1071946881670430756) (lf 132507124990184) (lf 132507124990184))) (node (node (lf 5704491029) (lf 12080144436) (lf 17181769832) (lf 5704491029)) (node (lf 135802102669491) (lf 9297969747952281223198) (lf 135802102669491) (lf 135802102669491)) (node (lf 1827019) (lf 9298122889031309770816) (lf 1827019) (lf 1827019)) (node (lf 14093884496544902529118) (lf 1130538761970434152) (lf 14093884496544902529118) (lf 14093884496544902529118))) (node (node (lf 51129237020685) (lf 10470162460) (lf 8560262128882793775160) (lf 51129237020685)) (node (lf 12953559213) (lf 1008906378532012072) (lf 12953559213) (lf 12953559213)) (node (lf 1990885) (lf 16845438984) (lf 1990885) (lf 1990885)) (node (lf 3326247) (lf 972852292208951304) (lf 3326247) (lf 3326247)))) (node (node (node (lf 11074084997) (lf 3277173) (lf 8707601874500905631764) (lf 11074084997)) (node (lf 57728185999369) (lf 8264852999531353325596) (lf 57728185999369) (lf 57728185999369)) (node (lf 127557845958792) (lf 8855256906177794457646) (lf 127557845958792) (lf 127557845958792)) (node (lf 13429734148749317144620) (lf 10403102742) (lf 13429734148749317144620) (lf 13429734148749317144620))) (node (node (lf 11611119757) (lf 1080971123422527516) (lf 127554489745446) (lf 11611119757)) (node (lf 3557187603) (lf 8855392004271011168284) (lf 3557187603) (lf 3557187603)) (node (lf 48934106587207) (lf 963869284760207412) (lf 48934106587207) (lf 48934106587207)) (node (lf 13724936101522781667380) (lf 1098969578946330662) (lf 13724936101522781667380) (lf 13724936101522781667380))) (node (node (lf 954862087049461892) (lf 1135012667535679552) (lf 9076545771971115532324) (lf 954862087049461892)) (node (lf 1515577) (lf 954849988058923038) (lf 1515577) (lf 1515577)) (node (lf 15101305045) (lf 116556688949326) (lf 15101305045) (lf 15101305045)) (node (lf 3219847) (lf 9002677715489687502856) (lf 3219847) (lf 3219847))) (node (node (lf 105014031999119) (lf 9664315432) (lf 1153040265016705092) (lf 105014031999119)) (node (lf 4228243487) (lf 1008922871206674472) (lf 4228243487) (lf 4228243487)) (node (lf 7852597349) (lf 1071941932593037320) (lf 7852597349) (lf 7852597349)) (node (lf 3506497) (lf 130851279847436) (lf 3506497) (lf 3506497)))) (node (node (node (lf 4764852231) (lf 3359103) (lf 10066984982) (lf 4764852231)) (node (lf 7315234829) (lf 6641602571436743295004) (lf 7315234829) (lf 7315234829)) (node (lf 1062970471896088716) (lf 11677581358) (lf 1062970471896088716) (lf 1062970471896088716)) (node (lf 16980484269) (lf 12349300792) (lf 16980484269) (lf 16980484269))) (node (node (lf 96217938927759) (lf 94568939094056) (lf 108864805060676) (lf 96217938927759)) (node (lf 101716973740197) (lf 1134992876461064220) (lf 101716973740197) (lf 101716973740197)) (node (lf 135804250415255) (lf 954863182198456374) (lf 135804250415255) (lf 135804250415255)) (node (lf 2023543) (lf 1044942876092203076) (lf 2023543) (lf 2023543))) (node (node (lf 118209782145159) (lf 14228676692) (lf 7305739406784581795878) (lf 118209782145159)) (node (lf 516157) (lf 9298167906335885885470) (lf 516157) (lf 516157)) (node (lf 8523604055) (lf 9298122900026426048596) (lf 8523604055) (lf 8523604055)) (node (lf 3178765) (lf 134149546344456) (lf 3178765) (lf 3178765))) (node (node (lf 1466531) (lf 864786795630952494) (lf 1098997064119550032) (lf 1466531)) (node (lf 1153027620231151800) (lf 1032232) (lf 1153027620231151800) (lf 1153027620231151800)) (node (lf 16443547845) (lf 1130504670935449612) (lf 16443547845) (lf 16443547845)) (node (lf 3490127) (lf 91268994875406) (lf 3490127) (lf 3490127))))) (node (node (node (node (lf 1106053) (lf 3490139) (lf 7969822180245194080270) (lf 1106053)) (node (lf 88859811120685952352403462) (lf 1135012668878323776) (lf 9003083094431732973676) (lf 88859811120685952352403462)) (node (lf 1613957) (lf 9297978762848117375020) (lf 1613957) (lf 1613957)) (node (lf 16040911047) (lf 1130494775464869902) (lf 16040911047) (lf 16040911047))) (node (node (lf 79174032212100) (lf 9664315459) (lf 891795194960723990) (lf 79174032212100)) (node (lf 96218744414351) (lf 7084360458003596869660) (lf 96218744414351) (lf 96218744414351)) (node (lf 16309199059) (lf 1135002772065714222) (lf 16309199059) (lf 16309199059)) (node (lf 7584211053) (lf 16509788278) (lf 7584211053) (lf 7584211053))) (node (node (lf 12013707411) (lf 13087637548) (lf 16375513168) (lf 12013707411)) (node (lf 9002857885867424645268) (lf 783713201815928862) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 778333) (lf 12885540928) (lf 778333) (lf 778333)) (node (lf 2056427) (lf 130852286480464) (lf 2056427) (lf 2056427))) (node (node (lf 1261056277933637640) (lf 1032259) (lf 7969885253729721565240) (lf 1261056277933637640)) (node (lf 1548349) (lf 11677319208) (lf 1548349) (lf 1548349)) (node (lf 1153045214564942040) (lf 138554572243056) (lf 1153045214564942040) (lf 1153045214564942040)) (node (lf 3473695) (lf 9002758780282980319240) (lf 3473695) (lf 3473695)))) (node (node (node (lf 872488965) (lf 3342697) (lf 101165002326036) (lf 872488965)) (node (lf 31338833174537) (lf 131951060041840) (lf 31338833174537) (lf 31338833174537)) (node (lf 13356277897) (lf 954857687458938924) (lf 13356277897) (lf 13356277897)) (node (lf 7449976939) (lf 747682760227078164) (lf 7449976939) (lf 7449976939))) (node (node (lf 9731940491) (lf 89620666974236) (lf 118758262374436) (lf 9731940491)) (node (lf 4362461225) (lf 7896071240443822080028) (lf 4362461225) (lf 4362461225)) (node (lf 121510599237781) (lf 1080962874132250676) (lf 121510599237781) (lf 121510599237781)) (node (lf 7986913395) (lf 1130504672680280102) (lf 7986913395) (lf 7986913395))) (node (node (lf 46732801187861) (lf 98964502765620) (lf 17181802604) (lf 46732801187861)) (node (lf 101717107859607) (lf 8264961087021922041886) (lf 101717107859607) (lf 101717107859607)) (node (lf 2056403) (lf 1008911878103760960) (lf 2056403) (lf 2056403)) (node (lf 141304224686305) (lf 1108016360619688046) (lf 141304224686305) (lf 141304224686305))) (node (node (lf 85837127663780156267462668) (lf 774706006990356510) (lf 1153040264211398712) (lf 85837127663780156267462668)) (node (lf 12685058205) (lf 105558351282216) (lf 12685058205) (lf 12685058205)) (node (lf 1990887) (lf 1130494775062216712) (lf 1990887) (lf 1990887)) (node (lf 3244337) (lf 8560262102494514708488) (lf 3244337) (lf 3244337)))) (node (node (node (lf 13221601413) (lf 3252619) (lf 7969876226739257507860) (lf 13221601413)) (node (lf 11745468587) (lf 711654511487467548) (lf 11745468587) (lf 11745468587)) (node (lf 1663115) (lf 864786791201767470) (lf 1663115) (lf 1663115)) (node (lf 16175177963) (lf 1130494776001740822) (lf 16175177963) (lf 16175177963))) (node (node (lf 43432789794827) (lf 1134996726765027356) (lf 135251071254566) (lf 43432789794827)) (node (lf 16308936883) (lf 8265105201110486532124) (lf 16308936883) (lf 16308936883)) (node (lf 65426781003799) (lf 9298239976024551850036) (lf 65426781003799) (lf 65426781003799)) (node (lf 139104664576181) (lf 882806692436803640) (lf 139104664576181) (lf 139104664576181))) (node (node (lf 2080563219) (lf 117660831105102) (lf 8560118002699601379364) (lf 2080563219)) (node (lf 4362543159) (lf 1134993975838097438) (lf 4362543159) (lf 4362543159)) (node (lf 1810645) (lf 117656200593486) (lf 1810645) (lf 1810645)) (node (lf 3350935) (lf 675614716265152520) (lf 3350935) (lf 3350935))) (node (node (lf 999886538786652302) (lf 1179688) (lf 1107994367903793222) (lf 999886538786652302)) (node (lf 12953575599) (lf 1080981565829988392) (lf 12953575599) (lf 12953575599)) (node (lf 7315693637) (lf 1107970729612066824) (lf 7315693637) (lf 7315693637)) (node (lf 3195205) (lf 972854491232206860) (lf 3195205) (lf 3195205)))) (node (node (node (lf 9597689991) (lf 3473791) (lf 130851950936086) (lf 9597689991)) (node (lf 103915460010125) (lf 7895981168451274506268) (lf 103915460010125) (lf 103915460010125)) (node (lf 61028331806791) (lf 8855392014166615818286) (lf 61028331806791) (lf 61028331806791)) (node (lf 69826572574767) (lf 13288128539) (lf 69826572574767) (lf 69826572574767))) (node (node (lf 711647915559436422) (lf 98966985670696) (lf 129755526299716) (lf 711647915559436422)) (node (lf 134702322573477) (lf 864777994169024542) (lf 134702322573477) (lf 134702322573477)) (node (lf 9076798002144061571270) (lf 12214452278) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 69826975031351) (lf 108862053679174) (lf 69826975031351) (lf 69826975031351))) (node (node (lf 963870385950048390) (lf 14362632278) (lf 8781541983078813581350) (lf 963870385950048390)) (node (lf 1564861) (lf 1080950780444147742) (lf 1564861) (lf 1564861)) (node (lf 8523603999) (lf 131955623329876) (lf 8523603999) (lf 8523603999)) (node (lf 3211535) (lf 6789140484234552836104) (lf 3211535) (lf 3211535))) (node (node (lf 88255274378863047984037892) (lf 1135002773273673774) (lf 1071984262045827152) (lf 88255274378863047984037892)) (node (lf 140750441906360) (lf 7895990184446622285868) (lf 140750441906360) (lf 140750441906360)) (node (lf 1892455) (lf 85221547048972) (lf 1892455) (lf 1892455)) (node (lf 3244369) (lf 9530114062) (lf 3244369) (lf 3244369))))) (node (node (node (node (lf 1597573) (lf 3408225) (lf 1153029266276384782) (lf 1597573)) (node (lf 819750800901554310) (lf 131951059927118) (lf 819750800901554310) (lf 819750800901554310)) (node (lf 1630279) (lf 105564659515436) (lf 1630279) (lf 1630279)) (node (lf 15503777959) (lf 85221681266702) (lf 15503777959) (lf 15503777959))) (node (node (lf 9597722763) (lf 131952335257712) (lf 972859988790345750) (lf 9597722763)) (node (lf 131404458746023) (lf 8264952078723155656732) (lf 131404458746023) (lf 131404458746023)) (node (lf 16309182611) (lf 100067638165556) (lf 16309182611) (lf 16309182611)) (node (lf 62129722695761) (lf 747687708499165220) (lf 62129722695761) (lf 62129722695761))) (node (node (lf 14161436819) (lf 11678277678) (lf 129756868477016) (lf 14161436819)) (node (lf 65424767508503) (lf 783713205037154334) (lf 65424767508503) (lf 65424767508503)) (node (lf 778323) (lf 8265096213702441074752) (lf 778323) (lf 778323)) (node (lf 14020088513050138345532) (lf 1130533263338471512) (lf 14020088513050138345532) (lf 14020088513050138345532))) (node (node (lf 221203) (lf 138551552360572) (lf 9076689898154307928120) (lf 221203)) (node (lf 8389140541) (lf 954862082686615592) (lf 8389140541) (lf 8389140541)) (node (lf 843877) (lf 698134917183275016) (lf 843877) (lf 843877)) (node (lf 3195173) (lf 7305739390291907379208) (lf 3195173) (lf 3195173)))) (node (node (node (lf 1409392645) (lf 3309933) (lf 118757188632596) (lf 1409392645)) (node (lf 2751766537) (lf 711654505716105244) (lf 2751766537) (lf 2751766537)) (node (lf 15638143173) (lf 1008900882987483180) (lf 15638143173) (lf 15638143173)) (node (lf 16040943819) (lf 891797948303196180) (lf 16040943819) (lf 16040943819))) (node (node (lf 95117487743109) (lf 810737553593761820) (lf 134151425392676) (lf 95117487743109)) (node (lf 7583670313) (lf 954848888547295260) (lf 7583670313) (lf 7583670313)) (node (lf 134704470204565) (lf 7896161325630509187124) (lf 134704470204565) (lf 134704470204565)) (node (lf 16443662515) (lf 91269867634726) (lf 16443662515) (lf 16443662515))) (node (node (lf 117110136283283) (lf 12215148598) (lf 17181868148) (lf 117110136283283)) (node (lf 105015642742935) (lf 864777995108745246) (lf 105015642742935) (lf 105015642742935)) (node (lf 9224371956932425629850) (lf 138551351017536) (lf 9224371956932425629850) (lf 9224371956932425629850)) (node (lf 141304157569248) (lf 630578719991365640) (lf 141304157569248) (lf 141304157569248))) (node (node (lf 990895282651873428) (lf 86871082909726) (lf 1153051259327840312) (lf 990895282651873428)) (node (lf 16980091037) (lf 1080969471201902632) (lf 16980091037) (lf 16980091037)) (node (lf 1925315) (lf 891797947497889800) (lf 1925315) (lf 1925315)) (node (lf 3424565) (lf 1153052355618258952) (lf 3424565) (lf 3424565)))) (node (node (node (lf 7231862348606289805445) (lf 3187075) (lf 1098959680724140052) (lf 7231862348606289805445)) (node (lf 15772016811) (lf 954848888546983964) (lf 15772016811) (lf 15772016811)) (node (lf 15906611397) (lf 8855301942174068244526) (lf 15906611397) (lf 15906611397)) (node (lf 139104396091621) (lf 85222218137622) (lf 139104396091621) (lf 139104396091621))) (node (node (lf 43433863667727) (lf 107212987547678) (lf 12348686392) (lf 43433863667727)) (node (lf 1482805) (lf 963856090620674076) (lf 1482805) (lf 1482805)) (node (lf 103367511432038939215151126) (lf 1135006070600597556) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 139104664330421) (lf 1044936279022436408) (lf 139104664330421) (lf 139104664330421))) (node (node (lf 30238650327059) (lf 639043) (lf 8560172045895129923620) (lf 30238650327059)) (node (lf 3825639465) (lf 116558836432926) (lf 3825639465) (lf 3825639465)) (node (lf 1810589) (lf 16107044942) (lf 1810589) (lf 1810589)) (node (lf 3514795) (lf 101164197019656) (lf 3514795) (lf 3514795))) (node (node (lf 1335331) (lf 819749699845537836) (lf 1153040265150922822) (lf 1335331)) (node (lf 12819226783) (lf 1080987063388209192) (lf 12819226783) (lf 12819226783)) (node (lf 6778560549) (lf 698139315498287116) (lf 6778560549) (lf 6778560549)) (node (lf 3342661) (lf 1153002877996924942) (lf 3342661) (lf 3342661)))) (node (node (node (lf 10134610055) (lf 107212853870620) (lf 8560027923010472411158) (lf 10134610055)) (node (lf 1062952877763674276) (lf 774704906270769180) (lf 1062952877763674276) (lf 1062952877763674276)) (node (lf 43435743043599) (lf 8265105211006091182126) (lf 43435743043599) (lf 43435743043599)) (node (lf 110620845065368920025317422) (lf 2056272) (lf 110620845065368920025317422) (lf 110620845065368920025317422))) (node (node (lf 783713206178758790) (lf 123151745089571) (lf 17181474884) (lf 783713206178758790)) (node (lf 134702859493557) (lf 1080950779504033822) (lf 134702859493557) (lf 134702859493557)) (node (lf 9076798002144061472918) (lf 9298113876334496874550) (lf 9076798002144061472918) (lf 9076798002144061472918)) (node (lf 135805928259798) (lf 1130531063107223622) (lf 135805928259798) (lf 135805928259798))) (node (node (lf 5972877333) (lf 15033983072) (lf 1071947978161913894) (lf 5972877333)) (node (lf 2056381) (lf 783720896249823272) (lf 2056381) (lf 2056381)) (node (lf 123160269340830) (lf 1135023662786642004) (lf 123160269340830) (lf 123160269340830)) (node (lf 3408153) (lf 8707601867903835865096) (lf 3408153) (lf 3408153))) (node (node (lf 125906229502117) (lf 98965711208500) (lf 1099008059235991632) (lf 125906229502117)) (node (lf 680003) (lf 6715425585324827770924) (lf 680003) (lf 680003)) (node (lf 7047274535) (lf 1071941932861472780) (lf 7047274535) (lf 7047274535)) (node (lf 3342675) (lf 130851414065166) (lf 3342675) (lf 3342675))))) (node (node (node (node (lf 1597575) (lf 3539297) (lf 9076770939857856561166) (lf 1597575)) (node (lf 8486322024707295297670) (lf 1080980468466057300) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 12027736550504384708614) (lf 1008900880974069804) (lf 12027736550504384708614) (lf 12027736550504384708614)) (node (lf 13282160193960349040680) (lf 1130531059349127182) (lf 13282160193960349040680) (lf 13282160193960349040680))) (node (node (lf 13624270987) (lf 1179715) (lf 8560262110191096102934) (lf 13624270987)) (node (lf 1071961176664260774) (lf 7084369465202851627036) (lf 1071961176664260774) (lf 1071961176664260774)) (node (lf 64327403610181) (lf 7822284277342989189172) (lf 64327403610181) (lf 64327403610181)) (node (lf 132507192107241) (lf 891802896575283236) (lf 132507192107241) (lf 132507192107241))) (node (node (lf 3556941843) (lf 954862082686738484) (lf 17181638744) (lf 3556941843)) (node (lf 93696104703966975552176150) (lf 7896017198347805163550) (lf 93696104703966975552176150) (lf 93696104703966975552176150)) (node (lf 1810635) (lf 954868682575216704) (lf 1810635) (lf 1810635)) (node (lf 9445872513900345131196) (lf 1071984265065775208) (lf 9445872513900345131196) (lf 9445872513900345131196))) (node (node (lf 1269907) (lf 810733704497758236) (lf 1071957873766563896) (lf 1269907)) (node (lf 4094009373) (lf 1135006070465789992) (lf 4094009373) (lf 4094009373)) (node (lf 942147) (lf 1130484879457419272) (lf 942147) (lf 942147)) (node (lf 3162407) (lf 8781478916191355863048) (lf 3162407) (lf 3162407)))) (node (node (node (lf 4630683653) (lf 3309935) (lf 134150351650836) (lf 4630683653)) (node (lf 57727112224777) (lf 7084261378811794538524) (lf 57727112224777) (lf 57727112224777)) (node (lf 127557845958852) (lf 11543756844) (lf 127557845958852) (lf 127557845958852)) (node (lf 68726792478765) (lf 1044920335634071572) (lf 68726792478765) (lf 68726792478765))) (node (node (lf 11611021453) (lf 954852741669879836) (lf 107763280150566) (lf 11611021453)) (node (lf 1369155863667130408) (lf 1134992876326469660) (lf 1369155863667130408) (lf 1369155863667130408)) (node (lf 9002984002601856041108) (lf 954862085505450036) (lf 9002984002601856041108) (lf 9002984002601856041108)) (node (lf 2007157) (lf 1130531060959739942) (lf 2007157) (lf 2007157))) (node (node (lf 117110136283269) (lf 954868679756505152) (lf 7969741127546529169444) (lf 117110136283269)) (node (lf 9076653869361651925142) (lf 8855301933377975222302) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 6510321693) (lf 1008922871206674510) (lf 6510321693) (lf 6510321693)) (node (lf 141303352131776) (lf 6789041405042750504968) (lf 141303352131776) (lf 141303352131776))) (node (node (lf 10551960965571011592206) (lf 94567664025640) (lf 972885277557784644) (lf 10551960965571011592206)) (node (lf 4362592287) (lf 131948912164904) (lf 4362592287) (lf 4362592287)) (node (lf 1597603) (lf 972862740790706184) (lf 1597603) (lf 1597603)) (node (lf 3350935) (lf 108861046964236) (lf 3350935) (lf 3350935)))) (node (node (node (lf 2617319431) (lf 3416479) (lf 91269531746326) (lf 2617319431)) (node (lf 7315234859) (lf 10469310492) (lf 7315234859) (lf 7315234859)) (node (lf 129757137682628) (lf 954858784151945262) (lf 129757137682628) (lf 129757137682628)) (node (lf 139104396091565) (lf 11007123492) (lf 139104396091565) (lf 139104396091565))) (node (node (lf 87420906365067) (lf 10603749406) (lf 130854232637496) (lf 87420906365067)) (node (lf 93089501971846011145191444) (lf 9298239962830412316700) (lf 93089501971846011145191444) (lf 93089501971846011145191444)) (node (lf 135804653084887) (lf 8855301946572114755638) (lf 135804653084887) (lf 135804653084887)) (node (lf 1135041812513849524) (lf 1130534360702631992) (lf 1135041812513849524) (lf 1135041812513849524))) (node (node (lf 118209782145171) (lf 963886874261880899) (lf 8707908128071660404772) (lf 118209782145171)) (node (lf 105565532897460) (lf 117658348077086) (lf 105565532897460) (lf 105565532897460)) (node (lf 6510338127) (lf 1032270) (lf 6510338127) (lf 6510338127)) (node (lf 3227913) (lf 118756383326216) (lf 3227913) (lf 3227913))) (node (node (lf 417827) (lf 11543904300) (lf 1153052359779008582) (lf 417827)) (node (lf 1441187619047702584) (lf 16107044904) (lf 1441187619047702584) (lf 1441187619047702584)) (node (lf 15638241445) (lf 738675560435449868) (lf 15638241445) (lf 15638241445)) (node (lf 3260743) (lf 7969669057857863204878) (lf 3260743) (lf 3260743)))) (node (node (node (lf 13355901063) (lf 94568939913260) (lf 828744800177422358) (lf 13355901063)) (node (lf 1062952877763625100) (lf 7822203199355556839452) (lf 1062952877763625100) (lf 1062952877763625100)) (node (lf 62128917192783) (lf 963865986225324078) (lf 62128917192783) (lf 62128917192783)) (node (lf 1080995317913796782) (lf 15570526312) (lf 1080995317913796782) (lf 1080995317913796782))) (node (node (lf 79724123619464) (lf 548904) (lf 129755660517446) (lf 79724123619464)) (node (lf 103915996881045) (lf 6420241643651337650206) (lf 103915996881045) (lf 103915996881045)) (node (lf 5973401685) (lf 1008906380545622070) (lf 5973401685) (lf 5973401685)) (node (lf 135805122822326) (lf 1130537660177088582) (lf 135805122822326) (lf 135805122822326))) (node (node (lf 3825377289) (lf 16107044931) (lf 9002983976757023670310) (lf 3825377289)) (node (lf 2056383) (lf 1008900880973791272) (lf 2056383) (lf 2056383)) (node (lf 1585320401457348696) (lf 1080981566769725526) (lf 1585320401457348696) (lf 1585320401457348696)) (node (lf 3375389) (lf 1153011673687425032) (lf 3375389) (lf 3375389))) (node (node (lf 1026919682161262724) (lf 1080963975791640630) (lf 9076843038133824847960) (lf 1026919682161262724)) (node (lf 1728707) (lf 7896017206044386557996) (lf 1728707) (lf 1728707)) (node (lf 7986798663) (lf 1107970729880502284) (lf 7986798663) (lf 7986798663)) (node (lf 3539285) (lf 7305649321597894688782) (lf 3539285) (lf 3539285)))))))
set_option maxRecDepth 524288 in
private def p38406 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x4e0e38e838c89ef2864515866d146513d627a852509ed4e0624684f2a6ff1acc2f385c0a6fb1284204430f86360c3a3b0c5ff09a6107a1a1c8130ec10d061a0837906854bde0ec92f6861f076c187537b850203d29bcc1db062a08c410693190c491dc64278770a6ef004c0078168a6eb003c0b5430f8bee01a4106430b861e0dc41855373832a1c1c2b083cb0e52488c0e053718a8e4dbe2b8858ca51f0204947536da6da329c1d08bf8a6db0e5c1c88393180d05c60b8902f030243620b8c17f030a40da0b6c171003605b21a9c35326c94dae9b5936d216208ec86d536d847e091c853536b9ec23d5c11e8f52a6d344dc85d82dd20854d9e0f0804d03f14d961ac8ca4a6c74d8c81b90d902ea41a29b1d363205e05f48145363830605dc8305361821a0502372c5470a16163236fc6e50b4e1b7a3e4c02101621f229afc54b0e5e16429aec7390b254d6e2fa8622a6b317ac100467f8c6619fa9abc09701914d5634386a683a70dd41b7857303a5087e1ea83d7043d4d4e1e9833aa6a304340b5534f8b46169433f482f8f7e20ba9a6c5e324ed4d2e0868146a69304f41845347812e03c237fc70b0e751bee37d85af0dfd492e0ce924b0a6d4d0e09a9342a68b078c30a821e8b2b0f3c95545938b2a146c2c9431d863a21b43dcc8550f714d0e2a981b68373066c0dc53418ae6163299fc48f0d79210e42c8842a67b025c077533b83ca0944015531380c24c4a99cc31504194cde1e783e4a66b00742e053338c0610761f9841ca6630fcc036841e908f20f4423532f85960e32996c05302854cae0f186110b814ca61f08738a64f1a0c3ad5325822a136c24c53238c2201cc10d532181121e5e3cb931f90b21d7298ec82b0f5f213c3d7531b8c42082c98cc683104d1fc640987f0a62f215c3d55315a6061faa989c3f3083a4c46044930f8fb2215c3ad530d80360084077530b849e0a724e3c47f138d1ff642a87fc8d73170438686b90a6d4c26302862ca60f076494281f290bb142c3a0475190ba1d44982c8170afd101e1f8840688330fcc20c530390ae1f62980d301218e08848585301847208b485252ff8a4614d423041ef83b207ba389c7050e254bf614e86808d6b1c3435a52fb85d60e3297cc3f10b92101a35ac6b50a6d4bde16c85cb007a07c297ac5c90c454bce36b8720a5e304340a152ef8a9e102c23052ed832a0f0c0a881c0a5d706541e380d703854ba636986cd0b814b9e40d881d0f8d07460ce81d0a5cb135c3a3c7530f191c8e2aa8722829711fc33691fc828b0514009814a87df078402385e905f607fa1f6c3ef06de0fb23a2c00d0e8e1d12214c07f08514b8e2c0872b25c3219c40a477990aa1de2214c3fb09da184c21452df83c60cbc10e52dd8d2617c431252db896a143296cc60b04394b5e04e828f01d94b562ed862ca5a70b4c1c652d18a9e1192967c2cb06794b360298146a59700840b552c990ae209a963c10d02dd21261fc81e100aa00aa41cc85710711d2e3a58848a58b388c7108536a587204c3ea52c190b21e5a95fc6b30df94af616b835e900b043c1c6479d80a20c0c0a3474f8e9e1e72050c1a101411e2640287888dc7183c30b829e8d6f0bbc2f486b70dc54ac69588788a46f19ac151478f8eaa1e3a3f2d2370fc94aee319867ca573185410e52b783c6087a95ac11302d14ace0868168a56321a440a52af827604d401552ad8b6a1b72955c24f05454aa62a784baa54f184c952c3fb08514a2e9458580a5470fec30b8428a513066c94452a183c6185c10f529f87520faa94ec48d09814a6e3e8876b909e1daa94cc3ab07d54a1e0cd9286906b213c41a52978d661b6a94ac54908c14a4e3858722a52321643e7528f8c2e0872946c781102d1d563aa87e4a51748b440b480590d2216a401c81d10091d4e3a98802a4f7066c93d52898aae4a1e1d481b8a50b1f54409879aa50715542335281874e496290ac557242949ee2ac927aa4ff1f3c42c8828a4fb06740d080eea4f70edc0dc5279a4d649de3198668a4eb1edc42a8860a4e7183433e5271849e0a7a937c5a30df149b62d785b50cf949ae2d185a50cf949a63ab8862a4cf028c31e9258a4cb183437c5241873e4902931c86710b51c9e383856b0cda1c9a930c3a707c9497e1a282a787020a9a92ec0c30371496e0f281e707194966127827aa4af1e7c42b87cca4ab113c29b52538e160ed433387248f2b1c143ca5251a4720f7a927c7c30f03217c3c0524d81d6074a925c11503a11ed642f87b4a4930ff41ff8536a48f122426b5245818a07d413e524382361afc25e52418a8a190438b523f859648f612783ad071948ee0c98545035548e691687c28f9306e40da83af028d1e562a287148d0b1e54341c8570f3d03d634185ad0d0903ce079801901e91d663ac87c8a46f210443747a990821ea291ac10d005548ce062827aa46306740e9522f891a12f2916c85f10b948ae03780eea44b1c1c91252298f82489e4348788a44b15b40ca866d07961cac0e1922390e21e4640e879090cf21a44335221814609ea90fc51308f948761d283e4a437093c90cc3ad04ed485e43388690f8148560cd80c7076606e23c2c55f0ac62d323abc7570f09484e23f855f0b0106de0cd81b6a423064c29f8395035516160ca8563077e07022c1c44d08bd143e2c2850f0b05) (ReplayFast.packedGroup 6 0x181c9ee485790ae453c116913aa86b155c0da400d8ee20032a19c54f286312eca17c52d08c150b6293858ca8571fbc3e84627904e189631385970c4950a62b981cea83742bc265905ca7ef113c0504ea19d3e3a8429b525f87a6497a9f0c4070b2e10729ecc52708c14ec693f9338a6334c6499c539b883a1f743f78484a72317d420e537f80ca0a142fb820aa6f31fc441653398b9218828b0c69d0d2a45828acd391273d3ffe18084b890b32164999485d90ba3ffc2399158a5e702ac01552c9a84a180c1428858a4bb49b4a05524d8e6a0fb2920c86b245a1f2a800c3d510d315cc918485f8a9a06d242ec47108de400242cc7e30f4e082a42bc2430452450242ac61104352146188816c909f49249fb48418bc2217241ec07d283520c62fb9378904b17dc96448238bee4ce2145c5fb0515207602d939a90371a3c9f0481387f24dfa408c06d27611d861f98760901f01b49ec435387b60d4a406c70b25e506ae0c981aa838706540e1480b8aae497238cc7050e3107b60ec81ec83e707640f941f183b207c20d6c193035906be0c981ae8353064c0d4440387e2100a202c3f1080907160ca81c4838306540e041bf832a06fa107c1db041d081e0ed8206883f0fcc20f420b83b6082a104c1db041120261eb924c8e5b1c1c39647298e0e1ca23e5c70524811c56382871488370fcc20d47178e0a1c5a395c7070e5502563e580948f271f2c3c947878f961e1a3bec7cb0ef91ec640e87b08fcf207440d47bf903a1f9a3bdc81d0ef51d363df874c8ec71efc3b1474990261d223f0c8130fc118c642086308f6f21543db477390be1dca1b6c85f06d9042e42f810a8f7b21a43de42c9907a0b223fbc83d10a11fbe42787ee8ecb21643b2476990b21da23a1c8570e8518c641886308b4320942d047f59046168228cc8110a311fce40685188f7b202428c47b1901e14623b9c80b0a31122e3fb848a8ecb1fcc24547498fea122a1b6c7bd06d90b263d882c882171dcc08540958eca0252006c74900191d0e3a1800c8e9b1d3400653878e3617849c354278b6a19a2a12c60300da11c420e53cd83364f329edc06727b5508e2a69340a6e314149b8539f80da4e7a10fc1e3043d4d660f09358a67f1c3499f532587fe4c92999c06d26651c8e3858722a5d715b497552f7847a4bdaa10c3cf24c14b5e03c92d68233067c08c46bd8e1a1af212cc1e504b1086e0f1821a8433078c10c41b3833606ca0dac19b036906ee0cd81ba8403078410041ff83c207fa0fdc1e103f507f60f081fc842f078c10b463b8e1e18ea390c70b0e411c7e385871e89330ffc24c41f983c207e20e7c19d039d07560ce81d4839b06740e647258e161c923cac3a30f294ae603e92b8a73b01f49ce52a181024a82929c55524a5507e1c0837b067950761b083a506c5506e0f1816d01ce085aa0cc6890cf9505e06f802aa82b166433b420d8bee076ca01820c84ff0bc41c6427984f20dcc13f537d80ea4a9298dc03f26f94b26116931a8f3f17d43cf92c926b54c8e1028aa690a7214c3f0523f87a648fa10ec07303c64c8c3088291052e0872a09c2d7028d1f6603993a88f4f1efc3d3479f83b60fcc3cf87d9041a107c18884c502dd504608692f1005602f42ab940f889e119210ec21d281b0c8c1c6540b8c1a1bda98dc1db050e1a4c98d5409a6321882a03c02101e1501601f92f524fe4df299cc2312672500e98c8622a803023c00880f0a573078c19c92b8a7ff4e2c31053fd86620d8a9fdc1e30662185410c47c98aae1f229d4c1e327514fe640b87fb90be1fea9bec3f10b924df29f7c3f327dd4afe30a8331257d4fde35a8537022a12629fac081254510261f88408a7e7171c31153f183b608329ccc3b107190a2e0ed93db05164e62947c1e3251d4fbe265841ea713076c9c4528f865e4a3a9cdc5f72735026e04d8536a7db01ec95253eb8b9217c49f4c6930c414ea630a93a8905f1d8c4178620a7cf20bc3b144ab895614da9f2c54f09794b8e2b092e29067216441953e38ba61294364476d90ae1db241dc84f10754f8613385cf0c8d4c5e98b82bca78b076c9e253df84aa0a723ddc8690f760db29cdc1db04564e6a9eec6b30ded4f6e2fd847b08394f66189939ea7af078c94752d983c64b62261c045011d12fe25f851d09854f562ed86a326114f4e30392bea7a310749e7c0db0ee21f729e6c55303694f2e303862ca79314b429384eea78f0e0414e53c584160afc98bd3170f3d4f0e1b9829ca7830f3419d837107c94efe199816ca77b0bd4174838ca673076c99c46478c5e191a9ddc2fd02894ee626286faa76f16c42d9802aa76b0c941c653b3850203c29d8c3f306361d849cf9391a7221f8222cc45908a614da9d7c061272d19fe34f867e9043216441085a0a75b19c46c848539026214a42ec71b10ba1b6a3eac1e304391d2e3a587d49097215c42553ab8fc219dc409883ea673180499c53a9866208729d3c69f0c0a1a029d2c69f25754e8e34f8680a7431e043c5531f84ae0e323e7d31f0f9d4e7e0ed860304194e7630592dea7370a1410553998fc24e44105539787e617fc264841ea72b134c35786f0a72712cc0a1539190261e929c7c52708bd13862da868689b7138426d8536a71b188c9c5d303104d4e26143820aa70f19a42da86daa70b0fc42e9849f0811)) (q (ReplayFast.packedGroup 6 0x7eaa90c5472a4156260fd95878bd217943925585817a4a22ac1c3b7252556064339558aaff15c42c8557d8ffa12a2abdc21126a5194632d86510b8155e61e08728aab315acaac5577873a1b0c38a44d79006135aabac5490b1902b605b80acaae715b41e59558aae319bc39540ad815a00aaab7c2cb061155b605f86672a9555ae2938464aad314b42325567817e041293ac39d24ea1c52ab2c0790545558e41087daaaaf0eccaab556190ce1caaaafc4910231557610880e505391ffe3c387feaab71cbc2c955598cda1caaaabc54d2a3555562f281feaaa70e8c2a2863d0e2d55461d3952caa9f02ec93d554d8d7e0c22aa5d42d08c9552603c802aaa8f1984aa2c0bf04f51e3e3c7847caa870eaca96552387ae548aaa0c3cb0e5254fe91181c2aa7b1ccc6c7553b8cea1caaa9cc6ef1af554de09281aaa4eb49d417147e58e561f9423e5535870209daa99c37b04ed54c609e81b6aa5f19d46ab552d879e0faaa95c3cf054554a62a69440aa4f1bbc39455258a4a12e2a90c5712a41548e0738868aa4314142c7551f81ce0a8a10cc60b0431200e4018870aa3b17a40fd551b817606e23bbc7810eed54661e6835b2439545e25a86deaa2b01440fc5513879607143949511829a1b9c19f550f8a9a4a1aa86c54d03713d2e83c950d00da01ac7a5550da0f23e0c0348f4ca0f3017402f806120f1542e2eb94c0aa13177ca83c04703f948d603b9234aa0b180c10553998dc21b6c1659398a6434c84a6055038402031c0a2547f80f251faa80c4b50f3953fe34e8624a9fb00cc99094e4a9f715d40e854f9a8fe0a640b280f6a9ef17dc2e594c2a88f1294a23546180f25182a7ac5f70c4553ce1d483e4a9e301340fe54ef8f4a0d0c04454d580a25352a09c5d7282553b62ba9230a9d7177c98454e98bd60154a4f52df80fa4b7a17fc05105fe07e41d99360a9cf01442f4830303fd13ae27592a4a9cb172ca6054e3811252b61a194aca9c31f0c1ef54df8bea00cc2e584dc8c7318e412c54dd8b6a169437054db8b9617c434994b12981536601794d780b60222417c10d05f2051a26ec82f0111136626e84d90a6d4ffe2f8869108de4ffa9c4c5fd271153562ef94d385f207faa68c5d7080d533e2fd802f08de4c4aa66c44d0c75532e165833ea64f0224993820aa99301f4a5054c786560d8aa62c617043509be179826ea9871a7431047678e861d9c05353ffa7fe1072a42c06f01f2025ca4254c18072098c0f742d9807e0b640f854bf8bd207faa57c041295e07c2a48d491105152f616583d3067d4c7615e931d0c4952ee28d84f2a9730eb492c54b7817e118aa5ac04700e65282a59c5df03f952c696088290c4152be960882926b552b64168624a95714942c654a78082175ca5382d929531f5c3a781f0a94f128420454a58472528a137c26f03f1528e2eb81ef250a1022a50c60b0bbe527e3ea821b03fe48fc0fe549d8bd607faa4dc3a707ca52661bd827aa92f17ac0fe549580e2023aa49c04703f1524696081f0a91f0ebca46c557036d522e02085cb29131884a43c8292522101aa09c041081207c424d9412a63317dc98c44698bee08cc105446388c6147c23448598c0601b4143846f10b15216301806d0d064ecc10554838cc21a9aa40c5f5273551fe14c8611256d505e086941726a1518614c8854a7634ec4a2444af87aa0cfa255c4af09554fbe2e4946128913f9603593ee81bb03747f2426d84da18d4a32547d879a0f9aa3dc03b27c151e62bf8773102d4f8624287ed0fd64a4498193e0a8ef019c9ed8289279d51d61218624a8e70b2c18254718c2a086aa36c501144d4f4e169933ea71b095c2e047dfa8da12123b8d27f0c4903769e98067215a11c406e87710fbe1f6485790b9087a10e42ff90b1215210742e49303104e1a7430e47df8ee24f4c03390ad08e2429c857843d087242c4854824327191dc69e990ad082e037403984fb28e2100421f860b04361f5414083110fbe1f643b890b88fbf03749e98417215a13eca388401087e429c039860b0faa0c4410d82810ee242e495c817d20b91dc603384710bfe4e5c26487db0fba1f7c94887710fee036c37880030b36101aa38d471215210ec8585471a7a642b4238947101ba1f6485c84c91a9551c623880670bea107498188270d3a1894a37c243214d51b62f887eb0fde20e441586770b321872a35c63928cb026412c53d3a7a642aaa30d27f0c394f4e06e80732545203e114880e8c4f0f441f540dd9fca429485694610c4e10f421d90a9215e019ca1287e30f4e180c142820f062211c43ee877101ba036c00187db25224e1482e831b27a50376a3280dca537173c049803b04ce029c94d8406a8d314046bd5461a14a51843135467a4d64c22313d0ad2602189c8585465837a214410754638c0a4e92a30c4352155517e2ab9440a7a742e49e990b699d317643164b4996920544674545d8f024842a2dc3330df551661b981b8a8af171c30e54558b8a1a5c30e5453864a05baa28c2fd0971513e30792a4a59301949645319a6fe1a7498c4627a6fe1a743418626a71b17d420e85c9271951362a4845ea89704dc08c544980764be2a23c5d3081151161b78344801b003406d54438a4e1642a20c3a9036d50fe1e881cca87b4e2c312543b87aa0732a0dd41b215550e61668118a86f) (q (ReplayFast.packedGroup 6 0x11c497f88491d2e3a9cafd82991c154c8629a819f0a4606846f9932104c6589a990cdf31b823c2477a8535033e148c0d093212c4f588475156258f9e1012990c061005e06840ce8237299e02249908f1f0eba165c3b496131c3a57c407b82991d7938f60048e7f0a6a148c21684609c6738f40c28e329daf090476b561f9bc23b0c75993d11c1957ce14f95f2ac0300bc01a8de8a9f3182c31654e5a9be53944ec82ad1415539615582b313b9537e4ea94df13d54ab69568668a9bf0ae44f353af8bf64c4a9adc23704823a6a988c033005e377a152c05105493c660309311275d1e6678c93eb1dc9138e3ae929125f100266d2824500121e646f88def0d3a537cb008ddf0b9600cca7c8343105a18842f785f309c64d6aa6dc69d1ce91e6629a85230342067cb1087989c33586c72847999b4a091400496272c4a397ca7294db1c321e6c3cc83430d3a587c7875627805e09140d0819d0bea018498994fd215a533c2388ea71c1657c407b82991d2d589612285350a56148c2988ea129fa536c02f805b1df63acca308e12ac4714d40cf85230342588642484609c330914a7e94db00be016c78c8eb92c0e3862b0fc02f29b2022402f805d2c363934b038e028f33091413194e529fa1e6402d805d0f5e0af4140961b2be6380aa7cc08900ba53e2b00c24529be0fec0cf81a103c200ac0288dd702e653e6b0d8ddaa9bf067c0d08deb29be17d403088491bd200d4afe9338a9bf377c6f5947780c2537aa0cc08900c239c2a02c10524f94f46049847b28ed4eee350860d25754e1603393d089c7138c95252f58472539295fc4e3257d029e207802a8013067c0d092f50012365c6da88491b5208e4a7292c1105206840cf88491b5208e4312869d1b7500267358245033e066c0d088490012377c2e58033014e20a496081f105ae05ec0c08ddb1bae014c9b040a78c4a1a746f74009801206840cf8849048a029c1a1882d0c4a1a7485640a7805e067c0ce8089030a05ec02f8e9b1c96580474b4009805e091413194e529fa1e64004876b014d4d6e1228dff1d5653f4a6d805f00b63cbc76596071c494bd6af19405048a4d6c3ae8343252220b4312961f25e94d6ea028245283217249c29291105218949f592f52c324d6c34485ef0bee4eeca7c8deb1df63c0475994d9066251fc70954f989f614ac29881a1254a588476584f31e5e37fca7c94d91c49588621492bb02f6396a9ddd2bb1db94e1612280350b924c6c20493850936399c044962100be066c76393bb1c5d58860cd819d011205ec03096212b1e051417e8e5cac4338dc9478e28a80b50642e48d971b6200eca028239045a36a46d6962126364e146ce94e71b9558869d48dcf0be613ec29585310f9a4a4498188290c3a1a4c6e3861125be36842798fe5254a36daa02d4050be617dc6e793a91b59501601d85c9033e066c31194051052367494892c108124e14a85849b1b9636a417e8051029150662e4819f0336090ca0c8623280a20a494892c1030a365c6ce803b2a1610249c28da90936372c02883030291506612185ef0be2588c41496210c4a18cca0c56238bee17d4121819f03424a44960931b030a365c6db8dad1b3a542c0f18da900a20fec0155621830a371ab0fc5f10bde1724344961f2576371ab0fc035080d5876319932aa8a3067c0cd85230a62050ca288140ac37067c0ce84e502d558662f98622ac2f07d413a561589a625ca9dbc19f03424edab09c093014d584603081a1033a03dc14c8de10456583e30195f089bb018434c85c5048a17d426e560d8d3239fab05c4072c131f3c04456078342067414c80f6abc3578441b47ada5821eb2b02c32f26ed580e0cf819d02fe05cc74d8e4b2c030cbc0b455ff8ac656b2716c0531c5957f69f38088abf736a4af382450436182c75155f985120af2afbc60b043557d6afa8289050a3b0aafac5350a56148c2988e0d050e4b12af9c1a1033a03daaf7c19f034257baaf8c1a1033a03dc1409326abdf07f40f085a9005557b61ca95eb877e0f7aaf4d5e50876579eaf38221046e36b2af3ce97045636a2af2d5e5047208b474b55e59d46088475e55e38a6a148c23255e1a586101a0dfc153037d20362a883b11019577e30b808129d1577632786590b81576e2f185e10971576629e92510e2d575e0f281e3053957562a9809f012e14dc1bb81b8aba714fca9b55d1a4f6012cacf55cf82ba058c01555cd8cba15542468507081656cc25c858325d1572e2b08707032614fc3b955c9891a141c25d42a586060a92ae3c255054557161fc83fd08bd193632b864d0b81570e36786d50b8157061ea857502ca0742adfc5af0b461b82adec4490882182495255bb87aa05840e655b9a51a15faadbd28d0b0156d6958850eab6718a4210843eab63030c0dd55af8a5a149c27955ad838656ae958857eab530edc39055a7891213fc254558b8796562aac1c5592b05567e2ac959e854b17a410042a1854a0dec15055a58cba117aad1d41f053d568605e927aab3f0edc0db559d817a06d2949c54b2525566e24a8118ab330b0c1c6559787561ccc1f5557d80f2085a430d57d10c156563379593879615bc39555918bca07f2aa6c11b2a994a4e399929285bf08441b0425d84ba0b7aac7c32f00fa4acaac6c3a52a59562e91181c4a46f032c91b41fb8bca) (ReplayFast.packedGroup 6 0x24c14280d89d4753646ee4df7810a37da74fd28b0e2d37de004807b0edf0e0c07f89ce8ed33adc1428e1687073a0c04183831b7e1da45be80090102036e04183830ed22df40048dd31b7e01e403e83870a560df429882451dea396470e876f01b6399c1518f1f09f23c9414494b08edf3bd42388f088ed3091411b8ea28707241c6d240db8c66020c1c185311b7e374c12282371dea387475180610bca2df40048df3003e003c0178093265607fc0fe82fb04b61af49fd828101b61da43b74dd3848a3b5a041c083120e374c5be8da5001201f403f807728c63a7c7568df704563aca756c22b1c1937de004807706fa01f41c3829d08f657d407d89e88107374c5be8009120e0e1c1be819d1d5a1824305860501060a7c6fb4ead9ba62df4004800f29661764330862c96fb01345be4dd3920e579c3058ead1b2e374a756c9072bce08dc3058ead1b2f17646cb4e67870e0df49fd95652751372e0298dc69b53372c6d48dc09cbb012c07e474b8e964f8a6e5cdcb1d7a08947514dcb846608fc74b4da99b5a089c6d44b7d8bca09cc0fe49079cba398c0398dcb0012241c5be4e5d9b9608a47334e5ba4fa392e07c80089b970e1c1be85230a62372ca85806f00e601d4038829d1c9a380c729822d04420a1472c8e4b28c653541f78e5b087638a472e84c108f639442528c5eaa17372c0cf819d0012010c9db89072bca391c0b581690666542aaf2d5e525be392c11c8e58920f09cc483550b8a5614c421a843d09dd372e6e59451801e010c0045415833e06842db85b90055372e6e5950b28a201bc03980752bca10f40a6852b0a625052af1c66101915146a858dcb029a14ac298808f001203e4af195e5086a10f4a0ac4f128a2505411080dcabc74edc0a68387033e14ac1be85310342078c9d4821b00560a8c1fd84f901ba08e4a318e7eaa17372ca8588e703c657a2a85c0732bd152c62698c609b9717940fe8273001201cca58843b1b9553163068680a96309cc97f54159d7205dc7175405ac0a525206cc0d90eb54e9e0cf81a103c60204015494f8a6a066c29181a10192013c22f476d89a6253a3a1c2250111055e03e832f042d03660ed876d0d06082c10380d90b3a055c3a153938ade070a9adc00f01ed4c86a158406a62f01e407b4ed180f603da755cf0f27123ada750c54507461c5a74fc22b1d8538f69758e37a4520f7a716c19d1bef04140794de99baa11cc2388efa9bbf0204a624dd58a6a14ac29185311c2e4b142378e129b9f38741168e0c9b9739fc1168e629b8f067c0cd93929b7f08ac1228ebc9b6f4bd43d682bc8ed31da4b094db5850e4c5c9c44da18082175ca859285080d366697a85cb2961241e02395ee8013241c0044d978d4a18b25bece5f046a399a484ce97050a382a474c633274d239e0cf81a107f2012401540a788e2381a004c375070e588c13a80090a6a148c6ee88e708c257940248e5f04c6029a473c00908764bfa41cc38706fa57ca053c19f0342239c474802a80130e1c1be81a1033a38f40538eef10723c3c004829f1d6e03dc14380ff1c2e11ec4f44009801238f4990860b10720e1c1be821b280a0a8a41cc0a71b76578c0048e3d2642176434f8839045653e475b4839abc618cc0048e3d26421a7c3028681014e36ec777806110720e1c1be8907053a583c75b4907abf64bfa41cc19f03424c444249600814f578c0048e3d2642067c0d080a71b2e241c6d488491b6a518c6db803b034206746e3869508de17ec9e88e9b1b321fb43f580f7252220e41409415080d241e0538d971c7a36dc00493212bc60e1c1ba852b0a6207a41318275120e08d4af38db1273a4ea46d084f91b9e134ca318c1d08de371a483c0a70a6a067c0cd89071b3a4bfc02992ef0285241e1ba838703d209d46cb82631c7a36dc4838dc708de2df2483c375070e07a413a8d9704c6578c0048e3d2642176429a819f034218cc34f866925fe0fe49778437081e36fc01589070946374c38d8dca814f578c0048e3d264217640cf81a1014e37ac0308909045608dc6f08ddf109253e4b008de90d121a7c9f0846f1bed2426030819f034224246ef88492c0237a4044875d0ebe4a443f784071d36165c6fb931308e258446ea490980c200cc044875d0eb64a4498194d11bd257ec6f094250c0657c46ea40a79c6e242411b8375070e07a413a819f0342239c47480a725fd242671b80091c7a4c8429a8387033e0dd429585230a620684b1182751d423a7caf3935b03c64e749d48e4b09f23aac26989092c0600ac71692fe9d3f018401780890eb64c0c97f95fb1da13a6e34a846f090938de01780091c7a4c8429a819f0a4606841318e370eb64c0c74f96210a6a14ac29185311d423a6c0308ed1273a4ea472587611d553b4603095e72c4d3a7e71b875b2606098c0178e3d04823b4474f962325fe57ecb13ce97284a180caf88e0aabf70fe40cf81a103c6029a74fc2630a6a067c29181a11d3d3b4671e8535033e148c0d080611d3f588474f4e3784c6096c0048e3d264257ec030805f00ba3acc74f8e532bde4e740288ed102fe38daafdc263005e002471e9321011208ac12095fb1d663a7c768939d29aa394c0b98e36abf70adc13180091c7a4c84af1819f034257ec24287eb260610742fd92ff1092518c75355fb8456098c0cf81a108de)))) (q (q (ReplayFast.packedGroup 6 0x3bba3a7ceb71c1a11cc761467f80f649f206cc0d9133e39c215fc38706fa4bf206cc0d90e9e0e0c74183fb274e116c33f82bf1bfe39ac1fd93a70342067c01581e11b8e00d4044875d252257c42cb8406857f0fec3a793a7057e017c02d8e0c857f0df41fd874f274e0e1c14e81a1033e19fc01581e1282a036415f8e8308b618241c193a31bad19fe06c82bf1d06116c1fd874f274e0e0c1c3837d00b201ec14e867f16fa375a33fc6090cfd375e6ed8dd71dc63aac01a94ee9bb73a9c3af8ee89baf1a546e393890f461e943f78343090a022423980351c21371e74b8eb10ebf00cc6ed40d9933e1d3c1c180090ebe016400f8eef274e01fc03d80d88ebf4bfc0048059133e0afc1c18e83085a37ac01780890eb61d7c34187ef28c6016477d86952712121475980791bd1267e15f899f005e00c46e396012622375c21b94d51be206146f24dc79d0637dc4cfcdfb1b8e018420b874f07063a0c6f08b7d133e02243ad93031c16385c6ea8de927b63c3a70bc061070602243ae92911d064c4c2fd845b29a23ba24cfce8316fa078c1c1819f034201e401583f9133e01841c180890eba4a4477194d12159378603080890eb61a0c6f040ed8342067414c807901d937ee15f94631d0537be00f93349b8f3a0c15f946300c20e0c044875b0d063a0c15f85d91b8e37bc3058dfb0bf618b43528f329bf714d429585230a624c4c6fd92c508e23c3a6fdc46f08f6385a6f9c085020937be20b961f2bea54126f0ce872712398a3b7c407250a07ba3a7c74f0ede00b41c18e711cea267e743883988de4eba3b7c2bf0ede182c9d28e828edf1dbc3a78e83057e0e0ca31800f1d6600b476188390bf63ab4706476f8e9e3a0c15f838328c6080c016800f10721dbc7098e1710b238823b7c05f040602243ad868326064e2475594251df51d3e0078009057e1dbc304804b009e003c4cf874e9bb702243ae929129a1267e02f802d070602243ae875b25221a0c9c48407009a0e0c74185970bae082c7538799850219fa3a7c74f1c691dbe15f8e6308621dbc3cc818102fe3b5216cc5d705b120760958127133d1e66298800f1d0614ac9ce94631cce13cc951476f801e00240258e2a8e9f060477281731c3117ce0f0804d00550afe15f8e7e861f11c498942bf861e3a0c15f85f3006a376a2f9c30f057e37cc15f8de1070617cc3b7805900f61d3c75b476f8be60afc75b805f070617dcaf8874f9c2e53bc40e45f38706378418782bf1d0637bc1fd93a7009601342e48e29010202242f9960727d63c3a2f9c05b1c2d0afe6f0830f070637ec3b7800f009e012c0268e2d0d3a3894b038e510b9238a49f593391d4e390c2f9817f1e5e3b74198934505021e643e887d70f5e1d3c15f81f107b64af23ccd3eb288e4c6c79692bf0f3138a6007819d105220b494892c106861024044805d1ca638a4b02961b1c65394e72b96029ca3067474e8e350b963ba42f8862110524b0497b81731d9e58147284e258d3a013c026804b07f60e0c7418e251d3a38d470885cb00b602243ae8343258220b40f8862105ba17cc2f88eeb1dda394c7744e258d3a0e0c97c819d0fae4a443b1882901124ce402d805d0be6380c712833926ed395e09581f09ca718cc35985e1265538b6187876f0096003c6fd8de1070638b4044805f00ba38bc726961b03023ae2716c30f0ede0134025804f002a37ec6f08383068620b47168e53068620b43ae929107f60e0c7418eb11d4638bc34e86330c1e511c99c8ec70be6178476586b30b81394e1c18343105a53da716ce9d1d2e172434e85f70c411dbe6fd8de107f60c3c1c18e83033e06849d3845b1c5a394c044875d0eb64a4434192f91d3a3ac40f0881d005601ec3b74e53833e068402c805f0056078474b4e2d861e37ec6f083fb274e0e0c7168e8308b60e0c3ae8343252220b497c94f71d6138b60448dff80be398a6fdc30f1bee3a0a6f0c30f1d0637846fbc03508b639aa6f9cddb1d0537be3ae929125f2376a6f0c3831bc21d74a0c4de1a522378497c8e6a9bc3116c7414ddd8b92521a6edc45b1dc51dbe22d8e10861f1dbc1878dc780120e1c1be8079053e38b2187cde11d0618cc004876f00ee01e46fb83831bba0c3c77a8ebd1cb22044a628f24861f37dc3b7800900ee01640078383061e1e941a187e10112580401780311bd6376c6eb8dc70bea3f946f8430f870637dc3b78de11bba3a0c319800900ee01e4a628def1d66394c1878f009bdf00243b7807700f201641c1928b0d3a3adc72b88111e293776004807900b20a040728def1dea3acc6ee84689bdf002402c8def1be63af40178603264d37be00480591bde1a744e64ddd801201643d28343011200bc6ee4def9bde3adc01794ef08d13786004876f00ee01e46fb805927524f8c78f82810706002402c8df70ede01e403b86891dae52c46f98de11bfe17d423486b30d0637ec41385c70c4152c60048059070600bc044875b0d0600243b7807900b239fc2348e62a7c7002400e801f2bba3a0a9d4c689070618349458ef51bd63acc7298f01005e53bc187528b870637fc01794e31d7a39644088f249bff376c6f088111bfd3c7e3b78e2d810a38b276bcef51bd600bca71476f810a1dba705ce0b27b63a9a756c47b26253a8e75e8ec327d63ac206cce171cae37bc75b8ea3005e) (q (ReplayFast.packedGroup 6 0x54440e0552783ce4bfa91bd593246e4e4aa8dc66104ed542e9348dc6aa0b146cab555038e1e094c1c654fd8cd61a9a18bc3171dd153de06381b28e2718f438954db81464b42a6cc5450e2d0b0e16187baa9a348b438b54c5833e0b3491e54b18a8a0e8ca5281aaa6b303ac9ac54af827256c276ac6591da952969348794a92f102cae4474b8d5e1d2a79dd231012e3ceaa43c33f28ef01f410d54539af213fc6b554518db60c22a23c133027200aaa0cc6db061550561a78cfca827153c78a53e38816118a9a4c3af26914ebe91481c2a753573c0e853a78c6609da9d2c44f1e754e8e0518dc6a71b1034792537f87020dcc1c39292a6fb0e041b98306a6b303a4015534583a2492c0b7533584ae4b1298dc2cf0d791d2e3a58e58a6230c1c184805103f91dee3bd87c6a5ff0b3401552fd875a48f492d82cf0b814bde2a7840b1dba12e2972c6bf061939362ab83af1c9a202c0db88090f924b8e099802aa58b0a7c93e82a2a57f11342278258a57b148c29a894f08c94a8e88490ad044e430a94cc04f08914a4e92d938d07194a2e02694b2a4fb01e43ea5007859e0e327efc3f907f610fa37ec5a70b461bf27a0c38d24b6094c2e04f01875a3c0279ece3725d93cee0e892311e6701dc0784f2f811e110a796c02102dd3c96224937d087d3c7e03982169e2b102c22f4f0f813a0962784c1f504f13c0613b8efb85ce0e3277ac6c9108e1fd2777c13d0375385e2a98e169ddb094ca664eeb87764942774c75907bd3b9e1d980c704f53b961ea838c9dc30ebc7264edd8a5a117a76bc3ad027a031c0dd4ed5881a17b213ec38104f91b063608820895f0b2c2574ecf875e06da765c3ad03ee3b1e12782768cf319e433d85c09d87012ca814ebd8e0e4b8a75cc19b2ba93ade1cb95d89d6708e4a7e4eb18a9655b2756c04129493aae2eb94ae9d4f17d4a6147c980221f22751c3c92ae13a762e39618837f15a40df4e978ade55023b2c39b2a6d1d2611f9476807300e4a6847098226514a318c3f70e91122e1fb876483330fdc24541978e1218c2085c197021502560cc80948593077c1644e118ade3842703c3c51c0d371e1d18dc69cd70104a684e6780da541272dc5412aed396601f944689d7183c2754e5380e24d42728c3b32a3539362a995309c97177c0ff426f809a09ba721c22d26fd38d61e888688cef11ec34785fb051218bc33b480b8336202a404c19d101123ee2f288fa9c670fec9d34e2d80aa525a714c3ab252538962ac95a89c4301549ac4e198796489c4338e189c3b55cc97092129c3315bc70881c10dce05342794e17836e06e404b92ae9c270a24ac94e1187961ca2706c3a30a8a1e0491681ab2a9a1e52705c541024e0e8c0d54e078ace549a18bc56f244e219c0e083170e51380e2b0857e9bff157429f857e9be311fc6f84dfba5ca07026fbc56902a607026f8c5010a1d37ae2b187070b024b8c40a866b244e165406581c29bcb1cc494c4de18ae61cd42c84ddb8afe4b843944dd7853e0a8c04b95489bab0eb4a9a83069b8f15140d649cb89923f7a4cfc5570371244e3338722921318f435448fb809a09cc100432188a2115c29b431f86420da418f48f9843e0742234c05f08d123ce2f2827103f923c694892c1282523b602085d7081123ae03892c6910b2214122822b200d221679e822d1e8121f679e82211e7520960a98155166517ce0cf81a10be50c4ea04820a841b0c4c106474f80ee03da06cc5c91049029e06c8da5014e1d3c3b7c06f1c951d3e0538383011651440cf81a10e9e00ac1fd8de08e9f0df40f195d711d6398c1428e06814f51441c1819f0342029c3a781e310fa00aa3a7c0a70012067499e80a700125144741876f03420e1c0cf837d053a1d3c4848883110a00aa3a7c3831d065144053800908b606840cd80c904b6371c0cf874f057e0fec21a8ee71dc600ac34e8896814f029c1c1852b0a6201d4039806f00e213c41be8387053a06744e089ad1396054c72682851c051d3e0d0819b0192096c1c1874f057f175c15f47698bae01043b440a79bae10cc053428b82a2391a053cddb0706067c0d080a71bae10e4a28828b1dea3c2447688f11d7a078c0158e5b1c3a11c447948f191da4b2472d8e1c91db01cc0378ebd25923872145c383051623b4478476f833606843b748f19d06066c0d092ff0edf09cc064428ba5fe0e0c7418387033614ac1be8531034223b4064825b0caa0a2c039806f00e2267c14e94c509f203742e582bf0e9f3b847718eb125923842145c19b0342032412d819f276e0a2c015876f0b920afc3a790ac8edf3b8c3a7c69d11350a2e93e828a857f01043b7428b83c60df4aeb82bf051657d4489428b9bd237543a78eef1e1e01b414548ed8116536c0cf81a111f623e40154769a88e0b74a5440a781b236946f28ddb07063a0c21c87690086029c6e38ef51d663b8477780f92632384a3b4c3830012022c4e740a787063a0c1c3819f06fa06840218dc701f2022c14e88ed0ed2029c47888f3005537961c18e83033e06840f18dd700e600240218dc70056392c6f0c8f31cea029c7384ddb81b210f46d2499f8706267c29a852b0a4614c47618f0f1df64b24962499fabea0e1c1be829f133d375e06c8da491db067c0d088eb11da00aa6e3c19b0342578a4cfc19d01e627a46f48dd508f6) (ReplayFast.packedGroup 6 0xf3c170573d844e3ea2396c3c50e592b160928ac4ade715d49c056b987a65bcaa8ed51d03f64d9c71095152d715cee0939042ae73489c6fb573787220b8ab9ac3970e2d5cce24985368d73184c35c53a58a4e4e92b98c24b07320db2773c6611dcd13862d784e0ae5f046c171572d86960b8ab95c0110042051ab94d59f2ba2051ab85c0cb2e155c9e1d48626ae1b5c346645725876a0e32b91c5e70dc103c6010801b01e15c862a7853708a61302b8fc63d04f15b661da86672db2494ab57c3cb2d5d5c761e995f2ae370f4c93855418782550224bc4970d791b2e3658cfc8b7316cc2dc867cae33489c4339236a4eb1b0c2a0812b24e95c5e39b95508e5b159c3964913876a244a562c12b15895c56b7592691cb5581e1aa96570ec935466a89607190935466a88c810cda318a6a8c66f1aa15c4e0a28127205d0c760aa831cae230f44b87c3a707d533fe1dd83c119fd55961af9564ae1b0d54696570b829a1b9c335925eae1318242e05607ac0e36220f4c6bf03d15c1e338847cacb70f54b2d570587a23792b81d6750f0518e61498638863b0f14377831d1c0d4ab62f092acae031794b7b56ff84220a72b7ec24f24b25bee13b96f9809a392ab7bc04703fd5bd66e393a127255bce91388672a220e0491b42e1849e499c435878b246d07a60f482e0ade3176c31685af0db95bbe31e8462addb182c93e56eb8736150c09781aaadd30eec1ef5267874615143c0922d24cd48de1e59236adcf168c36e52679b8e499c38b56e5878a5562b71c8670dce55e2b70c78103555b7e02a949c87cf0f3c1f356dd90c61d5c3b256db8026006c04747198a8a0e8c38c8dc6adb309ec13b96d7809a52fab6ad66b0e7d5b4e026804b06095b4667e96cf9b1a1b2e3778d788d8f0f3c6f2459b8d96166c36356cd87825562b65c07b00de110ab64c00f02855b1e1d893110e495b169789696ad870a8c14f8079267946e637d91b8804b009400b80c8ad8315bc1e581c0ad7f0ec436b85510e494e4e1e59392ad7b0f5c1f556bb882a04fc95456b98a9e119c29684c0ad6f525479c56b5acfa023c0248462a43b0f5c90e56b3ad2e011c18256b18b5e18b2b57c3df2452578ab56c3a5266d5aae2108446ad5311cc39556a784aa02c49fb56a58bbe176c18556a39c5a118ab50c66b01960a82b4fc507091a5a7620592a8ad3717843345541aa821caab4cc1e503c60a7aa9fd593079615bca9f5697860a59cc0fe472d8dde1cb298fc70f263d5a5624685072d27153cb48c40b09715a3e2ec862d2d1b16b4334431990ce0c64b45c66b2b250c6638383c3032a489c43393930632032c3dd8249054505860b0815b00555a26b43807d05390c661e2856f1c220c640e050078e1a401ab43c2a3053a5a1630887d4ad073d847aa82271ea55a0600780f0acff00440474639813a18e2b3ed6270086006406454af8aae0ebca57567b88b61302b3cc4950a6d59de3c696758ef2062a971cee1075e066c2ab880b0f924b8c76755118ade0f2c91388672a2159ce18285e9061159c61ea833c9dcb0b2c7725311860e1794988566fa57e0e32b36c045028559ae2aa865d0e4959a62aa8724accf1554390566580de023ab31c57503a9598691c8794acbf0f44918565d8a9e117ab2dc57502ca0752b1fc3d124393db63ab88708e331e1c38c423d9f023db411e8f88ac235844b1f8f56acb305340c55657a49e0f7a6fdc5691bf51dde3bb8190aca3150cb2856558ab2567c17e8724ac8b18a435347e58ad61f92a0ad4152c8a2ed2b29c543072a594609381aaac9f01bc039829c85df0e041778276aae355c4696564d8e160eb478082770a460bec3925633875a0b9cb19564b824e569ab24c5b10b6e19f2b23c3d107d159161a88cfcac87006410b560f8e621c8a37cc6072c1e1be2b20c2412c7f09141159168ac7b58d43c6523b874648eab1dc73707d954c61e5856f2a62564a7dacfb504723dfa6e9d2df24fa07326d8cdd31b82090c6d85581878a5602af9c3cb2be558e67c9822d1f6958de165833aac6b1de40c756058146581238cc8650e3158ce135838cac633d541108f52ac5f074403b923081830eb409c80c1036558b60479627008a06cab15c85b10ce381ab14c28722614d1e9a381ccac4f010c04756239b66090c6e1562180e205a2b0fc38104e93b5e2a98ed6ac3701bc9a34fe382a63f8ab0cc4990a6d584eb09823b045e4292b09cf5504463d4ab08d611046208bc7b05611a18e091c7aa47ff8ffe569ab07c5a70c59354633a8d50ac0f19c46aa540180de5002b02c7571b8d580e038816e863f1ee418f55f3849e0a7493880cb0cd657cc9c94dd583ee3752a38c07328e15806151829d0c2257ee03987d4abeb011418555f3a446564aaf8c5671d453b2e1eb923c8cb7196c76555ef818e09d2923c4ff248d3bbe2a98eeeabcb05341a255e38ade4bb2aecc00f042d575e1dd834f07bd4b9608d92e4abab0554377831eab93058c0e755a9859a04341825577872e1c52ab8c35917b155b639d90e48dff1bfc74a556b849e0ec432f872505f609da325c6e71c21192607a91328b33192c2cc8648aacb1cfc872554d8e7e0ec448947018c1a1c0213ec3ad04fa0c12aa4c66104f11c8e32e8722aa7715aca9d55419dd221caa9bd3d709e954d639d86acaa63488c0e055119c22))) (q (ReplayFast.packedGroup 6 0x20cc75f8e2d04563c2a5c2cdc91b5e0e241bf829f045a2e126ecc1e10bbe37625c2c28717094fa601a92f890671c3c38683fb2f511b0641986c10c894c3e987841a9e23185437b482f80a220ba6dec69d1b791eaec068ef129fe1eaa778d4c31de2183c9f48f10a7cf18849f397eea7731d6c98193b926615c2675f870f07120dfc14e8e1f0d0e4b243078ef6ab171a3c6da4f0bb01a183c790825b00be36d434a8f0a9e1b15bcac54dd98e1e1c341fd9708904700bc0188dd88d1760342f583f90e1e14cc1c585290a42078435c860f10463cc4345912c904760343078f0d1e523b142e2805f10453c3634586911e193c4e0178088896312c436d4e09904e1a0c70447ab8b8e3c4a30fc2bd0f561ebc341882b1cce187c2e38ec8b01f168c37b580d8e1e1c340f083f90bd61702c05c5cd093e100ac04c68901e94b7696e94ff1e2138267328e431c11386e75d8e431c35601e2e79321090d5f661d597d8b00b08b4036831283df09940f7406580ca08b4142831291f30cbc47c58038b9e10740008406a85f153ca1784c0b00327744e682b514150c4e2fb8312afff5a0c11f8233214939760228e5cae07049cb819650affb198435457fb8742190474f57578ac614f4bab57eb824e48ec94697eaaff315cc1e881d0afef0544976834b2ced4c1e2eb9306adaf0becb6b57f58d2a36d23d1c76b0f455fce05e8462a5874b0c41b57f186221a0c9cf55e1805e57823a1c0330e855fbe02f95e184560222998c6032661206e01d95e11035495e2049257041d5fb685390bd044a3d5a0f9c04103e55fae27e8dfeafd314b428f84b8a5874b0c20457e7840a4342bf2c54f09714c1e9838408afc701cc10d56c980365b22bf0c0bf04f15f7e1d297a507d14ea61e893a8afbb40ac81b9039046e10f47a157db82a20f0c77d57d98e661c82917c5470a0a48bab77c0a32ddd5f5e91d93a103815f563b293a11bed0c76162831cafa714fc4d3560f8756583abe8d2e10a1d533632994cc8da7198c36987248f1f035c3c748619cb61b0c43057cf80f257da0e2c3cb0389213642686f0a63308b498c47c983361f22bcac3952f29591e1d49646aa770f24a9d57cd8bb653e2ae9c39b2ba5125e16a849689d701fc27557cb870e029c31e837504f55f2601990ac8f3f01b43cf4deb879637aaa89c56f2a25375eb4c8dd6a82f01dca0b4e9f8a7a3a7a208c411289600aabdbc3952f6d45d611c822122e95f1e9768bac9bab176c6ea57c58a7655862b095610afd5f0e1bf8536af830f041de83bb18995e2e1fd81e32f155efe1d08714af7b0e7c0d657bb9eda4842bdcc5610ac62bf2bcac39f2f2953461cb94d0af6f595c0d657b58ac2158c2ae8b62af6715842b189bcaf630efc6fb57af80fa4d42910ce0d1b8e0e0491057ad902e1602bd5c019001e032289dd13b0b015ea630b85c0af0b4ae42774faf847e08948ba4f87af0a3ebc1168f86af4f0ec43925561aac22052bd2c37906de0c1abd1c05f10615e860888142af3f088411b8f84af1f0784bc7579d8ab21c92bcdc44307f210342e0579987823af2bcbc38105964b12bcac3a318315a5e00982cd026e5a5a777c3af1ddd512e248944aa67f0b3c99f4ee5833a3b92b11c65f2d7d3b66b118241048a3b62bc9d447036d5e461ca81acaf1f079413b576daeda26b2bc6cddd26715e2e30b95dc9fa309941318fd0af1344241238f5caf0f176c2ef8306af0b08ac122917cacab0ec4b2a57838a7a14ec68e57818dde3492bbfc395072629ca6b3c5030a02359abbec53f0a76295a177c3ad05dd5dee1d895c30e49376e2b08ddaaef3155422f4f73aef23e1c1108f72aef308dc115913eaeef155c22f57758866040abb9c0b90055512e166944aaee31794a83576f82da0462bb6c9af056a26d299fc6d1267d5dae09f808eaed30c2c18483ad03f93d061d68f40959714f429f853b15955d9e88390c5222a3fc498c90eaaecb44542fa90faab570de41b7830ca75f0114186434d96820d3457c52b1872a0e4c1cb8a74a29f0dbc182513ba562070277dc5632b56070211ec3bf275d089e1798efa8447088c8a7913b044e08fc11e514f8446091c118823ca2773dbc119913a8447453cbb28223047608f2bb2d169044a3e6a8a7d14f228208bc7ba57638bce1b6abb0c38106e60c32bafc4ed03a1276603b80792c6d27064e089d8a5ff496c97f838c95d70a2414290ca93b3279c4ec8aeb16f55d762d785a30db55d6e2818b56936326c44da82af1359267e05e899eaeb326bc15589b0aeaf160495881c2869b0d3459957538a06346a57fce3703852bae15489c495d32bfc57582ab15d12bfe15782b515fd56b62b183bf2b5959ce1ac834f13855146b39945093ab14042818d6493835d4c4ea82b513815d562808d249e5b0064796575385560abc4df49d98552276291bc867244e093c1e99236aea3006c007814896d30f041df8b6883f738b40fd936708c55c7e2a892e90e4153661d18781245a371ca6c80a32e3d5d3e0a996771bed498e9318716adbb1514b6e87caae5f1afcb97574d858a5cc2ba5c1532c790b6694282d8ae9317a436e574780ee05aaba2ce210402179422f4f379e6e3f3c0c08fb8acff01bcb3f80eead030044b4057438022003c0775741adb6580ab9fc047011d4ea62ba93a8a9ef0ecca7b42e1874e) (q (ReplayFast.packedGroup 6 0x1ae43078dc31b5e0cf46e8831517090a0e0cb9813301a0a0c30b8e728507065cc098e2d04b660341418f0b1dee3b4c75a86050482017cbfa8efc8507065c0ac9813301a17bc30d8ed9082e2df41418ded1da63ad4017869d264e017c41882871e06183477e42838c36604cc0685ef1c5a096c2f5805507f21c3c299838b0a520dfc290838503c21ae4307833d0d3a0a0c1608edf305e3aba160c3f9097a3b1496e931d10560a243d78e0f058205e40bf9673030a393c7188ebb09ca505a25ec05f106236d47984417b02638b412d980d1df23b6c760860f0d16017c6da8f28832f105c0309813301a065c38783f90e1a17ac995860b02b2134476c86c5097a3ca45be8df925ba00bcafe44bd8d8a1a74c09846f097a20e45df94e71046116c35346c582b23c747908b7d299e37d2268d8132dbe0bec0cb980d0c163a0420b9813032e1c3c1fc870d0bd64cac0ac8245097a3ca45be8105139d12f60308159299e4ffc2e38dfc882f1c3cc0983f90e1a17ac0cb932b02b237146e48b7d08de041450c4197b02660340cb84171b7a1a546e186051b91105e0cb868902b2604cc06869d0d2a105c7908f291d8a562c3038b7d09a23cc40178f19086e3c6a20bd813301a17bc3028f1d1d7e2df46fa802f26f64c9a0cbd813301a065c20b806102b212f4302860d1e3a3afc7938b7d04560a0c044875b0d064c0c9cf93310d2f1bbc5f344bd80c2604cc0685ef097a3b1430fc46f083a1f743f78e9a897b604c2f5870f0e1a0784115885926723c8220bc38906fe36bc6e18605053e372423782870c5231920cbc197082e36bc6e4822d10b1105e30d84173026603430c815900c2091425e861f011200bc2688b7d3039187e3ad97f12771134642c8df8897b05647608ec516fa533c6f141978c360564c09980d0c1a065c0308245097a3b045be828329c512f6c09824500c260343068159093a52b4bf7449d8c36604c2f5803105062df48968e411062534c76d4283b02617ac017882329a6379a0cbd813301a183433583f302b217bcb6f82d71c5a096c2f587031b2a36bc6e881db045a01b44188db305f6534c6e68d9f0d5e3a742e3861f1052209c141884310424c0c36286c926624ccc2a0849d09a211ac0cb87f282b3604cc0685eb03c218f44a98e2302b2370c34b8a15097a36e250acdc307120dfc419860f1b5e1a9c6e4829f045a530a25ed8131c5a18f41c4837704f60fe42f5980d12a6388c0ac8dc30d2e171425e80970bde105c50a8daf1c0208b4c02860d050237444088da3017e3cca50ace2312a605646e18697302618f42f583f90e1e1c3499586a71b9211bc6ab44bd9b861c3c1c4870d06fe366c0328daf0c2e4cac6dc86a71b920a8c70497a882b3388cc098e2d0c7a0e241bb827b301a4f9c25e86112756609c34481591c2a3bdc75a85c500c9056625e98131c5a18f41c4837704f64eacc138689301a18343088e230bde05642388e0f1c4e387cc11806d0b8a18844138683260610e49cb8e1a82b3604cc0684bd0c1a1844716863d07120ddc13d93e700aa4eac05f949506fe0e2414e8529070a14bc0ea84f9068a27ec7029811050a26dc50a81591c9d38167078e050636389a25ed8131c5a18f41c4837704f6388cab186a7097a4eac7048a1730265e8e05f8e2ca757604c02a93aa897b4f9c25e8efca7cf10bcc0944bd9c4618f43539563302638b41c4837704f617ac290852f085e10e477b8ef327ce2efc1218ed307de534c77f8e39097a5c262518d40a7cf604c217805508e638549d5c06f01f2023a711d81312a660342f78dd90c0a182c34d843b1c013826238846f1c4538066dc8dc91b5e18bc237828727564cca4a9c63d12a64f9c7044de79bea378c70097a31bcd4f9ec09980d27ce376430786a6a7cf604cc06862927cd562e1158ec4a7cf02142234f239eda54ea704c953010a604c716825b301a3824785869b088e1814303860b1e46562c02f93e6ab1714a429784ef1d6a3aec2378ecd1a914f9e115958a9e4714a429784ef1dfa3cc478d8ec5045613245e74e098d2e604c7168e09048a3c8a704d8130c7a60c4716495392a61a5cc0982451c1238b431e838906ee4f9c13d4953b02638b431e838906ee09ec704980d12a6184421b8ebf0d3608ac9f34e09b02660344a98611086e18f42f78e2d0a6614a41bf85210d1219ec23280bf1e7603cc7048ebf04565c22704c5c51c120914310583187120ddc13d55638d2e1a347904953b02610ac21b80850c7a60342f78e2d07120ddc13d86a70d364f9c122822b1d7e185476c96d712a54f9ec098e2d1e4702fc4e649539dee3c8c7908f2707e601842e6846f0c5e1abc20e89532ac508ce11985f70d3a4f9ac17c287264d191e3468646a8ab602c948882928a960b6119805f062560ae14082871bbe36ba993c22b00be4c9ac14c22d1cc9609e387838906fe19f407a8611053960963088686b047387c1168e0ea7df17d49f75821865e20f2c0dc06708e24e4299cd81b17bd49fe97c927f0bea1a5c99c4dfd9e562df46fe581b8c52606ac0fc03b080d607642c8f28b03724042e05819845a090c7574ecd89923b32c0bc70b0e6d534e02894d2831b1de40c65815899235eac09c5330a4211845be845eb02311c44f457a985123192a7fc5330a421182a61c28717193c2e6ec81e10bd6) (ReplayFast.packedGroup 6 0x3b6276dc3cb2ac13b663168f2e9d5f3abc4564ed3873e099c0d64ecd932e1c644694ec982b20e241bb82769d8b15543344ec1af6248a4af54ebb82a641ca44dc3952e05224644d847f11213ad645a871912353abe38c88e28eef594409387769d3b07ac06e495ba5ce0f7a494d28d2ca122f645e871912b512f611c84bc9203240449481eb121d235e2af856311ad3a6e09597f69d13153c2604e8582b2527a38fc3b50cbe1c7a702c5551c0938561fe83f90cc23852740c3fd07f2155c05e84609cef1ae481b4e758cbe3b1a739c731101939b62ab80bd037539961db81ba9cc30d6ca3e4e39874a38e272ac5572b39393e8a2822b1ef539261fe83f90cce02fc9414e458c02083a720d24f035538e6165835b061138ce1cb95d686770b2c1ad83cd067538c6946850e9c4f0f24ab04e23a52239aa70fc14d0dce13d21ffc3ff118d386eb0997ec9c2b155c06384669c1f1584abc4e09a5c215f2702c3fd07f256926fccdf90b2638063978dfd870a262a6fccfdf0b6216a43164df59bea11ec23790049beb45dc23890088edb1db44c544ef8ae213ba6f6c6c520d1379e11c822122f9378e2b884f09bb30f44a764dd1879e4c2a0f7c5d103dd37369fc84a69b7301049834db38ac60f0c89d4d9b8c5a10fa3b6c719119912761eb923087ff11fc45e43858a921c643888db3093a0ffc2d885a90052007c00b85bb07f21db46ca850b0a120e141bb98130db61bdc39c8e91119a06dc0a3830706b61f54963893b1cca0c6c724476d893a16342b88d9a87ff444c2c983fb220a3a546d985b70b6200a400f83fd0b760ffc28488cd0a9a14dc37b8573227219f40b5913320e611bc3b6449d8e3212742a688cc893b36e41fd9105093a1c646d985b10052007c1fe85bb07fe14dc2b885730dee05ac89c961520e53716238846f2a7d36e638c8db3093a36541fd83f9087e1a946dc88cc9b7b1524ae24db987fa0fe4bbb4db58a924d0224ec3fb07f2604c7368e951ce6398473b849d1d1211bc4ac449d80821a8c3508e81093a49fc7424db38336233250aca152475368e0ee81df06d9367e73a8e771b2a444a6cdc5b10b520fe43168f249b2b16242c39248970b1e0c3fe84a68e332e1438c4c65874a0faa38cc81712a21c6427d854512ee259e4b3857e8e33254438c4b9787820f7a38cc71912ed25462a48950970b0fe45c2471987f2259c38c8817170b1e049168dc72dde3a824b3c55f12b11c662a2857f0e32140c4b34a15a4d23a824a9c6bf023652c24a8c3fd07f25714230863d11b7028c421d50b1d411c661fe83f907fe153c25c965d08c21afc31e80a30e3120ce021929890631a4c6da42d9807e175c11a82d9081120ae194940c904718cc31a82a2904304ac0928a568fe72e5c0938a548fbf172c31047af875254b23d5c3a10c8214f438b47038b9e607a362c6c520ca133488146c58996132483846b98d7240c424f903e8d73128c25090f28d17151c2c6452f87da0f941d5873689a308e411a90da897b08d48cd449d84723a0220bc95111b6035c48a438b8b9608e475343158a965f62160c05502b238ccaef415982b239da141c0bf020105660ac840b3025065e1d192511d410566141861b032e604c716825b301a17ac1fc870f0e1a14a4297842f0872056499586150d3a520c27782c117c62efc5e783150cea4c72160c529302617ac0cb842f087214bcc0681590c2a13bc141870f07f21c34995869d1c5a186ca418055058235ec294852f09de090c18a846f08e63b4c7798f031c2a133472a832f107a5252160c529302617ac0cb842f087214bcc0681590c2a13bc71682830c361c3c1fc870d2656520c34e8d4905820c5677e8f3109923c6a160c283302617ac0cb81590e1e0fe4386932b0d3a38b430d94832dbe0b0414087de85833c7c63282af2a3234320acd8130506186c71681590d3a520c5ef98131c5a0a0c30d815929061a742f58197085e10e411698191d6a3aec76283ef29a611bc76497091c610566c09819708720a0c0ac8e2d05823c5c75d86610d3a08b45ef42c18a52604c2f58197085e10e4297980d0c1a13bc14181591c5a0dfc1c282c107160c54a69833d0d3a60645ef8bd117562f9c33086ef22590b0629498130bd6065c21784390a5e603430684ef050605642f78e2d0e1a1c2c36d82c0871714a4c0985eb032e10bc21c852f09de0a0c0ac8e2d0e1a1c2c25186db07150c5671c8e411c8a0c54718438b9dfe3cac79a8ec9062b198434e84c9045a2f3a160c3151e56198416043158b8e1a74160861d0cc2209c77c8ec1225a4c0c036939685831a745e48d63045a3b3475a4283832e604c21d8e80832f604c2f581970506534c16083151e16604cc0685ef1dee38e4302860b00623bf4c178eb4862b0b04c0985eb0506534cb6f82fb032e60342f78e2d04b60fe4387870d062a3bfc71c85c70062091434e82331de23ad4415932b0f5e3bf415e95f902e60a0470a8e55065e55f218ac1e1302617ac4198e653026603434e96df058207842f58833048a14a41fc85210e1e14cc1c586b905060bec0cb81590bde017c24e8089068620b43d542c1b026065c716825b301a17ac0f08db91bb220cc3078dc31b5e1a746e4822d30564c72141c197302660342f583f90e1e14cc1c5852906fe14841c281e1050636e46d98dd91066))))) (q (q (q (ReplayFast.packedGroup 6 0x5caee4f17802e570a789c017255d02b600b80ac9e17005ca0b4f03802e504277fc01726753bf600b932a9df3005c97445c1802e1702015c017005508ee2fb805f0b9608ec0198ef927e20d2ca4894f49df317dc2e5823b28053bde77b901d08e2474a77bc46f08e64062779c05129413bc603e81c7066e4aca766c4b3259916ee29e85610b753afe387982490c31504430434986925ba275ac34f2d5d3aa62ec8ea89d5f182cafd4ea98d4a19a201cc0390f9e3c4a751d5930d1a3a82743c3db27891d0e02f87428bcf056411c82451b5512c6386870b0bce12c2740c5452f6d398634e8e4980ce11c4a404e1f8472088475f4e15850e00bc9934daf844208dc6d745a982b216a47544e059c0a385463c866d18fd385633a86711afd38166a78c610cde3522700c11124960dbc0db4dfd86aa3b026fcc127035137ae00b83d3049e0b2c91f94c503425f2cb69802b13b25bfa6f4c38106e60c126e4c0551c5a52e4a4e4db78472098c6db4d9f8e161ce26cac017015e5dca5e6c017016a4bca5e3d0611eae05cc8174b97802e397401580ab028120865ce835517711fce41087f2932326445e385011789264628184ff1799260600b85e52c3925de00b85f30011000e9c280032625256601a9625011125560099374921f238c7b0822b218d238e122822d1ea9235ea9d922325d5234e1a396b891a3134c87d48cd85965442450c7c12bd50ffe88683ff21f1005e00b88a0918f199cb5f48bd8e7e244a45ac53f1c064b9c00f48ada8ba205a448c0e707ae4aaa2d8c3910b611dbe91388670b0a387cabc45b186aa0f7a1fec4732ac10fee1eb951e87f356b41449560804b15d424e401f872a2e5a00bc5b107f20ff46fc843d004a005c1fd801f1b3e1ce43858d950ede3a1c73f8de90d2225521fec01707fa007a3b6cf5d0e33435c0bf903487fb0ff439f43f987f216c600f8e0107f916a611b8dc887fb005c702873a803f444c00f895887f30fec1fc85b10b5218b422143858af21cfa00bc3fd2b0a224445e838512ee1db446b8581102a219c4c08017115a22d438c8ecd11c63a8c6f58eb4916b0ff47248016915b224445e838512ee1db446b8581102a219c4c0801711a622b47518deb116922f61fe8017070a25dc29c853d0a7e394472488d091230ff44878017070a25dcac28e49117a11fc463476d87fa005c7248385002e5c44487873688cf0f2c6fb85012b690ff61fe890f070a22444bb43fd9322005c90a8981070a25dc2b083fd07f21db446685550cce14fc233858112b2028c40b866d0f023af41b381ac9303243c4c04973879a25ca6dec35b259d366e2b08ea293170f3c9384985817609d2487c0171c2a243a4b9c35b299525ae4b5915104823dda4b5c235046e3e724b3c3cb1bed215e42b8235047208848b4490fac1e1db200bc90f1142005c4c0960f2b0a1db21ffc47b1fdd007e01283fb220a11bc89940178d120e144bb8017003e3a04448401f802e1a244b580a30d1216c42d483fb07f2366c27d838512ee1a241ff853f073e06b43c0881712cd005e344801f0d1225ac01285a907f6005c1fc90e921f244344b981fd215925ce73580410f9a1f5c981876327b63fbc07c8f5d00c20adc044496b87fa0fe4230898508c525461cf9650927708d48564901846a3e6240dc5cf1035230e39b83ea8b771d4438b4385870a1ccc6fe43858a9216442b88dfd070a0f34acb43858b6216ec37b8385227122ee05f8460870b24ec4c886ef12e500a6bcf90ac804b00a44bb838500491c8e2a0848902562182012c025131516fe1ea81d0804b00a44bb80252c920edc2dbc72f0e450096b24802912ee36f43308e050b6e0fe41fe854908c2009473080a30cd616fc4a8896b0a863aba2dfc50b1bf116de2db9649005225dc6de866107f20ff42a48461004a18f47308e051bf219ac45d88d111a622b495883c10ade1cac435922d0e2e150428588c28b6f00a44bb96491b7a1a8433083f907fa152423080250b6216dc343952d074a005c2d482010b2215c434f85bf07f616ecbcd80f912020372762c237044208e47c44e61805225dc2db85b12a461a1a718c15904e9265e35183ea9223039cb2d4905874a189a458c3a51cc122ae1d395332e1d229e1e28ebc911b38c4ae942bf84ca0afa440c5c9008208e4a44487b847242b2014d64907fa0fe470280292eee1db224ec0e7093900a601489112c92198431e8e050cd6223474088ab114e21ec435922d0a7a1c5c1d0888090f719acac9887a911b234c46888b1115a14f41d08877a4c6564a014c9112c921a7c35086610c7a381433585b70b620fec01483f910ee3a0446988d111621a1c2b0853d0742039c1eb871710b6110c433872b078222ec0e68dd9132d21deb248e050c7a198448888770d425c9c44688a70a7a241438b488dac92244443b86a12e4e216c43388ab0cd6158439583c1111924161cb83a112092446b24869f0cc2381476287191221265e1f6952d2c06246e1b9832f05392446335899712220e7c2b0853f07f60fe421f84fb0afe558440b88a707921e0448d81ad01ce3b7e05181009d8b14fcb24869f1c0a19ac38c899711c60f2cab084fb1fbd3abe0d18ecd1d5e564c38c886b12221e04bde49858b6e16a476248c7918e1c644c24ed9ac1a029a00fc5b10b520fec00f801707f2) (ReplayFast.packedGroup 6 0x1bb637688fc8dc32bac3704875844208e48c346ed83c2078c49593008dd30ed473a46e19fce0a1c7fb45bda95a1b822d5c3d306890bd64bc81d783ae14240eb82f50dd24dc42d58015004e16f40f0814328311ba64c381d7119216ac00a80270b7a1b740a0922f208e1bb217ac34703ae23242d58015004e16f443a894b1192075c1a3839511ca0f7c3e1878105ea264c49a897b122e48ea17ac8c903ae22241ca834707be1f044a586e70ae223642468e1911c21ba417a82f7245d2366464839507be1f04913896d0b56078c00a80270b7a079c0f081430db6236418696c106de5794477494b9192075c1a3889d2b82009482597c112da258a444c8c903ae22244a583c11319252e1a3839507be25ec3e186bf0f0248ec08d922f1c160e541ef87c30f021f04433894b126a15acabc488983ae232444483c11325245e35f891691130d1c4b6937112d121d636e8141245e21d444489691326150c72049378ae255d2183c3ad060d21d67c786ed911252c2183c1e703c20c1c4a983048dd30f041ca81e703c215144bd92e51c8116ce2b981d083af23241ca85b303ae16f437b8937131a0f0443a898712de159c82d896d25c6007c0cb897b0f821734433872b2af218bc37686e91de9416e0f18347293e0d0249bc8c9131a24dc00f87c110ce416a49bc34f126d416e4b78e07126d412e2a385052681402e3e0922710ce24827ddc5090b251a2e34585472a493c5635284629d5b1e04ae94e7ba81a3f1413382651f75399691c836924e9387e16292749b9f098c75649978ac64bb24bec53d2aed25eeb3083de92db0e54b2b9652926b594c4b64921a7265a84ac9491d82a25c0a48bc11b245d23beaf587c10f86489c3c09653126a4bb42b6894a919f078c0f283d7227d231643388bf8ac21caa459d5d3116522de49088c512f24b8c4bd48af8a0644ea444c8b7117e247243fc5591cc91b86444887f0572225a00ec01d079e245c48582a911f9105e29e97be85130a24143900a804714cc2908f14803b008c2d985ab0c5a007447e890b06ee078c0f282a9122e265c14f4023803a23f40f181e13052387c752401d83c6079400e81e7115e0eac1c680a70012008c31e8e292c1e1b84b5f892b119e0f9407c835b053a007400480f9014e18f429a852b0a6206740f180272ef210bc21c816909e239ec4ea8991082e373a467c1e303c2579c47e46e1915e07940f383ab071a148c053863d0e4a14d42d585bd0dc2102cbbc48af8b5616f482d88ef22b6242ca2383a507520f8c36e88cf209622ba467d25b0c7a411c467864112fa1ab421d843d097d511e485905b03ca079c1c681e104ca397a92dc015004e05028adc90b22b60f92495c5b30b5618b2467c1e11256496c467515ba0b60e941d488c9124a0054013814103c2496a477d05b22b6511a457c027002a05040f088af11de496e092925aa88f078448582652175496e132902aa2b7416c0f281e722b60e340f094471cbd456e1f188fd03c2078c70d5047930e3e3e82389249c9f3e3c727513f81ce0a7282dc0a720b6496a866d13f045a456a82dc3a511fa24942d985ab03c2078c980862d03ca242c0f590b30d3e0aa414f8916a097078c0f090cd044242da823c6c312c50b6e825905b05b6411a011c015003a008c0cd80c9001152b633383b52f1d3e3e11b82211f1d52861d386612f1d22fe09288bea93f078c00e802703ce05acb38816ea93b0ddc0db54918a92552aa44d7ff2d06431c11290b091cb0efc1e088e4a8fb0f0491cce5b247216c245bc127025622da949c56902a64a4aa2ec39b2c0d511e132890aa82f066c38583b724b535562b1856f0ada3552a08c1531fb1503613382632165500e7b2846f1eb542f6853822121794fe630493eca7cf0a8c793829ca7b7199c39b53b985465a6479853ab87a2565a71bce3703814ea6165957aa72f151c20592950a1614b425d537f8e0a15043b9537b8ae643ca9bac3d710d14d6612b94cca677054c2808efaa6730f5c07381cca6570f5c94c53278a0215fa97ec3a90a9a543497e81b6a63b48c4b178e16a627157489d530b892a057427953078a0237fa97fc53f1c054bf6bfc92351c694bce1db8559027656c23a8c5610a761d4472d47fdab4e1ff46fb44a9a7f212a24c0c24f053a49644c08274a5d35b8c3e04e41872a390400f477b83221dec1ef48098ae62022973d2270b094b8e1e092dd87224abe2a29606a53315cc434801703a14a4e1df9283acee0702921c781245a48ec92187148e430ec4390527fa44e4baa3c7c78f25d549c61e08dda8ffb1ff43c65269a73a4a3c21f5263865e3c7a138c26b04e20e32928c22b271118762fa85c90c39493e01d8408a49300d402f960aa46b025c0258016a45348c4911c36f0371474e716977108c545f62a58573076e06dca8695d110d2074404b8016a2d318cc30785c0a28b118c71090aca27714ec2bf50f38a92164200bc0172469407600b93a88823005c2085009802e5e4a7a0c0171e81401600b977a9fbf005ca934f89802e4bfa7bdc0172e3d3cd600b944682c3005c0b04f33802e4b8a726c0171c993cc600b93589e5f005c97e4f2b802e4a4a794c01726fd385e00b8e169baf005c6eb45f3802e17ca793c0172c39194600b86508cf3005c33c4f21802e573a326c0170c993c7600b95cc9e37)) (q (ReplayFast.packedGroup 6 0x440c0308eb30f3642e2106c003041a0c3c10fc081043d083687190cf047642e40f094e716fa44d489685c70d3208340329071246a3fe2187d0e3061e1e6e3ee807d1e510c3e88190e30f3644c42fa8247217200cca308ff9061e44423eec21f03c6000c2f594d321c61f74794c17920e11f760018053021a00ac794911d09661f72794c0850c3613ec2234ef3905a4fcc89a479b848a018488893ff299e1e6a10fcef30856447430b81e30006014c0c2817b21c641c4086958f065e00ac10f92b71e62571a779c42b223a185c0018ef321c605ec838958f065e13ac10f947f24613bce215883f830a447241dc74321711f7e0bd90708fbb1f2497846778e86433a251c5eb29a500f6c0d8ff880073ca489280031ff200f485c86770fbe440c2fa84a3098a444434e87dd219e5184898846f08321f844169457226a0fbca3a90e28fbb08b4a1e9330894719dc21c8677007a42e402a80031ff23ca4205911d2082128c0bb907089474494037808f223a1f741f79821226a433c251822d17951f7e21786768fbb060c87146779e5241047b480310cee3da4867805f224a0914888869d29c51e6e2e28ef28cef000c7fc805b1e5244948209111048a00c441c8173220641c40bf928f21c500f60018ff91e524494820803d225a19dc41492c125ea116c7e44677a24a19dc881838b222119de3a190cf224a08e43cd8617053218cc343403d8e86433c8928239007a1a640f792c110521f7c2f8805ba8c244c2001cf29224a000c85c85cb0472016c7b4842f22064444c0d938b1d4d016e00190b91e52449402d8eb30cee3bca3cdd1310be21a4c3ef46779e52449400190b90472410401e81ef20121e6a001cf29224a41040018001006e00c47e48f691f1e17ac02a8e8d00e60b045be8e85220644b4308913108f619dc41f87e12721000e2f580551e52449474680031ed2402c03982c11d0a440c3088067226211ec9c893d10fba3f2441d8b7d0cee44b2805c0031ed23ca48928f8fa19e390c3d287e1085e3e3a001cf29224a4104122817f02e6438c8388003219e390c3d290098686535a001c32f251e01f410b87d522060a042f78611000611ec8984f8fa206606c8884f29a08210ec21b8f690302447277ad7a302013ba60c090408e873bd487a8ee91ed21d0c21791029deb44447748f690e86440c1108435224a17dc34e948a9dd33ba487a85d704424922774c0331dd244942e582329de73f2422d912c9dd31d0c21691028f331a6c38b47438e863ba47b44743a22200cc779860300da088442c91310e8618143ae875b25821a0c0f7820b0f3244b2779d1250b963ba47b48033046708cc8884ee99dd24442776c683290a390c7fc4ee98c0608849648ff91dd244942e58ea71b32209ca428fc89dd308849648ff91dda3f24a4287cd1cd63ba2776c2211b423ba621d90f49b331a746cc461d88de1874414882725224c0cc014ee7886e10f487a8f690b9e00d4030960a9d970edcbce4ea5839e073428d92229d330beca5f4e758026003c0b74e13865e0c8c08c4d99847236626fec19f015a5f2a6fcd5d3251a4c1a6eac2791b7b5b7c23144bd897a42b22c2c3950f821f0c91387810b0a05dc0d54dab8cba5fca106c069041909c60ac827095d70e446fe49938a8637e24c6c1591de5261e0ce8eca930b017caf0431d86960c724c1c0732c4d25ee0ac94c892f3017c928496f808a52524b4c5752615258ea0b917c87cf0e9c1f3495b879a36f2369c5550da507ce2eb81f2838b15bc0e248a386f6228a4a5c159296924d62ef96f6924b1954776491982b23a6248ac1591b55242e0ac8ea491cb58bc9a2420d84620832470c3af201123261bc9796916f0564b1948b3b01a53a2454c5d91ba9089e0ac822691470e24794489d8a7e297c2dc83b7133e273a44bc3cd1bc9222616986bc91071a4c5d446eda9ce09e22ded6b90f8116e629e8be4860f093c773428992b615fa142d27f1029079e1da86672a89075e05f9548802b242c00a83a72f1e075c32f86ec83cb0a2481382852311075e1d381e503c209d4063898703ca07841d3827501465e3c31e88431191005648581e1002a09e405f889c802b0054485894303ae0dbc37681e503c209d4051863d0cbe22740f281e1126a2324421898683af18f405381e503ce0bd433081d711060acc44b42f58e165c920ebc1e103ca24d444488c9071e0eb449281d7077a0acc957898283af07840f2893503ae232448c89151d42218c3ab88b2804f0d1c7744015802a250c48581e3131652842dc4015921607940f088e1002a0d1c17a83db004e16f418388a28b7b0d54492402783c2009a00ac2f507b6078400a8027876a39d42de401591ca0bd40f281e11152228c2a280150c7a3a8443187571b8e028c13a83ad0eca249200ac1e503460f6c0eb8015004e078413c9219014605044928dc70f0e21943ca86bf0e824da2454c1a303ae07940f0866104f2486405188b70a7e5edc1e088a891cb07940f088e192962322467d4d10f850bd60f281e1126a23240f081e5126a0e544b188cf2bd61f043e187c7244e1e04a6c87e7295a0bd429f85630b0a48440bb857e919f52b41ca81e1119e2384a6c87c311ca0f7a4b1c35911f9252e1d995ee926b0ecc4c2492ba01657aa477ce132725236633a9132911307940f080bf04e9) (q (ReplayFast.packedGroup 6 0xd42e486990c4217d4881808127d21f5c3b1808900ba4a94272907080cb00e4001800509f6112201ec0051ed2000c87a8035007244942e48232800b444401e912d000a433c3a190b9008e078401c91250bee016c00190f50d3a4ec404893191f92440c7fc80f9012e23ec139807526ae1174470403d8072449400290cf0bee016c00190f50b921a64310806510523fe4948806f0e063f2407c809725f200049d98312800b016c01c9125000643d47468073000a17bc2fa91030866444488e869d034a00f489682bf21723a142f491350ee2602a01ec039224a444434e805b000643d43128829252251247e48b7d1cd642e2002c039224a001434e9110800b001402d800321ea00e4bc69124800b016c00190f5007244942e4803b1f92010485c8b7d225a1a643108827260620a4948803f2082539c89a800507e2100c24f86c1223a18bc219913122064444a30803c80b702a402d8f68815300e4122912480b700e489281a700b644b40f190cf00e602a48988039224a3a347488b7d0bca011cbb88fc903fe3a14479826b0486185c8719103116e20ac9e88f1f052a3fe20f1c039045a4492054c039224a3a347488245045a08e41218f69219e42e4871804711e6087202dc039224a000c87a8245045a08e412186991ed2433c85c90e301523f2494d881b00b63fe2054c3ef226a00e4892800321ea3a34748826f043a44c42f881e3220610cc054911083c7444401c91250be2000c30e90f4834f08e485c41a58072449400190f5008601140238fc9208242e42508dce82930b44acd40a9a8aa4472048c039224a17dc00190f50b923a9c34e882727623bb47e440398072433c41d80911ed205240488f69086a440c49a82d72a12096c0238039219e000c87a8e8b1d1e44440f194d507de410489a86b9007e39643e687d10fa64c0c3b587ef108e4cc499994250d8a1594263846b1ff2525407c8fc90152069c0d287b110c6140424387990b35078e0f184fb01223da421a91032a12078401c90cf000643d4871820d098a13d499887db2522060c82094e7021a25bc89a80ad0ba6127c9278fc8841b438c0f180911ed2542449a83ad041a05f4838821f06120b34165816e843f438c88880911ed210d48818039219e08a442c913127aa44e2106d0e3007202447b49509126a0eb4748817d20e223ac729941f1dc9078e0488f6900e241c40bb904129aa05f48714091841a078c871809121725354774420da23a00e486784312206083411589792262518c773912c841b00e4867883b0f4a0d0c3d092910072433c0f190e3000643d4a6a90411cb244d4b6b89851f91078e00190f5006a024485c81e30f424a440c2911d02fe05e48209071021a540489a85d3080d078e01c90cf045e017c00190f5006a582401c90cf045e017c00190f5006a08342cb85cf0416078c896420d8006101c87a41e3850200e486788e92c51024633b803981223da401c904102fe05cc871939d20e102460489071007241040bb8149887a4472048ce8d129642e401c9041273a438c00190f5087a447411a94a68073182c0f180031d1a3a4404884c500723da421e80732bf6011421a911d2bee0f4c362810d12de394c19a802b1e1648c412a85250a36149c1c680a103622e5c7ff92f0807300e48388149217253540bc90e2829308dc01c907100ba000c3af90f480730244262860b00fa00e4952910280733a3403e898d21724e748718241021a000c87a803500c200e47e4804b011223c43ae4091a222000c87a809129aa42e49ce907102923da40398045086a023c881806b043e3fe4238820d0835087e00190f528c203e48988fc90d2a11bca3d4149800643d404894d52172175c020939d20e2017411b960a812302447b490e30292440c218883e829302447b48061000643d4746814900f251844c69131217217ec20f820d9c461f6a0a4d0e301223da41208ff91ed2018400190f5006a4444238930f011102460f18073008a57dc140820d021a25bc21a802b01c2444488180911ff2019c0a4420d80e657dc140860b2bf60f4c746894b2172011487181e3000643d4838833f05a200ac04884352222440c03581491ff2025c7e482351b41052623893cf0835000e0019125029210ec7b44003841a440c888821f2172000c3f0882d0715000e10f90b902923da48888439223a083488185f500063f94c0d90711ff225bc07c8d991f91087e001821f226a12dc1528303242a051210fc20d220617d40a48f690872447410f90711fca1f8441691110d3a515a10fc5eb02923da4888820d220617d400180531d1a3a4408680711092024410f90cf03fa07fc17f88b31dfe0bb4308838d22620cdc778846f1e3e3fe41409384843f05247b48003021a087c89a85c700e20834881879f0462128c871421f896e1e72106c149085e3da20a4c0030292449421b911d043e42e4a6a820c843f05248928437223a1f7c3a190cf0292449421b911d273a08360c290e2829305248678003081a444410690b90fba534c03e8f2921c508360a490cf043e440c34e87488293102c11d875b0d0611a4140820d010a000c029874321720be471092152ace390c0a49751280e3fe211dc83b041a000c2f582f9130a3f242058ec2841b438c1238003041a3f2418790cf0bee08ec4c290b90686539c779430f843e) (ReplayFast.packedGroup 6 0x157426a88070efa1e4c0ca813103820dac38985390a7a232c0e083b9121a510408d818b068e53ca497c3432799225607188948ee30ea41e88770923f247c48b492782c223aa48fc98f111614ec2b3870707ee0fd4a3c488b87e20fcc4458e78922f001c4ba490d9bfa251a481c733122523feac988c188e64e4a45cc44d06111c4e1fb83f30e25225606f83431ca9200691687812476245c3ca41a58ae206922c7c54b0e5e163a3fcc45510e913ce18884f28e8f1bec00141318ad237ac3a397b0800f001c09888de894f142401e85930a961ce2098cdb5026213ec28584a712ca0fc41fb8543024e2e14b2944a7894e263c28480071312237c4b888cb12c60f5449c84f38df61bbc00144a79002142c279898f12ca04c41e0850909f61c141f883f707e60fd42a089711196159c91c854d124e3b3c08d84a70ff21ef4445ce6f085639a2279c50b09f613cc4b2484b8f024e8a400c0071b6a237a3c6c40b172e1afc97b97e90c7a236c9774713979a200426a459d8d7e1c5c31e92f689e715141f883f7024e2e1470541318b3a25144c4871309e615cc3c695750a12263c2a281a3032625c42b381308f1b13cc2b986e512c91dd639a970e8e27001c46f876b11951a2e2b9854d0b2116764a293ab09e7237c003c00709e61ccc2ce89448b3f160c184459d913e001c2ce82b91c2a3ac4486459d800e13cc397897e800f001c279ce150b2504c638283f707ea1ef43bf8e0b1195001e4c4895d000e04c470a873507b61a2c7114131925e232a003c92f000e232c4a283971c2a06541fb83f502624dfc2ce813d09e6054caba8e170816149c44a80bd252916762a68893133e00f41d7895f15d6247a279c3bf1c6e0d544934131877e38543c587c303823a340be817907e20fcc7264007925e1c1470a819507ee0fd400388b912920f2c098877310d61e2c70881c3038237dc37380cb029a250427a8571084613cc24a888b0ebe0402098c8b90a9a38542a0893f0e26525c42d97391281001e49780071c2a0fc42ce85410262230420590308b3b0efc382819507ee0fd43de87730f821e2c746859d038104c62a089650a8215341df892f02621e446fb8e91292e02f444a459d87e20fcc0be817920a6413c2178f4482631f1c746800b86b223fa003c92f1c2a06542cf800b000e0fdc2ce83f502363a2c700893d0f161e349138791245a4dfc3a987c110e21c4c1cb83bf1c6638dc2d88183026237ac3ba884b0de255e44c74713917224fc747840b2d3a031c25f852d12061afca0983a10e25380608d892f1c013a2e70a8e8a9d234e5c0da88c09d1f4e5c49f4e8d872e57aa497c7051c2a06541fb83f50a8a0e8c3de87730efe1f0442d878b247659443b2871525da046c35f892f127a054c0ba95eb127e48bc4a0493dad8207041df8948925f046c74596c1125e38e449e4e8b87e20fcc0bb81731c9b43ac87d842f1ebd390e2a6858c8d174854aba85271dc2102ca0992ad0d15388e0ca83f707ea25944a289570e6a15b44bf898f26fe21acab94e178a9a00f24aec56d0ade257270ac50909f625c44c785691bd6201c3c989669c0354a44654dfd9116568445c4deb87ee0fcc0a984d49bcf0e949974ddd9bce43326e7c269044d36862f481d49b330b2ca78830c9b2b093c1b882d104ee4964026802a86a70d4c41048efa44e219c4774bcd87ea0fdc3b94b978a9e52c43ca811b10c65814a1848618ca60c2228bc5031cb6218443185170fce22ba4c6c3b3017649624c2c3971dd655da4a5c34b069e32924a1c75f28b2028247eccc91ad61b0c6c548e78ae623860b081d085db0104176487d817a156432e8dab2a0a119429695af085613e243ac19b1c0214da42cc661250121261158237228d20fe26684c920f920ee1d981b8854f0de4153481ba202132488c481381ce0a823a5d07d210a132484042dd85ba1d2a3efc6bd0fbb1474ab447d381f2589a3d8c23903e1005600a8dfc8f3f005491a479d802a45a23cdc01526551e6600a92988ee3005498e476b802a4bf23b1c0151bd51d7e00a8bcc8e8700546ca4017802a005a381c0152039104600a84108cf300544704677802a4012328c0151ef5193600a8f3482c300540b0461d802a3cca2fbc0151c9917a600a8f308b83005470b459b802a19422cbc0150cf1141600a88e689c7005479044c7802a1932250c0151e3911ae00a8f1a8717005478b4343802a3c4a056c01501590cde00a8f0286270054409430f802a3be2184c0150b8100ae00a802a85ff09c40fe42ed91da175ca5442bf8bfa3852152c0551d3109ce31e94fc848f08dc7c9423b84563dfa00ec87d045608dc7fe4015803a23f400a82b5128508ce0198838843b02f4082401d843a007210fd40d2f79087612d8014841b15cc9af41e3875e267a0f0c8752175069e9928536834b123428284f28153035c50c409182fa05e47af40659ed608ac868405da7ae5e1202dc6ab0c661ab201ec50926dd00e60fa8fde801b45fc38d9182800b018c049800c800700147b4800321ea00d401e80391bba449201ec03d219e016c01c9125000643d49f591310c220174896863300ca1a2404882990d01024601c9125000643d40028f69006a016c7fc84e329ad019602d80390c4a449202ec065223a00f4867805b0072449400190f527d644c430880051ed2)))) (q (q (ReplayFast.packedGroup 6 0x269c7bd91352fa6484c51096eb0efe28ac4338eeb13da54ec5194f7b934e3dec510514782365a7a89cc91309421cfa4a9d69512a65a7a89ac8170f025bac51051319d5a205a45ec5791179449629d8ac89e3b3c745b8511d8a7a14fc55951118a7e14ec55650e399aa438c6ba51038aea073c918815d02c60dbc1bd9233103943d651096eb134d438eb758ae4a19f0e5c1ca8ae69bab03146ea4f7bae2a28c24f9c19f2cf120767bd80b30055166e40e89a3024a27ca13ec59b061207dc13e505b941a28644dd89ed01ae56b24a5d05b12963382866c50318e142e68279204a0b7252c82d507182ce057c015505b86aa325a829c34f1891413e6528d370d86346a825c3910cda0d54aa05041a0822862823d53b1431410646b89ec862f0f0440a8317103d27be4f788d7143540762818a24a017157c50e50098a3a52ea802ca2114621b0c4fa4ffd8a2e27dc7fe4fff8cd655824fbc5031441145e51289f70256145a7feca3113ea1d445104517946a289428b89f68ccb0b2c1a246558cca19541844f7b9ef600aa7fcc53d0a76288a6f7c6f50de637ba222ce4b2dbe11127e4c43708c536861eb8da099370d3c1aa8c9a9f2704ac28b4f8f88265f927bdceff27ed3da628f80a086930e441a44f458cbe496279ec5031ae93cd62818d429e670d54798c50305113ca61bd962f1dfd3c862ba83d7246207440ae85e89e3b2d5c3618b249e37108c2204e1f8696387a123c2472291051e00d800f028d3c5e4ea8d789e27275488347e58cda1f92785c5970d513c0e16585ab842616aa77cc3652a213bce205850b08813bc6108925e928b251414e4eed93aa2572775d2530dd20ed432e9259009a3804a5f4ee9a426352a1fbc49107ed3b9e16897289d87497414f4eb39afe54e467c431f863e21b2752c39b03593a462d394269d173a2c6614e8f881e118a745c6c31ac939e63c092209cdf0f44a794057881e015a734c355198539362b59540908f1b2442387f49c471c349694cfb99f61fde0a88b5e8de31bc43fb87f4800f0efc5af4005800e0012360c0070d811d36003874c8b43001c2d047f5800e1fd23a2c0070e892c461df83bd1621385e1e783a7049e4ed4a104e15a44e31ec9758d4a996f04940938cb69c030f5c0ce8661075a093c32d94b9200e3b240628597298a4ee26fec1272fad37ae21f86131e491d962a287649b9b157c6a54d95a98a48fc0b74bcd877a51725cbd28910164d0c05881610f25265629f8ad4931f0d3c79e459d8b3a1c524c4c8671c221b9c91396c1029a0d04108951105a20fca461c3a9079e230a4bfd267102d25d69d095d292e355f410b807d287d192e433864a92cb0f54473809710d1258eacf879f24f5257e2cd8d9492bb143488f49578a92378219ac335128b044c4a249498cea55024a3c365068109ce29e85bb04e655824a2c07d02dd25063479798927b11fcbfd493980c603343b3c7810ecd245e1e3847f01ae5d5a3b3c0070746151491d81ad021200dc3b348cd8a8a1dfc42d87719da63a8228cc7350f5d0fde09a969c87eb0f341ad88cc800f263c28c89170ac2001c29f83f707ea572c40b8707032651e427d877112ae484c4bf878d2c1e262228cc945122e1584003853f07ee0fd4ae58707032651e428c87870f860e541e083df03064842496c2fb243124361bd8de491bf18ac3564519800e245c29f819307ee0fd438385610a3123561ad96ac919f201c91848cb877e5eda005c4932635001e003800b12e923061e88575121a376244fc5672a8122661d980bb0375224e26691bc8e2715d427181d486ff233c2d8400b9196002c1bf877087e702c4061802a87e3102cbf4846086ff0dfc4c4800b0e260edc1f883f324f64d0c20590e708461d7c44f47718a0625921bfc98f00160dfc389c50112e10dfe005850312ca1c440038ee106fe237c2ba95c10ee224e439d894506be0d3c872437f8ac214f438283f707ea06541e587bd0ee6255c40a886b0f161c4c2c0409b8aea12342a9819b039e48c491484e306fe026a389c8c10e55002e4c789170e26002a443c575100e073c46a92288e2714f42b0870707ee0fd4389400b801625c446588872b0a227a447c47f2fa255ca443c989131e245c2b088cb076e24f408d8945125a267c449891f110e1f04433888f2d9a128444c493f878216c2443c3c10b62221a49ed59f119524b61f883f70a76373489d4131896a04c248fc48d0aa61b5cb5f813d2cf63bba486c79f03a1235605584e2914b3cec944488b892a0574099943890f33a94403c0e301be00aa3c9c3d70bd207323bec18b07aa154c0e6923102b6149c3af8943125d062e07195ba8017232c0058153122e157448f877d12ca237c0aa814d131224e40c5943a8efb0fdc1fa87050a7a1c4e445947883170edcacf85c100f6062a259c66724a612dca5b418b87e20fcc87384b321f504c625b90ea8017245c465813107e60fdc2ae84d50ea620642bf853d0016062c4a395851149062e389855d07e60fdc26a87531032143c403877d128a567c08d818b068e591c398897f08fe5614447471391aa561443c400b923e259448b855d07e60fdc26a8753103215fc29e88cb100e1d640058995078216c4770892c8017245c2ae83f307ee135446588070efa0edc005818b023639b444f436b8a7a15fa098c3f307ee) (q (ReplayFast.packedGroup 6 0x5c4238fc73107561c7c32f827b2dae09da9f9c3e307193a6e2818e9aa7d71e044a853e987921c1cba653db915e4a344a853d581ea1cdc89953d18a0630aa9e7d3bd29e5189e39b8626a79b10f491053b9850e430a9dac137027e00aa9d9cac125d6293a9d8c5031ae14e9e31486aaa743319c70e8c8c961f2c3c3368b16a72319b464348ad82ea22b21f8c54f07e10bfe2f282fe8b0b14fc2c24e6586aa3992775c69b1dd527961cd89e4a62713f4989493d8abe24f23d8c5cb0f610d4e1ed83529bcf0f346f348e787aa239a279c4c509e51c8e27f8722966b0efc59a538f81da289a3e9c06f0fa54946a10824f079e5f2c1d39250a717416cbb346c18b9a1b0271bc3bf1c6d1dbe2b0876e9e033b247804763875a1d8a418c22d106117de0cd85f6a70b19bc28197c4a6df0ef41e083bf162d4d161de83c113e14cc629e9330a67b23bc40a533381ae57fa998c39705114b9629f8395051109ce1cb8272a4ff0d541c882888c630d3c3185267824a5f5a914c355072255027fece1d189d3da60a4875e9e77157c5a64e718a062b22731c3ad1cf138262af8d5e942f0aac61149e9855630fa318c3952dd1168631885a090f32054433953b1a7113760938c9e8273138c0e8409b8aa615d404d80b5245102ae2ba888b027202d4055880709c6073a09cc575111604e443c84e3100e13724c1ce092a7504e61d781390365257e50b89e90cde287233fc66f1a191376918837b1ed248a2100c64d10fd01461008051009a21fa0fac6d7098103b60fa8f3b01da554216ac24f12bd03b60fa92670e623cec12783a710b21984062827701da5084a8c8e9925c903b60fa8f3b24ce19847648859018a1a241e7824f05020f6c26e82d52d5a380478096c3267a5994076867f1cc639c43518059121e180c9e242d583ea3cec93384dd074e093c33082771d9221640628731079e28cc7fe82d52d860a64af989ba85ab12340ce85750bd20e3416a88052e925c8226ec3a7049e198413b8ec910b20f3c2ca8dd10d46260c9eb942106c23c0417c80a71cfe36947388e2b00621372933c1f51e7615e499896ad06b6499c93f53319e76093c2bc96d90e6d499e0fa8f3b079e0e9c933530f933a235c4d0511b93e226f406b8a1c9e7741049878f3b03e939e69168e789e770f4488d8575033a0e9c6ec962f07ca3cecb408eff24a14cae05489baa61f4c3c820531d937a5f6c502530f83ea0e9c90251bdaafa46f26f7c3a70596379ca818eff02ce37bca65524fa49e243a054c0a913d921ee43d9108a61743141158f5ea5fb442411690c29cf3554c73c51bdacb6590c8de52f78cde389a97aca1908fe28aa972d6951ff94a6e94d8680a30f09141159186a2cb091411b91649cef093c1098e77105547e634c91f8a5a7054468052b7881e110a957cd57190e19d46c85235a46a18b2956ceff04e94a6e12993a6a533140c6b9495f8422257c4bb838ca4ff497c940824f079e5b0c06283a704ee1cdc935964d03fd49be2ca8dd1064649ba8c1c213230549d629e97daa4df0f3c12782f524de19ec39b526f879e093c1d3931f071a19f43508ec8a4cf093c0ce8f21018a49441b0525f8cc24f6a4afc2d30426257a92dcf490456417a928c22704e9493eb9f9300a493140c67a52458a062f2a91cc179212d48d6210860709e948ce28d938ea45f01cc04746ed8cce1bb49295223888e11042ee9308a4433d7411590c2a40b0f44ae0836107c947d62d3926ea3df1a4c88651bdacb6576438940d9a0ce430c8749109221a01a406c51838dea0d0225dc049008a12ea8bfc53d0a7e2b8a8b4c6f30611124e24991688293057c0a451698de622228adc503158d446e010801301e21c4a881d6fb04f5416e88a822d218939de38686551d910b768749035215a0b748874231a212435c11890c282e305c47a18f5703063d7a117d0d71eba08bc86144a59cee446c25290ea9e8b3bac8f6869323e93bae347869923dd20160cf880480b71aac02d86868bcf179c6e14edd84f6179413a4db99dc25d4a4f2c2c5024a5cb20fac1f5141920debf2830325511ba6457928d1c150a1614292128b33282c23f8a06890b10fc024844683eb3bac24281f51d263a5491f9168870b0eb492241f5890a3bac1d692150af20e1439d96230dd23d140fa80a31e425ecc4fb97d30afe205c3c09791134d13de28e8edc890b121427d92150b3257048b485790e763bac27b848509f648542cc866109f65f4cae089e522b61b9c881957d1466558433589251ef6108431486188b335f4c82d44f78af21cfc07a84f72265121690a97d31dd615e46dc917f0e76588c4fb905b1dd636e48bf85790e76588c4fb871104b61a2433091170b3220dc3f892152fa65704be09107090a157c2bf88170f0228cc51095610cea594c4ce51038cc2440a8bfceeb070a36e616b825b223e27dc2819695081636e4b4f49e587760ef44f2517da6ee4bc2820c9bb208228ca8b4c3632ce643928add7d324e228ca7c7c1372d391b6636c8f8e9b730c0c87b8db921752cd61e083bb1669452601c8274a27313ecad78464a26b380c6af4f7b8aaa19da775ca0d1dd615e489c8f7b1dd6254c5184f7ba42a269a775d21513ea269c89a8eeb242a28642af89f5134e5f4c2c089bb077e2884b75877f244e219c0e196a914653bae90a8a1913ea) (ReplayFast.packedGroup 6 0x503629f85612ac2550445f81832f75383e70789eca017158480549db8556276a48fc9f7123e51b29adc3b10dae5b5440651258a7e4492707c2af139d2116a748d04906b39e440b46c9915e3502323c8670fce173429e85610e56383c2c088af0d5e1b2442288350556191a6dec0bf0cc236f40eb4e5d9cba4d82161c2c32a214b4605e8100a59718f4a6d48e18aae394204dc895013522e61ea88e08827118c96884131171460e1b894449cbf39fc6d2823f1cbd40a688b8f63030240ea784c07725961d3a6c4d037205205ec7a14c8180224d6a477c08d011600aa3fcc52703a1097612e87f90aaa09749298667017e32040f3827907020dec1288d892d7e243417d83032ae25414232852d03aa0bd40b088ee9b13097405f866704f25b7ca5b4d2b821a4cb2640c25d12261cfc1dac3b5017e199c92c954710070944396c1050202022c07b45218a42200c39642f5833a0bd40ea825109c523be4778cfc83ab046440381d4921b02dc78448ef8df65b3c28694532359225e6c482bb17b9077e44b81df19020abc5eb489798aa34ac1588bb48fff05840ea47fd85f614ba3fcc667017e09e4929949b0e3f0fbc08244c78e620fb4486871e84bb30d4aa5960f1a5a0974aa5865d2c1e131ca0a8d8d2d7e0f04ad08ad912da35aa263d54b2c1e34b4aa5825d076259ac35f865d2d7e131cad095c115b235ac3ff8d78898f3634aa5825d0cba5afcb0787fd0ff235ac5b289510efe23bc2638c828ff31ff412e85552a9619741d8966b15b239b405e82fd08ca0aac2278c8302ce1fe23fecd8d0782552c12e83b12cd61afc32e96bf112e2d946b58d79024e150c3fe48978726552cb07957104ba0ec44cf95448fff254409385430ffd221e05c81048ff30ec4b3586cf0daa19742cb918326b23dea290c5670a411566757810282cf059c0af9456861f0c3cb35436d81c2571a12ed54b2c1e30d46648d2d0ab2225c1aa839919fa0eec1628ad9032604946c6870729c20e643da825d06d9156661a8cc9112e0144a0a835f0ab20e646c68d2d16ca3ad467e45598ab21c2c93d95d1214e1b2c1328575110e1fe486e4897aa96225ca068d2caad30ad41558b8aa81b30d415a8bd89c43118c7108e7a93e7028c4f9940caa871d0caa1555387aa062c0e69553020127ce710846289bf137c4f9554baa96361a07dd367292603eaab1d467273a204aaafc35b05965e1c31694f90c0e256a102c20521953db6b288f6d2dc91b2e3658d8caaa7056c3a1554b986a0adc5ec55498dae5a52939c25724e555165238ec1159d550e2318465082a113c01555378cc63dea9e3d3c7068901461db85592b0e0142a99c37928ab0e0416793e68d971bec36580028b7b16f41ef464b8c965152a93d5bf25a9077e15d82b3171507760ee81df0f7554962a587330b21547e04b80f6aa1719bc43b41398aea04e2921c3a324853b3eb4586a891df23bc3bf475f875e3b3c099875f037102ee05580baaa131cccaa155018d2a448aa7ec365265e0d8aa7ac4490c121102a78c3471d1906960a681a4a9db14f4b9a54e98a0215841e286ef09ae14446ed54bf816a52fc99c45518aa21b5cb6352478a7e52a266ec16d26c5135e703815509ad27963ac893e925f0954015477d9d3633722e0c15502a62caa290c1550dde491a05ac18b0efa037c2e0892f06860dc405a875f02c2557a060c6bf13c902ee1d980bb0a420302993c55d264d29c61598a70a0130ef42d84eed86b651ca4d9c15502a626ca718c5791dd932de65b8a9502562b0a58bd5d3134d2c2e3c09008930f095499741cfa6de16c20d9cc1105563132060c0c11ca206cc28d8133100e073a4a1c0e7093a062c99c851b0a4e056c4a1867890772c2c1558b168a4302ec1d980c1107606cc0c5852102663bfc77247f5875a093c718898685930b243fa54e78e1648fc3b185232ad5538e3368a06a9b307441ea89f889af1bbc26b54d7840a5752a68d4a91375533ea8c8c40a99b0f4412794c2839f073c47580faa9935e0467054c381ce5a2499c54bfaba24d2cacf54bb811603faa5ad4a9168152c68038596a95b4ce424e852901ce0f5c0ce8dd12556385c03e867b0fa952a61e5933aa94f19d465854a1878e4ceaa4fc35b1cf1525e58a867516991b0635786c11099263e3369530915b0efc4c74585872a14fc2b183bf0b0a15fc14488ad1df5522e9469212898f5ae4263836487fb0f2c1fe95fe8677379c147833aa90b157c2b08d12a8f70d3c5535459abf603eaa2bc75f0401515643392272d8224840a69536a65f0f4c997544786b2297a9d3c67b274d50f61e08b72a87704ec09a943981c203940154b9b856a2e6a16ac15905a9509e6888f931a113666385819b076e0f4c165838d04aa4c7c2ac8213042219dc1c582010c9a195c6cc4edd87a6066c1d9824f017626347118edd27cd3da61e98553244e219cb8c892106e6095410883431ed206ea973d7532fb633822c2c395284e1614af5877f02fa4b9aa18c397072a2932a13d211072a16140c195ea869b0d8c1a690e4a013574c55844c790ce489c1e997192d8238444908257029a1b9c14782130716002c26386770a3a146c804977509f150961b290e526cb20841ab936495db5b9457654198a0632ea74dc5631d3524761cf891ca82f05441e19266a80f27cc01553ff8e6e))) (q (ReplayFast.packedGroup 6 0x5742718743020a0124231863d14aa14fc5338b9f18120aa45d04b9faa7621ac9168717180e0aa45cf4a67972a5f9c6484a5594ce0aa452a4135816a225409a81cd2c0603f209cc0530271359e0dc80bb194932be0dc89f494d319bc6574a51a696051c9a34927924e586ca1f4a2d90ae524cb0849298c564e323fecc0b12a2336a3dfc54f0f0248b491d8dc70f2a3a8408d80a30d7e18f4232867f8a5a19fa3dcc929115d19fe2a7840b0981189e27d96928afb28b44d28e0b143d0a3633a867e840b1f9c3df921f0af906e605d8205037236145728d671b0a0f442bc828d2c1e1ff4b078a73055a0aa452e428d874a15e414686268f531bbc553428d874a546455e86752a7621bc3d4828d0f7229841548a74851b0e94a8c83c92a8e02fc124810101960a349918a5e8f7354ec43687b910d648b41e883e5068e38cc7478a6f14a2535c5344e8f8552297a719c53d07a215d46ec81d12c5e037c0ae84e30e86041402484630c7a1c5c707c3a114e53616ac28d6783c62ac20dcc205017606e2681c6711a2506e60dc8a0c90f314f429d8ee11a3906e61d283d1033a15e443c89a71dc2485430e8557288206e413989d50a1a58bc51385291a061bec6b386751b0a311c9004d85a8d64f3a6b3ca2729d233ba681c3d106b62764add4c478dde28024cdc9a513521eac4cd49719b362b7243cc879242a26aa43ccc3f0552274a139c557288223040dc420581760814139855f0a7e15e44b8935b2ea621e42bf49718a7e5c144b883c90cea558475e85030a0211fc6b795491af51ff692986670ffa5f824b8d70512e211fc6c84971ae0a03d446c910c84e7081462380bb04e50a1e299966e84e714fc1398287079219d4ab08d3709f61e34ba942879a7209ce29f857904e60f2433a953b2ac221ac281850127aa0a1c68189d5248a526c1548c2a850f36045f2949b055230f2139c3d1074a157c29f857904e654641f583e512e20d1c6b38f3d0afe20643bc8be7050e15d40e8962f029a05740c787431be50a1e2bc850d218a416c14386a32231359e1d283d107ca06742a78d670aea526c6ec81d12c5e037c0ae84e32a861d0c20a813f0c9e118494e8f0f0a664bea6b3c53f1ace36145498d032609359e29f9307102e364c681d22d0f020e8c482cdc70e2e028c1f4c63d27c509ce1d283d10e6e03d41f4913306b619c44b88be32fce340a102c0bb120a357c29f8d0f2e0a0f4407a82731a96355c5e095c1237a19bc1028cee84e70f2428082732ac1241605d8c47120a357c2b0853f1ace3cd42bf88170f0235747058d429acf359c61180bf0cc24f8a6b3c2a9178124162bc8737120a343a623c0bb1432311c29f8a332a7621c43f3855f242615e44578a2b2c1e4d6c5044c47946619d4a9d88710fce0f2429f93272ac22ff65138a3112a627da5f6c9531ab12a565138d671bfe205c9f58a22952713ec3c640bb952602ec62043f181460fc2549cbed0176383c54995a115312a4e5fe8a93153a48541558c089527158471982ab2a7621c443987e70eb20f6c4578a93152a485405a936d2bae2fda54aca9b152a14041b54bfd877a2ff454e8cd7196a026c29e83970abe570465f8c9b1e612ff62b08c471c660aaca9d88710fce22bc549ca93242a2ff2719ca91242a0aac5fd4c4781362a625f6c0bb072a0ef465894db19a918c65f68c5e895f323463d84f3189102ee70781e301762a1c05d84af0c612fb66378c73127a2fb2318cc8d18f615841e0850125ca0d645c744af817612bcae083952f8218c47198f288c6318c4908811b2d3e4332318c53f0f021f0c40b8e8f242618c46234e8f8c62310a257c53f01763a3c0b28c8d1d6e49c445a86e7068e12ba75bd0cd12a612846454e8f817615d40ce8fff1e523a3c08d8eb720a614fc27d97c1072a0f7c3e1922d191616748664fffaf820e54719c81f0eb238ca794c53f25fe15fc2af8c689d6f1c2c53890cc9d1f5f041ca92110f021f0c719d05307bd3736563847f156d29c62aa8a708d0f19d43378aba84a71ab412986050d0d30ee2b0855f1581306e6f88abc94e31b5cb5f848d06424a724f4c2ab14e1261615582b3187522f66a082b91835197e07188070e863a3a17ac55d1b9909f60ad944a8177383c05d827d130a0f6c45e427d930a588caa783bd04fa2b946ba896d06b22f9a13ed6232a9e44941de865f121a588c1d880bf0aaa494c0eb95472a0a1bb436782ef05f611941bd825304fa14b417a862913aa3ffa4c8cd9b1a02381c568498593d22614ad09456930b0ef41ca94db142d23669d68d5e84e719bc6ab40bb8176511470786470566364205dd4451c1e09cc05d82b315ba191e1d683db0af21984aa382530c8e1a1c30295348c8f1cecbfe42739c1e511446c82b307b615e432382730e7a03d4a97913284e702fc1d683bd0af21984aa384632a0a2434082837b1e520744086811508725a7421d8273055e2642323ce0f077a511415988d90a7e0f6c2bc95c129361cf407a91330cea33b4719834f0f821f1c75b86471309236615983ad07b615e405f88d90cc2551ca4d9505121a0dec12881d102c22114a704fff9ffe520aa70c395077a3534a6dc6752819236639e80f511b23562a4dc3ad0cc2551c486837b04a204e2a22ce0f03c65114a2bc2ab14e5511695882ab187e0ef4a0686751845) (q (ReplayFast.packedGroup 6 0x245c7138d7e922f4e3caa788c70dda480479892f71a9d0fc605d86d902ce02a41f88b5e921b561451343f1921a14fc1f88933142e14fc1e395ff122e14fc14289da942f15e427d8f170f1a36024edc53f0ac615fc40b922d0f5635321f8c90d0a7e0fc4499cc31050a30721f8c90d0a7e0f1c1f894692bfe245e06b8d4887e314fc2bc8d831b364bdc43584fb1e2e1e0436b83f12f792436513958515a20ab4537480d901a38c21fac2ad15c1070e46b8d4281531b640b38a17015256140e1960f121a0fd448b88d7123f254c57243f59b26235c6ae424b878e158c1fa853d2bfe15fcbed80d7102a205c1258cee87eb0fd429f8abf11ae2b9a1fac3c70ac657fc2bf97db01ae0fd440a490dac1e276c90083c72bfe035c2b1857f102e2054bed890d07ea092c673490d8ac615fc40b8781102a5f6c1fa824b1c162a821faccf107ea35820e1c1c30db10bbe2b18acb0afe205c3c097db19ee303c4a88aa8838756140e182ef121a3cd448bc9531579243627d853d11ae4bac48b8ae10f164ec42468e3285df14f41e385632bfe15fc06b8815102e092cbed893284970e941e682cb06b654447068ac08387561412581c305de21c43c892eb1aba1bb646389da85df347428182531b2625c4aca88d717d9070eac2824b0386035c53580bf2f9656141e385630e16494c463866703ce1bb436a82ef24025f84486837b0afe3bec17d8815029a219cacd8def2fb633ccaca8cec8497247c6a280d7049529ae6ac8d61237a2afa125c24b0a7e29ac1568aba84975f6c2b1857f102a0f1c0ca8c271576356c6108ced0e0e092c1cf83cd06b60b0a613d2f7055a309a6a2c1c3123f347448f8c3c9a3b55244edcf3511ae3cf20e1c3c7038657fcaa49200926733b449980631541070e2b181c3244e2054aff850f0a7e2b7c23f8abe923f0ab46c740a982ce1b6405d891f0db2583c05489db2d3e254c09e930f13550bc609e969e81531b64b0782f10db20f1c4fb80a92bfd247e48f857901e61cdc9ea8d1d1ff5247eaa4891f2402351480e88d70a06284a68ec0d712bd247e2b1891f0a2614ec68e8a130ce211fc3c7491f923e35161e395ff01ae446c4af8eda93af5f6c4eb4b6f9a8a19d43388b6e9a8b35145a84a1782ce1b6405d8a171cf1167e27d859f2eb5285e50b960f2b0a2dcc5b88a4b0ac21ba44a98b569d1f525c7134e79817626ea50bca1716d639e490295850c8e3a3c4a98b70a40b56145254e8faeb63a3a73cce7916d546f629f92f69cf35524ac2975b1cf214fc747d2f716e539e679d8a41149e290c23f853b130535163378b4a942f03b458482ad16d5009e1d68397102e207c0138e78906b4b941a3883482cf059c36c91bd055e2f42100c3b10aaa197473680bd0a1a04cc232844f089a23bc1008f7b084a18a422349db9436235c51a425384a63512178c53d0a762c1c129c8d71aed059e8de82f11d1e1b6405d857902ce1cec12989db2409094e1d68253271d276e2bc873b075e3b844ed8a1704a71984aa382532ff94816155858514e5285e50b853d0a7635ca900c53f0a762b3446b8ab682cf15e49ad89db02ce0ed48928a17a40256b406b8a1693b703b44ed920185564f424edd2010a76276a900c0a92b5946f617886d91ffb343c46b8d38960b342446b8d1e85e33a3c36c80bb05e120ee155883b2a762c12178c2f116bd191e29e853f14990bc61788b411ffa191c75b5053877a558433a82ab16090bc61788b4089f314fc29d8a4285e33ff41da8eb682cf066c1d8966b0aaa19741da80bd1cda541423282f10a5a113c226828704023dec1ec84230dea059c27c4ffd81da5d624cac53d13293ca629d92f69a3b350446b8d7098334bac6864ab38a7a14ec5ac4767983234749ed8ab2819b19041d0950a80c714fc1e385631df657fc2bf8063019a205c91687cb0ecd3a3e79486d91d1e3ff46ab88d71b213ffe29f853b158d3ff615986d89d1f34c436c8f291d1e078c558853f050a343a798d2eb08fe56d2794c0bb0db22d041598b6a960f14f429d8d4496072c0c15982ab160d2c0e59f82ad16053c3e59f847f166d3ade1558b089d1f289c07694e49c67153c9214d858d2a1a6c43b48478dd6211a41ac3ad106a0daa6b3c53f0a7629fa657cffd18b91b6636c8c409527060c0be97d68d8318fc36046d981761b646b389ed2b0a583c58a8a871916158c29f8c8d0dd232bc5498c709acf02ec36c89ed2b0a2c546438a870a7e4e82657c5632fb615fc62483f510292e7e29e853b18e51b6605d89ed03c6316436c8b1494cb299415c8a84837306e462b46d98b0a2a1a2cfc54f08161234b4a95b30db21b44235859e94ab09ac1348462837311fc62740bb8372295405d8c412a3212bc1e885751bb20744b178b9581be0574533c74311de041252ac1b913d902ee0dc80bb18b11c7e2d796e68373359c0dc8caf14aa299c1d383d107ca5c442bc80bf0e6e497c929871f2fc1299e66682ad1809295665781b91b7a359cb8281b91b0a295454c8cc30aba299c66b93070dd2205c3df8cbe94cf0f2429f8501294e558252acd85195e359cb8283d1037215d4ae08dd903a258bc06f815d09c61d0c0828f1f009248141b08a5514ce118c1c7853f0c7a1a945168ba1173e2e526c2ccaf2b0a359a533c3d107d60e3c94f97050aea37640e8962f01be) (ReplayFast.packedGroup 6 0xf5c0ce85790a1a27547af8e7d1f123654149828f26ae446486282bf1f8113968e284d321150b761d280630aba131416b802707ae15e42728ee105ba0d1c1ad965f287e149439b86fb029a39d436b96bf118e1b4cac8931b0c4e4f9c1c097d3061a15fc08d96751031139603184c505ae009c1eb819d0af214344ea84e506b650fc8838e7d2e8215f46ca861d120915f603e807f24460a82272c2d72d5a009a16ec2d7243a009a0c7ce752d8a06261c0894480c70b5c0138063074a54b40c7806305ae009c0c48731144e039c24e95850ab626546c08ad3142e15fc080884b102d063e0c782d7004e21e407480eb05b9063e03182d7004e0e94a9682d7004e018c01280ed0312583c1d28273159621e4ae087ab0abe269c4fb857f102e1e0448f80a30afa03ac0c78f21081e56cc23187d50d4a493a0c7c2d7004e018c01280ed0312583c1d2827315961eac2af89a713ee15fc40b8781123e028c40c87790aea0f5c79081d1266e103c0a684e5068e118c352818e923f371cbde89e0831f110c042818e8f5727dcb078acb101a44d22bec9f7159615f42af89a713921ba44e8457d901a380c5e1418980c60b5c0138189004a546437d94cd000614e67598c33056e2f420c4ca27271e018c16b8027031221e407480eb05ba0e9413989f725ea143c40b8781245a15f44cd89df0f56254451142dd8a0e5a7c29c82dc8313018c16b80270312139e1d296bc831306742ba82d7004e018c9c78dd901d203ac27383a504e627dc4828189220d139e38593b514e10b7609b802a83130b5c013857507ae07449c78063074a09cc16b80271bb213ecaa4890501d603a427184e509ce00b42078003031210f49c7850f21d23d7487c881700c217fc3c0841f02ce1f6c94884071cd6170c2e990ad29f2443c17d822e8313053422180852cfa25bcb9f818908c61c6c16e490581521584be9857f102e20343c0847f13ba287c4a889a4831302a42b097d30afe2064406877908fe062450f8127134921e66ec8062901b205c3c08d43157a25446114167aefa059c52f4201945e0adc4f1416782ce049c5e5416794be06ac1cf8b8080c70b5c013806302ce039c2bc81e31c02080438989950e76352c2af8ad3142e5e542bf88170f0206ac0d6811b014603fc482902123d621e403a880c920b143421c93a727c650bc368846a8e270ec432e966b0daa1b3c2cb935905421a9c305838a8403039c1eb96632cb6058c0ae8743040203fc3898047008a0d8c6f49686906b039c1eb93f510260a74936926b0c1e228a406cd4b101a4a920b3c06302ce24142bc8741222620d46a5491781ce0f5c0ce824f075a224405f90071301208e411969a920b0b5c01280269117093c1d6961690f340848eb847123d520d623f8d7a82cf018c16b8027004a059a406c47308e2480c30791d6840309549fb406385ae009c5138f21040220342bc82d7004e018c41a873b223e141c43c46458b9e18bc961864490f315e439d857507ae074488f84e5220a57048898a330ac221e44458abd0dd2350a445cacb0ac211bc4d395610dd20f144fe48798ac203b43b38d5d25620f04237940d134d20d61d8966b05ae009c36a86cf0b2e4d641c5865d2c89203627d89f70a731234b5d43059b26247c79e42018af21cfc97a9112815328bc23f8a1c80c70f5c44594af0bd25a9c389402780c6009c36c80bb0a020e942628579101a0f1c0a98df729421e44288853d0a7e21c46fd86e710f20f34165835b015225cc4ad956f060a255403e815902d600840cf8f8904021b5c458873715c63b5c41a420186b60b2c29d853f0a720e94100960f288225c456642018a722b2ca7b820090f32034a50853d10f2583c422c8451b2521e643c8ee1078e37dc3c88871294214fc262899115c921e61e38df70f2221c4a50853b1ade57c46ba483586b60b2c1d2819b1dde04f4a579349016251cc0ac8de728d609b412c85ad27ba25cc4ad897b0d4d2036a8c8647966653a45b94201837651442da9464804f009c03186d901760804323880d29420abc2dc480d8402191c1de85010aba21e477082af101a2bec41a8a4a90f3080432383bd0a0215745599327102e1e04157880d242a21e45ac8835148521e6b298a36901b080475b86479682528443c911c84030ec4b3586d70402485432391252941191e28084f91d1e2dca100c3b12cd61b5c3238201294214ec1558c2a84030ec4b3586d70c8e140410084f920a62dca100c3b12cd61b5c32384c50af20804bac4647968252841f8c53b1a35009e03186d9017620341f88905242a009ca5085850a7a0acc56f4027877a191c99382b31492009c5b64905a42a4474a509327168628fc40b97eb07461e0491689051671203603186d901760fc440689170a7a261488e4917a9422c0a406cb031dc20f1c6fb9227102a5284989853d2f060aac61646ed967e2ce47948b4487e3018c125c4c502cf15e439f880c8153046c1e3855d098a52840a98511250637ec1a386e729965ebc96740638db202ec0b380a900c60fc45af960f0dda285c12546ed81522b4c1f8c16701522432031c6d90176059c05483f10dda2d7c0318d7d121a2b4450b853d0ac60e942bf97db102e527c67c40638dda2d7c4868995050a245c50b8d4d129a018a48bc90d15711bb65af938f2a9e231c3768e052402)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x496c01484db136e05444fd44db88fe4b4c4dc44d984fa430c7ae90ad221a43a44bc88f10f410bae57e8aed15ed059e0e482d7004e0f3c00b951905d64b5c4fb89050a1e205c406878102ce143c40a84d92e3228ca26cc4f90ed10bae00b81c913ee2414ba182eb2cca48820e4c2d7004e0f3c1d281c907d51046bad8f3d0a0654c40a88cf4839315e439b8555302e0b5c01383cf074a0724b34863d0cc6515498880a706b60e3412a8411295e19e494481fd08b6115426c82a129f2020410a95fb0885136631e80a70af2605c9848291260249149c584db09b24eec13e90f90006419c40890c28823005c4fb97b32fa615fc406873126390bae287928d08210726a8c85790e6e1b3c36a871b302e0b5c01383cf074a005c33b965505fa0bac17d89f70da2566c36b81c90c4e4c24482850f102e1e04208930105220854afd8e5f07191b5e4fb800f2d0e228cb5a97b32fa615fc40b878108221b5c15094f90c2e4ada3b4c2010e6326ecbed8e1d13fd1b5e9848291249d1b469bb968904aa032473d97d313ae26ba33bc57905ae009c1e7852e8c4f54ac1508215114515f6b70881689cf102c21f448f8dc64fb220ac45b020110464df89c912a226620e6c1cd03a24d5ca82433baa0a013c919433991464b1218dd1651f690bde02393ae85bb461cb1c417582ea023a13ec9c7139905d6b9f95f480c734243368d1e802f005c03184c505ae009c0ba8e3105ba09f4205854f07ae0a4c368848f267e130409f87930bd2058419c93de85bb131437d933f05250b66821817f1ed50afe1eb819d049e196c1d694b111210a4e9d3846b11be3c2a0e4c92f2d0d062684b84d3239905d60ba8579031254640c7418982ea15e40c4818fa6b61cea0c4c1751dc2005c16b80271c02018c26283d7074a0f9439883470392039c0758189081656f4b3e976b2865062616b802702ea005c39883d7074a0f941a381c901ce3b847008063098a0624b3e97410ff24bba0c4c01700c6131427d82d7004e05d439883d7074a0f941a381c901d603a40738ee11c0215740ce818f26ae17a49f192ef28965f4c3528533057e15fc1478815121e06220c7c17500c61314205801709f60b5c013873107ae0e941f283470392039c73a81d124661a9422193f5121e063a0e4c063098a3b8416b8027002e38042ae83d7246207342928527029a0724081808511d65a7427d82931bfe15fc29e8ae709e62aa2149d6351031092e11c9108839313147968e751dc20324977418f8aba16e42bf88150313219c2be417582ea0b5c0138579002e1cec1d8865d2cd6155436a86cf0b2e1a9c9ac86290ced05d603184c505ae009c0c480eb0c3a039c4ea80171c0215743988acb0afe205c3c0922d134e05d47508ed313bd062603184c513aa15e4286801705ae009c700855d07ae06240c78713159615fc40681cd02063fc416e847308e201c488c944f21f5062616b80272d4e52bc2ab83af00c613144ea85790a1a005c34483d7033a0a040e6867902c2016403e807103121bec15090c526164c7c00186011d0e19ec3508f7b0e75063e16b8027002e3804031855d098a0f5c2bc9231039a146c29381c90e760ec4b3586d50d9e165c15182a11146084c0c741c98e622754565857f102e48b43c089a7123e028c232863d1d4205d654a89e0802f0c6c0e48063098a0b5c01383d7033a092c07480eb1c62126c00b81d120e61044a2585250a3643dc2f4813f20861304104817521c9082674a82d705ee53f417d828f2176434411082ec802f072403184c506360b5c013824b01ce38c424d80e9081643dc104801702c204fc821829321ca0bdc179832f226e42ec86882210ed10a4e16c90bb008e0cea00bc3632e8239d48728f6b002e05fc8214209833a3a5407583d71b2a126c07480e7050210541888ee502c20a4c147802d2266434420285fd0f9a1a0c107820900da493c9fc9104882b0d8cb4b816e84970b5c01383d7039a092c18d81c900c6131416b80271c62127429383d708164bbcaa9923302062df41b194c311d637a2125c24b0636072403184c505ae009c1eb8e31039a1054313837309cd189e14e82a3065e49b4935946721ca4f9c893912f04861a645ef44e78816067474a923f07ae48c428d8525039a4cbc12a8161027e13044119232882b0d8cba090e506773dac12089ce84970c6c1258062831f0d8c0c7431b83920b5c273802685bb15e42868f12839315e40e4873e83eb4c4c6ff8dcd0a1d072616b8027033a15e4c0b81c905ba0cec1eb831b0a9e512c2f4813f082a074429281f50e6d15f64e18e0713a50c6e03184c513aa15e428682d7004e0b7407581c90df641a400184d321f64fd4a2793f920b6431488c91150636220a16ed43f03930b5c01382dd01ce072216ec3a500c6131416b802707ae15e416e81e3122e546439b8e75031215f436b96bf2b220c3447581028afb0b5c01383d700c61314a8c81891cea530cb569563106a15e428689d525e243ecbb291151fe2019c2be8dd30522168c88c81fd08f61a4c8578239177d15f688a83a507b60a0440990c520b649ac9e281fd0d320c349c39116857f0e947c48de71ce9072616b802705ba03ac30e81c900c613141eb85792a324b1cba0816f057e1cdc2a7870b0dae19fc92542bf80c61314a8c8e7505ae009c07580e9074a) (ReplayFast.packedGroup 6 0x57fc6ed814d01961b9cb53802b046609261e982110cc908ce3898ce282cf04f41e5800b0af2059c9ad818f223a57fcab08d1108e6444a0b3c13d0796158c00580e105ae009c3b391110cba15fc77d95611bb6205c0a6866b0dce1e049ac81671e063dea09ec00b002e2d0458482b515f1002e11995850016140448682f113ed002ea8c813d001608cc29e97db2b0a2802005d519002e2dcc09e853d01c20b5c01380170ac215fc40b922d0c8e2c245af8b3307425efc1e285bb0d7e55846ed863d0cd61b9c00583cf0d4e18ac31483388467546412484fb046604f429e80e12c1e099c1758a73154e0e844cb82ef8f121672175c50112a6285a133c5030a02158c0ca853d0e0a583c00b8e7113aa49244b083c302a2265c6d9830508225f5c9b9878b0bf2350c08e86eb245a19cc2368ea10f2a1dcc2e685a08493546416b8027079e04f411982490ac614f42bf8817245a1e04bed8aab1822371c1338ea08493158c29e857f102a219c91388172fb606541e597192d82564c7088249029e2a9c164c5f9245a1e54357922d0e0a0e8c75087951b461eec2e6862f059108ce09e801704661404bad8a4b12a62d7a119d519027a08cc24d853d05ae005c79d857f102e48b45998b731612237452583c5082e3a84ab08ddb0c8618fc2fc88468467005c5258b571e761ba209ec0e104660baca8c960f05de35cc09e88452d3e2432177c53b0a065614b0797db14050baea8c823301c2583c1758ae305de0e2c2808a168717583c571853f2fb63412177c2d7004e0724b5642eba5320bba119c0e12c1e005c5b8421f9c3a3442104ce1d19b1059e3fe8a9e826f1bd496740e181c2059c16b8027014256341b6813709f606a42488f8e83534f44ba982b5248904de16b802701c256340b39113223e04dc21e84330872449c88290f70d3a17d444090bb23a603e47fd8471177e343415a8c20826f0b5c01381670206032c08280e11ed6447c050836d2b1a444c74981e3002e15e410f81a90a1a126c2a7840b092204dc87b9043098208240bf90e48353028c88f8149023606a4893928b0862519c85d9105226608dc11941a9848a1a74bdc81a914b9087e1b1834d21ca090444e95ad043e57fa0d4c53f2b7206a2052c7a30149087e1e18ba280af028447780ff01ca015c01540e18af20e2c10f82d7004e059c050801705d605b4a25836c81430954070844f015e02821b6c8ef02060414072874285d715e431c821f8af20e2c0b381e305d64f444ea80172eb613ec2bc981705ae009c39f87371e7a0e941e782ed0c961dfc79a821f27ae53e42558485088e10fc1b680730a0a3e24147810107fe028c2bd847f2f7a456a10fcf3505ae009c2bc873f002e5d6c27d89d51e7a192c3bf9245079e0e9439b93d1080a519c91a829f05424ddc8be8381019607f4912830d22b61c6c29f821e85d715e4175838baa321cfa175c2eb002e05b42bc850d0df6000c26c853886cf2af423f8a4885d715e4c0b873f0e6e0bb42aa816705ae009ca8c81e3002e0e2ca3393cb29f218b4150842101960bac1b3843d087603e49e4846086cf0414051928b06ce14fc29d8a571b9a00a21b3c5630afe57fc40b836707960f0c3c081ad15550bae79d84f90afe2dac40a880d08fe219c88393cd05d50e2e0b382d7004e5ab41a382ed2a320f3c1d2801709b60db41c58381059a2324a9588ef0842039495b8fde87170b5c013801702ce0bb426d93590aaa078c2e984df06124b141c5800b0dce1694065828f1d2e10145d68b831796247453145a5820657ec15044df89b6174c2b1842109be023404593b7071a16941478101014617f429f853b1b9a0ffc55b45fd8afe205c406878107fe11fc61c97bd15b916961508619080a032c3738bcb1d2e14ecbed8bac89bf10840818105088e110c2d280e50e86114c26f86188ba73cec5ab913b102a203443382eb080a4f5c5b58ed908fe0e3414783fe8b4b085408192b7051e4edc1c644db8cd612ac20297b9179644ec40a922710ce0bacac997c689570a641489601020510169809507121d0bb62d185a52a6d081e2c1867c83935a5417e969e82cf059c24d82d70392081c27d8501144e1234b4a840b2d3e43dc41b82fd2176439411a82ec840f0724103911e84fb4c34ba34207802e059c0e48507144e102c87b82d7004e5634bb6827d04020c447498e9509360a042bc8577080a410c09b84b5095644dc22785d30056100c02c82110f9a4344341820f040e17f43139132880b00fc20287cd0d060c440a9907309b643941999495065e000c7b590d100be391213ec9551d7508060b68eba8393059c0e485790e6e5524a3641c9802e15e40b3818f2a3219dcbda8a2703923b8400b82012fa653420e4c27d0a1e205491381c88cef059c2bc8639aa921cda313d46724d607f40f0922f063516660a989ba82cf059c2bc873f222609f4c0082bb0b31136e26d824104863dac21e912689b709f48894167aa32059c513801702da27542bc850d09b3209483441c993864bb44d6416785ae009c1e783a507d607240b382d7004e15e4c0b819b295e005c98684d9079e0e941ad89d9125e4cba26cc2d7004e0f3c00b84d925ae0a64b61928885d70bac57844d9802e4c34a579665033615e439b981705ae009c1e796ad2512567c4b1965508b62df49de863909b2)) (q (ReplayFast.packedGroup 6 0x58429e85010aba15fc40a88671bf2087c5728abd154e54ecaa980e7150d1cc61aa84d487174854ac28713026a304c62882a9176104d64cf836f1caa02f409a43058dbe143485c421f863a2b9207ec99f071e395408d9215017a0d5426a83c10ef6021407e8895173e0aac10f416182c20c14ac287132b420942182cdf9071605846fc81e7060a197457143059bf22b946fc81d714e60e6407383d701422ac46fc85010aba0d5418283c105121cc489241619bf20584b07958515c5058616b857902c25684259c73b2849094669b8aeb16e105866fc8ae31bf205840f3ca4b15d62ac20b0cae505ae53a454381e714e605841828a9e83cf0aac55841d593ca2ac20b0c3d50aaa197405f8dd503ce5414232838104a214b40b081d509660512398d3e3081602e491987fe8e27039c9684705817a4b4403781048de3038ca1f86eb80e2040a313cb6f0c4e2c4a0e4c1c91a651b5e1e98cf68dab0a3468146d19a8231bca9d8d708413082466f44cf99a20a1465a419998ba34d41428d1281a7035c6b040cf8d3a449a002c00508f2034c06787bd0e9a133c358819883af19840eb864b017e52e2329c5130ca51b061598a7c8a730e5c29e85630a72250474f42c98dde0b22357c54f2a8519e61e995a28cef0e94aaf4673928652fa26bc56709ad196e26294c88ca715b43c746518a86592a326c9d528a5192e6de81fa8c8f02dc4454273875209ca013c2d7004d190e1e9898887f30ef41fc463f86e65c6231cc6d3081618bea7a862d089104be1cd812e8c4f2dbc587412f8a7604bc2be45fd845642922e9d2131ab91736081879f020915f62b1857d0afd169611c82371f5113562b084d48b430ad44e7459f856a2e3229cc53d1b09137e6588e5b1a85136e0f589ce89b30edcac186530ca113561e0828889830f2c3f244ab8efe1e04bd68477a44e219c47f446d953a07ac531441791ae2af2208cc1918ad10167988d128413082467243f5902e484c68743f18f023b7c0d643c38786300c15d8b7887870ae45cd43a1957a484c56e4393801632921c5d60f15c50c161828aa6870b583c518436d8c264fb21a6d5b703550cee84e91e90996473a19cc95f0cea19b44f5431f877a0f045454317953a381c54643059c0e485c1a443038f522b92180cc2f055a35c2178c9e914c90bae451863a839b074419d81cc85930c7c703428781420db213fc3f514ed099e29a828683770fcc0dd4233877e0e4c2b1857f051208cc130c8d3102908ce1c985630afe0c5c15c8d00843f14f429d8c2c840311dc26a41c9843e34ea0d4c53d0a7e29d20c7c1a1130d04f615b89de826f0c0413f406380c63462076c2b9056e2712070c24f03cd005e001906709a643e2005c00b075a0b5c013824f002e15e407095470cc24e3c076838524b248647648137027a1cec749932f04020d3209ec65b049e0f3cb5688d5298a089c17d82e70df6375c29886bd0b2d04de127866124320eb4b3588c729ce0bec181850d19b9038600583ad05ae009c12780170af204dc39b9551027a03849c780ed0dfe0804749932e81c304f42bc82d7004e002c09b87372aa20eb412780bf2f9609d40ac932f29fa038477090e5031e1614a3d418f831e34dc1758ab0831f44742b197db0afe338c4bf8a9e81c3002c16b8027017e5f2c1d6824f04ea0564997813d0af204dc39b9551031e16140d480e11ce106a600b800b05ae009c05f97cb075a093c13a8159265e15e409b87372aa204f40c78b350ac606a429e93312fb60d645d541a9827a15e416b8027001604dc39b9551075a093c05f97cb04ea0564997818f0b0a0384571418faf064b9a09ec57905ae009c00b800b026e1cdcaa883ad049e04f49c786ff1d264cbc323413d85ae009c00b800b2aa20eb412780bf2f9609d40ac932f069904de127954d24a6199c49696ac826755846ed95ff2e163bea070c0a1291e02f432680e52975002e00580e11dc206a409940e1826e04cc00580e10af2005c2818501027a16145698ac914be063c0e4835921c904f62cf8b5e826f04cc0058db9001604cc28085030af22ac468d8d2526b6254c69b413385ae009c09e81950ac604cc2c283bf026e1c1429e839706d64cc4bed95ad26763bec40b834706b2032c0a6922d1b4653b44be816714be523cb53864d2752341a0b3c5cd24e255842fc86af0c5e1bc209bc13d0266161407082d7004e04dc5728ee1291e059c29d8d7482cf161457283af2fb656b406596a70c9a158c1df8efb029a56b40658167059655ec1a382fd051259ac1c98c3c826f04cc09e81371dc208cc29d8c2b056a2272119c2d7004e038409e8133026e523c1df97db24e256b477d86e701960534b53864d0492059e3898d04826f161452f82b514e504ce099800b1a7104ce09e8563026614f42bf8817245a205491397db032a002c070868905ae009c1e594a92ac2376cb6093930dce17e40a6814f019604dc770948f2d4e19341248c0b1262336c1d084170d8216ea09bd22d0f020b5c5588167182d04ce0058d39027a002c07081371dc20fc4bed8132826f002c09b853f156104de09e97db295204da0b3c2c91b8e09847504137827a002c07082d7004e059c0cd83af1dc2523c099853b2f06336c68a870b2cd60bb46cc83d305961b3c17e81371e5504cea478133295e0f2c16b80271df6) (q (ReplayFast.packedGroup 6 0x158c1428a8914fe29f41898e1d14f6583c54242858796070c2b180272b0a0a141fc8c7318be014c70e8c6e87f3158c0e19585050a1b6401388af062620543e68caf244e014c20842858db231ac1898c5283871b6499d8aeb0a76359cac28c508333034c36c81c3191e3e4c63a819915161ffc4a98c7e8387034c36c8c6903322a2c29f85852ba631743c0960f102e484c644419981a6410436c85632b0a317457581cf18fe1f1c3f388af07ee31d2069c563004e034c29e819911ae0a14a5486e903860fe44a98cac87f3066414280d3004e14f4a5488d72ba61e1c43284de850b066446b8abd2082009c0698199050a14f4a5488d707f20fdc65643f9a08202f4ac2802701a60664142853d078e105c2468ffd07f2073c1bf84fb0f8218f4a828e18882f52a446b8d4a850b235c1428a9105df3e4c55b42858a7a235cac282851956327428183f8850b3e4c6a1419981a614f48208027033205841778285082e254c6634417874614f4ae981250f0e15f4432840589f61672142c417050a25d497542efa08206640b080d30a7a009c20284cf153a2b5c9d9839d0a0e0bba267c161004e02f426786c907ee331a364c53d078e194e1f4837e899f56141fb8d28880b009c069853d04a60a161e38653197d0666069853d004e0664a5084cf2ba61dfc3c3922710ca4bac26f419981a614f40cc8ae1050a2b02129cf931ae9034e069825311ae10146ae85852c1e3ff2202c02711ae32c4ae9877f10ce56546ab425381a6009c3648253080a335cae9877f244e4bac6b04405a08205842508d8284a7094cb07858508091b2629f8d5f050a3642129ccd704a635da20bcd47196a094e281812e81a7094c0698416866f2b449c28ac284a72b94069d041004e561406988d704a60cdc1c98d111b7a0aac612433784a6034c46b9041066e1b241fb86d49047021407f46d585663522364c8d7004e2bac0a98a692a610cde46b833707ee56146854337ab0a054c146953084a7034c46b83c70ac6410401386c90daa13f40298253160e32cc189c3911e65014e05e865d1b560edc43f966b028e014cadf94dd066e0c4c43e44fda08205840138d3d195a14ec27e46d5ab0a3ff2364c6d511ae158c159933d0d911b56ac28b05051a14ec2818eda81a74104ac283c70ac6009c0cc81610daa208c1c98cd707220d540698afe872702f41c948239a76128469446d5a08256141e38027080a20dc65f853b0ca7140caff80d7196910161e38d1f0a76140c9998d1283334104ac28027080a20d40cc882320820f1c2b1839106aa2bfc06b8d4f07ef02f41fb41999a6a1b54689819908fe194a41ad041004e20d44118837878e158c1c881cf06aa1f1c57f87e701ae22bc6a34835ab0a347c29d8198880b1014575882385663342202d5851a6a14042024811ac1e2932406c81510ce20ec59b47ff8db237e454547fd8942289a322c0410c891fe636c8c8f1f2631d23f2c53f0a762b323ebc53f14951f3636c8c5b1f2631423dfc39d0b391ef60a995308b630d5429e83910ac60efc71b837f2662053431e913889fb0d541c897b5162216c414487c10a06489c5a98c6b25d634f2254c53b2626122427e84a88f77283c7c98a088f5714ec1c888af0512205c1b487b52e6d0fde977844f2d3e141c20583f711de3c6c1a147a9913250ec76e47a380162ffc49e8cac89bf137c4a98d4a8ba7574c3c088170a7e174c6c7478f82c2330a3bdc46b08c91dce25097548ed30c0c569474d8f023a92360cc471465196e038816a8a230d841f641b5a6ce54540da44dd87a253ea236c6bf05c90e2e1108bd085cb0e640f5835705c90bc651f8a9f1d362ab2163d075045a41da102c11f09b907a632d8d3883b308ac89e411f824a04ac556410b94ea2a6c0f58a6081ab002c65340d182c203d413c81e9017637e42bc80d115ce1cdc0a540d18a9e126c0b080f504f211fc05d8df9004e14042ae82f10ce20e2c1d5840b23820d4cac490ad03b223b402087d708da25c44c1886b10e2144410280cb01aa0344a1f874d029a0b1c08f810a88db11b453b438b82c215e455a873f02950bc66fc8a8683d3058405d8df903d2306c13c41e987220d5440b881f0f6a1d642d88369077a0bc454480bf03d10c7e05d82791bf20c7c2d887c70fce37c436043538cce52da13cc0bb1bf2058456e41e98cce09e40f49252843f039caa9416182c2087c1a9838b2b0a14042ae853d0afe2054913800b194a002cbd88b2487170584280855d06a614f42bf881700162a643df86e919750d4e1a981610016335405e8161043e002c1c5853b19a632ec1c9c65d1b563b2c25b887e8717002ca548b2486a7058410f800b06a6583c5938a9b248e335a1a9c161043e002c1a98b191952491c547435382c2087c0058a99062f1614592421f82c202ec00580e70e2614042ae821f0a7a15fc40a881710ce1e04aa9810127460c5a10fc1610176002c073821f2c1e335caa984f31931087e10f81610725087e0b080bb00161c4c2808a9919aa0d4c45a416182c21c8c29e85010aba13142bf881f0eb2087cac2838b0ed22dcc5758d388ed3131428081610e4614f42ae857f103e1d6410f838b2b0a52a449f8b408ecf3f448a2438b8e2604d41c5893f0b620ef463a421f82c214f4280855d0afe20549138df9043e292c4b38ae4843f) (ReplayFast.packedGroup 6 0x26549f495c115510a360fa80270176004c09c80fd03aa583c12982790a9e1bc40b083c90ac20a3429f95d30afe1dfc27d88670e521b9c6a5848d1bb225a4177c8070e8612ec082428d83aa2af20fac0270176004c0ea8815102e219c3c0953b03e909e6b078561159609e42bf8f352a7621ac3c095d31ce109e640a881710ce1e04a9d95d305de2afa129c5612fa6094c13c93270afe289c27d828d2a7621ac3c0922d2ba61efc4d4428d9342254c50d4279902a205c43387812a76574c4d042538ac2094cae9877f0f02219c40b953b115e284a0eac13901fa583c01383d100260f2438380bb05ae06742ab8273242a56141d49287144e0ed445293a50a52411c43588710fce4c9c28a853d13c2504cb98826d2b3103f60098561004e02ec07e81d507220d5449f95410f8619d43c081f5aba62af20eacd0f2a762c2c43541c38afe14fc88e81b989422aba07ec02701fa04d401380bb00260c0482340fd8026009c05d81c32b42075407e81b910e61d6449f975281fb009cad080130ac202ec2bf80fd2f05075640a881f10ce1d64a9d893f284d070e1e48561038504e60098027017603d40ea828d027207d413c83372ba61dfc4338d9b2a76355a19bc97110e21f9c1d083370af61a1c886433792e221c43f3850f066e2aec56886750a0e446219bc66f08fe44642838ab884f3009c0fa8013017637e4280827925ee14f40688abc83eb03d40098561004e02ec16b814503ea0cdcae981250efe1e0481e8867102e19bc45786d0866f0f242b08971066e21bc4388dd90eaa1f9c06588af1b9a2adc56385810a265c1a0facdf90a0225c497081f482730a3400983c9004e02ec09c88bf10d61e0458b428d804e07541e880f5002602ec16b855704e64854ac283a928824a1c51383b502724e9440593430162140424d83f3124e446402c8f651d9a43c4ba28959046e42d20eac013004e02ec1bf828d12e20754439428d879214fcae9945d0efe0a34462437f81ea004c01380bb0af20dfcad092150e7a44cc3378675051a35647c9813511790dfe00983c9004e02ec09c88bf060321cc3ac893f1419094e4d48f931345073e3dd8ff924fd070e510853b062628320dcd53b1e6904e633a895e8027009c05d81b9073a14f416b81390386073c129830102c236f4378837f2ba61e1c43287170c7a1abc01080130e06360a1bfca770552298a180c9ab04ff37e44a98a2684a7009c12980ba839f070c09c8027017606e429e871107f215e49ff827e838704e401380bb03723e4c29e81c3039e0c041bf83bd28ba2b921bfcab512a634a218fd48b2ba50c0605d8df9063e2ad20e7cd1f179a2b3209cc285004e073c01380bb03723e4c29e8a251a3e48541de837f0602267c72a87c90c7a05841b797f3027235a21fcd5d30f02205c1fc43b587a2155c1d492892882202c5284367825612a20dcc027017606e41b3853f2ba61e0440b83b507f3357c9098d9086cf0d9c57243b5ae0a364a1b3c1b9050b561451941b9804e02ec0dc8d3920121f0c3c095d315c9070ebe981c2837306e401381cf946604d604d81348373009c05d81b9039e574c3c087c3102e402468f9485115d073e3f2802701762b3455a83bd18760c4a0e1c9ab179a28420dcc0270176070cad08d610abe06e20e1c0270176402c0e141b99a7606e46bb41c3942228940dcc3bd033314ec18940d38ce22f0a013c0d3162a034c8208027033206e40e181cf0a7a0a1451d836712a62c7a1b3c1610a024bdc5914285a082009c0e7853d03320d9c0b082850eca1dfc3c3886710ca54ec26f42858386034c52541cf81a6009c59281c3033215840698285076a0e440e783550f8655043c086752ba62902142c1c30332034c14287d706cd0a16b078811050a2d3a1b3c1c303320f240698627117e3af44358ead06cd0ed651f8b37050b3c8cae941c3804e034c5929041017a56140dc81990792034c0e1853d0ca62d020e1c1b9033215840699041038656145a18b37072654ec78788710fce143c28083f71675070e1c883552a82189c33a8393169d06e60cc856101a6410401381b903860a1458e86e914750a167c98a430eca1dfc433953b168d070e29e83c903862c7428195610cea2c6a0e1d5850ac23e4c0e141b983320f242b080d32082009c0dc84f9050a0fe45938b1d0a0622bc97b9561164619d4b0783b510190fe61e485612ba651743bf878110ce205c6cd88af16aa2ce4b078b58850b13e41e485611476290c281831325ee28fc4088a48837306641e480d32082009cac281b9164e2c7458c853b0a064bdcab08b230cea014c27e41b9ab0a0f242b081c30a76140c18981b90dda014c5a141c3968e2ce433a922883730f242b081b916a60c4c59d41b9879215840b085010dda4bdc1898b5483332dcc069c56301a61b640cc83cb037214f499d81c3050a574c255895318c10a160698a872082034c0cc81b90386153c36c85632b0a02f41428c59039e4ba42d8428581a606640dc853d07964cec63d41c38db23e4c63841b98332034c36c8563037214fcae984ab18cd06e60dc80d3150d06e682080d30332070c2b1958503720fdcac286d918fa314c1c9839106aa3814aa041b98db2058457581b908cd070e1e586d90ac6009c0e182850a76359c5cf8c6b18be56140298c51209631ba142c3cb0db2)))) (q (q (ReplayFast.packedGroup 6 0x4c18380510cba1c443448053039214040dd86d30d9a165c05241c9944e1c4c5b141bb86ce35d20d9c0e92d4d06464fb81ce829728947c98a3481fb575c5024053801a0e441aa80130ac60efcaf58aff0f82032cb53805301fa02f407f814b125601cc1a18e6d06de18fa0a5c05301fa0fdc0068aeb1b0503f6029809b0026158c006839106aa0efc57f80cb2d4e57ac3e08aeb07b6289c51995410cd603f40058579096503f61db966b2b3e4d6425a834301fa109c3b740fd876e0c3a029c01301360c1c2b1800d06aa0e44af587c70fce22bc3e08867077e2bfc06588ad15d6155c005814b017a03fc02995790dce064401380fd0b621b5a0c8cc290c963a745e2414b801a158c1aa83912bd61f1c3f388af115a28944fe800d06aa0e44af587c107b6002c0098579284a052c93d873a82970d9432140fd801a158c1aa8391077e2bfc06580bd2bd61f0443395790dce1f143bc8e37029a155c009971906e639b408d80fd09f61dbcad780ff085e118207ec8230321026e00683db0016018e2bc873f2849014e006856306aa0e44af587c70fce22bc6ba400d801a014c486827301fa56144dd40538296014c07e809b00c614f400680130a020c7499388190ef22ccc1d48557288239bc405934302360d1cb2c87928297014c07e809b00c63e4c0068cf529d224341398b5680a703f40318f93001a004cac289bb00a6288207ec0fd00260034031809b073a3e4cac283cf144214f40098a012fb60c6427d814a81fb0034031853d013652a4486839d1f260ea4ac2853d0ac2155c0098a2101fa123440a885b0afe1c5427d86bf2d21018e0069585070a018a0a5c85b0b3904c63d9969f2d2a046c23640fd90ce489c2ab93932d82564c70880cb029a19ac37396a71de20d0c068c149037502ee280938f137628ac4ef8a192d3e5a54ab9811b0d7e21ac3da82e5139d024eb4f972f2d29018e90a800d2b0a28ac4ef82b7139d00360068f9300c628340498d1a80c7004c031800d073a026c29e87110ac215fc2dd88150c7a219c50687130af21cec7678b4080c700341ce809b1f26004c6988d1b141a02f404985bb0c7a190460b83b324b1003669b806300260034183868900160edc32e966b00a21b4c36685970ee60296acf84b5093604c485791170c8a4462031c00d017634dc009800b076e59ac03180a50e262832052c0a5004e06ca05dcd37001a0edcb3586bf0026026c05d80d10cba0edc005814b2fe6009c73692cd1a2a2cec16880fc8297002c50489b51dce03f205dc16106ce2882031c6bf06ce346a006c013017600340a58a0c801b018c006809b141a07246998ce316860544a98866d1a21072600580bd10fe15e439f835f1296024c71284b5235d018e00680bb0136004c03181c9029756840a541c9941627e450483c50a76140ca71956080c7003404d806316562cfc59c8f0f166e19b429d88a680c7072474d815100c5072666d853b041106ce68a877d167502964da89f91d362822006c0bb0136002c009800d0366283c513965b01d603a405292f3068605242f441b38ce6052e0128d26814b15e439f9753014a19cc0128304814b15e439f8a0f14163894a6e95bf140e19f40a5400d8366004c2bc873f141a024c69b80bd01420c440d1828109b23894ac1887f0bde084c35f84b7096a50ec1a180590019024e1fb9754801b471c7e9800d2042024c01d80a5041d06ce5a081b32f0607220d9c09b0af21cfc0058e252b065374adf866306120b4c68d80fd80260f4c2b0800b115e3be440a40bb81360c7405d8ce32b4227e205dc0bb01a2004a05dc0bb0936026c18e8501098a002c00982810af21cfc1288e252b06244c26c83b700a21afc2f78213141a028405e8e6d06864b6c25b80591fa6457400691c70076175c92b40bb802602ec068ca0d0ce634da05dc09b01762ce40a9806380c654c205dc09b0a7652d204dc2851a71014e1d48b96804f0e4c02940138026009c05d809b19163e4c63880fd150e03444f6816112a631ea068c09b002615e407a81b30e6e319c9c891328137026cb07801313da319c068847f190d0346013801301fa026cb0781b318ce1c440ea80d118f62a1c64395c10a7e19b44538c4881a302ec6fc80d114f9075607e8013004e02ec866888d150d06ce07e8013004e02ec5458c69191214fc18f40fd81365614129409b8026009c05d81f501fa24fc3e187812ba62a1c0138253026a07d404d8013219a06ca04dc1f50ac209e404d8013004e02ecad08a2703aa24fc3e387e7115e128463842798136058412941d58026279a0d9c013004e02ec3e68b9f02730e44398409b8026009c05d857901ea06cc09c856104f2568490a873d226638140ea809b078218c45cf8312827306cc009802718fe0a34ad0809b02710a3600989f0836703d40098027017615e42ae850103660c7413c95a1133e1cf41c7913303aa0d541e084d526622e7c05a8c4a84f3485400994de8367004c01380bb191231746348df1103e27c43ac95a1242a0d240d980b50271094e00989ec83eb004c64641d598ae19b4627413980261fe207ecc590027004c2b0802701760b5c09c80fd2c1e075412981611b7a1bc413c854f03ea0a34a9d886b0f0248b4ae983010afe13ec19b84dd091a37640ae82ee866f29bc56a83990b390c0628a853d0352) (q (ReplayFast.packedGroup 6 0x9c068853f07361404ae981250f061edc69c835528ba0da417186bf1e7a5a546c14027804e14fc02980fc804f03f402b8051004e003400980a529d22b4c01281c8814b28f401280a5154503f602b8051004e004c07e853f2ba61e0440b857f0ab612743c240fd801a004c527802515ae0296181874680af014402b80fd014a03f4006814b22fe5f6a07ec563032a004c140853f073604bc2be857f025a048440a8817000a1d32052c057014a583c0068add111e2af2052c1bd001a015c2b1805106be252c0f380fd21ae02943e08815127e070c17840a5801a489c23b89971541015e0288027001a015c0528aab24ea2b9a02bc057014b14fc1cd81250af9015e00980e10ac600345558a770696265c0a88399244e38dc40a8ab50a1e583c0c88ae080a306cc2b080a500a1001643392270e0e0f2c9c996c12b2638440ee800480a3009c0288056821702fc9404057839e004a028c0270366014409c8013001a2b4c02b8abd111e2b740eb864b029e14f42dc81a9021642b423b8130829f06cc006856100a204e402b8abd09360f2c0ca8707062255846ed95ff1df617e423c814f28f21ac4245884c80af00340288027036604e42b08ad307960514565857f102a219c02b864b02932af4aac8adc827300348bf94a880a3009c00980e100a2583c0068a7302672b7415b8a5e80a301440138013001a04cc4888ad28267014409981b3001a004c031813907220d540a484a1148905261e083650b7904e600681b880a3009c0d981610ac20034028839106aa058caa041338026009c0068579028a06ec09981c9004a32dc2869036826704e400980272c1e0eac0dd800d028a155407081b32b12066402b853b1ffe29b415b8a5680af05241e58013026608443a18056833329bc56882b714b104e60dd81b30ac2009c00680130272244455783c1033104e60d981d50366003427c8139147d07562b0800d07962b245589125062506660068ac303322aba0ddc027002606cc0dd81cf843e07260068a4a8377003489294a8836703441cd853f004e004cae981250f0215f440b857f0abe0bd44888b50832311fc560409b801a2b8a013c09b004e03ac13f853f146a014e2b0805282cf0f142b088670e56058e56e866d1579052e0068aa681fb15e4ab2409b8136158405280eb801a269a04dc0d101fa0344075809b142103ae06880eb01fb2234b0780a881d728446fc8a272b8216144de40d1801a2b92013c00d004e2b2c06885610afe205c3c095d3001a2b24013800d01a21d4457140d1804e145a052c53f00a744c42bf4027801a5f4c01385610afe003440b878121e901460068ab0804f00343f280270722014464d80530137574c3c087c306922812029c00d15560eec61d828880a300343f28051144e57044d595d30f02205cbd9857e804f2844b0780270f02205c054850e80a300343f2855d0afe205c3c08027a1c60036005800d00a2014c013850107ee330a013c05100261c4c006800b01a22c9402880bd2b0a002c006809b242a4db401380a51d6a03ac07e8c91193214f42dd83fd0c7a09948a240fd81d6065402895850016003404d921526da029401383c10ac21c1c00983d301fa16ec1b5933104be20541a382c281fb014c02881610136003400583f7198903ae02895850016003404d921526da009c0528eb502c2004c2b08053180e2ffc5fb836b1ed22052068d215014a003400580eb01a22c02075c0a5004e026c006800b01fa03ac29e82b9199d03f690a802701360294006800b180614e46034053801a002ca0c80a500a25614006800b013603f490a936d029605840b183c11c06135440b834f245a014c2dd95771246059a029c0a50016003404d80fd00a2561490a936d00261c4c0b184d5069e15845938cbd00a632620b1c00b001a029460482b51741052e005800d242a0f0c05240fd8a7614f465e40eb814a003400580130466034615c8b22814b0144ac2800d0016034405280d100a25614006800b0136329c65480bd242a4db41f485ba81a30144ac2800d0016026c653853d195202f40098c9f0a0623845fc936d0b7618f43898b19193a0ff43b340a58a020fdc650409bab420142029c3cb002614ec28188af04c20a22028c00d001627d2013c00d00163352006c013001a0d5402880530e2606cc04d8561078224fc3e087c30f8e219c91687e72af21b9c013853d266255dc99384fb0d7e289cb79848d02c60d0c9f240278026014c38980271461026e00980530e2628ca029c05100a600341c883551e7602941e0893f0f8648b404d853d080a4cc204dc09b00a203440b0802700a60fdc5b040d180a626ea052c05316e501460138013001a0144389814b0ac20f041ed819080a3009c029800d07220d5455980512eb61352028cb751f262d6a013c09b01a20e4c3fe809b00260034013856106aa0e44aa0866b01a2002c1838051076e59ac32e87110d12140405240d1801a009c49f87c70fce004c06887130ac222bc51040d1804e1584006893f0f8e1f9c457805316ad009e04d81bb0942026c0dd800b004e0edcb3586bf00a6003479e81c901a2289480588ae81a3002c04d81bb004e0edcb3586bf002600341c883550aae205c40f87b50eb20f7c07e83692cb65cdc075811b01a107261aa8b5b0f0a04ac3d541bb876e026cb3586bf0016) (ReplayFast.packedGroup 6 0x1dfc1a788672d9a3132240c3cb2fa907062b783cb2c7a070223fc5710e6a43ca23cc0c103d6029222fc3751e49109ea0985270dc90e1e0b1853686eb168cb464207a576081a145c15302aa2cc213bc19f04ed05060cf814104ef03943a18008829f38ac6d281731c8d05061ba83cf07ca029c31e8387033e0dd406583cf08f25f2c13b80c50fa65b5c4bb8dd700ee01e403d814111aa07dcb6b80a3014e18f4213845f029e1ab439a890f0515053e053863d0a460dd4392819b033a3b64487814e88bf14ac2989309086e165c27886fb2635109e053863d0a6a148c22f4141af960314053863d070e0dd413b819f033614c414096fd2dbe07fc0a084271d12170c3f980a71c5e38fc6ce8699305911e6053863d25790a2e0ce828d05160a22213d5e7084e003c4bb44778e6a54b2236c00912ee119e1c38375014e18f413b894e884f579c7258dbf1b8208b46d644178ed61046ac2805682ff43747b1817f207510161d3951a861f0c3c06b836687eb09743a040b7850a0b0c15c825280730eb41c68f89007202dc1fa43fd9dd63d1434a869d24110fe60ea82b101350fde8a0822b1ee90fd61b8961e87e302fc330846287d3445426590fc878b068cb8943c38ad2054c6fe400b80162b121ddc00b1aa1077e00581de876b002c44b43a1801655a212ec00b04b90e7600588fc8737002cc03439980162da21c9c00b19fd0e3e0059414870b002cab8437f80162fc21b5c00b09050da6005848686cf002c622435f80162a921a6c00b19250d2e0058d168693002c6364337801635b218fc00b159d0c660058d20862f002c6bc43138016291a187c00b165d0c160058b208607002c59e43018016300217ac00b19710bc60058ca285df002c66542e58016307a171c00b18290b6600588f685a7002c5cc42c580162e2a161c00b16fd0a360058af48513002c5d3428580162ed213fc00b17b509e60058ada84e7002c54b426180162f7212fc00b14b5094e0058bd684a3002c2404233801634fa107c00b19d508260058a8283eb002c63b41e78016318a0eec00b18a907560058d86839f002c6a941c980162d9a0e1c00b190906f60058c36834b0f2c2b7880110d61e2c70881c10dce06920ddc36510421fcc81741b980fe01c422141b3847208dc6e141ab85b243920d4c3c11d01066628489368323165c0b3c8a3054505962b988691d721e620b1c70d0e1e0c220b0c2b1055e282a0a7ca5d15ee2f84b7a8be28297177c316414986de526209cc00b0d9504c60058ad8825f01eca27412d8d8a234400141218a9222ea085c40b28261c6c25c40fd80165c32075c69f220503862b5894881ab002c67e40d180162f62060c00b186902ee0058b64815358ac38a40a58016332204dc00b1905024e00596d080c7002c6b54057801628a2029c00b1a5901460058d2e804f002c6c5401380163632006c24f075a45243fa400b8016004c013805300a2058400680251985003600680570126254c00680630ac2015c37480271975024e029805102c2009c6614063801a015c029805102c2009c5948cc70ac61ba44a98cbe80af004c029805100ae024cb078161001a14fc0138b2719ae33146038563073e32cc3dc84ab197a451c0d5405780a601440098057004e00943c74057801a009c18b800d004e014c04d856100c61ba4028816100ae254c64f4063804e003418b801300a2014c013800d0136158429f80d516323274070865d09562fe44f997bc80af2c7c2c28ca080a3014c0138013015201440128057198253a410f8c9480af004c02980a900c6015c01280a5004e02ec3d14057a6721274294819d00ad02ee0068051014a0e8c01380530026018c28085bb0c7a19040858c04814b009c666802719a6004c02980a901ce003429f802701c230141cf80a524260fc440b40a98152009c59240a9804e3334028800d0a7e3874052c0271961026e65485851651024e05f885880af385ca664053804e27d2006c027001a2a62028ccd5004f009c27d805700a21e34028805701261584ae9801300a6009cb8a89d50a7e350c255802516ad024e79e802680a3015c29f805300a2174cae980931b2615840098d5d004a12ac5b8409382c2360202bc05300a2009c04d839d0a7a13ec00680131ce22b94280856115a62af42ce885b10c61f9c2c08477004a292a029c051004e03ac2808bfc80a30144029960f00260eac1e7802709f6015c29f80931bf2574c3c08817014a3ba4a3440a58da60284385969f2d2a18e436688ef033e04340878f2b246a108427340938a7e004c79e89d50ac20094bad8f350956574a02bc05100a6583c00980e1004e00347388ae50a0229cc569802515ba292c55e95732d3e5a54435811b0d7e1ed41728a5e80a7014400983cf004e014c6f280570a02289c4fb95d30f061edc50080c12d29015e0068e7115ca14049c78ad314e60e6455382c50696059c3d9809280a7014400986c700a20eac385802709f6015c0298555144e27dc369848d014a02ec4fb40a5833a05942ba85372702113437a916880af009c0688f3d07361404704853f144e5a7c08d80a90699014607e80570a7e029402840fd80ae009cba9853f2ba61dcc3c083f51a6102961e0945c80af0144013805300ae003455883c1127e2b4c3e084a110ce052202bc00d1ce1014e280802680a3))) (q (ReplayFast.packedGroup 6 0x40aa102c6c3024a081481544cf97961b0c5ce44b7826612dc25cd519014a5c5403144b782660fee39a81a32a3205141ed83fb097232ec09284b68973068c0a28127096f40d4209c69b14290fee66684cf1add04ce16d81330e6a5464ac283abaa46297c5728a9914962b741e58abd2ab221ac9168e5b15924dc456981530966032c0808103017e4d9c74e8a7282671ebcaa88a73075604ca0fcc1f926ce011c08243ab85b6164c388951921e61494149850b0dbe2222180c01524dd0b7e0e2951905be03941da42dbab0a04c20e2c3d329e60b6c1f6933706e20dcc19f83fb2a56053406581c502621cd456e8ae5149612cc55e41c5a66e0eac1f681c50602009c39a953c860307141f6830100261cd46c84301838a0c0416d933706e60f4c1b8833f029a0fec1f684130ad612e439a84b716d512e61f682db266e0dcc1fd83d306e20cfc0a68301038a104c2b580bb096f0f2c9334413839e1cd46ab41c585b64cdc1b9952b01960f4c1b8833f029a0fec1d59421082612dc25c84b3038a1e2c91687cb184512e616d9421266e0eac1e98371067e0dcc1fd952b0602053406584132dba30fa25bcb09056e2be2209cd5d1b2612cc5b8430185b64cdc1b9952b01960f4c1b8833f029a0fec1d583ed2a320c0439a8ccd08262c9c66b84b31965104ea8c82db266e0dcc1fd8b252a320fb41808735199a0b6c99b83732a56032c1e98371067e0534a10841317f63024259cf0d2ae5104ea8c83ed06021cd466682db266e0dcca9580cb07a60dc43e5885b244e219ca898cd48603546405242db87da0f4ca799519266e0dc41d583a7067a0cfc109829901f6028416d8e5d01a2104c2598301056e3332259c357214e40bc0f5812514e5104e07d86a30206040402190710793134406e42db81f61cd40818101008641c472e80dd24da4aec93594670dba0f245c08b9d17ca2f7c52f864105b50f2616984bd0d3633340f58c3885a70b4c11a824322bd0b4e8d8823922a109fe268946f2161097e1e9955c84a709fc161825f05a65b7412942db824a0b6a1dac3d3278d0d9ea24834da8560da2102cc2b03d632ea08fc205023e2a3a1a5cccd024a136218ec18321a90bd636f81450b36401482642f185e242448c781791f450bc6178907d02f63e5a178c17d030a3d320e1c1c303ba0f2402841c387820ef40e142e5824e0bd2144c25d00ad08263318860837b06f412e868904120eec259420984120304144868907ae039c25d819d11221274127926b24da44fc79386111d920b9491f82f10d120ed497182bb05a50bc615d825e85cb02fca2c4289841206f41eb80e705c6093c14480bf29765a1a144c1bd04120b8c488831911220f5c127913f0c2212ec344819d24d649b495d8163247e0bc4391834b017e104a104c2b900a606f612e8027037a082415b82ad058906f60de83d104ba1a2417241bd837a105c3448025096e0a2413c8273063e0c741af42898d1212dc07380250412073c3e5828910b60bbcac0834c8513096c3e5885b10ce0a24b72810303f63a741304289856e0a22172c0e709724ce2104c689018209749ff41bd8d121c4439b84172e2206f453982ad041106f6b88868901ea0eec1b382e5037a0dfca9d886b245a3a8434d91fc86cf073c3e5885b10ce0ab41b396e5038515a633795952a6254fc49c886a800b15bc002456396823ff462c456186b234c22afd07f1f3205ec8cc455d8c6e11922aad0ad1f5e5cf47c244b381ea12ca069c66f01a514fe5c68bbf0cea2f8a29ed1191eca05ec837453ba0de44640be90de8a3b1474a55452f86ca14ba29ccaef170e2ebc46b8bba8a2314445dc452fa6ca2f1a291c665128d147e18682cb06c5146e41f91968a2f132426590a0837705140dd4515a0da3d8c0b9903a8a2741bc0b9903c86a30d641a88ce08a230d641a78baa8a1f061483445039b12140c0b9818120d1140e7af81771e9114066ef97cf088d13f6633866d191913ce5f38bd109e62eaa27cc807285113c628f944289cf147ca1644df8a924f64aba44d9999a04ac56344d78e6622c226ac54b0e41133eb8a81d52a7a34c205bc0b705760adc17144bb84ba009a25cc7370a5e246c1f544b787ae097425ac73718c912ce39e913289570ac415682c2895319bc46c41e9a99207a4694449d893a146c72844a18d3647ea243cc650a2102ae0cc8e3501be038cbfc841707a202ac0ce848b1b6a121c25080bf074e0f94082870911de10e40ad810d08c60d8445b830d0d7e12a425582b117a112aeaf8886b05621fec3288a5e89530ac45e544a1855a0ac45c0448785622f9a055c48b0a92548c64680ab007a31ea055c487091213fc26b80ab2756548c6458c490e46533a246c439020902aea9180ab18e2122e2b986e4890f548c6384483872a5502055c0ab090e548c245848d2b825f04241834f12da2a1a241d7c11886120c53c40ab890e122c24695c12a46555c05595a109420ae45f544a18942387c15c8be889430ae45fa448daa4631fc2468a812aae0ae45f7448daa46594c3bf88672d9a3182245c48b2a46319a245c487091a122c434448daa460dbc1dc83d5091a31344cf834f12da2a2a246c66d0a42120c4cf8a788917037ca918c8d090e1a2433696cd0a4221ac3c096532a464dec6248a870e7257444734487aa463162241d65312da) (q (ReplayFast.packedGroup 6 0xf941b98476857f548c12e82be871f1cec1c7809323710afe0138053002603440de81d5093a0afc15a80c0893b034402980a525c60ad4098849d018106b62a283a30f0248b492181ad1d4214b496544b788e24402259c699224d128633086ac85cb054c0a88ba484e7084c136882a8017002c172827289373f6c83e90831cc241fa248c69d24191056197807d0faa124420a939d2d55124620a832f00fa498c96f849100ba14a429585710aea5884a0292b5256649a41b0836304ba168c1e783a5298a0e34a83976108165d72248c32f00fa04540b4841524c64a3c9ce848509c602849174415a7ea4e74223939d065e01f4b01926302da5b6cb42883d2a4610fc0de81d5082a1a9a1dec8d7039d0c5e33a81ce8153035400980a9062d08061d28eec819b15140668568828f0804669839d077a1cd42488f1d093654a4a87854d0f5e051cb95804b2afe32c462080f726963a2c06b8fe289372a641ce8201077a1cd42508cba89230ef4100895707390ef64fa839d209e1244a918c41077a2a64aab849a8923413c6698cbb0a820e7478e84b7153227d466a84912aae30141558c408923555c6028cd3072e3ad464b83d32aae02f44cf8e2106e618f4b8c885b2e6908064fa84912b0a12441008f1d199a32ec6698a990746051409390352ca21dfc3c3886710ca3a8c66a4201999a105c54c8cd3074632ecb28877f10ce33541008e8b2b82325cb728cb0840308049bd839c89430514b9d420199aa33341ce873904023c7405589f48403334c6668cbb09fe054c65881950ace1224ab984b310d621b49bf875304010ef61de84a0896f27d482783bf1976594c4b6877f068e252c1de84a12d7233521dec3bd03ae12421ded04f18820ef465d936512d91286620904f09370aac6024491a09e333415d82de807333346c786c31add005600a8038890315bc71b447982ee38da23bc3cf29850fee144802681c715d407195c8875735544564371aa76026a193d42100460d8405f9250864b102c09043019b2254e468042efa25a1a3c25042df899e2f9213bc04f0209094e83281732065091e0a981551659068e011811d879e121a011c1a3079e565ca9180230dce09dc08e8b711b02364c70888710f22259a08ec02304ee04740e2c5a7301d047613b811d0d120f3c01181a3048e0f941988ec3049e565c12b866927960712123c68900460f3c0d1959706e60e9c76182130dee169c748862d038b49741fe411d838a0b7ca8c8023079e068cacb8277048e561408e83fb028a5544129411d83460b7c2a28277038a548c08e8d7b1b2212045b542dfab0a07140d183cf2b2e548c01186e715c6292c5728e1110d648b472d8ac905be047456e42df834656141e7959715c6546434483aa84ef06640d1425383f24da2123c71f27b9081614e927305410716a8c81c52b0a2a620e2c1a32a4654640e28b2483d7058c795411d823a068a0e2c0230dce54640d183cf2b2e071419881eb19aa3844435922d1d2e032c14e837308ee33343e58cd283d754640f5824f180907ae0d183cf2a3207ac3ba8c0483d7008c0e28331079e0a7413b80cb053e183419386e72a323a5c604867d074e540a0e2c1a3079e565ca9180230dce5464a10924d199a07146028cd5199a1b9c708924119a507165938b0116521f2c42d88670e4e2c6a0d1d519014a087c05d80132b0a04c401186e71c2221ac3c087650975057e26890a6826702941ab80d08247246411589148047048c12e8023004d048e1e795970266048c0af8d8f0a322b8a0afd519038a0d1ca9183cf2b2e04cc0918be503462dc46c78cd31b261dd439a81250ade0f2c0fc8c3d0b2607ac27d902b250605140a993711b01048e09983cf2b2e548c0e28123079e2dc46c9815f074e57cc00a8e7682bf2f9415b8c3c819f033c8894133826608140af863d11b606be372852725dd057e21382048247039437582de823b1cd4285859281f7152c12e402387a603ec0af802307d60dc40e28133040a048c10f849b2a320a040d783450532242408e41afaa320cbc32580d10327434411090ba82bf039413b8133040a087c24d951907a60a041c08389051e0d140af863d0239057e2a7854507461abc086849102be15dc29b867f0d7e1e549f1886301461d5c0d64023838a0f8c07d82770266081409183d303260cbc192829f071a1a840114193838a0f8c07d827707a604cc102812303260a7c109882b02c618ac32c86a6832704cc102812301f603941e982990d420d1416886ae81f70714099820502460f4c0c982df01f60c04b8740fb838a04cc102812303260ed419182df0a8a0e8c07d810101461d0c248829302324f4c08d86bf294a06ba07dd519038a03ec09982050246064c1da832305be0f8c1da854507460f4c080810301461d0c0cf849108164c7c08c811b035e1e1c4328ea10f2a167431e86bf087a4f4c2f68efd0d4d064ea8c83d3065e0a746e882a106e603eca9686a326020342091d5190e221cdc25b81a308f2094a08ec5450746064c38b8843142a216c0928123023a0c1400282ee8477091c110823a88f3547423c90ba896f1c44b8b4205826612e4a8c87110dbe04cc0d18145040a12dc092903e896f1c4436f903f024e32ea102c4b72aa204cc0d181c52a3205141d18347099e164c0fc84fb040a32ec0938777046e) (ReplayFast.packedGroup 6 0x30c405950d036e02c43cd89c0818704d431c85730aae105c1b7837306ee074c1db83af2c5e074409d80c307e62594078815d10ea114c1ae8165088603a410196f11de64014870413b875e50d41b7857303a2043409d83b703a60dcc09a8639242a155c34581990c7d04d605e899f026a3954082836f0f9201143cc415782ae16fc10b437f804a0dfc31b44ad8e9246d209dd2cd095a04ea31fc46308c2113475493a5091e110a31cc63900e225bcb13885e8c7315cca1481d100de0dbcb164637882e014a0b0c161057628aa319c22b00be53bc4bc46318d4e0ff40ea4623806608dc04440b7816e075230fc1d50182190401345fb8d1e44321a1c3432b0a34922f4c0f920290d0ead08d81068635946c1947d0bd10d0ead08ee11cd236042fd8b5f1d1a1f041a18e148bf715347288c33004a0aac63d45f98d5604bc22145f788e611bc7f645ed8ada3a843c492ec8a3f147c1b245e983c6330a2dbc54d0ebd0c76819831d21f510a621493f5067901762b893d700ba378a2a0c6fb000652241d0c5b717a10b8e1e0839507410a1607c854083bb0dfc0ee82e305520a1211ec23d2bd9178e227872c80171b7c005814520b1174e7848102824736bc09144918d3612422e5c3cf049e0e9c2ca96c302825d0c92c8275044e55521a1c0a11caa1c141a145c786de4f0a2e1c46f08e2404a2dec69b073516ee2fd861e86770f4c127964e843f051410f41898676062426684c9211d134e2dd85bd099a134c80c45bd93963f722ddd01b203e132c7f041a9946e2bf40d48afa84ab027c04b92948193095412780c88b731aec37b45b78d2e2eaa2d8d159083d167623794808b0b4c541b54581a1be3d940bc906e8a371d2c28d918f09a646b228dc4cb0a3515fe3c592271cc61f04a78456b85960eb4be5824f0c8e52e41e982ff04e9124e7ab90d902f64182246d0050b361b7c81f4457a57e5194232430f9c5a51345be9294841f0c3c1074451891a52da1a4c49304110b0e6ef82191e3e110a138c2c305720a12119c3a31c1d082e1a4953b0465072e242843f239a47842fa8f05088e072c8b9861100e61a648f185e3041609c445990ac84e3172c31188292582530422d8fce841708e474290ac83974784116843f239a60248f5806d23c217d4140820b0f4a1f8420f84c50d06209c7828f070d121a648f18633277647a426990970c46172c2e390ad23ce1c6cb4d840b08a2115c35b884f04e2072c1e9816c894b1ae425244e589ca46ea28bc999055e26720b0c9c502c2279a1f4c3e920d512768b6822122ad117628b856a863f127422e41658dc60c7a09dc13b02c90e6e01a839a8aa7154c3d4414b8c16052a12ed55b04b9039e0738288815702ac0de44d589aa0a222bed50904b90836106825c8af703ecbd342d587a60b522bcc1631e8115de0b18f2e88f335ec69282b918650e862b78545152611e4720431395a248ec6be41c9860a072496e831286ff0e841bf82af0585157e64084bb028506160c2855e8aeb0aec15c82b316ed029609880bb002615bc06a94170149145e28b909f09a647fa096c12d1bd90e3612783a7079e0e322b5d09323a213348ed4339867228aa2b4c23f20d5159e353854f87fa28aa2a5c4930de61ad4ad7844f20e1020630b80810ae24a922a0c79f02e1144e85682371f310ce619c895f0ce227c2288c2af057631ba27ec6fb09d70c0400144e980e2580c800816a89c701dc77f44a98a263d9222ed1b30d2a466a1afc45d06bd02b605692ac86a7559c12e8eb108720d4a1a8d2af095213f20c2c351030a48e226cc6170c16110a267c62702a6381225dc021003603da25cc25d0e66164a08fc34b023e0aec3f9449d8d3a1a4c8cf4487967e054c69144778ac22f7a22ec69d23dd109e88583e58d3a44821c7d0db070f43547f48e6121ad0d7ea80910886a33e9c0be8f4e81f703ec2a58056863f4fd49f6829c843b10ec10e42c98e6a068a15fc6a3289e111a13cc6c1144d087e36f87f305be4132074c02501d215cc02b40e9843e03a422a845d0cc200941eb923103a2239413c879f2939087e074845508ba06742ba821f0c52108418f421f8cb20afc23540e98592087c074880903990b260128056843f03a421180252c4e087c1648057084215d40ce85490a1225a441984491b42103422984e9070d0b2607484310aea0094aba8056843f03a42ba83d72ebd0736a279645254903a6164802507ae0d441af81cd0406087c2b9854910d2109c9af86fb03a203a42f487d30f3e0e3c0648e0105e90e3e1eb81d1022a06742fb81b70dbe0ddc24b88e508b2113422186290c560c220e6c02507ae105ca1081cc86bf0b2401283d706c60d8420b8e01039b09e40e64351859200941eb80c3018a39d40e642c9804a0b24790840f0882142402b431f85924adc79042c980863c8215fc1632e6509e67968e750191087e1fd8711071d080e1a8851081cf0ec42db40a980fe513a012d523037a075407383d7267248c401282bf295a087c04986fb07ca02a42868e75082a121c409867b09d61a8c49481fd0c9a47a46ee9181203e4b248ea40a981ce040c1f283472a4606f415f821f07f6009407381d5082e0f5c91885270a4a4ce40a688eb090e504c20586a11d120a8435f820304f20e8c2a280a884f309e41af82c9063d0f9615f821f07ae))))) (q (q (q (ReplayFast.packedGroup 6 0xe966f08004873b38a40024399aa4200121c9d35d00090e16a14800486ff49340024371a84600121aed3710009074e0e9800486934d040024319a52a0012182c57100090c0e2c3800485c3142c00242db8a12001216cc54700090b163978004851b15cc00242898e6a0012130c7330009097e2c9800484331644002420f8b1a00120fac58b0009079e2c4800483cb153400241e18a9200120efd5750009077631e80a703c20b74023955505960bfa0eac433025f04bc08141cfa0ce1a7483541c9a6ca0d9418f41c3892247e48f941b7800a18442a48f270aba0c220cdc00520e207d20cbc2a1017e4aaca5d83d30fa9064e73587cf0c4505a67db86951f5904ce16f91a0826300142a4860511d2160c34040fd81aa0a82071c0050a92181410340d58bb253e2068c005020a10f421d84de818313bc00240bba12a42747308fe0816f364c3778d04814b0014a94835b0b35026e002804b0f3e04342749371007a15349784093802a289a032d0d920c2132c86a405780ea513a028c1890d3a28aa013ca2702da1bec28d40158d8226cc84240138082528a005cef3000b002c0498027000a0a24b8b400b81c60fec013800b00ae004c181805100ca066c1d98393049e0f4caf9898d1c46084c32a401387260c6407183fb002a009c005828900ae004c05285530391004e1fd83970026038c00a8027246e03f44504015802a024e00283f901a1005602b80a10136009c02b824f01c60f4c12f86ff0029009e049805705b2008c0608131016e002c14480270176073c2f680d481830a2400282d91186024a05bc0050512187a04dc3cf0512001425a40938126026a056d3f50885024e0608005055a0752032c1310a8a0e8c032800503aa083c89384b30d2621da032c00505121cdc032860b000a33a40a58093115601943058093000a052c96a8ce9015a075425580b70cee0e94a968218816f015c1b08023013502b600281d52fbe04cc8db869b2349024e0028057012602b407e83f521c902b604980650c16001431688a9016d024e1c98365000a0194305814b19d2486c05b406580ae019405689350326546421a85df000a002c14484b5079e06dc37c843b26121cdc045843d07de535425f8093246a05a425d83bb03ca409c8ef91fd08e2079a049c00505121cdc049864d240d064e00280ad0bbe038c0cb930903b902b60cb9215038602b40c941ddae36077a0c9c00505121cf40c98260815b019402b8005032e070c04683a7011602b4011809b001612ec37086052535070e0cb800501c60e9c0ee952d077619220cbc19703ba070a138c635053d09861fd8131000a0754005827104c20b14b8e828c85b3001405b42c5800a0754005828d05b20b140668260841f00141fa805683bb0014144873680cb019406841c3800a0754897869b222506de00282892c75065e00282892d1d019600282890e6e01920cac105017e4a2a0aec07310a9042642b97012c210296005815c80a70e5c24040379eee08ac8a140058026002c05d805307f6001401b800b014900de029841101c5001602980e300ae0b6c0ca805307f60e8c2a281970182070c435878b036e564c9c996c10502248433580cb03ba18f450a88431d42042401b885b10c600143ab8e0a83bb015c2ac8630838715143c0922d0ee106de3c593932bc6002c107419780a60fec07183a500ae002c1709547017e200a029c00b00a602ec02b802301360ef4009405380a6065c00941658d5a040c0b28104832f002c05d83db070a15bc1ed83fb072e0a2439d83c100ae0f7caa087c10cd6489c35493930c7a032c0cb92d1026105761828e6516ad04fe14d810082731ab448797712601038e144800b00a602ec01380d5072e0eaa06fcf7d04423e42061c21906fd018e082845b06b9002e06180630016141c09c40c380ae002c09c80e3018613745ca8dd88187015c1fd80c302620e8c01281c3070a06dc029406383ba04fc02b8399001604e46ec80df0de213740ae802b04ee23bc08288c1094a018a0eec13f0016015c1cc81dd027213740ae83d118ca37641a480250de2085c14482fb2eba03449808d970cbd04fe02b83990016077409c8dd901be1bc426e815d005609dc20b813107f6009409f84bf0d7e1e5442d8867039e0dc40094277809209da1ccc34900160d8a1bfd2a11e3e111a1a4c1dd2c7e0a241a441dd80ae00940ee837f0727026c06882af00a50dfe00583d106c249820eec057004a077402b81f900160094378821702660d8485e80d086bb1aac3ce844286930e14ab6433782a6418218cc39900160e4a18bc085092605e428742a98b0a1072106c0bd0f921cb20fac4951bc503b64ef80ed145506f69c3834881d31a442f880e186d24de431040b58df603a2005c0572b8206f4009800b016a0e14098802501c2026c0298395062e227a070c131063207d40e7839501c106f60de81d52a32009404d80d11b7a0aa4060400b801607540de805680170cdc058820d0e2257040054337841a5464ae087110e7619344ae420d80ae0834013420b8e5e082c12e418b87aa062caa985b301be056c533420b8cba13c4a2684370d5906de1ef87c110ce25b4105833680170e74286864d0015059622d85f882770414078c45b089103a613c8002816302c4061c0c3242a0dfa061c057016304d490a8557082e) (q (ReplayFast.packedGroup 6 0xb8405e92f106ee070c18185d3050e067c258c11508b1070e356831b03850dde1bb84b08c9304144aa80bf03f912c6258830c82cb0a2428381648c8f10cc21c843d0d124d9486990db1f7a4fbc86a464388de11ec8064641af2a1dda31fc82519f518de16d93f48c634ef40a242eb88d60baa1dfc3bf2879188e27883188bf70a2435545e9820a040c22d807b039917060f282890a1515be0aa85c102a628f459a854392da2d5a244c489024e264c2a18b8485170a2c67c815116b9056e1ea815b03a114561e8816c85070a0c04fc27501e602fc04f44ad825a38121e2c2e10606079c16d96c9029e586213ac09f074e0c9c1e78141049e5b0c13a94632df909d612783cf2d5a518c780409f874e027c193824f2e8609d49288e4a813f03cc3968105013e10ec090433982da26cc13c8339214507ce735928503e503be03c80ee8723273c0fcc3591419070e0e18bde831b1a143d8417f9766054c577414789f60b8416d817f037610f421c81f9028e0e741b293650d321a6c8cd41478dbe051c34c869b23e1051e1fe866b010a0b7c0a38357072202ac78e818d0c821b0ca5b8c2a831b364c6c08d732b26054c095818d10d90e4616f82bb209d07e60dd8439087a10cc16d82e103f21ab435382c5051219ac36f836526ca0e440a3918d234246d48ca83671cc217a47e64391a6ca0f141c88d731a3635d49718aeb159202c45ab43c5868636045698d8325c634921c8c7231a6e364c1c8889e83f333340fc835717bd07e617084fb05b606ec1a5839d00721b7c21c808b03f20d841cdc023079a078423194b70a1e160c9198743077a115c29a853305a24fca0fcd18d2342155c8aa94b703f10d2e1b29365069635bc05883c515b90d2e6b78d31199a04ac5b5929306860f1456841ef846e00ca0ddc2e1020a18dc0f781bb02fe0b842568e5517be0d2c120823707360e741a9836503f241121cdc6df073600e4b6f90b6895b05fc34d81bb02fe17eca338699221107be0dd817f05c207bc2568e5506963d0a256c69b1eb90e6e1a586df0ade00e42de905083df0414170863683770b8434481bb02060e6c21584370d5a1a9c1628289095900ce01981ef0f2e188a256c6df2dbe51841b293652c820b7c8ca84ad22a90e6e0dd868902fe18c41cd851506fe4d9486945158a2a0d92318c2d30a2b0a24248c4f10a1d0b4e1b2936521ad06ee16981ba86ab08942ab8f5283770d94170820b0dbe3d9c8278f5706aa051a0dac4310a2905fe0dd817f092206d431845ff8346174a248c17f05a70a2427886ad086e143a0bfc1b506ca05fa0ddc2e10c7206d621e8439036a0e741a9836526ca524c8ce918b2362454434e8556836b0b8421e84390c8a10cc36f863f0116023416d81bb23da4764811806708e20b4c34481b509210b4e8f682df1d0600e49cd86ad0bde17fc3018289225a46141b281c51d0a0b4a0ddc6df0c7e0b7c121823901ba07e44708145037600e4356828906ca190c8ce41bb8d1206ec0e141b583ce06d2322c0f908c506d60da863f0dbe09841b29365233a46c4321d1931cc2404231fd1f723ba482c7309024836b1afc0dd81451d9623840da82df01ba08e489041bb8c7e0984acf835306ca06eca4982d28c7f109c01c4631873a0b8436f8f63225618e40bf86312242091416f4639820a18de05e81448c6310c41708f63073a1b7c318946723ee4774907863580c216ea318c103020a0b841ce96f905be0d8401197cf006d145687f81950a29187e94596a28a2b14543ae92910c3e10dc8778e6b2165145603080310236022428a817f04564e74864461f823640a2302cd3912ce2d021cbd77f2a810e561cb839515a916262c48aa28be30f4c10245ed872a38da2dfc3650cca0d8a2dbc25f0d4a0fe22d9c28904bd167e63c8c5305762e222c9c30503bd16465e78d23055e31e22c7cc7b055630ca2c6cc4905563032171cad31a4a0b8c5af43dfa6de5dfc1ef40539496014c571458b98ae167c5f9458982aa0544522458785c2097a2c2cd4b1b0637145af457389d2201c32d40459ca623ac022815b87aa056c46745718d2a47222b7c0390696415a272c4e50ade1324265908c8adf224c843455da22a132487e40d381a614fa230c8491d8a3df2171c2c51b060b8c6c041f583c2118c23086a50a4e07d22acc4e70a1d0bae184859705d508967ac90bf044a42a22abc369285639aa01bc037046e08847c5401da65600722a9c9ef146915360f081a124a90ab6034883083d307a400142558aea2dec1568b86800b095400245498b1e001202ec05d000906be0d7800486870d0c0024135826a00122a3c5b70009062e0c580048417082c002430f861e001228ecde30009146648180048103020400242c98592001223fc47f000913a627480048a1f5134002450da7560012192c3250009142eabf80048a13390c00244f989f2001226fc4df000906660cc80048a0f3eec00244f189e20012277c51d0009139e27380048917122c00244d789ae001226ec5b3000906960d28004896b36d4002412182420012259d525000912ae4ab8004894f259400244a58a320012240c68b00091046253800487f7239c002403d807a00121fcd49100090fd69cb800487e74dec00243bda1e600121ddd37500090edebfc8004862b0c5400243b3ab2e00121d5ce350009) (ReplayFast.packedGroup 6 0x88e01282db05c2075cbbf822316ae3b046b24223966a1bec258896d0ade1da484241378116002405088ef004a02340238081087e0b6c17084fb010a0f4c01182d1026e0bfc23194b72fe6051c051950705da064409286a70cd607cc1038359044612c47608e4d0eee293a111cb571c9a3b046b442079a362ac44c9877f1a4a489c30241f384664ac469b419184460aec15b8c16826f020409b930082cf08e411082b703e645b209bc3d30116002405088ef008e020421f82db05c2084c1cd87d301ba059c0c88ed508d6082c36f84f70a1e1a9c2998291026e384c2684167808e020421f839b05b61f4c06e80bd017e084c0f0820702cd082615b81f282cf008c1e98047010210fc17084fb010a0a8c451816705da08240a341678e72059c111c47704450e6e109802303c2118c18c846b0412149c39c8218844735bc3208adc82cf072416b82b7047207cc8e540818876088c040839b05423abc30583d302cd0e6e3e983190a4e0e72111c5d924660e72040c59701c501d651582bb1419016e002922a808f011c215842f089d011e02d80750102011c18c822309ce185c21982cd820a0fda111c05b00ea020402381f509be10cc16d93ed01fe0fda0fac19927e9069e34e8570810318242168ce908c501d602d8075085a10c40fa407580b601d420680c50c2e0202062c1e1061211343bd408180ea10bc023948880eb016c02384632f16522418c843309cd016e023842100ea1a2402d842f08661f4c0ef819901ba02048ba80b98aae08e424e405b8172016c0628412817301d421081e1015e02e40d38449081a114c16685e8834f01d402d8421008e4dac1b1836505960b8421582db03664fd46d480b9015e078408181d507f601ec9f6836d0bf203dc35385ab060611540d340758842011c03a822305b60ee2111c047084201d40f08449106610342298223015e0b341dc42238842011c03a842307ed01d621981df01024c0202dc421018a016c1118075085e10ccb1384b903be066422f92328447108402d80c5008e113c21582db27ea088c263826107ea0fdc081807b27da0db41ba846107360c02263c2db27ea0fdc057810307e6068c768405b8bf60a24307829300b5113e210804703be0204a44442583c21092210c42d0c12078421084258612160c327862c884702040ef4421886210b416ec5d90ab1031606282dd0c121954218855885bb02fc16e80752c4d0b76062804708920b6c16e40c5885e011c21681e1018a02cc215840d08a60b3416ed3f529110b3618296ab0846058ca034047808e150421782c1121d07de39c82dc808f150426381f70b46108421294d30a2a18f45be8383063214b4227854f0892011c047950711de5c0425a82cd023222dc195816c8a9f185c219890e8a2b534c231850f09ee01342f9844f03fe07f401582e71b9e0464137c32b0a2a0d8a0fbc5250a82131c0ac81e10612179423192330a1e09bc29a820f08660b6c95293ed03ee4fd42a78a551ba253f22a7c5e508c609bc2a741f783c215042638525061217942319233041e0b6c9f692a5086609bc0fb854f83f60be4081948d2f5507de2f284630a4a02fc0fb836509021a042a7452583c214922a0c1e10c1210b42ef83090a4b11342c18b7d0631134e273830e898f131c21982db27ea5842263c1df09ce0204b08830f00ea10bc090973e89270c2449281fc89030a24250446d81e64cac442441393be0ad450643f794560fd62aa8ec50d3a0fda004c19f00121d0c23643ed8e720c6a0d9c1b30bce091448543db862a393c8028039028a00a448783c103761a6c81443c199d2559c1ba40bb817642821dcd3f5121d0e7e99584d287335b7c2a0437f8b4e5ac21a1c6df200a458c11b8fb2866f48fc0764247848e2d220d2c343144d04960d283371a1e049455e945f0b8212041f683a904be0fac08d8d4b169a0d1c27d83b92e9d049619b8d0f06fe0e641cf878b023604943c08cb11ce635746e380a307e90e7e19b8d0f07321e2c3c0923b2c1e35721ccc1a506fe0e646a583c1169a259c6af437f873e0dfc6a1439f866e343c1d1839f1aba131c611437f866e343c1bf8347034a097c27d83c1169a5c0c0a985071a950f0619b84ab1a1d0cde6af8a19066e2af44708c23056a2f0219bc3db034a104c2c38d42834b357c1448d0f07820b146ae8337157a4b7465884131a86124c611848b169a15fc0d2449385120b146ae8d5f1a1e0cdc55e84131a860b641e088cd244e06945a682e1069106966fb81a51a95104e68783c112da0d645e04337858a35741448d0f14320cdc6a18e6503c632c219bca19064b02f40d7410ba10246648d3918f235201ac348859c80cb124c0f0819903be097c2928527066e102ca09810b2bb60c94513906100ca133421a8deb00050c9697794130816066419280f916fa037486b90d30aae1a2434a927721bd0cde0ef828d0ab6097c0cc833726c6418486b841309fe054c5ab441382360d0c0a284130962120a003c00712d912c66c18b5f15a634941e5896c89070d0c5ab8d691a7a2b0c68a823d08e6120a209c34306fe0984a8c8d810b12104c1454337851a289c27f833716ad0e7621e81de86ef459c1158f9683870e7496a857b06c9013e16d845b086e070c027819d051a040c04b80770f3e201c7ef83770961070e0b682cb12aa))) (q (ReplayFast.packedGroup 6 0x102c002810b00723c2405c905b28e204b201cc00503320204023805d087e102c515810b021205b401c80e709fe02ec9318561201e469c8c78e49233100e6023843f081a102c00284b92a321b6c05c80bb199a00e493183572355042e0d28ad11ac635245ae8c79024e4bac157878b1a461e0425c83128213022c004843f081a12140849471042e117411c824301ba146c71694d306520c8c05f881d02320bfc3ee4109887e102c05d40e78a22346205dc0b91dea377205cc4ff1add020604080a180ba0d7c00280f4810328ac038c19908720174002804700e251c4a05806f0fa602fc040947126021b840fd95070b16546437e408187fa2df406e80a1254501c6002843900e201bc0cc8005087201743e980bf09e203d418780dd06be08e48768557221101c60cc843900ba0014023806f0fa602fc038826101ea02045be837501ba5f8c95180b90143069c73587d10fde01241b54081828e0ff4a8c8301051605b405d4071800a066421c806f015e02fc045800905c2083404684fb00ba021402381e100e2051c2c1850f08ae14cc0c88f7b05da0ec407a95071f1218641ec832904fd01c604587430012023400281e110822df422a873906060b8427d870b0e3a14dc07a97a1022e0c340e4834a80df178c18c405d887610f426f805d087a001421d8199008e07843e9820f04be14a4295923327962df413680dd00de022c05f87432bee01c40b681130102365c195938306e9020611a90bc80e3011c0028199087604c421e805d279601c4039c4ad0a7501c60238005033210ec21e87d304be0784107805d279601bc05f923316fa03746cb837504c20d9416b847909ca0624104855680df5b6c513865b073d017621e843b05b90146314862b0849012642e82211bea400c239916e800b0124002805100e2075c716806f010210342cb83630d4e11ac109930080930014028807103ae38b4050802500de0124023808110ae01cc0158439081a0a4c2cb86a708d61854109820300ba05b4085851b01270694171405d892a0172038c0510142009403780050092011c04084390816103447780710332039c1af8093068e04dc08081092602105409681a5000f348c0038d62826f0144002843903be156c07383470332024c023808100e20d7c205802500de1f4c05f80bd054238b420a80dd025a092c2418d23000f001c56840e78332024c002843909ce01c402880a111de103402480470102039c22d810104fe0426249808f052a1862073c1e108ca1f4c05f8e2d0791024e0288005087201bc0408093260238b41a98392812701c4002840d087201bc30a830926b20e4a038c0510116002405088ef000a103421c8049008e02040f0809301ce0f4c168808f00e2183418492bb03d6113423287d30b8e037495c87d9047208d403291a680e3001402880a111de0f4c0478047009210e4206808b0012024c205808126021844a3081b702c6037405e8071065e1342073c00500a20284477808b2d0a02049808e2d011e02fc09f4093892a066c93280c0811f0564b6f94c51c5901c6b42829105a20cfc27786311c2501460028049008e0204917808f2cca10e420682a100e2165c0cc82a1144e01442f8870080a3014422e406f800a01240238081079e01bc917808f2cca10e420680111ba201c40fe820509ea037411c845d144d01be1e7800501020784012857d00460b241938e2d08721034045819909ce016c0b684650fa6037411c806f2d0a4c02037c3fd051641aa02dd34d0cd20dd499a4005808e020421f82db026e0014008806f0fa6050402d94ff076e5d0470b804280df0014008813700860f3c1278595074e593cb138980808704f4515401185120a4a002c137008e020421f82db000a118c02187d32c4e0eec91782a103720044a0583b480230d8c101800d944e166424d4005826e0204008810901261f4c037800500b60f5c00680e706e60ec414f92790d420a4a073c047010210fc0088137012601bcb9f88570fa60014084805b001a130c170851f0bc21b6c07380ec8127011c040843f0022042409b82e10b8e024c1b183d30596057c04782f70bc21b6c38d81dc82bf011c040843f05b600440498363054204240dc940b0491024e00882a10b8e04dc0238081087e0b6c42b977116fa5cfc19d89810372080c37d83d7012504261b281088023241c09b80732c4e0c64299801102be011c040843f026e01cc1b282db2e7e0f220afc07309865cfc0af830b1bd217849f39533229d057e1b18213247e11ac0764011826e01ccb1383190a4e48bc00884c32e7e241c0238081087e0b840779461051e0a540af816706c6084c47c41678a660c2c2f093990db6080c073831f1455057e1b2936502bd04de0238081087e04dc0b380bd133e078cac295a12fe62384080941d0c8e28b41ba927c82cf011c040843f05b6009409b816d0116002405088ef011a0b8411183cf05921bec119836105ae3f7c15184f708c6143c08c87d30a660be431880dd02ce0a441fe828b060202ea0b3c16725450a8e0238081087e04dc16d823306c20b5c19382c90afa00940b6808d2b220dd4afd92a30c7e0b1c0b3c167017108ce19382c90afa5ab40a38a2d06ea57ea111c047010210fc16d813704461bec0f44223826e011c040843f04060d8c16d802502da088c83082bb0515) (q (ReplayFast.packedGroup 6 0x260038005121e00140038075036600841b2836300a2002419b816080130024108816080eb001c0028075291201d40288007000a0204a4186a726d611ac1b182131381020603a8051081a0b6c00382e10b2e3c9c0db88551d7e006c24c86ad08ce0c0c22c407580ea014420682db000e0b8400281591c5a020405d8597036e2154063801b00fa5b2425084990606053c22c40bb8cc2001c35340818cc2001c3538007000a165c2364075851a00140038047256e0b840f0821900ea00846cf836307aa0fec0e893250a9901d6146819d081a00140038047256e0b8403a86611c5a4dac0d9836306420f5499281d080eb001c00281e10d4e165c03a961106c6129ca0783fa80eb5184308947707090146003800500a20594082807508b6062c3538363010101d6002800700a20594092840d05b6082c08280a308b602f405f86a70b2e02ea028c005000e011c95b807500420d8c0288083851a056a028c07500420d940f182db0802001c17084fb000a020c08281030146116c05f8e2d00a235bc56e848709120ad4618408380ea00841b28007000a020cab38e2c8107020c08240af9ade2b7444d8d308107013c7a4856920b901d616d8007000a559c0818e2d020a4dac22d814706b61bec275805187ea51841fe40398b4a42b2003c051000d00de7b882211f05001e07382e1000a10dc16d80df00420d941b180830262078c003812300ea00dc2ec93cb026e19941ea803903c204140818219015e115407b84bb078904de9928137051a174a09bc1e10a6e1154082400781be00841b2813103c60d8c1a382db086e001426c94f9273a0ca467482ed09ba3f24a5b81f301460b8410382bb000e3b045b5413181ce04c409b8237215904de515946701be10dc041802106ca0014076869502c20eb412785a929f904c6a3380df00420d9421b808301ce001409882ed29f204f2098c7391f423eb47bf81690aad037e16d843701ce001409886770df6519c09b80df09b233a413c82ef1455037e13c80de826f0b6c09886770df6039c002956702065bb406f8301026e5a3c130823a81bf212406f4137800a0284014413185c20014a93831502620f040a3413180860b84073861b09f648540a2859b2fb9039e09880e70bbe0144984814b086e04c40028b7d026e04141c18139027b01d40b04139931628ac15889ec826f2df40288043000a0412098c63d000a0144098813680a310dc0284137886e118c94580bf145504c62ef86890d1e1a6c0a593091f5608ac8bb40e78bbe05641c182db086e0144231814b27965be4945912d04d202fc13c8de7006f011c0028443010601d40b094b70c3e00da041c5350106143a03ac02106c60014023836500ea118c1e98123059648f4221928b006f00a41128037014216f41aa40a18d3600da03ac02106ca0d8c1e9800502460b2c91e8075020a03b203ac005008e002c220802106c60d9416583d3088617649e58345264a048c91e81e12516115429b8039860608ea010c0e700420014023803900ea028410982110012045ca7c814b19d210340984075800a011c03a86110422002408b80752446518c0a58437026325ac11b8241215a16f48a54117888622cc9b540a187a6584470d8679053e177c30388a28073001408b80f501ce011c1208377014200e208bc021000a011c005811729f21764afb801b001e04c42ee8161028e1102098c2cb2d4a5e1c1d78142822f0014023844326d6042c0828160821738b405f816081cf0014073810b01ea001401080e726ca042c03a9461304e1d8c08180ec821715840858695045e5e240a5893a821708d412182291ef23ec40a58f8c81cf00140238f991f2e039c7cf846f0d2a355a073cf971f32488c03a94611e7e11c40338e611f36518c21b814b1f3a3e547b7869b00824f8203ad61129d6386a010c203000a011c03a80e700423e5c1bb8245046e46440a5914c81cf0014023800b24460204a319309086e051cbf985db0bbe4d3cbd296a526fa386cb6482992d0d0206002804708864dacb08840d1c5a02fc0db4021804200e40508081063e355a050c22f0b76021c0368f808103052c96c851300b216ea01ccf9f048a08dc11591b322a6052c8b5402180423e7c8cf82450456170c8d996ed22d5008623786431f3208bc12296ed233500160f0803900425b6c0029401007a13a41c2402180720a34002804703c20d2404082db011a10f421c80a1004222e478f80e70226042c1b1941d07560f4437d80f50fa6186423183190caa099a085c1e106920b6c04680a102260a340228439087a215c08587d3017e074cb598a2c821706740808463038e0bfa073c3f3076e0e1439c83630fa60d4c8e98856814315cc27c40818072001402ec4ab03c20d240c5843d08723c7c1b183f110ae1494a8397710b464d5201cc1990142022c01c805d000a011c0f080810fa63c2407b806f035e1f24a0784390cc25dc42d980e704fe0d1c084c4b11ac9039e0969471260102060cc80390142082c02e8125000a011c080808125a2028c05f80bb087e134c22d86a702ba4c0205dc1f305c2081c1ac936f01762d5c7608e3d18d502ee1ac81f309623b0457440a1807200140cc805d2802020451396db0cb64caca0889b0810317ec144815d090204e202ec43b00a100e605081991456011c02e8081087e) (ReplayFast.packedGroup 6 0xbe016906701420214223844121f200bc0f08349007a05b2017c415010a0c44195833300aa030cbe4802f0062535479b8e3b019e5b7a02ac3330656105401496df00aa0a9471680c50a620454067822709c603fa062d31b000902ee05d825e8187026c8b98f1922f102ee1f980bb086e028401690f91be6031406383630622036c844907b018600d404d40db86c60c441b28437065645ec06d822b0137018404d40dbaf9200d477180cf9b9e4a2a063c2db010a17fc83340c5805a028405d939d20e5030e115907a817700b4042844307e602140829067014b116c0dd82db009e17ac32440a1805a419c0428103020a1e7c38c402d805a05e486b409ba9de4e7a016c09b05c200b411b90ad010a05cc050409b805a08dc8568085032a111a016c085013600b4be4802f0062029422394d5296602fc7dc40a5810a0b84050d03505f218e204dc17b220e021404d810480934c0c34186030091026e0b990f9206a0184044875d2582026c0a3845b11f643a40c990ac81370b5c17e82f9215a1ec40f885d70baa47c421b91c281332f2c0958127173a151c52f40878206040401c808b2fc63c7c21c85050b5a07841078529010e0f8c1ad827310565b7c04c97e104b1021e08184392fc60784107855b0b5e10ec080834708b6001405e80bf0d4e0ff45f1853f072e2eda040c6e1171d01fe17382f9023100465868011147101d62e88265057a1eb40f640698d361a54894406780d2098cbfa405b89da4efa01cc03904bd011e09280471a9100e6889805b087210f403a80f9224e00e473090168073016c21e806700ea03e404d91270bea010c7eb869d007e00e203ac439087a449c7e5803721ed019e21c806701f2188a024c04927e1019e21e82db00b641cc1c28ffb222611c40928b4d02a6033c6a4405b88664412028c56d0bd901260aa841e808f2ef415d8d0a8087019c23882a880730d3497c40378d3a0d9a010d74b037d007e34c869b2211007614c931680230efc0078af905c20d642a1400f801e292c0f2825d007a2dc45af801116ae1c8c0f18b248023003c1928a4a801f16cc5a083bf002225b45ab801d001e2dc200ec5b316820efc008896d16ae0b645b9801f035a1f0a008c5b316820d6457c400f8a92149c32e9412801b4d9417a4009800a0dfc2d785a70012003c00882c1081e38b4b6f800d0436042c03c80ff02c1003622382db000a0b3c1d6870d0b6a16bc2d3801d1b62045c3b1857700fa01e41018297032e003200ec3631d324ff473b80198a621af2008c4430c6e18ba007c009000a0dfc9b5836506c60cc4007801107da084499f870d0b6a16bc36784d51ef606f41d8849727ea063c95b802a8023003c002837f26d61c342da85af1bbe086c00c83ed04b23dec1d880db1055003e002837f07da1b3c9294009800a0dfc2da85af0b4e58441b2800705b607dc3678f7b24a6002422193ed254a040c00781fd07ed002622d8e2d0599001e002837f2c220d8c2d384470c5e102c0048e2d000e3e1c1fa86f3065a02e41b682050b210026002837f2c220d942da85af03ee199c7bd4007800a169c317840b081e0dfc223961106c616bc7168f872bd20fd405c800727da4a942c8807f0769001e0f083050a9500160048007000a011c2238195001200140038047088e11042ee801129f218b42f79223001600a47b9803700420074050402181720da43f59303083e0084043806d1f1900de01b823703b100862378418803b116c0824009800a001c0238441088e17740088009244653e4010836302c25c6c0764011800e07841a48005000e011c223862908821774062845305d60c24235840f0016049400481e1007a097c37b86a3058a18ec249976307020dec1b980110a3e00742df80290f3e012200ec4472bee4e74be796c902060e7c0d240119c36521c0614009800e07841a485b30332001400380470882103c004800b04be110413092232ec6004422085dd0c5a16b4a7c93cb0a7a140c001801d29aa0f840148351053e0e041a2869506010076001853d04c20d041788185062e0c041a8868d08de262c1238ea91ea1004622085dd29f205b433b84452696517c1ed4009800a001c0238446800f011c002800708860024028840d000e001401c84ab002217ec144848101e61ab47168f27003900e6002800703660b6c0048051081a0b8403a80810072372c02186fb00b6069490a8e2d26d6031c1d4836105d20f3c0f582150c39016e99696c9261a5a1410b83cf0b2a0ecc02d856680870f34a8c8dcb03c2051476683a9251204441f58453060614da01cc005000e014400480750366103405d936b01be0c8c01c81b701ea119c1c680428073002417080bb01be0804b918315000a001c9b5803900a2039c18a80a5200a3d1a073ca2b22c208fc1a140df800a001c05d800901be098418d40df800a0b6c028800928be1bec170800700ea06cc04080bb26d60d8420681e1144e1b6c06395ab2ec2037c2e5952b2d86016ca0780ee81bf3c9c0db968524325eaa05dc009000a0b8400382db00a201d40d980810176103471696df0a32289c36d8e390df6037c17380c7079e053c91e40df85b61bec51396ad018f03d419c40bb82da01f419a832f26a24dac71696df09ae0e9ca28408185c2067414683b707564c94a3083210acd01d60028007121d)))) (q (q (ReplayFast.packedGroup 6 0x1741d04031896a02fc3308450805f00b40cc8025005e163c05f80d1290500be0cc802509c200145e8402d833200a404186fb03d2066401480830df612ac05584ea805302344434017802600e400b846f22e218cc7d240178072477c8c4809b1f6d002e08182850209001e08180070882002c223821d1a5605c2003c017096a05b47848023024a10540038bc0802f01c422384410bba04949e540138026005c87c84ef005e053428e8029087e013c0be84cb00ca05dc81a84a3215a092c5de4029802e441c87c802f00d605340098017005205f4265806502ee3d7481a841b005a10eca6a87db21d242b4948807d0bae010420490c3093e5f34887402f805e419c009801721f2105401891730c0601b420e87e30fc21e9c416803d23c208b49c491e50396189201ec031002e00a47d3808d0b2615cc0869055002643e420a917300da180c20e87db252210ec8df803f007a42b4110804c807b46fc1f78e5923cd00c600b841504be004c014803121f2430c2c9803d0006132402a8101008e2ef41f092fd044202548564055a1f2005c0148f5d007a000c2648593082a004c07c8bbd01a24bf201ec59328b500be83390d7002e441c00b825f0052060c7ae9035005a0262009c02f20ce005c009807f21ad00be014801300aa00bc00b803d0132021c86b4099811a0264245837125e10266086808d011658849a883050a124d84978951905961ce41a98550810f441c0c1903480ff05f4883405580723eb2028cafd14c601445dd4013a1f2005c009805500fe42b427780c10006441c12584c917a101fe02a80170026111c01c808b090a10fc017802900625b7c1f78e2d05ce07841a98349017e01fc99482fe80ff5b7c1738e2d0bd60bcc6e481490fbe09ec07a85791dfe186425d808680ab005c0098447090a10fc01790f9009e01fc01c83630666020c3ec873906a638b4951841100aa419c2658bce80ff005c00984470fb2121401790f909de01fc8fa81c50666147203fc07f03c206641a486fb2a32008c0ff92a3221a11ec23a80d30c4e14fc2608b9280ff066492e40138026013e00b9106802700f401c843b011a00bc00b8013215a177c72581fd29aa0fbc9e5930906a612fc39c802f002e0c9ca8c828309de02ac0608301017238148fd4013809e00f4017807d00260ccc37c4013805e00f4027801321f2013c0368603083e1f8c3d3802f002e08840229389062213bca3380c1074247ea03ec01321f201b403e801709ea0e2a03ec6f90622088402240138876005c87c84ff099601f40c49089279608842ec801304ca426203ec4ff098a01f40b68363091602ac05c407d811a022c04193510cb6088408a92a91795013e02790c280e313bc060404f805e00f401c808b1d5e182cafb8ce90046070c39c40458c0616c2017c0291eba00b601c808d0116005c2d990f909de00b42a39107005e435c1b18083001e011428e906702a60b8a022d0d7220e13bc19980c100061324171402f811a080c0c1817d010640d48338e5306ba4bc2016c5b305a5005e0148f5d005e00b4022801705b61bec1d091a3213a0d8c17283b715f1005e017802d008a10e421e808d05b61bec86b9067002e4bf4027807d0fed011621c843d05b60d1c10186fb008a5ab4161800304620e82022c0390606080c25983b7068e10f417082db028e1b7cb80863f097a0b7c84d402d80720c0c21e808d011600bc17082db02b600b41a38045096654641e6828900464f04930814706ea5f8a022d3650a8e419c884824300e205fc1ee8bcb15f22f445f283c314bd00b6170802f00fe022c87c8045005901fe01790d7062210f4027d0f920ce092c88492fd00d642b42fa87d907de005c001910f083e214c9ca4045808a10f4027807f028e0d94b8084bc80ff435c21e82f910f5013e0228039011a0c0c0ad82db009e01c61a982c517be01565c09067057205fa027c439087a023404582e1009e0b5c2a3966d2f42435c874910900fe3aac856404f85c20d94a8b8132808b00e4046830302b60b84a8c82890046051cb80804f008a56140a2404f887a4a8cbf185af00e10116a2f80392a320c0c25982e1009e087a017c02f01320b6c01c8303008a022c02a82e1005902662e6876c80ab00bc0148055215a12f421e890080ab00bc014803100aa442412190d680fb009404182c280ab0b6c21e822f00fa25ecafb802512a900be0148055005d025606796f880ab10f47ae404d8bae4a449608e57081100be87c802f215a0b8416d803d0072022c04684390ae60c0c086804d02da0c4419792a3009e0d9487490c322120b5c020818d273d013e259835b28be1fcc16f86df20ad01360f3830305c20b6c012808302ae0d8c95183a501562f2429f8bcf175214845f1403d80523d72017c2db005200c4137802f020a022c04684390e120bfc231402f85b609bc01740318342067c4778dba805f2df40a3804d05c220bc6e781fd1c5a169c0dc8005005b026481a4029a1f2021405080bb005e040c082802d0052110c052845b033a071c0dd804f1b9e38b2014c085020601dc08282db273a00a402694b32df225dc6e783e1298d00a604281050206430c30181db00ee028c06580612f9200a4044809b0eba1d6c1888683260605bc733841f083a041c2b287450896093404a87e9277211f2016c02d20cd) (q (ReplayFast.packedGroup 6 0x740078085020a040c04b8001004a0b6c22d96cb088603dc953801f07a60d141c0848e803f021408181050002116cb6582db08864a9c001801d121e0e8200ec085020a000400e801f05b6116c056401f83ea111a00ec01d01aa000200ec60b000217640b18085020a2df40818097004a4c5c14a828f003a01e4007863d014e1a2409286a504be161c22d8431002600f400b804b005620140d886310b02155c23790aa802f0214254846f04a5003e042810502060004012879f00120b6c22d816d001e136419793f5088633a435281aa801f02140818077004a000400482db02d6045408280970e9e05b41e984550c7a029c0f0800b053e0e2429b8303001e0d7c48786ab17bd003e0008085001207840828455020601dc01282db02d6045431e80a7012e1d3c0b683d300160a7c1c485370606116c090831112aa10c42ec8013007a00d40078689024a155c00b81fd0bf9003e00080090862004c2ec81e1020a11540818077004a0b6c0b581150c7a029c04b874f02da0f4c005829f071214dc181825706e602f422d812100460b8427d814d0cd2599ca1b941f068e02bc34a91328017041422d82db03aa110c34f80e280130664081810500ee001e22d95bc8003000400480071ebe002c02f8061218a07d487d400b800e000400780091ebe445c2de90eb020a040c04b802503de42bc0cc800b00ee1d3c0b6816b07a6023a005c0090002140c0038001001e00247af91170b7a43ac2f594d3062d001e0048001000e140c005817b062e41b400f844720ca535403081ef20b9007e0038009001605ec007906d0b7a418c34d81050206025c012807b085a03dc83582810b8a09140cc93f527da417c2f7940908d1002e00481050002001c281804b001e040c04b80251ec63d2434d800b00f603dc015810f033201ec01281cd27da4a9c2d5828a8017002400080071e9202447ab800f1ec61a6c08285030206025c277825f004a111c7ad851d29aa01ac2658f530b76099429e86a324ba007407a828b1862460c76340078012003c08281030002097c3cf800b00ee40a400f8181006200b400384471eb611bc0cc8f65057e519a018c0010ab100b600480010016105408281030f3e40a400f81811eaa009402d80030c02003c34d842d121e3d842e280e0803f00240818105012e00943a78001082a01dc3cf800f09de3d0c81685bd0456017c818803304ee40ac01581990052023a007c009020a040c00091071eba05ec0c090670f3e40d2004c00109ce003c0048012801f000427380090076003c020801f08e611c488090ff0d3643fc016800104be0094a3380f509fa10fc87e802300621ce406e83531c59007e007801f1aad01060008592803f007ca338068801f00ec092847308e20664000825f22021a8c87e90fb004a003c1448125005a022c02390652a62394c8198183070e0d9420a854700824302023c289004a054c049403b805a000412f80251fea3fb47f8869b00760494144800f08de54fc7fb86a31fe606640238fd909961612023c001005a3fc40458025029a394c7ea81831fd20d9420a85471fce0106116805080773fb42c98ff11aae11bc7fb925d302a000a018c239177e2bdc01880d700e900c657b8bb715d62f3a016c0f900020fe2004c42f0a1d0006016801b0002007c02080091ec210e421990ed21fa173c1b487ed2522101c01d8fc301f23fcc23881251aad006e00984331eb9002602085c50002007c0168025008e040c08280310012006c21580a528fe3d6c7a48f4b1eaa243c7538049104d011e02085c50002007c0a384390866011c873855706ce42ac7df836901f21fb43f89291105a101c201812920660be4a3a8386808f051c21984390082000400f82db0c8a17d473085c51fd6155c06e83690fda1fc4948882d080e100c310812904863f5417c83868083000400f802d22163d8c8908439086643bc87f83671cc23f1407c8ff4803f007c213402d80020214018842b002600b400f83e4805b021400d8001010a040c0828097004a002400e890f05b613ca00dc0010206041404b802500120074487803108a60294051814705c20b6c5ef86ad06060b140f3802d00360394270940b093219941be97c2805b04941659519004a0074065854701ee081c14d935315f20d141a3856d047a1b9c0164009800200940a383fd0d4e0104a8c800917bd010616d84fc8063040c00082db08865b2c0ea81cd27ea0ff44878bde800310f42188437002600c4000803d0b7a44a431a90fe807b004c873863521e100060098f631eb63d647b2868d0b76173c237825100024c82018c43d0206041404b8431002610dc012801d00623d8c7ad8f591eaa173c34d83690aae1fb43f58f5325221a0c203840302523d0c3cf94d51e92203c7ab4031887a040c0828097004a00742188013086e0b6c01885bd21ce42fc030869b04560da43f5868300924e7c4289062806310f40828103086e10c487790c921fe06d401a822b00da40ec044879f0eb60124836402f95ca511c084815300a500b60168e971d822b5a016d0cf1d2e50c2014c37907a65dba012c0290106066401286fb005a00bc257800305660c02017c1990052020c37d8003006200bc1f982c5004a00a4041802d2f82066409a8769016e151401e80a32f6e0d3c2c6403d8052020c0cc8025020a) (ReplayFast.packedGroup 6 0x29c012946324d649b495d8f6121fa3c9c2f7860d001602348638003050e399c03680430f421e947f987e105361d8420f81cf0aba394c089843920720bfc876803f009a42c200dc199002e004c3358011000e000401294631ec243f401c86a1257617bc0058af717c6010ca9f40118002186c008801f003600e4350866b00261a740cc80252576002c5e78af70f7a2f8a00fc10508b6110a00dc01100261a74004828103320004012808d003e032c07c9439003600840118fbf1b6e42acbb89555011e096c2b5829502da4304156906480470044009869d0332001c012846f0b76049400e8b4b1ab601ac6a482431d2e13240e04021803e006c21c84ef011a0024a1c80f90022004c34e8281033200040128fc71b6e42d4bb89555011e15ac014816d05f214ea00fc01100261a740cc800102022df406e8239003a17dc8808e611fed006e008861b087e13ec009869d0332001c01280cb01f2008c00d846f024a352400e8b4b0486008200dd0f1006e3f1a008c199000e005c0088f5d001f10bc007401780ae04ba008c61b00020044215842f027500460cc93f5000e003c4718f651eb21724074400f801206649fa82a1086603e426f40098002003c01c80170d4a17649e58003087a13bc04595f7086a10ec00880090332009400d8e531e1205b40b5831d2552040437082d116fa0cf41b783cd2b5252342cf811f099240da00dc001001e00e400b86a5086a17649e5843d002200240cc8072802f003c0048199004a005c00d842f0026007c784802b21aa418403585ba8057003c00b801b087210bc01281990026007c784800100220d7c015846f21f605f4832402b824a352400e824307d1006e0158001001e00440cc802500264fd400d8f0901b100ae0078025003e03e403740239f7e43f401b90e6803f005c000800f00220d7c004810116fa09fc00d85f7003b04945df401b801e0024000810116fa09fc008819927ea020200bc001001e00441af8199221a448c00b90f106ce3f1c07c8ff71cc24c6488093f52195005e00780090002004486f8243221a06640128439085e44648808e610bea18947fb88271e124c0c7f2906e8023008c01c400f800e000408181051eba005c03d80591eb616ec7b288e908b65b2a004c0010c7a029c004801105120f8400d808d001e002c6cb97e326025dc445b9554801f009457c800900220a240078199003a054c0d28b8917a623d452c8bcf019a2f5200ec02503320024008828906a203d483795311e1205b419786e11725006e07a80071eba007c7b286950a7d004600380391ed5003e0cc8261076600e41e6801f09e500260008011001223a407a84e1058a195c01c80628013004400780070012006c00e80390206005c7b2807b00b216ec7ad401d86a6009416285390aea2f7a004c01106ca0ec41b1831106a603ec00783470332001c000802504be097410780090e36156c2a380170a722e04bb883df0a3e1f1408d8779030e133c1cb825505563222008c01104be000400e80238d4203d200ec0010c7a003c008836506c60c44004854700460404051802b068e00749fd86e080572e444218a52803b040405180250332097c00e8bc10aca0c4400480170002000c39c853903521a9401580131dee206c26484731fd900ae0cc842f27ea4e2c37084cd0bda294a011c02503320d1c007801106ca0d8c18880090a8e00745e0801701f2008c217806e80470c44004802501ee02740cc8f09002e03e412f80010c7a029c009812d27f64eec19682272836008c83290c12202019c7df402388de41bc2659118803b2e245d98bbd15e60e541e38e3c802f0094081951f02090026003800100b2022c0818f5f0012140403d8f491eaa3d6c26580448023003c0038001004a006c5e080110206041404b845b01ee5b2c03d9463280500461b2800f068e022c2a38199004a2f04170810915f214e42b281530bda00ba007c3470332001c0008025001e13ec1708365003e00e4045801d0a8e005c5be810101961ce4084802100220abc2b14017803e10f400b401f800e00040128103020a025c5be93172c6100761a98001087a5dc400bd30100165f8a007c00104be005c046800f06a656440058d972fc64c02007c00f002f001c0008103020a14045be9630801f0e4c000825f0d4a023400597e326025dc4479826b2a8d002e2d78004800f066400f800f010a040c000802527f2004c00380e511d2002c09286a50b0e005c382855e8017007c0428103000e039400e800f27f241e4005801f010a040c9fc8001000e039447481050046116c01e803505c200740078025220212a483790cb0abe08ac04d81550349002e00980250015008e000801f010a040c00380e511d2007400793f920f2004c012853d0017133c2dd9064800f007c042810327f2000400e800f020a008c015800702060094082809701ee002c1e985d9053e0e049e58344805702140828001003a007c00986890d3e2df422d803d006a155c85a86332149008e00080850206007400f8025020a025c07b802327f2004c007845b005600b434f8b7d040600f42c08e1b21aa00d441c402d803e021408193f90026003c07184fd0d2a1602015c001003e0214081801d004a041404b80f706c6008e2ec802503460b242be809f079e49dc1388ea8803f0214082800101e2))) (q (ReplayFast.packedGroup 5 0x3200ac001000e003c00896db2cfe066432d801d004200549b2838e803b000400796db0332196c5138007040620948304015800200141e994bd275258dc78886b302e9001e000800f024a00140cc8a27002a5b6cb3f865b0046001c00e90668047008c1504007800204940078199002a59fcb6d865b144e015c003802508e25042012c15320c900560008015000a0d8c1e983650022009412786611e0239fc12289ce804b000400a800f0332289c1b1801100125db4487824502a60cbc835401580020d941b180051b4e369491f801480474fd40114011802210b4218825f09ce1a942874011824a004421b802500461a7c3518490804b00040078011087a006c16d800b086e0b84315862902c60014ba1930d04fa050c297814f247e4d5c78a86228023000400d800f024a001412f86a30b6e008cba1930d033203246eb83d30021008e1ff85f7096e3fda007c4b505b6003a010c001000a0f4c9fa802104fa02a4153842880434fd400283d30a464d4c30985b8803f00045139061003b054c00340118002004200dc005060e005e000801593be1684506400b8002002c513401186c6080c0134005800a12ac00080050162004c00a82e105b60044513814d02aa005c4d38001268a25b4510401780020a34a6c401580260014058828d0a92000450689a714624d144b6878d1441004e00083908023000417084fb000a02c400889ce801f000417084fb0162273c007814d002300440008a0d134e226c5104011800207e2007c001051a07441ea80b4800b003cb078001001e0044002828900260ea41f583cd0169004e14482e1000202d445881450919004623f800f80022704330800501e6003c7f78ff500263ce42de8feb05b610dc0084013887a0b6c008400583be0004009825f051200144e089b10d4a0b14a8292150146154c50685170a8a232a009c00104be049407980050d461a940ef9233087610b41ff85f7139e09047b24011800226c40798a270012054c99580011fe63f6412289552d6d0016000825f0512001433089c0801f000499540058d4e13840028008801b0004006400b80020d8c10186fb02da0052004c001139d001e00089ba800728cc000c025000218f4053819900120044001800701160234009910906be448c00790fd08de16ec036801d00d6431c005906b2bf60cbc13f816b02260f4c17f400f800e000c0074013800e000c0048001002603e4068401380721a9407e4007800600440cc80070002040c0828f5d1eca3d845be869527f23d4c7ad846f0b760074036806b046a3d547a4939d1ead000e00d86890332005c009801100120a0400380010c7a) (q (ReplayFast.packedGroup 4 0x400489bb0a1a28c4ae08a27000e0b8451087232a3227d2004c005000228ac519866d2b2621c43c883cb000e37dc16d8a26800f001c0ef4003800600045068005000228ac00689bb00160022006c0050002105c4d3850d14620e8c50080b514560d7450c8f6d1441001e0008305144e00140008a2b0006001c0a98009931e2862003c001051a26ea002c005000e0a241e781e1095600241d3848110b2093c1f397fd04ea02cc14e840501d60a4c28582d505f60b9c04a86fb00310026003828900120474002400b800228040a889ba8013001c14488b100020024003960f0dbe07ec00284a5028a277c2cd900513ea136c8244009800e0a242c340078012001c1de400980120d941b182cb000a0f4c294852b247a005a004c00707e6006c003825f05c2141c004895525e206ac00096db0cb5002600385070026007a003c199002a001c00782c500220014006800b0042111c22182e1003a08441098023297a071494b80251b9622cc0044025829e22cc18540238016001400e8211002a004400780070042110c1e9816b011e00269b58008803b0054008800f000e002c010844705c20034165800507a60b1400d9353067a255497881c5252e5da2005c00f0015003600a8007001e00440068447089200849eb8398801b001c00d82c505c2) (ReplayFast.packedGroup 0 0x14000800314560aec4e740038002000c50680011432)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok38406 : (runProg 6 (evenMask 217) (s38406,get4 s38406 0) p38406).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H3_R1.H3 := by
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
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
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
  have Z149 := (m.upC 3 0 [2, 11, 19] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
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
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z273 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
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
  have Z300 := (m.sepC 6 (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z316 := (m.upC 6 0 [4, 22, 38] (by decide))
  have Z318 := (m.upC 6 0 [2, 14, 38] (by decide))
  have Z319 := (m.upC 6 0 [2, 22, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z325 := (m.lowC 6 0 [7, 2, 14, 22, 38] (by decide))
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
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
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
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z462 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z465 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z470 := (m.upC 9 0 [11, 13, 1] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z474 := (m.upC 9 0 [11, 1, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z476 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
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
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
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
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z637 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z638 := (m.upC 12 0 [4, 28, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z688 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z689 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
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
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z767 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z768 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z769 := (m.upC 14 1 [10, 30, 46] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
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
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z905 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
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
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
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
  have Z1056 := (m.upC 20 0 [22, 28, 4] (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1076 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1082 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1083 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1096 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1099 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1105 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1107 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1108 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1111 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1127 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1128 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1131 := (m.upC 21 1 [20, 5, 53] (by decide))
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
  have Z1154 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1155 := (m.upC 22 0 [23, 18, 54] (by decide))
  have Z1158 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1174 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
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
  have Z1202 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1203 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1205 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1206 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1208 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1210 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1212 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1214 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1216 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1219 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1224 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1226 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1227 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1260 := (m.upC 24 0 [25, 28, 8] (by decide))
  have Z1278 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1281 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1286 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1287 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1292 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1299 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1321 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1322 := (m.upC 25 0 [27, 17, 57] (by decide))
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
  have Z1352 := (m.upC 25 1 [29, 9, 57] (by decide))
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
  have Z1370 := (m.upC 26 0 [27, 10, 58] (by decide))
  have Z1376 := (m.upC 26 0 [24, 10, 58] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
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
  have Z1416 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1418 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1419 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1421 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1424 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1425 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1427 := (m.upC 27 0 [25, 19, 11] (by decide))
  have Z1430 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1440 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1460 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1462 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1463 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1464 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1465 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1466 := (m.pinC 28 0 (by decide))
  have Z1467 := (m.pinC 28 1 (by decide))
  have Z1468 := (m.upC 28 0 [29, 30] (by decide))
  have Z1473 := (m.upC 28 0 [30, 24] (by decide))
  have Z1476 := (m.upC 28 0 [30, 60] (by decide))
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
  have Z1611 := (m.upC 31 0 [30, 27, 23] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1639 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1645 := (m.upC 31 1 [29, 27, 63] (by decide))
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
  have Z1695 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1701 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1705 := (m.upC 32 1 [40, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1801 := (m.upC 34 1 [35, 50, 2] (by decide))
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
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
  have Z1886 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1967 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1970 := (m.upC 37 1 [45, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1978 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1980 := (m.upC 38 0 [39, 36, 54] (by decide))
  have Z1983 := (m.upC 38 0 [39, 34, 54] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1987 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z1989 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1993 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2051 := (m.lowC 39 0 [38, 37, 35, 47, 55] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2146 := (m.upC 41 0 [40, 57, 9] (by decide))
  have Z2150 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2152 := (m.upC 41 0 [43, 57, 9] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2158 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2175 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2176 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2178 := (m.upC 41 1 [43, 57, 9] (by decide))
  have Z2182 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2184 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2197 := (m.upC 42 0 [43, 34, 58] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2199 := (m.upC 42 0 [43, 58, 10] (by decide))
  have Z2205 := (m.upC 42 0 [40, 58, 10] (by decide))
  have Z2206 := (m.upC 42 0 [46, 34, 58] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2211 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2221 := (m.upC 42 1 [43, 46, 58] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2246 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2255 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2279 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2297 := (m.upC 44 0 [45, 46] (by decide))
  have Z2298 := (m.upC 44 0 [45, 40] (by decide))
  have Z2299 := (m.upC 44 0 [45, 36] (by decide))
  have Z2301 := (m.upC 44 0 [45, 12] (by decide))
  have Z2302 := (m.upC 44 0 [46, 40] (by decide))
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
  have Z2433 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2446 := (m.upC 47 0 [45, 43, 39] (by decide))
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
  have Z2492 := (m.upC 48 0 [49, 56] (by decide))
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
  have Z2520 := (m.upC 48 1 [32, 16] (by decide))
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
  have Z2586 := (m.upC 50 0 [48, 54, 58] (by decide))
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
  have Z2626 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2628 := (m.sepC 51 (by decide))
  have Z2649 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2650 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2652 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2653 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2654 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2660 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2666 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2676 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2705 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2714 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2719 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2720 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2743 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2752 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2755 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2758 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2760 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2762 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2763 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2764 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2768 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2770 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2771 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2772 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2773 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2774 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2775 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2776 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2777 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2779 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2780 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2782 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2795 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2796 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2797 := (m.upC 54 0 [55, 38, 22] (by decide))
  have Z2801 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2807 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2817 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2820 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2834 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2835 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2836 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2837 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2838 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2839 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2840 := (m.sepC 55 (by decide))
  have Z2841 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2843 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2844 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2846 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2847 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2850 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2852 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2853 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2856 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2859 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2867 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2868 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2871 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2877 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2889 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2890 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2891 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2892 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2895 := (m.upC 56 0 [57, 58, 48] (by decide))
  have Z2907 := (m.upC 56 0 [58, 48, 40] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2927 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2933 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2952 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2968 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
  have Z2969 := (m.lowC 57 0 [56, 59, 61, 41, 25] (by decide))
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2972 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2982 := (m.upC 57 1 [56, 41, 25] (by decide))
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
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3012 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3016 := (m.upC 58 0 [62, 50, 42] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3023 := (m.lowC 58 0 [59, 56, 50, 42, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3045 := (m.upC 58 1 [50, 42, 26] (by decide))
  have Z3046 := (m.lowC 58 1 [59, 56, 62, 50, 42] (by decide))
  have Z3047 := (m.lowC 58 1 [59, 56, 62, 50, 26] (by decide))
  have Z3048 := (m.lowC 58 1 [59, 56, 62, 42, 26] (by decide))
  have Z3049 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
  have Z3050 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3051 := (m.lowC 58 1 [56, 62, 50, 42, 26] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3125 := (m.upC 60 0 [52, 44, 28] (by decide))
  have Z3141 := (m.upC 60 1 [61, 44, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3151 := (m.upC 60 1 [52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3195 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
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
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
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
  have Z3370 := (m.bitC 4 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3403 := (m.bitC 8 1 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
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
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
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
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3699 := (m.bitC 40 1 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3771 := (m.bitC 48 3 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3843 := (m.bitC 57 1 (by decide))
  have Z3845 := (m.bitC 57 2 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3850 := (m.bitC 58 0 (by decide))
  have Z3852 := (m.bitC 58 1 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3855 := (m.bitC 58 3 (by decide))
  have Z3856 := (m.bitC 58 4 (by decide))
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
  have Z3963 := (m.poolC true [59] [16, 32] 1 0 (by decide))
  have Z3980 := (m.poolC true [7, 13] [32] 0 1 (by decide))
  have Z3983 := (m.poolC true [7, 14] [32] 0 0 (by decide))
  have Z3984 := (m.poolC true [7, 14] [32] 0 1 (by decide))
  have Z3988 := (m.poolC true [7, 19] [32] 0 1 (by decide))
  have Z3990 := (m.poolC true [7, 21] [16] 1 0 (by decide))
  have Z3992 := (m.poolC true [7, 21] [32] 0 1 (by decide))
  have Z3994 := (m.poolC true [7, 22] [16] 1 0 (by decide))
  have Z3996 := (m.poolC true [7, 22] [32] 0 1 (by decide))
  have Z3999 := (m.poolC true [7, 25] [32] 0 0 (by decide))
  have Z4006 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4007 := (m.poolC true [7, 31] [32] 0 0 (by decide))
  have Z4008 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4019 := (m.poolC true [7, 38] [32] 0 0 (by decide))
  have Z4020 := (m.poolC true [7, 38] [32] 0 1 (by decide))
  have Z4023 := (m.poolC true [7, 41] [32] 0 0 (by decide))
  have Z4027 := (m.poolC true [7, 42] [32] 0 0 (by decide))
  have Z4034 := (m.poolC true [7, 55] [16] 1 0 (by decide))
  have Z4035 := (m.poolC true [7, 55] [32] 0 0 (by decide))
  have Z4036 := (m.poolC true [7, 55] [32] 0 1 (by decide))
  have Z4038 := (m.poolC true [7, 59] [16] 1 0 (by decide))
  have Z4039 := (m.poolC true [7, 59] [32] 0 0 (by decide))
  have Z4040 := (m.poolC true [7, 59] [32] 0 1 (by decide))
  have Z4042 := (m.poolC true [7, 61] [16] 1 0 (by decide))
  have Z4043 := (m.poolC true [7, 61] [32] 0 0 (by decide))
  have Z4044 := (m.poolC true [7, 61] [32] 0 1 (by decide))
  have Z4046 := (m.poolC true [7, 62] [16] 1 0 (by decide))
  have Z4048 := (m.poolC true [7, 62] [32] 0 1 (by decide))
  have Z4124 := (m.poolC true [13, 14] [32] 0 1 (by decide))
  have Z4126 := (m.poolC true [13, 19] [16] 1 0 (by decide))
  have Z4132 := (m.poolC true [13, 21] [32] 0 1 (by decide))
  have Z4134 := (m.poolC true [13, 22] [16] 1 0 (by decide))
  have Z4136 := (m.poolC true [13, 22] [32] 0 1 (by decide))
  have Z4138 := (m.poolC true [13, 25] [16] 1 0 (by decide))
  have Z4147 := (m.poolC true [13, 31] [32] 0 0 (by decide))
  have Z4148 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4160 := (m.poolC true [13, 38] [32] 0 1 (by decide))
  have Z4162 := (m.poolC true [13, 41] [16] 1 0 (by decide))
  have Z4163 := (m.poolC true [13, 41] [32] 0 0 (by decide))
  have Z4164 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4170 := (m.poolC true [13, 47] [16] 1 0 (by decide))
  have Z4176 := (m.poolC true [13, 55] [32] 0 1 (by decide))
  have Z4178 := (m.poolC true [13, 59] [16] 1 0 (by decide))
  have Z4179 := (m.poolC true [13, 59] [32] 0 0 (by decide))
  have Z4180 := (m.poolC true [13, 59] [32] 0 1 (by decide))
  have Z4182 := (m.poolC true [13, 61] [16] 1 0 (by decide))
  have Z4184 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4188 := (m.poolC true [13, 62] [32] 0 1 (by decide))
  have Z4211 := (m.poolC true [14, 31] [32] 0 0 (by decide))
  have Z4224 := (m.poolC true [14, 38] [32] 0 1 (by decide))
  have Z4226 := (m.poolC true [14, 41] [16] 1 0 (by decide))
  have Z4234 := (m.poolC true [14, 47] [16] 1 0 (by decide))
  have Z4241 := (m.poolC true [14, 59] [16] 0 0 (by decide))
  have Z4243 := (m.poolC true [14, 59] [32] 0 0 (by decide))
  have Z4246 := (m.poolC true [14, 61] [16] 1 0 (by decide))
  have Z4248 := (m.poolC true [14, 61] [32] 0 1 (by decide))
  have Z4250 := (m.poolC true [14, 62] [16] 1 0 (by decide))
  have Z4254 := (m.poolC true [19, 21] [16] 1 0 (by decide))
  have Z4256 := (m.poolC true [19, 21] [32] 0 1 (by decide))
  have Z4258 := (m.poolC true [19, 22] [16] 1 0 (by decide))
  have Z4260 := (m.poolC true [19, 22] [32] 0 1 (by decide))
  have Z4262 := (m.poolC true [19, 25] [16] 1 0 (by decide))
  have Z4282 := (m.poolC true [19, 38] [16] 1 0 (by decide))
  have Z4284 := (m.poolC true [19, 38] [32] 0 1 (by decide))
  have Z4289 := (m.poolC true [19, 42] [16] 0 0 (by decide))
  have Z4293 := (m.poolC true [19, 47] [16] 0 0 (by decide))
  have Z4298 := (m.poolC true [19, 55] [16] 1 0 (by decide))
  have Z4300 := (m.poolC true [19, 55] [32] 0 1 (by decide))
  have Z4302 := (m.poolC true [19, 59] [16] 1 0 (by decide))
  have Z4303 := (m.poolC true [19, 59] [32] 0 0 (by decide))
  have Z4304 := (m.poolC true [19, 59] [32] 0 1 (by decide))
  have Z4327 := (m.poolC true [21, 31] [32] 0 0 (by decide))
  have Z4328 := (m.poolC true [21, 31] [32] 0 1 (by decide))
  have Z4342 := (m.poolC true [21, 41] [16] 1 0 (by decide))
  have Z4348 := (m.poolC true [21, 42] [32] 0 1 (by decide))
  have Z4358 := (m.poolC true [21, 59] [16] 1 0 (by decide))
  have Z4359 := (m.poolC true [21, 59] [32] 0 0 (by decide))
  have Z4360 := (m.poolC true [21, 59] [32] 0 1 (by decide))
  have Z4364 := (m.poolC true [21, 61] [32] 0 1 (by decide))
  have Z4390 := (m.poolC true [22, 38] [16] 1 0 (by decide))
  have Z4402 := (m.poolC true [22, 47] [16] 1 0 (by decide))
  have Z4410 := (m.poolC true [22, 59] [16] 1 0 (by decide))
  have Z4414 := (m.poolC true [22, 61] [16] 1 0 (by decide))
  have Z4416 := (m.poolC true [22, 61] [32] 0 1 (by decide))
  have Z4442 := (m.poolC true [25, 41] [16] 1 0 (by decide))
  have Z4443 := (m.poolC true [25, 41] [32] 0 0 (by decide))
  have Z4450 := (m.poolC true [25, 47] [16] 1 0 (by decide))
  have Z4457 := (m.poolC true [25, 59] [16] 0 0 (by decide))
  have Z4458 := (m.poolC true [25, 59] [16] 1 0 (by decide))
  have Z4459 := (m.poolC true [25, 59] [32] 0 0 (by decide))
  have Z4460 := (m.poolC true [25, 59] [32] 0 1 (by decide))
  have Z4462 := (m.poolC true [25, 61] [16] 1 0 (by decide))
  have Z4463 := (m.poolC true [25, 61] [32] 0 0 (by decide))
  have Z4467 := (m.poolC true [25, 62] [32] 0 0 (by decide))
  have Z4469 := (m.poolC true [26, 31] [16] 0 0 (by decide))
  have Z4481 := (m.poolC true [26, 38] [16] 0 0 (by decide))
  have Z4486 := (m.poolC true [26, 41] [16] 1 0 (by decide))
  have Z4502 := (m.poolC true [26, 59] [16] 1 0 (by decide))
  have Z4503 := (m.poolC true [26, 59] [32] 0 0 (by decide))
  have Z4504 := (m.poolC true [26, 59] [32] 0 1 (by decide))
  have Z4511 := (m.poolC true [26, 62] [32] 0 0 (by decide))
  have Z4527 := (m.poolC true [31, 41] [32] 0 0 (by decide))
  have Z4531 := (m.poolC true [31, 42] [32] 0 0 (by decide))
  have Z4542 := (m.poolC true [31, 59] [16] 1 0 (by decide))
  have Z4543 := (m.poolC true [31, 59] [32] 0 0 (by decide))
  have Z4547 := (m.poolC true [31, 61] [32] 0 0 (by decide))
  have Z4551 := (m.poolC true [31, 62] [32] 0 0 (by decide))
  have Z4622 := (m.poolC true [38, 41] [16] 1 0 (by decide))
  have Z4625 := (m.poolC true [38, 42] [16] 0 0 (by decide))
  have Z4628 := (m.poolC true [38, 42] [32] 0 1 (by decide))
  have Z4630 := (m.poolC true [38, 47] [16] 1 0 (by decide))
  have Z4633 := (m.poolC true [38, 55] [16] 0 0 (by decide))
  have Z4636 := (m.poolC true [38, 55] [32] 0 1 (by decide))
  have Z4639 := (m.poolC true [38, 59] [32] 0 0 (by decide))
  have Z4640 := (m.poolC true [38, 59] [32] 0 1 (by decide))
  have Z4644 := (m.poolC true [38, 61] [32] 0 1 (by decide))
  have Z4647 := (m.poolC true [38, 62] [32] 0 0 (by decide))
  have Z4651 := (m.poolC true [41, 42] [32] 0 0 (by decide))
  have Z4661 := (m.poolC true [41, 59] [16] 0 0 (by decide))
  have Z4662 := (m.poolC true [41, 59] [16] 1 0 (by decide))
  have Z4663 := (m.poolC true [41, 59] [32] 0 0 (by decide))
  have Z4664 := (m.poolC true [41, 59] [32] 0 1 (by decide))
  have Z4666 := (m.poolC true [41, 61] [16] 1 0 (by decide))
  have Z4668 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4670 := (m.poolC true [41, 62] [16] 1 0 (by decide))
  have Z4682 := (m.poolC true [42, 59] [16] 1 0 (by decide))
  have Z4683 := (m.poolC true [42, 59] [32] 0 0 (by decide))
  have Z4684 := (m.poolC true [42, 59] [32] 0 1 (by decide))
  have Z4699 := (m.poolC true [47, 59] [32] 0 0 (by decide))
  have Z4700 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4702 := (m.poolC true [47, 61] [16] 1 0 (by decide))
  have Z4706 := (m.poolC true [47, 62] [16] 1 0 (by decide))
  have Z4710 := (m.poolC true [55, 59] [16] 1 0 (by decide))
  have Z4711 := (m.poolC true [55, 59] [32] 0 0 (by decide))
  have Z4712 := (m.poolC true [55, 59] [32] 0 1 (by decide))
  have Z4714 := (m.poolC true [55, 61] [16] 1 0 (by decide))
  have Z4716 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4722 := (m.poolC true [59, 61] [16] 1 0 (by decide))
  have Z4723 := (m.poolC true [59, 61] [32] 0 0 (by decide))
  have Z4724 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z4726 := (m.poolC true [59, 62] [16] 1 0 (by decide))
  have Z4727 := (m.poolC true [59, 62] [32] 0 0 (by decide))
  have Z4728 := (m.poolC true [59, 62] [32] 0 1 (by decide))
  have Z4730 := (m.poolC true [61, 62] [16] 1 0 (by decide))
  have Z4731 := (m.poolC true [61, 62] [32] 0 0 (by decide))
  have Z4732 := (m.poolC true [61, 62] [32] 0 1 (by decide))
  have Z4752 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [7, 13, 38] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 55] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [7, 13, 59] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 62] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 14, 19] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 14, 21] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [7, 14, 22] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [7, 14, 26] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 31] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [7, 14, 38] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 14, 55] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [7, 14, 59] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 14, 62] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [7, 19, 21] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [7, 19, 22] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [7, 19, 26] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [7, 19, 38] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [7, 19, 41] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [7, 19, 42] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [7, 19, 59] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [7, 19, 61] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [7, 19, 62] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [7, 21, 26] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 21, 41] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [7, 21, 59] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 21, 62] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [7, 22, 26] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [7, 22, 38] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [7, 22, 59] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [7, 22, 61] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [7, 22, 62] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 25, 41] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [7, 25, 59] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [7, 25, 62] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4841 := (m.poolC true [7, 26, 38] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [7, 26, 41] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [7, 26, 55] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [7, 26, 59] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [7, 26, 61] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 26, 62] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [7, 31, 38] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 62] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [7, 38, 41] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [7, 38, 42] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [7, 38, 55] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [7, 38, 59] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [7, 38, 61] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [7, 38, 62] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 41, 55] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [7, 41, 59] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 41, 62] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [7, 42, 59] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [7, 55, 59] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 55, 62] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 59, 61] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 59, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 61, 62] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [13, 14, 19] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [13, 14, 22] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 14, 25] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 14, 26] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 14, 31] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [13, 14, 38] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 14, 41] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 14, 42] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 14, 55] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 14, 59] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 14, 61] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [13, 19, 22] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [13, 19, 42] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 19, 62] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [13, 21, 38] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [13, 22, 26] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [13, 22, 38] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [13, 22, 41] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [13, 22, 42] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [13, 22, 59] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 22, 62] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5119 := (m.poolC true [13, 25, 38] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5124 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z5130 := (m.poolC true [13, 26, 38] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 26, 61] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [13, 38, 41] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [13, 38, 42] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [13, 38, 55] [] 0 0 (by decide))
  have Z5169 := (m.poolC true [13, 38, 59] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [13, 38, 61] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [13, 38, 62] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [13, 42, 61] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [14, 19, 21] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [14, 19, 22] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [14, 19, 26] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [14, 19, 31] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [14, 19, 38] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [14, 19, 42] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 47] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [14, 19, 55] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [14, 19, 59] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [14, 19, 61] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [14, 19, 62] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [14, 21, 22] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [14, 21, 25] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 31] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [14, 21, 38] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [14, 21, 55] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [14, 21, 59] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [14, 22, 31] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [14, 22, 38] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [14, 22, 42] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [14, 22, 55] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [14, 22, 59] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [14, 22, 62] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [14, 25, 31] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [14, 25, 38] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [14, 25, 41] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [14, 25, 42] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 47] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [14, 25, 55] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [14, 25, 59] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [14, 25, 61] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [14, 25, 62] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 26, 31] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [14, 26, 38] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 47] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [14, 26, 55] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [14, 26, 59] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [14, 26, 62] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [14, 31, 38] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [14, 31, 41] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [14, 31, 42] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [14, 31, 55] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [14, 31, 59] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [14, 31, 61] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [14, 31, 62] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [14, 38, 41] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [14, 38, 42] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [14, 38, 55] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [14, 38, 59] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [14, 38, 61] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [14, 38, 62] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [14, 41, 42] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [14, 41, 55] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [14, 41, 59] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [14, 41, 61] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [14, 41, 62] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [14, 42, 55] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [14, 42, 59] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [14, 42, 61] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [14, 42, 62] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [14, 47, 59] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [14, 47, 61] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [14, 47, 62] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [14, 55, 59] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [14, 55, 61] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [14, 59, 61] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [14, 59, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [19, 21, 22] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [19, 21, 38] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [19, 21, 62] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [19, 22, 26] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [19, 22, 31] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [19, 22, 42] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [19, 22, 55] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [19, 22, 59] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [19, 22, 61] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [19, 22, 62] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [19, 25, 38] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [19, 25, 55] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [19, 25, 61] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [19, 25, 62] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [19, 26, 42] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [19, 31, 38] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [19, 31, 42] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [19, 38, 42] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [19, 38, 55] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [19, 38, 59] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [19, 38, 62] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [19, 42, 55] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [19, 42, 61] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [19, 42, 62] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [19, 59, 61] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [21, 22, 25] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [21, 22, 26] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [21, 22, 41] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [21, 22, 42] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [21, 25, 38] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [21, 26, 61] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [21, 38, 41] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [21, 38, 42] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [21, 38, 47] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [21, 38, 55] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [21, 38, 59] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [21, 38, 61] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [21, 38, 62] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [22, 25, 59] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [22, 26, 38] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [22, 26, 55] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [22, 26, 59] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [22, 26, 61] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [22, 26, 62] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [22, 31, 38] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [22, 31, 42] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [22, 31, 59] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [22, 31, 62] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [22, 38, 41] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [22, 38, 42] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [22, 38, 47] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [22, 38, 55] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [22, 38, 59] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [22, 38, 62] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [22, 41, 42] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [22, 41, 59] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [22, 41, 61] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [22, 41, 62] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [22, 42, 47] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [22, 42, 55] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [22, 42, 59] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [22, 42, 61] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [22, 42, 62] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [22, 55, 62] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [22, 59, 61] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [22, 59, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5590 := (m.poolC true [25, 26, 38] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [25, 26, 61] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [25, 31, 38] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [25, 38, 41] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [25, 38, 42] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [25, 38, 55] [] 0 0 (by decide))
  have Z5629 := (m.poolC true [25, 38, 59] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [25, 38, 61] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [25, 38, 62] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [25, 41, 61] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [25, 42, 61] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [25, 59, 61] [] 0 0 (by decide))
  have Z5651 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [26, 31, 38] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [26, 38, 41] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [26, 38, 42] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [26, 38, 47] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [26, 38, 55] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [26, 38, 59] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [26, 38, 61] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [26, 38, 62] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [26, 41, 61] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [26, 59, 61] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [31, 38, 41] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [31, 38, 42] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [31, 38, 55] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [31, 38, 59] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [31, 38, 61] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [31, 38, 62] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [31, 42, 61] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [31, 42, 62] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [31, 61, 62] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [38, 41, 42] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [38, 41, 47] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [38, 41, 55] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [38, 41, 59] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [38, 41, 61] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [38, 41, 62] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [38, 42, 55] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [38, 42, 59] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [38, 42, 61] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [38, 42, 62] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [38, 47, 55] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [38, 47, 59] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [38, 47, 62] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [38, 55, 59] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [38, 55, 62] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [38, 59, 61] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [38, 59, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [38, 61, 62] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [41, 42, 61] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [41, 59, 61] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [42, 55, 61] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [42, 59, 61] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [42, 61, 62] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [59, 61, 62] [] 0 0 (by decide))
  have Z5874 := (m.poolC false [3] [12, 60] 0 1 (by decide))
  have Z5954 := (m.poolC false [3, 5] [12] 1 0 (by decide))
  have Z5958 := (m.poolC false [3, 6] [12] 1 0 (by decide))
  have Z5960 := (m.poolC false [3, 6] [60] 0 1 (by decide))
  have Z5962 := (m.poolC false [3, 9] [12] 1 0 (by decide))
  have Z5964 := (m.poolC false [3, 9] [60] 0 1 (by decide))
  have Z5966 := (m.poolC false [3, 10] [12] 1 0 (by decide))
  have Z5968 := (m.poolC false [3, 10] [60] 0 1 (by decide))
  have Z5970 := (m.poolC false [3, 15] [12] 1 0 (by decide))
  have Z5972 := (m.poolC false [3, 15] [60] 0 1 (by decide))
  have Z5974 := (m.poolC false [3, 17] [12] 1 0 (by decide))
  have Z5976 := (m.poolC false [3, 17] [60] 0 1 (by decide))
  have Z5978 := (m.poolC false [3, 18] [12] 1 0 (by decide))
  have Z5980 := (m.poolC false [3, 18] [60] 0 1 (by decide))
  have Z5986 := (m.poolC false [3, 27] [12] 1 0 (by decide))
  have Z5988 := (m.poolC false [3, 27] [60] 0 1 (by decide))
  have Z5990 := (m.poolC false [3, 33] [12] 1 0 (by decide))
  have Z5994 := (m.poolC false [3, 34] [12] 1 0 (by decide))
  have Z5996 := (m.poolC false [3, 34] [60] 0 1 (by decide))
  have Z5998 := (m.poolC false [3, 39] [12] 1 0 (by decide))
  have Z6000 := (m.poolC false [3, 39] [60] 0 1 (by decide))
  have Z6002 := (m.poolC false [3, 43] [12] 1 0 (by decide))
  have Z6006 := (m.poolC false [3, 51] [12] 1 0 (by decide))
  have Z6008 := (m.poolC false [3, 51] [60] 0 1 (by decide))
  have Z6012 := (m.poolC false [3, 53] [60] 0 1 (by decide))
  have Z6014 := (m.poolC false [3, 54] [12] 1 0 (by decide))
  have Z6016 := (m.poolC false [3, 54] [60] 0 1 (by decide))
  have Z6018 := (m.poolC false [3, 57] [12] 1 0 (by decide))
  have Z6020 := (m.poolC false [3, 57] [60] 0 1 (by decide))
  have Z6022 := (m.poolC false [3, 58] [12] 1 0 (by decide))
  have Z6024 := (m.poolC false [3, 58] [60] 0 1 (by decide))
  have Z6026 := (m.poolC false [3, 63] [12] 1 0 (by decide))
  have Z6030 := (m.poolC false [5, 6] [12] 1 0 (by decide))
  have Z6034 := (m.poolC false [5, 9] [12] 1 0 (by decide))
  have Z6036 := (m.poolC false [5, 9] [60] 0 1 (by decide))
  have Z6038 := (m.poolC false [5, 10] [12] 1 0 (by decide))
  have Z6042 := (m.poolC false [5, 15] [12] 1 0 (by decide))
  have Z6046 := (m.poolC false [5, 17] [12] 1 0 (by decide))
  have Z6050 := (m.poolC false [5, 18] [12] 1 0 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6058 := (m.poolC false [5, 27] [12] 1 0 (by decide))
  have Z6060 := (m.poolC false [5, 27] [60] 0 1 (by decide))
  have Z6062 := (m.poolC false [5, 33] [12] 1 0 (by decide))
  have Z6066 := (m.poolC false [5, 34] [12] 1 0 (by decide))
  have Z6068 := (m.poolC false [5, 34] [60] 0 1 (by decide))
  have Z6070 := (m.poolC false [5, 39] [12] 1 0 (by decide))
  have Z6074 := (m.poolC false [5, 43] [12] 1 0 (by decide))
  have Z6078 := (m.poolC false [5, 51] [12] 1 0 (by decide))
  have Z6080 := (m.poolC false [5, 51] [60] 0 1 (by decide))
  have Z6086 := (m.poolC false [5, 54] [12] 1 0 (by decide))
  have Z6088 := (m.poolC false [5, 54] [60] 0 1 (by decide))
  have Z6090 := (m.poolC false [5, 57] [12] 1 0 (by decide))
  have Z6092 := (m.poolC false [5, 57] [60] 0 1 (by decide))
  have Z6094 := (m.poolC false [5, 58] [12] 1 0 (by decide))
  have Z6096 := (m.poolC false [5, 58] [60] 0 1 (by decide))
  have Z6106 := (m.poolC false [6, 10] [12] 1 0 (by decide))
  have Z6108 := (m.poolC false [6, 10] [60] 0 1 (by decide))
  have Z6110 := (m.poolC false [6, 15] [12] 1 0 (by decide))
  have Z6112 := (m.poolC false [6, 15] [60] 0 1 (by decide))
  have Z6114 := (m.poolC false [6, 17] [12] 1 0 (by decide))
  have Z6118 := (m.poolC false [6, 18] [12] 1 0 (by decide))
  have Z6120 := (m.poolC false [6, 18] [60] 0 1 (by decide))
  have Z6130 := (m.poolC false [6, 33] [12] 1 0 (by decide))
  have Z6134 := (m.poolC false [6, 34] [12] 1 0 (by decide))
  have Z6136 := (m.poolC false [6, 34] [60] 0 1 (by decide))
  have Z6138 := (m.poolC false [6, 39] [12] 1 0 (by decide))
  have Z6142 := (m.poolC false [6, 43] [12] 1 0 (by decide))
  have Z6144 := (m.poolC false [6, 43] [60] 0 1 (by decide))
  have Z6146 := (m.poolC false [6, 51] [12] 1 0 (by decide))
  have Z6148 := (m.poolC false [6, 51] [60] 0 1 (by decide))
  have Z6154 := (m.poolC false [6, 54] [12] 1 0 (by decide))
  have Z6156 := (m.poolC false [6, 54] [60] 0 1 (by decide))
  have Z6162 := (m.poolC false [6, 58] [12] 1 0 (by decide))
  have Z6164 := (m.poolC false [6, 58] [60] 0 1 (by decide))
  have Z6170 := (m.poolC false [9, 10] [12] 1 0 (by decide))
  have Z6174 := (m.poolC false [9, 15] [12] 1 0 (by decide))
  have Z6178 := (m.poolC false [9, 17] [12] 1 0 (by decide))
  have Z6182 := (m.poolC false [9, 18] [12] 1 0 (by decide))
  have Z6184 := (m.poolC false [9, 18] [60] 0 1 (by decide))
  have Z6190 := (m.poolC false [9, 27] [12] 1 0 (by decide))
  have Z6194 := (m.poolC false [9, 33] [12] 1 0 (by decide))
  have Z6198 := (m.poolC false [9, 34] [12] 1 0 (by decide))
  have Z6200 := (m.poolC false [9, 34] [60] 0 1 (by decide))
  have Z6202 := (m.poolC false [9, 39] [12] 1 0 (by decide))
  have Z6206 := (m.poolC false [9, 43] [12] 1 0 (by decide))
  have Z6210 := (m.poolC false [9, 51] [12] 1 0 (by decide))
  have Z6216 := (m.poolC false [9, 53] [60] 0 1 (by decide))
  have Z6218 := (m.poolC false [9, 54] [12] 1 0 (by decide))
  have Z6228 := (m.poolC false [9, 58] [60] 0 1 (by decide))
  have Z6234 := (m.poolC false [10, 15] [12] 1 0 (by decide))
  have Z6236 := (m.poolC false [10, 15] [60] 0 1 (by decide))
  have Z6238 := (m.poolC false [10, 17] [12] 1 0 (by decide))
  have Z6242 := (m.poolC false [10, 18] [12] 1 0 (by decide))
  have Z6244 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6254 := (m.poolC false [10, 33] [12] 1 0 (by decide))
  have Z6258 := (m.poolC false [10, 34] [12] 1 0 (by decide))
  have Z6260 := (m.poolC false [10, 34] [60] 0 1 (by decide))
  have Z6262 := (m.poolC false [10, 39] [12] 1 0 (by decide))
  have Z6270 := (m.poolC false [10, 51] [12] 1 0 (by decide))
  have Z6278 := (m.poolC false [10, 54] [12] 1 0 (by decide))
  have Z6282 := (m.poolC false [10, 57] [12] 1 0 (by decide))
  have Z6294 := (m.poolC false [15, 17] [12] 1 0 (by decide))
  have Z6296 := (m.poolC false [15, 17] [60] 0 1 (by decide))
  have Z6298 := (m.poolC false [15, 18] [12] 1 0 (by decide))
  have Z6300 := (m.poolC false [15, 18] [60] 0 1 (by decide))
  have Z6306 := (m.poolC false [15, 27] [12] 1 0 (by decide))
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
  have Z6324 := (m.poolC false [15, 43] [60] 0 1 (by decide))
  have Z6326 := (m.poolC false [15, 51] [12] 1 0 (by decide))
  have Z6328 := (m.poolC false [15, 51] [60] 0 1 (by decide))
  have Z6330 := (m.poolC false [15, 53] [12] 1 0 (by decide))
  have Z6332 := (m.poolC false [15, 53] [60] 0 1 (by decide))
  have Z6334 := (m.poolC false [15, 54] [12] 1 0 (by decide))
  have Z6336 := (m.poolC false [15, 54] [60] 0 1 (by decide))
  have Z6341 := (m.poolC false [15, 58] [12] 0 0 (by decide))
  have Z6342 := (m.poolC false [15, 58] [12] 1 0 (by decide))
  have Z6343 := (m.poolC false [15, 58] [60] 0 0 (by decide))
  have Z6344 := (m.poolC false [15, 58] [60] 0 1 (by decide))
  have Z6346 := (m.poolC false [15, 63] [12] 1 0 (by decide))
  have Z6348 := (m.poolC false [15, 63] [60] 0 1 (by decide))
  have Z6350 := (m.poolC false [17, 18] [12] 1 0 (by decide))
  have Z6352 := (m.poolC false [17, 18] [60] 0 1 (by decide))
  have Z6358 := (m.poolC false [17, 27] [12] 1 0 (by decide))
  have Z6362 := (m.poolC false [17, 33] [12] 1 0 (by decide))
  have Z6366 := (m.poolC false [17, 34] [12] 1 0 (by decide))
  have Z6368 := (m.poolC false [17, 34] [60] 0 1 (by decide))
  have Z6378 := (m.poolC false [17, 51] [12] 1 0 (by decide))
  have Z6380 := (m.poolC false [17, 51] [60] 0 1 (by decide))
  have Z6386 := (m.poolC false [17, 54] [12] 1 0 (by decide))
  have Z6388 := (m.poolC false [17, 54] [60] 0 1 (by decide))
  have Z6394 := (m.poolC false [17, 58] [12] 1 0 (by decide))
  have Z6398 := (m.poolC false [17, 63] [12] 1 0 (by decide))
  have Z6408 := (m.poolC false [18, 27] [60] 0 1 (by decide))
  have Z6410 := (m.poolC false [18, 33] [12] 1 0 (by decide))
  have Z6414 := (m.poolC false [18, 34] [12] 1 0 (by decide))
  have Z6416 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6418 := (m.poolC false [18, 39] [12] 1 0 (by decide))
  have Z6422 := (m.poolC false [18, 43] [12] 1 0 (by decide))
  have Z6424 := (m.poolC false [18, 43] [60] 0 1 (by decide))
  have Z6426 := (m.poolC false [18, 51] [12] 1 0 (by decide))
  have Z6428 := (m.poolC false [18, 51] [60] 0 1 (by decide))
  have Z6432 := (m.poolC false [18, 53] [60] 0 1 (by decide))
  have Z6434 := (m.poolC false [18, 54] [12] 1 0 (by decide))
  have Z6436 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6438 := (m.poolC false [18, 57] [12] 1 0 (by decide))
  have Z6440 := (m.poolC false [18, 57] [60] 0 1 (by decide))
  have Z6442 := (m.poolC false [18, 58] [12] 1 0 (by decide))
  have Z6444 := (m.poolC false [18, 58] [60] 0 1 (by decide))
  have Z6494 := (m.poolC false [27, 33] [12] 1 0 (by decide))
  have Z6498 := (m.poolC false [27, 34] [12] 1 0 (by decide))
  have Z6500 := (m.poolC false [27, 34] [60] 0 1 (by decide))
  have Z6506 := (m.poolC false [27, 43] [12] 1 0 (by decide))
  have Z6510 := (m.poolC false [27, 51] [12] 1 0 (by decide))
  have Z6512 := (m.poolC false [27, 51] [60] 0 1 (by decide))
  have Z6516 := (m.poolC false [27, 53] [60] 0 1 (by decide))
  have Z6518 := (m.poolC false [27, 54] [12] 1 0 (by decide))
  have Z6520 := (m.poolC false [27, 54] [60] 0 1 (by decide))
  have Z6534 := (m.poolC false [33, 34] [12] 1 0 (by decide))
  have Z6538 := (m.poolC false [33, 39] [12] 1 0 (by decide))
  have Z6542 := (m.poolC false [33, 43] [12] 1 0 (by decide))
  have Z6546 := (m.poolC false [33, 51] [12] 1 0 (by decide))
  have Z6554 := (m.poolC false [33, 54] [12] 1 0 (by decide))
  have Z6558 := (m.poolC false [33, 57] [12] 1 0 (by decide))
  have Z6562 := (m.poolC false [33, 58] [12] 1 0 (by decide))
  have Z6570 := (m.poolC false [34, 39] [12] 1 0 (by decide))
  have Z6572 := (m.poolC false [34, 39] [60] 0 1 (by decide))
  have Z6576 := (m.poolC false [34, 43] [60] 0 1 (by decide))
  have Z6578 := (m.poolC false [34, 51] [12] 1 0 (by decide))
  have Z6580 := (m.poolC false [34, 51] [60] 0 1 (by decide))
  have Z6584 := (m.poolC false [34, 53] [60] 0 1 (by decide))
  have Z6586 := (m.poolC false [34, 54] [12] 1 0 (by decide))
  have Z6588 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6592 := (m.poolC false [34, 57] [60] 0 1 (by decide))
  have Z6594 := (m.poolC false [34, 58] [12] 1 0 (by decide))
  have Z6596 := (m.poolC false [34, 58] [60] 0 1 (by decide))
  have Z6602 := (m.poolC false [39, 43] [12] 1 0 (by decide))
  have Z6604 := (m.poolC false [39, 43] [60] 0 1 (by decide))
  have Z6606 := (m.poolC false [39, 51] [12] 1 0 (by decide))
  have Z6608 := (m.poolC false [39, 51] [60] 0 1 (by decide))
  have Z6612 := (m.poolC false [39, 53] [60] 0 1 (by decide))
  have Z6614 := (m.poolC false [39, 54] [12] 1 0 (by decide))
  have Z6616 := (m.poolC false [39, 54] [60] 0 1 (by decide))
  have Z6620 := (m.poolC false [39, 57] [60] 0 1 (by decide))
  have Z6622 := (m.poolC false [39, 58] [12] 1 0 (by decide))
  have Z6636 := (m.poolC false [43, 53] [60] 0 1 (by decide))
  have Z6638 := (m.poolC false [43, 54] [12] 1 0 (by decide))
  have Z6640 := (m.poolC false [43, 54] [60] 0 1 (by decide))
  have Z6656 := (m.poolC false [51, 53] [60] 0 1 (by decide))
  have Z6658 := (m.poolC false [51, 54] [12] 1 0 (by decide))
  have Z6660 := (m.poolC false [51, 54] [60] 0 1 (by decide))
  have Z6664 := (m.poolC false [51, 57] [60] 0 1 (by decide))
  have Z6666 := (m.poolC false [51, 58] [12] 1 0 (by decide))
  have Z6668 := (m.poolC false [51, 58] [60] 0 1 (by decide))
  have Z6676 := (m.poolC false [53, 54] [60] 0 1 (by decide))
  have Z6680 := (m.poolC false [53, 57] [60] 0 1 (by decide))
  have Z6690 := (m.poolC false [54, 57] [12] 1 0 (by decide))
  have Z6694 := (m.poolC false [54, 58] [12] 1 0 (by decide))
  have Z6696 := (m.poolC false [54, 58] [60] 0 1 (by decide))
  have Z6698 := (m.poolC false [54, 63] [12] 1 0 (by decide))
  have Z6704 := (m.poolC false [57, 58] [60] 0 1 (by decide))
  have Z6723 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 6, 15] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 6, 17] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 6, 18] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 6, 27] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 6, 51] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 9, 57] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 10, 53] [] 0 0 (by decide))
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
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 54] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 58] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 63] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 54] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 57] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 58] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 63] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 27, 54] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 63] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 63] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 39, 63] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 51, 54] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 51, 57] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 51, 63] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 54, 63] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 15, 53] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 15, 54] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 15, 58] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 15, 63] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 27, 57] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 43, 63] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [6, 9, 15] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [6, 9, 63] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [6, 10, 15] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [6, 10, 27] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [6, 10, 34] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [6, 10, 43] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [6, 10, 58] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [6, 10, 63] [] 0 0 (by decide))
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
  have Z7082 := (m.poolC false [6, 17, 18] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 17, 34] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [6, 17, 54] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [6, 18, 34] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [6, 18, 39] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [6, 18, 51] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [6, 18, 54] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [6, 18, 63] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [6, 27, 39] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [6, 27, 43] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [6, 27, 53] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [6, 27, 54] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [6, 27, 57] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [6, 33, 63] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [6, 34, 43] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [6, 34, 58] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [6, 43, 54] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [6, 43, 58] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [6, 43, 63] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [6, 51, 53] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [6, 53, 57] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [6, 54, 63] [] 0 0 (by decide))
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
  have Z7204 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7210 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [9, 27, 53] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [9, 33, 57] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [9, 39, 57] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [9, 43, 57] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [9, 53, 57] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [10, 15, 17] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [10, 15, 18] [] 0 0 (by decide))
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
  have Z7307 := (m.poolC false [10, 17, 18] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [10, 17, 51] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7324 := (m.poolC false [10, 18, 39] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [10, 27, 58] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [10, 33, 43] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [10, 33, 58] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7363 := (m.poolC false [10, 34, 43] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [10, 34, 58] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [10, 39, 53] [] 0 0 (by decide))
  have Z7374 := (m.poolC false [10, 39, 57] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [10, 39, 58] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [10, 43, 51] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [10, 51, 58] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [10, 54, 58] [] 0 0 (by decide))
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
  have Z7413 := (m.poolC false [15, 18, 33] [] 0 0 (by decide))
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
  have Z7449 := (m.poolC false [15, 33, 54] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 33, 57] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 33, 58] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 33, 63] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [15, 34, 53] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 34, 54] [] 0 0 (by decide))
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
  have Z7490 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [17, 18, 57] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 58] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 63] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 27, 54] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 34, 54] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [17, 43, 63] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [17, 51, 54] [] 0 0 (by decide))
  have Z7554 := (m.poolC false [17, 51, 57] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [17, 51, 63] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 34, 54] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 34, 63] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7606 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [18, 39, 54] [] 0 0 (by decide))
  have Z7610 := (m.poolC false [18, 39, 58] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [18, 39, 63] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 43, 57] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [18, 43, 58] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [18, 43, 63] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [18, 51, 53] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 51, 63] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [18, 54, 63] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [27, 33, 53] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [27, 33, 57] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [27, 34, 53] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [27, 34, 57] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [27, 34, 58] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [27, 39, 53] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [27, 39, 54] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [27, 39, 57] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [27, 39, 58] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [27, 39, 63] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [27, 43, 54] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [27, 43, 57] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [27, 43, 58] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [27, 43, 63] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [27, 51, 54] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [27, 51, 57] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [27, 53, 63] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [27, 58, 63] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 58] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [33, 39, 54] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [33, 39, 57] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [33, 43, 58] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 43, 63] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [33, 51, 54] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 51, 63] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [34, 39, 58] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [34, 43, 54] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [34, 43, 58] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [34, 43, 63] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [34, 51, 53] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [34, 51, 58] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [34, 53, 57] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [34, 54, 63] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [39, 43, 53] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [39, 43, 54] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [39, 43, 57] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [39, 43, 58] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [39, 43, 63] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [39, 51, 54] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [39, 51, 57] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [39, 51, 63] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [39, 53, 54] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [39, 53, 57] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [39, 53, 63] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [39, 54, 58] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [39, 54, 63] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [43, 51, 58] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [43, 54, 58] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [43, 54, 63] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [43, 57, 63] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [43, 58, 63] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [51, 53, 54] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [51, 53, 57] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [51, 53, 63] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [53, 54, 57] [] 0 0 (by decide))
  intro h8 h12 h16 h24 h60 h64 h76 h80 h84 h88 h100 h102 h103 h104 h124 h127
  have u8 := negOk (f:=f) (i:=8) (fun eq => h8 ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mp eq))
  have u12 := posOk (f:=f) (i:=12) ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mpr h12)
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u24 := posOk (f:=f) (i:=24) ((cell (p:=z) (x:=23) (s:=0) (by decide) (by decide)).mpr h24)
  have u60 := negOk (f:=f) (i:=60) (fun eq => h60 ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := posOk (f:=f) (i:=100) ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mpr h100)
  have u102 := posOk (f:=f) (i:=102) ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mpr h102)
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u29 := Z1466
  have u93 := Z1467
  have u36 := (R u100 Z1818 100)
  have u38 := (R u102 Z1924 102)
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have good : Claims4 f s38406 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3718,Z7091,(R u1 Z3 1)⟩,⟨Z934,(R (R (R Z4846 u8 8) u60 60) u124 124),Z7828,Z934⟩,⟨Z1712,Z5438,Z1712,Z1712⟩,⟨(R u49 Z2590 49),Z6096,(R u49 Z2590 49),(R u49 Z2590 49)⟩⟩,⟨⟨(R u65 Z130 65),(R Z3992 u8 8),Z7346,(R u65 Z130 65)⟩,⟨Z1148,Z5109,Z1148,Z1148⟩,⟨(R (R Z2051 u36 36) u38 38),Z5577,(R (R Z2051 u36 36) u38 38),(R (R Z2051 u36 36) u38 38)⟩,⟨(R Z2836 u103 103),(R (R Z6328 u16 16) u80 80),(R Z2836 u103 103),(R Z2836 u103 103)⟩⟩,⟨⟨(R (R (R Z403 u80 80) u88 88) u104 104),(R (R (R Z4304 u60 60) u84 84) u124 124),(R (R Z7457 u16 16) u80 80),(R (R (R Z403 u80 80) u88 88) u104 104)⟩,⟨Z1352,Z5209,Z1352,Z1352⟩,⟨(R u12 Z2249 12),(R (R Z5702 u60 60) u124 124),(R u12 Z2249 12),(R u12 Z2249 12)⟩,⟨(R Z3051 u127 127),Z6594,(R Z3051 u127 127),(R Z3051 u127 127)⟩⟩,⟨⟨(R u12 Z580 12),(R (R Z4712 u60 60) u124 124),Z7616,(R u12 Z580 12)⟩,⟨(R u93 Z1493 93),(R (R (R Z5324 u60 60) u84 84) u124 124),(R u93 Z1493 93),(R u93 Z1493 93)⟩,⟨(R (R Z2459 u16 16) u64 64),(R (R Z5860 u60 60) u124 124),(R (R Z2459 u16 16) u64 64),(R (R Z2459 u16 16) u64 64)⟩,⟨Z3452,Z6807,Z3452,Z3452⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3767,(R Z7157 u64 64),(R u65 Z28 65)⟩,⟨(R u24 Z990 24),(R (R (R Z4886 u8 8) u60 60) u124 124),(R u24 Z990 24),(R u24 Z990 24)⟩,⟨(R u100 Z1799 100),(R Z5484 u103 103),(R u100 Z1799 100),(R u100 Z1799 100)⟩,⟨(R Z2651 u36 36),Z6154,(R Z2651 u36 36),(R Z2651 u36 36)⟩⟩,⟨⟨Z244,(R (R (R Z4040 u8 8) u60 60) u124 124),Z7386,Z244⟩,⟨(R Z1197 u88 88),(R Z5130 u103 103),(R Z1197 u88 88),(R Z1197 u88 88)⟩,⟨Z2151,Z5602,Z2151,Z2151⟩,⟨Z2868,Z6368,Z2868,Z2868⟩⟩,⟨⟨Z465,Z4450,(R (R Z7474 u16 16) u80 80),Z465⟩,⟨Z1385,Z5242,Z1385,Z1385⟩,⟨(R u109 Z2316 109),Z5738,(R u109 Z2316 109),(R u109 Z2316 109)⟩,⟨Z3207,Z6660,Z3207,Z3207⟩⟩,⟨⟨(R u109 (R u93 Z664 93) 109),(R (R Z4760 u8 8) u103 103),(R Z7709 u104 104),(R u109 (R u93 Z664 93) 109)⟩,⟨(R u29 Z1509 29),(R (R Z5351 u84 84) u127 127),(R u29 Z1509 29),(R u29 Z1509 29)⟩,⟨(R u49 Z2505 49),Z5966,(R u49 Z2505 49),(R u49 Z2505 49)⟩,⟨Z3500,(R Z6847 u64 64),Z3500,Z3500⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3830,(R (R Z7200 u16 16) u80 80),(R u1 Z45 1)⟩,⟨(R u24 Z1006 24),(R Z5065 u103 103),(R u24 Z1006 24),(R u24 Z1006 24)⟩,⟨(R (R u100 Z1866 100) u104 104),(R (R Z5518 u60 60) u124 124),(R (R u100 Z1866 100) u104 104),(R (R u100 Z1866 100) u104 104)⟩,⟨Z2749,Z6216,Z2749,Z2749⟩⟩,⟨⟨Z290,Z4163,(R (R Z7414 u16 16) u80 80),Z290⟩,⟨(R u24 (R Z1227 u8 8) 24),(R (R Z5171 u103 103) u127 127),(R u24 (R Z1227 u8 8) 24),(R u24 (R Z1227 u8 8) 24)⟩,⟨Z2187,Z5639,Z2187,Z2187⟩,⟨Z2952,Z6432,Z2952,Z2952⟩⟩,⟨⟨(R Z506 u76 76),Z4531,Z7495,(R Z506 u76 76)⟩,⟨Z1410,(R (R Z5265 u60 60) u124 124),Z1410,Z1410⟩,⟨(R u45 Z2335 45),(R Z5819 u103 103),(R u45 Z2335 45),(R u45 Z2335 45)⟩,⟨(R Z3316 u124 124),Z6742,(R Z3316 u124 124),(R Z3316 u124 124)⟩⟩,⟨⟨(R Z747 u16 16),(R (R Z4785 u8 8) u84 84),(R Z7744 u104 104),(R Z747 u16 16)⟩,⟨(R u29 Z1557 29),(R (R (R (R Z5394 u60 60) u84 84) u103 103) u124 124),(R u29 Z1557 29),(R u29 Z1557 29)⟩,⟨(R u113 Z2521 113),Z6006,(R u113 Z2521 113),(R u113 Z2521 113)⟩,⟨Z3614,(R (R Z6939 u16 16) u80 80),Z3614,Z3614⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3876,(R (R Z7296 u16 16) u80 80),(R u1 Z92 1)⟩,⟨Z1105,(R Z5086 u84 84),Z1105,Z1105⟩,⟨(R (R u102 Z1972 102) u104 104),(R Z5560 u103 103),(R (R u102 Z1972 102) u104 104),(R (R u102 Z1972 102) u104 104)⟩,⟨(R u102 Z2776 102),(R (R Z6296 u16 16) u80 80),(R u102 Z2776 102),(R u102 Z2776 102)⟩⟩,⟨⟨Z329,Z4246,(R (R Z7441 u16 16) u80 80),Z329⟩,⟨Z1329,(R Z5189 u127 127),Z1329,Z1329⟩,⟨Z2222,(R (R Z5660 u60 60) u124 124),Z2222,Z2222⟩,⟨(R Z2996 u124 124),Z6534,(R Z2996 u124 124),(R Z2996 u124 124)⟩⟩,⟨⟨Z555,(R (R Z4661 u60 60) u124 124),Z7553,Z555⟩,⟨(R (R (R Z1463 u76 76) u84 84) u124 124),Z5301,(R (R (R Z1463 u76 76) u84 84) u124 124),(R (R (R Z1463 u76 76) u84 84) u124 124)⟩,⟨(R u45 Z2385 45),(R (R Z5837 u103 103) u127 127),(R u45 Z2385 45),(R u45 Z2385 45)⟩,⟨Z3357,(R (R Z6787 u16 16) u80 80),Z3357,Z3357⟩⟩,⟨⟨(R u113 (R u65 Z866 65) 113),(R Z4811 u8 8),(R Z7797 u104 104),(R u113 (R u65 Z866 65) 113)⟩,⟨Z1639,(R Z5413 u84 84),Z1639,Z1639⟩,⟨(R u113 Z2553 113),Z6050,(R u113 Z2553 113),(R u113 Z2553 113)⟩,⟨Z3649,Z7066,Z3649,Z3649⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z8 1),Z3733,Z7103,(R u1 Z8 1)⟩,⟨Z958,(R Z4852 u8 8),Z7833,Z958⟩,⟨(R Z1736 u36 36),(R Z5442 u127 127),(R Z1736 u36 36),(R Z1736 u36 36)⟩,⟨(R u113 Z2604 113),(R (R Z6112 u16 16) u80 80),(R u113 Z2604 113),(R u113 Z2604 113)⟩⟩,⟨⟨(R (R Z164 u8 8) u36 36),(R Z4006 u8 8),(R Z7354 u104 104),(R (R Z164 u8 8) u36 36)⟩,⟨(R u24 Z1158 24),Z5113,(R u24 Z1158 24),(R u24 Z1158 24)⟩,⟨(R u45 Z2084 45),(R Z5583 u127 127),(R u45 Z2084 45),(R u45 Z2084 45)⟩,⟨Z2840,(R (R Z6336 u16 16) u80 80),Z2840,Z2840⟩⟩,⟨⟨(R u1 Z408 1),Z4348,(R (R (R Z7462 u16 16) u80 80) u104 104),(R u1 Z408 1)⟩,⟨Z1356,(R (R Z5219 u60 60) u124 124),Z1356,Z1356⟩,⟨(R u100 Z2273 100),(R Z5725 u103 103),(R u100 Z2273 100),(R u100 Z2273 100)⟩,⟨(R u45 (R u29 Z3125 29) 45),(R Z6606 u104 104),(R u45 (R u29 Z3125 29) 45),(R u45 (R u29 Z3125 29) 45)⟩⟩,⟨⟨(R (R u12 Z587 12) u16 16),(R (R Z4723 u60 60) u124 124),(R Z7629 u64 64),(R (R u12 Z587 12) u16 16)⟩,⟨(R u93 Z1497 93),(R Z5334 u84 84),(R u93 Z1497 93),(R u93 Z1497 93)⟩,⟨Z2473,(R Z5865 u127 127),Z2473,Z2473⟩,⟨Z3460,Z6812,Z3460,Z3460⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3794,(R (R Z7173 u16 16) u80 80),(R u65 Z32 65)⟩,⟨(R u24 Z994 24),(R (R (R Z4895 u8 8) u60 60) u124 124),(R u24 Z994 24),(R u24 Z994 24)⟩,⟨(R Z1817 u103 103),Z5488,(R Z1817 u103 103),(R Z1817 u103 103)⟩,⟨(R u100 Z2660 100),Z6170,(R u100 Z2660 100),(R u100 Z2660 100)⟩⟩,⟨⟨(R (R Z273 u8 8) u38 38),(R (R Z4046 u8 8) u127 127),(R (R Z7401 u16 16) u80 80),(R (R Z273 u8 8) u38 38)⟩,⟨(R u24 Z1202 24),Z5136,(R u24 Z1202 24),(R u24 Z1202 24)⟩,⟨Z2159,(R Z5607 u127 127),Z2159,Z2159⟩,⟨(R (R Z2890 u88 88) u104 104),Z6388,(R (R Z2890 u88 88) u104 104),(R (R Z2890 u88 88) u104 104)⟩⟩,⟨⟨(R u12 Z474 12),(R (R Z4460 u60 60) u124 124),(R (R Z7479 u16 16) u80 80),(R u12 Z474 12)⟩,⟨Z1391,(R Z5246 u127 127),Z1391,Z1391⟩,⟨(R u109 Z2320 109),(R Z5742 u127 127),(R u109 Z2320 109),(R u109 Z2320 109)⟩,⟨(R Z3234 u64 64),Z6676,(R Z3234 u64 64),(R Z3234 u64 64)⟩⟩,⟨⟨(R Z693 u16 16),(R Z4766 u8 8),Z7714,(R Z693 u16 16)⟩,⟨(R u93 Z1529 93),(R Z5359 u84 84),(R u93 Z1529 93),(R u93 Z1529 93)⟩,⟨(R u113 Z2509 113),Z5974,(R u113 Z2509 113),(R u113 Z2509 113)⟩,⟨Z3540,(R Z6857 u104 104),Z3540,Z3540⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3848,Z7212,(R u65 Z65 65)⟩,⟨Z1042,Z5069,Z1042,Z1042⟩,⟨(R (R u100 Z1870 100) u104 104),(R (R Z5529 u60 60) u124 124),(R (R u100 Z1870 100) u104 104),(R (R u100 Z1870 100) u104 104)⟩,⟨(R Z2758 u38 38),(R (R Z6236 u16 16) u80 80),(R Z2758 u38 38),(R Z2758 u38 38)⟩⟩,⟨⟨Z294,(R (R Z4178 u60 60) u124 124),(R (R Z7418 u16 16) u80 80),Z294⟩,⟨Z1278,(R (R Z5175 u60 60) u124 124),Z1278,Z1278⟩,⟨Z2197,(R (R Z5644 u60 60) u124 124),Z2197,Z2197⟩,⟨(R Z2970 u60 60),Z6440,(R Z2970 u60 60),(R Z2970 u60 60)⟩⟩,⟨⟨Z510,(R Z4551 u127 127),(R Z7500 u64 64),Z510⟩,⟨Z1414,(R Z5286 u103 103),Z1414,Z1414⟩,⟨(R u109 (R u102 Z2357 102) 109),(R Z5824 u103 103),(R u109 (R u102 Z2357 102) 109),(R u109 (R u102 Z2357 102) 109)⟩,⟨Z3321,(R (R Z6764 u16 16) u80 80),Z3321,Z3321⟩⟩,⟨⟨Z768,(R (R Z4792 u8 8) u84 84),Z7755,Z768⟩,⟨(R u29 Z1568 29),(R Z5399 u84 84),(R u29 Z1568 29),(R u29 Z1568 29)⟩,⟨(R u49 Z2525 49),Z6016,(R u49 Z2525 49),(R u49 Z2525 49)⟩,⟨Z3619,(R (R Z6944 u16 16) u80 80),Z3619,Z3619⟩⟩⟩,⟨⟨⟨(R u1 Z102 1),Z3881,(R (R Z7300 u16 16) u80 80),(R u1 Z102 1)⟩,⟨Z1127,Z5090,Z1127,Z1127⟩,⟨(R (R u102 Z1976 102) u104 104),(R (R Z5565 u103 103) u127 127),(R (R u102 Z1976 102) u104 104),(R (R u102 Z1976 102) u104 104)⟩,⟨Z2782,(R (R Z6309 u16 16) u80 80),Z2782,Z2782⟩⟩,⟨⟨Z340,(R Z4256 u84 84),(R (R (R Z7445 u16 16) u80 80) u104 104),Z340⟩,⟨Z1336,(R Z5193 u84 84),Z1336,Z1336⟩,⟨Z2230,(R Z5681 u103 103),Z2230,Z2230⟩,⟨Z3011,Z6554,Z3011,Z3011⟩⟩,⟨⟨(R Z559 u76 76),Z4666,Z7582,(R Z559 u76 76)⟩,⟨(R u29 Z1473 29),(R Z5306 u127 127),(R u29 Z1473 29),(R u29 Z1473 29)⟩,⟨(R u45 Z2395 45),(R Z5842 u127 127),(R u45 Z2395 45),(R u45 Z2395 45)⟩,⟨Z3373,(R (R Z6791 u16 16) u80 80),Z3373,Z3373⟩⟩,⟨⟨Z883,(R (R Z4818 u8 8) u103 103),(R Z7801 u104 104),Z883⟩,⟨(R Z1655 u80 80),Z5418,(R Z1655 u80 80),(R Z1655 u80 80)⟩,⟨(R u113 Z2557 113),Z6062,(R u113 Z2557 113),(R u113 Z2557 113)⟩,⟨Z3688,(R (R Z7071 u16 16) u80 80),Z3688,Z3688⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3741,Z7123,(R u65 Z20 65)⟩,⟨Z979,(R (R Z4858 u8 8) u127 127),Z979,Z979⟩,⟨(R u100 Z1753 100),(R Z5453 u127 127),(R u100 Z1753 100),(R u100 Z1753 100)⟩,⟨(R u113 Z2614 113),Z6130,(R u113 Z2614 113),(R u113 Z2614 113)⟩⟩,⟨⟨Z194,(R (R Z4020 u8 8) u103 103),Z7363,Z194⟩,⟨Z1187,(R Z5119 u103 103),Z1187,Z1187⟩,⟨(R u109 Z2116 109),(R Z5590 u103 103),(R u109 Z2116 109),(R u109 Z2116 109)⟩,⟨Z2846,(R (R Z6344 u16 16) u80 80),Z2846,Z2846⟩⟩,⟨⟨(R u65 Z441 65),Z4364,(R (R (R Z7466 u16 16) u80 80) u104 104),(R u65 Z441 65)⟩,⟨Z1360,Z5229,Z1360,Z1360⟩,⟨(R u45 Z2298 45),(R Z5730 u103 103),(R u45 Z2298 45),(R u45 Z2298 45)⟩,⟨Z3158,(R Z6616 u104 104),Z3158,Z3158⟩⟩,⟨⟨(R (R u12 Z591 12) u16 16),(R (R (R Z4728 u60 60) u124 124) u127 127),Z7699,(R (R u12 Z591 12) u16 16)⟩,⟨(R u29 Z1501 29),(R Z5338 u84 84),(R u29 Z1501 29),(R u29 Z1501 29)⟩,⟨(R (R Z2485 u80 80) u104 104),(R (R (R Z5870 u60 60) u124 124) u127 127),(R (R Z2485 u80 80) u104 104),(R (R Z2485 u80 80) u104 104)⟩,⟨Z3465,Z6816,Z3465,Z3465⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3806,(R (R Z7192 u16 16) u80 80),(R u1 Z37 1)⟩,⟨Z998,(R (R (R Z4901 u8 8) u60 60) u124 124),Z998,Z998⟩,⟨(R u100 Z1852 100),Z5495,(R u100 Z1852 100),(R u100 Z1852 100)⟩,⟨Z2705,Z6184,Z2705,Z2705⟩⟩,⟨⟨(R u102 Z282 102),Z4132,(R (R Z7405 u16 16) u80 80),(R u102 Z282 102)⟩,⟨(R u24 Z1208 24),(R (R Z5145 u60 60) u124 124),(R u24 Z1208 24),(R u24 Z1208 24)⟩,⟨Z2176,(R (R (R Z5629 u60 60) u103 103) u124 124),Z2176,Z2176⟩,⟨(R u49 Z2907 49),Z6410,(R u49 Z2907 49),(R u49 Z2907 49)⟩⟩,⟨⟨Z484,Z4469,(R (R Z7484 u16 16) u80 80),Z484⟩,⟨Z1395,Z5254,Z1395,Z1395⟩,⟨(R u109 Z2324 109),(R (R Z5747 u60 60) u124 124),(R u109 Z2324 109),(R u109 Z2324 109)⟩,⟨Z3305,Z6696,Z3305,Z3305⟩⟩,⟨⟨Z714,(R Z4770 u8 8),Z7718,Z714⟩,⟨(R u93 Z1533 93),(R Z5366 u84 84),(R u93 Z1533 93),(R u93 Z1533 93)⟩,⟨(R u113 Z2513 113),Z5986,(R u113 Z2513 113),(R u113 Z2513 113)⟩,⟨Z3559,Z6870,Z3559,Z3559⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3855,Z7254,(R u65 Z69 65)⟩,⟨(R u93 Z1076 93),(R Z5073 u84 84),(R u93 Z1076 93),(R u93 Z1076 93)⟩,⟨(R u102 Z1956 102),Z5535,(R u102 Z1956 102),(R u102 Z1956 102)⟩,⟨Z2764,Z6254,Z2764,Z2764⟩⟩,⟨⟨Z316,Z4184,(R (R (R Z7422 u16 16) u64 64) u80 80),Z316⟩,⟨(R u93 Z1292 93),Z5179,(R u93 Z1292 93),(R u93 Z1292 93)⟩,⟨Z2206,(R Z5649 u127 127),Z2206,Z2206⟩,⟨Z2982,Z6498,Z2982,Z2982⟩⟩,⟨⟨(R u12 Z518 12),(R Z4630 u103 103),Z7517,(R u12 Z518 12)⟩,⟨(R u12 Z1421 12),(R (R Z5291 u103 103) u127 127),(R u12 Z1421 12),(R u12 Z1421 12)⟩,⟨(R u109 Z2361 109),(R Z5828 u103 103),(R u109 Z2361 109),(R u109 Z2361 109)⟩,⟨Z3331,Z6774,Z3331,Z3331⟩⟩,⟨⟨(R Z773 u80 80),(R (R Z4797 u8 8) u84 84),Z7776,(R Z773 u80 80)⟩,⟨(R u93 Z1582 93),(R (R (R Z5405 u60 60) u84 84) u124 124),(R u93 Z1582 93),(R u93 Z1582 93)⟩,⟨(R u49 Z2529 49),Z6024,(R u49 Z2529 49),(R u49 Z2529 49)⟩,⟨Z3635,(R Z7011 u104 104),Z3635,Z3635⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3885,(R (R Z7305 u16 16) u80 80),(R u65 Z116 65)⟩,⟨Z1139,Z5098,Z1139,Z1139⟩,⟨Z1984,(R (R Z5569 u60 60) u124 124),Z1984,Z1984⟩,⟨Z2797,(R (R Z6314 u16 16) u80 80),Z2797,Z2797⟩⟩,⟨⟨(R Z349 u103 103),(R (R Z4282 u84 84) u103 103),(R (R Z7449 u16 16) u80 80),(R Z349 u103 103)⟩,⟨Z1343,(R (R Z5200 u84 84) u103 103),Z1343,Z1343⟩,⟨Z2237,(R Z5685 u103 103),Z2237,Z2237⟩,⟨(R Z3023 u60 60),(R Z6572 u104 104),(R Z3023 u60 60),(R Z3023 u60 60)⟩⟩,⟨⟨(R Z563 u76 76),(R (R Z4683 u60 60) u124 124),(R Z7604 u64 64),(R Z563 u76 76)⟩,⟨(R u93 Z1485 93),(R (R Z5310 u60 60) u124 124),(R u93 Z1485 93),(R u93 Z1485 93)⟩,⟨(R u109 Z2409 109),(R Z5849 u127 127),(R u109 Z2409 109),(R u109 Z2409 109)⟩,⟨Z3385,Z6797,Z3385,Z3385⟩⟩,⟨⟨Z907,(R (R Z4825 u8 8) u127 127),(R Z7805 u104 104),Z907⟩,⟨(R u49 (R u1 Z1669 1) 49),Z5426,(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u49 Z2576 49),Z6074,(R u49 Z2576 49),(R u49 Z2576 49)⟩,⟨Z3694,(R (R Z7075 u16 16) u80 80),Z3694,Z3694⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3760,Z7138,(R u65 Z24 65)⟩,⟨(R Z984 u84 84),(R (R (R (R Z4880 u8 8) u60 60) u103 103) u124 124),(R Z984 u84 84),(R Z984 u84 84)⟩,⟨(R Z1786 u36 36),Z5462,(R Z1786 u36 36),(R Z1786 u36 36)⟩,⟨Z2626,Z6142,Z2626,Z2626⟩⟩,⟨⟨(R u65 Z226 65),(R Z4035 u8 8),(R Z7372 u104 104),(R u65 Z226 65)⟩,⟨Z1193,(R (R Z5124 u60 60) u124 124),Z1193,Z1193⟩,⟨Z2133,Z5596,Z2133,Z2133⟩,⟨(R u24 Z2853 24),Z6352,(R u24 Z2853 24),(R u24 Z2853 24)⟩⟩,⟨⟨Z455,Z4414,(R (R Z7470 u16 16) u80 80),Z455⟩,⟨Z1376,Z5236,Z1376,Z1376⟩,⟨(R u45 Z2312 45),Z5734,(R u45 Z2312 45),(R u45 Z2312 45)⟩,⟨Z3183,Z6638,Z3183,Z3183⟩⟩,⟨⟨(R u45 (R u29 Z638 29) 45),(R (R Z4752 u8 8) u84 84),(R Z7705 u104 104),(R u45 (R u29 Z638 29) 45)⟩,⟨(R u29 Z1505 29),(R Z5347 u84 84),(R u29 Z1505 29),(R u29 Z1505 29)⟩,⟨(R u49 Z2491 49),Z5958,(R u49 Z2491 49),(R u49 Z2491 49)⟩,⟨Z3491,(R Z6831 u104 104),Z3491,Z3491⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3818,(R (R Z7196 u16 16) u80 80),(R u1 Z41 1)⟩,⟨(R u24 Z1002 24),Z5059,(R u24 Z1002 24),(R u24 Z1002 24)⟩,⟨(R u100 Z1859 100),(R (R Z5503 u60 60) u124 124),(R u100 Z1859 100),(R u100 Z1859 100)⟩,⟨(R u113 Z2720 113),Z6200,(R u113 Z2720 113),(R u113 Z2720 113)⟩⟩,⟨⟨(R u102 Z286 102),Z4147,(R (R Z7409 u16 16) u80 80),(R u102 Z286 102)⟩,⟨(R u24 Z1216 24),(R Z5166 u103 103),(R u24 Z1216 24),(R u24 Z1216 24)⟩,⟨Z2183,Z5633,Z2183,Z2183⟩,⟨(R u113 Z2933 113),Z6422,(R u113 Z2933 113),(R u113 Z2933 113)⟩⟩,⟨⟨Z502,(R (R Z4503 u60 60) u124 124),(R (R (R Z7488 u16 16) u64 64) u80 80),Z502⟩,⟨Z1406,Z5261,Z1406,Z1406⟩,⟨Z2329,(R (R (R Z5751 u60 60) u124 124) u127 127),Z2329,Z2329⟩,⟨(R (R Z3312 u124 124) u127 127),(R (R Z6733 u16 16) u80 80),(R (R Z3312 u124 124) u127 127),(R (R Z3312 u124 124) u127 127)⟩⟩,⟨⟨(R Z721 u80 80),(R Z4780 u8 8),(R Z7732 u64 64),(R Z721 u80 80)⟩,⟨Z1553,(R (R (R Z5370 u60 60) u84 84) u124 124),Z1553,Z1553⟩,⟨(R u113 Z2517 113),Z5996,(R u113 Z2517 113),(R u113 Z2517 113)⟩,⟨Z3575,(R Z6909 u104 104),Z3575,Z3575⟩⟩⟩,⟨⟨⟨Z88,Z3868,Z7275,Z88⟩,⟨Z1091,(R Z5082 u84 84),Z1091,Z1091⟩,⟨(R u102 Z1968 102),(R (R Z5539 u60 60) u124 124),(R u102 Z1968 102),(R u102 Z1968 102)⟩,⟨(R u102 Z2772 102),Z6270,(R u102 Z2772 102),(R u102 Z2772 102)⟩⟩,⟨⟨(R Z321 u8 8),Z4226,(R (R Z7437 u16 16) u80 80),(R Z321 u8 8)⟩,⟨Z1321,(R (R Z5184 u60 60) u124 124),Z1321,Z1321⟩,⟨Z2217,(R Z5655 u103 103),Z2217,Z2217⟩,⟨Z2992,Z6512,Z2992,Z2992⟩⟩,⟨⟨Z531,(R (R (R Z4640 u60 60) u103 103) u124 124),Z7535,Z531⟩,⟨(R u12 Z1430 12),Z5296,(R u12 Z1430 12),(R u12 Z1430 12)⟩,⟨(R u109 Z2365 109),(R Z5833 u103 103),(R u109 Z2365 109),(R u109 Z2365 109)⟩,⟨Z3339,(R (R Z6783 u16 16) u80 80),Z3339,Z3339⟩⟩,⟨⟨(R u49 (R u1 Z840 1) 49),(R Z4802 u8 8),Z7782,(R u49 (R u1 Z840 1) 49)⟩,⟨(R Z1604 u127 127),(R (R (R Z5409 u60 60) u84 84) u124 124),(R Z1604 u127 127),(R Z1604 u127 127)⟩,⟨(R u113 Z2549 113),Z6036,(R u113 Z2549 113),(R u113 Z2549 113)⟩,⟨Z3642,(R (R Z7053 u16 16) u80 80),Z3642,Z3642⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),(R Z3983 u8 8),Z7323,(R u65 Z126 65)⟩,⟨(R Z1144 u88 88),Z5103,(R Z1144 u88 88),(R Z1144 u88 88)⟩,⟨Z1993,Z5573,Z1993,Z1993⟩,⟨Z2817,(R (R Z6321 u16 16) u80 80),Z2817,Z2817⟩⟩,⟨⟨Z380,(R Z4298 u84 84),(R (R (R Z7453 u16 16) u80 80) u104 104),Z380⟩,⟨Z1347,(R (R (R Z5205 u60 60) u84 84) u124 124),Z1347,Z1347⟩,⟨Z2241,Z5694,Z2241,Z2241⟩,⟨(R (R Z3047 u124 124) u127 127),Z6584,(R (R Z3047 u124 124) u127 127),(R (R Z3047 u124 124) u127 127)⟩⟩,⟨⟨(R u12 Z573 12),Z4702,(R Z7610 u104 104),(R u12 Z573 12)⟩,⟨(R u93 Z1489 93),(R Z5314 u84 84),(R u93 Z1489 93),(R u93 Z1489 93)⟩,⟨Z2435,(R (R Z5854 u60 60) u124 124),Z2435,Z2435⟩,⟨Z3434,Z6802,Z3434,Z3434⟩⟩,⟨⟨(R Z930 u84 84),(R Z4838 u8 8),(R (R Z7811 u64 64) u104 104),(R Z930 u84 84)⟩,⟨(R u113 (R u65 Z1695 65) 113),Z5432,(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u49 Z2586 49),Z6088,(R u49 Z2586 49),(R u49 Z2586 49)⟩,⟨Z3707,(R (R Z7080 u16 16) u80 80),Z3707,Z3707⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3719,Z7098,(R u1 Z4 1)⟩,⟨Z936,(R Z4847 u8 8),(R Z7829 u64 64),Z936⟩,⟨(R (R Z1733 u36 36) u38 38),Z5439,(R (R Z1733 u36 36) u38 38),(R (R Z1733 u36 36) u38 38)⟩,⟨(R u49 Z2591 49),Z6106,(R u49 Z2591 49),(R u49 Z2591 49)⟩⟩,⟨⟨Z139,(R Z3994 u8 8),Z7347,Z139⟩,⟨(R u24 Z1149 24),Z5110,(R u24 Z1149 24),(R u24 Z1149 24)⟩,⟨(R (R (R Z2052 u8 8) u36 36) u38 38),(R (R Z5578 u60 60) u124 124),(R (R (R Z2052 u8 8) u36 36) u38 38),(R (R (R Z2052 u8 8) u36 36) u38 38)⟩,⟨(R (R Z2837 u103 103) u127 127),(R (R Z6330 u16 16) u80 80),(R (R Z2837 u103 103) u127 127),(R (R Z2837 u103 103) u127 127)⟩⟩,⟨⟨(R (R (R Z404 u80 80) u88 88) u104 104),Z4327,(R (R Z7459 u16 16) u80 80),(R (R (R Z404 u80 80) u88 88) u104 104)⟩,⟨Z1353,Z5211,Z1353,Z1353⟩,⟨(R u12 Z2255 12),(R Z5704 u127 127),(R u12 Z2255 12),(R u12 Z2255 12)⟩,⟨Z3105,Z6596,Z3105,Z3105⟩⟩,⟨⟨(R u12 Z581 12),Z4714,(R Z7617 u64 64),(R u12 Z581 12)⟩,⟨(R u93 Z1494 93),(R (R Z5326 u84 84) u127 127),(R u93 Z1494 93),(R u93 Z1494 93)⟩,⟨(R (R Z2460 u16 16) u64 64),(R (R (R Z5861 u60 60) u124 124) u127 127),(R (R Z2460 u16 16) u64 64),(R (R Z2460 u16 16) u64 64)⟩,⟨Z3454,Z6809,Z3454,Z3454⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3771,Z7158,(R u65 Z29 65)⟩,⟨Z991,(R Z4887 u8 8),Z991,Z991⟩,⟨(R u100 Z1800 100),(R (R (R Z5485 u60 60) u103 103) u124 124),(R u100 Z1800 100),(R u100 Z1800 100)⟩,⟨(R (R Z2652 u36 36) u60 60),Z6156,(R (R Z2652 u36 36) u60 60),(R (R Z2652 u36 36) u60 60)⟩⟩,⟨⟨Z247,(R Z4042 u8 8),Z7393,Z247⟩,⟨(R Z1198 u88 88),Z5132,(R Z1198 u88 88),(R Z1198 u88 88)⟩,⟨Z2152,Z5603,Z2152,Z2152⟩,⟨Z2871,Z6378,Z2871,Z2871⟩⟩,⟨⟨(R u12 Z470 12),(R (R Z4457 u60 60) u124 124),(R (R Z7475 u16 16) u80 80),(R u12 Z470 12)⟩,⟨Z1388,Z5243,Z1388,Z1388⟩,⟨(R u109 Z2317 109),Z5739,(R u109 Z2317 109),(R u109 Z2317 109)⟩,⟨Z3208,Z6664,Z3208,Z3208⟩⟩,⟨⟨Z671,(R Z4761 u8 8),(R Z7710 u104 104),Z671⟩,⟨(R u29 Z1510 29),(R Z5352 u84 84),(R u29 Z1510 29),(R u29 Z1510 29)⟩,⟨(R u113 Z2506 113),Z5968,(R u113 Z2506 113),(R u113 Z2506 113)⟩,⟨Z3501,Z6849,Z3501,Z3501⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3843,(R (R (R Z7201 u16 16) u64 64) u80 80),(R u65 Z62 65)⟩,⟨(R u24 Z1007 24),Z5066,(R u24 Z1007 24),(R u24 Z1007 24)⟩,⟨(R (R u100 Z1867 100) u104 104),(R Z5524 u103 103),(R (R u100 Z1867 100) u104 104),(R (R u100 Z1867 100) u104 104)⟩,⟨Z2752,Z6218,Z2752,Z2752⟩⟩,⟨⟨(R u102 Z291 102),Z4164,(R (R (R Z7415 u16 16) u80 80) u104 104),(R u102 Z291 102)⟩,⟨Z1254,Z5172,Z1254,Z1254⟩,⟨Z2188,(R (R Z5640 u60 60) u124 124),Z2188,Z2188⟩,⟨Z2965,Z6434,Z2965,Z2965⟩⟩,⟨⟨(R Z507 u76 76),(R (R Z4542 u60 60) u124 124),Z7496,(R Z507 u76 76)⟩,⟨Z1411,Z5266,Z1411,Z1411⟩,⟨(R u45 Z2336 45),(R (R (R Z5820 u60 60) u103 103) u124 124),(R u45 Z2336 45),(R u45 Z2336 45)⟩,⟨Z3317,(R (R Z6749 u16 16) u80 80),Z3317,Z3317⟩⟩,⟨⟨(R Z748 u16 16),(R (R Z4787 u8 8) u84 84),(R Z7745 u104 104),(R Z748 u16 16)⟩,⟨(R u29 Z1565 29),(R (R (R Z5396 u84 84) u103 103) u127 127),(R u29 Z1565 29),(R u29 Z1565 29)⟩,⟨Z2522,Z6008,Z2522,Z2522⟩,⟨Z3615,(R (R Z6940 u16 16) u80 80),Z3615,Z3615⟩⟩⟩,⟨⟨⟨(R u1 Z99 1),Z3878,(R (R Z7297 u16 16) u80 80),(R u1 Z99 1)⟩,⟨(R u24 Z1107 24),(R (R Z5087 u84 84) u127 127),(R u24 Z1107 24),(R u24 Z1107 24)⟩,⟨(R (R u102 Z1973 102) u104 104),(R Z5561 u103 103),(R (R u102 Z1973 102) u104 104),(R (R u102 Z1973 102) u104 104)⟩,⟨(R u102 Z2777 102),(R (R Z6298 u16 16) u80 80),(R u102 Z2777 102),(R u102 Z2777 102)⟩⟩,⟨⟨Z331,Z4248,(R (R Z7442 u16 16) u80 80),Z331⟩,⟨Z1330,(R (R Z5190 u60 60) u124 124),Z1330,Z1330⟩,⟨Z2223,Z5661,Z2223,Z2223⟩,⟨Z2997,(R Z6538 u104 104),Z2997,Z2997⟩⟩,⟨⟨Z556,(R (R Z4662 u60 60) u124 124),Z7554,Z556⟩,⟨(R (R (R Z1464 u76 76) u84 84) u124 124),(R Z5302 u127 127),(R (R (R Z1464 u76 76) u84 84) u124 124),(R (R (R Z1464 u76 76) u84 84) u124 124)⟩,⟨(R u45 Z2386 45),Z5839,(R u45 Z2386 45),(R u45 Z2386 45)⟩,⟨Z3359,(R (R Z6788 u16 16) u80 80),Z3359,Z3359⟩⟩,⟨⟨(R u113 (R u65 Z872 65) 113),(R (R Z4812 u8 8) u127 127),(R Z7798 u104 104),(R u113 (R u65 Z872 65) 113)⟩,⟨Z1645,(R (R Z5414 u84 84) u127 127),Z1645,Z1645⟩,⟨(R u113 Z2554 113),Z6052,(R u113 Z2554 113),(R u113 Z2554 113)⟩,⟨Z3651,(R Z7067 u64 64),Z3651,Z3651⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3735,(R Z7106 u64 64),(R u1 Z16 1)⟩,⟨Z959,(R Z4855 u8 8),Z7834,Z959⟩,⟨(R u102 (R u100 Z1749 100) 102),Z5443,(R u102 (R u100 Z1749 100) 102),(R u102 (R u100 Z1749 100) 102)⟩,⟨(R u113 Z2605 113),Z6114,(R u113 Z2605 113),(R u113 Z2605 113)⟩⟩,⟨⟨(R u100 Z174 100),(R Z4007 u8 8),Z7355,(R u100 Z174 100)⟩,⟨Z1167,(R Z5114 u127 127),Z1167,Z1167⟩,⟨Z2107,(R (R Z5584 u60 60) u124 124),Z2107,Z2107⟩,⟨Z2841,(R (R Z6341 u16 16) u80 80),Z2841,Z2841⟩⟩,⟨⟨Z429,(R (R Z4358 u60 60) u124 124),(R (R (R Z7463 u16 16) u80 80) u104 104),Z429⟩,⟨Z1357,(R Z5221 u127 127),Z1357,Z1357⟩,⟨(R u100 Z2279 100),(R Z5726 u103 103),(R u100 Z2279 100),(R u100 Z2279 100)⟩,⟨(R u109 (R u93 Z3141 93) 109),(R Z6608 u104 104),(R u109 (R u93 Z3141 93) 109),(R u109 (R u93 Z3141 93) 109)⟩⟩,⟨⟨(R (R u12 Z588 12) u16 16),(R (R Z4724 u60 60) u124 124),Z7692,(R (R u12 Z588 12) u16 16)⟩,⟨(R u93 Z1498 93),(R Z5335 u84 84),(R u93 Z1498 93),(R u93 Z1498 93)⟩,⟨(R Z2482 u104 104),(R (R Z5866 u60 60) u124 124),(R Z2482 u104 104),(R Z2482 u104 104)⟩,⟨Z3462,Z6813,Z3462,Z3462⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3795,(R (R Z7188 u16 16) u80 80),(R u65 Z34 65)⟩,⟨(R u24 Z995 24),(R (R (R Z4898 u8 8) u60 60) u124 124),(R u24 Z995 24),(R u24 Z995 24)⟩,⟨(R u100 Z1846 100),(R (R Z5491 u60 60) u124 124),(R u100 Z1846 100),(R u100 Z1846 100)⟩,⟨(R u100 Z2666 100),(R (R Z6174 u16 16) u80 80),(R u100 Z2666 100),(R u100 Z2666 100)⟩⟩,⟨⟨Z275,(R (R Z4048 u8 8) u127 127),(R (R Z7402 u16 16) u80 80),Z275⟩,⟨(R u24 Z1203 24),(R Z5137 u127 127),(R u24 Z1203 24),(R u24 Z1203 24)⟩,⟨Z2166,(R Z5625 u103 103),Z2166,Z2166⟩,⟨(R (R Z2891 u88 88) u104 104),Z6394,(R (R Z2891 u88 88) u104 104),(R (R Z2891 u88 88) u104 104)⟩⟩,⟨⟨(R u12 Z475 12),Z4462,(R (R Z7480 u16 16) u80 80),(R u12 Z475 12)⟩,⟨Z1392,Z5247,Z1392,Z1392⟩,⟨(R u109 Z2321 109),Z5743,(R u109 Z2321 109),(R u109 Z2321 109)⟩,⟨(R Z3235 u64 64),Z6680,(R Z3235 u64 64),(R Z3235 u64 64)⟩⟩,⟨⟨(R Z694 u16 16),(R (R Z4767 u8 8) u127 127),Z7715,(R Z694 u16 16)⟩,⟨(R u93 Z1530 93),(R (R (R Z5360 u60 60) u84 84) u124 124),(R u93 Z1530 93),(R u93 Z1530 93)⟩,⟨(R u113 Z2510 113),Z5976,(R u113 Z2510 113),(R u113 Z2510 113)⟩,⟨Z3545,(R Z6859 u104 104),Z3545,Z3545⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3850,Z7243,(R u65 Z66 65)⟩,⟨(R u29 Z1044 29),(R (R Z5070 u60 60) u124 124),(R u29 Z1044 29),(R u29 Z1044 29)⟩,⟨(R u45 Z1886 45),Z5530,(R u45 Z1886 45),(R u45 Z1886 45)⟩,⟨(R Z2760 u38 38),Z6238,(R Z2760 u38 38),(R Z2760 u38 38)⟩⟩,⟨⟨Z300,(R (R Z4179 u60 60) u124 124),(R (R Z7419 u16 16) u80 80),Z300⟩,⟨(R u93 Z1281 93),Z5176,(R u93 Z1281 93),(R u93 Z1281 93)⟩,⟨Z2198,(R Z5646 u127 127),Z2198,Z2198⟩,⟨(R Z2972 u60 60),Z6442,(R Z2972 u60 60),(R Z2972 u60 60)⟩⟩,⟨⟨(R Z511 u76 76),(R Z4622 u103 103),Z7512,(R Z511 u76 76)⟩,⟨(R u12 Z1416 12),(R Z5288 u103 103),(R u12 Z1416 12),(R u12 Z1416 12)⟩,⟨(R u109 Z2358 109),(R (R (R Z5825 u60 60) u103 103) u124 124),(R u109 Z2358 109),(R u109 Z2358 109)⟩,⟨Z3326,Z6766,Z3326,Z3326⟩⟩,⟨⟨Z769,(R (R Z4793 u8 8) u84 84),(R Z7758 u64 64),Z769⟩,⟨(R u29 Z1569 29),(R (R (R Z5400 u60 60) u84 84) u124 124),(R u29 Z1569 29),(R u29 Z1569 29)⟩,⟨(R u49 Z2526 49),Z6018,(R u49 Z2526 49),(R u49 Z2526 49)⟩,⟨Z3620,(R (R (R Z6945 u16 16) u64 64) u80 80),Z3620,Z3620⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3882,(R (R Z7301 u16 16) u80 80),(R u1 Z103 1)⟩,⟨Z1128,(R Z5094 u103 103),Z1128,Z1128⟩,⟨Z1978,Z5566,Z1978,Z1978⟩,⟨Z2787,(R (R Z6310 u16 16) u80 80),Z2787,Z2787⟩⟩,⟨⟨Z343,(R Z4258 u84 84),(R (R Z7446 u16 16) u80 80),Z343⟩,⟨Z1337,(R Z5194 u84 84),Z1337,Z1337⟩,⟨Z2233,(R Z5682 u103 103),Z2233,Z2233⟩,⟨Z3012,Z6558,Z3012,Z3012⟩⟩,⟨⟨(R Z560 u76 76),Z4668,Z7584,(R Z560 u76 76)⟩,⟨(R u29 Z1476 29),(R (R Z5307 u60 60) u124 124),(R u29 Z1476 29),(R u29 Z1476 29)⟩,⟨(R u45 Z2396 45),(R (R Z5844 u60 60) u124 124),(R u45 Z2396 45),(R u45 Z2396 45)⟩,⟨Z3375,(R (R (R Z6792 u16 16) u64 64) u80 80),Z3375,Z3375⟩⟩,⟨⟨Z894,(R Z4822 u8 8),(R (R Z7802 u64 64) u104 104),Z894⟩,⟨(R (R Z1656 u80 80) u88 88),Z5419,(R (R Z1656 u80 80) u88 88),(R (R Z1656 u80 80) u88 88)⟩,⟨(R u113 Z2558 113),Z6066,(R u113 Z2558 113),(R u113 Z2558 113)⟩,⟨Z3689,(R (R Z7072 u16 16) u80 80),Z3689,Z3689⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3756,Z7124,(R u65 Z21 65)⟩,⟨Z980,(R (R Z4876 u8 8) u103 103),Z980,Z980⟩,⟨(R u102 Z1755 102),Z5457,(R u102 Z1755 102),(R u102 Z1755 102)⟩,⟨(R u113 Z2615 113),Z6134,(R u113 Z2615 113),(R u113 Z2615 113)⟩⟩,⟨⟨(R u1 Z195 1),(R Z4023 u8 8),Z7364,(R u1 Z195 1)⟩,⟨Z1190,Z5120,Z1190,Z1190⟩,⟨(R u109 Z2121 109),Z5593,(R u109 Z2121 109),(R u109 Z2121 109)⟩,⟨(R u24 Z2847 24),(R (R (R Z6346 u16 16) u64 64) u80 80),(R u24 Z2847 24),(R u24 Z2847 24)⟩⟩,⟨⟨(R u65 Z446 65),(R Z4390 u103 103),(R (R (R (R Z7467 u16 16) u64 64) u80 80) u104 104),(R u65 Z446 65)⟩,⟨Z1368,Z5231,Z1368,Z1368⟩,⟨(R u45 Z2299 45),(R (R Z5731 u103 103) u127 127),(R u45 Z2299 45),(R u45 Z2299 45)⟩,⟨(R Z3180 u64 64),(R Z6620 u104 104),(R Z3180 u64 64),(R Z3180 u64 64)⟩⟩,⟨⟨(R u45 (R u29 Z628 29) 45),(R Z4730 u127 127),Z7700,(R u45 (R u29 Z628 29) 45)⟩,⟨(R u29 Z1502 29),(R (R Z5339 u84 84) u127 127),(R u29 Z1502 29),(R u29 Z1502 29)⟩,⟨(R (R Z2486 u80 80) u104 104),(R (R (R Z5872 u60 60) u124 124) u127 127),(R (R Z2486 u80 80) u104 104),(R (R Z2486 u80 80) u104 104)⟩,⟨Z3467,(R Z6817 u64 64),Z3467,Z3467⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3811,(R (R Z7193 u16 16) u80 80),(R u1 Z38 1)⟩,⟨Z999,(R (R (R (R Z4902 u8 8) u60 60) u124 124) u127 127),Z999,Z999⟩,⟨(R u100 Z1853 100),(R (R Z5496 u60 60) u124 124),(R u100 Z1853 100),(R u100 Z1853 100)⟩,⟨(R u113 Z2708 113),Z6190,(R u113 Z2708 113),(R u113 Z2708 113)⟩⟩,⟨⟨(R u102 Z283 102),Z4134,(R (R Z7406 u16 16) u80 80),(R u102 Z283 102)⟩,⟨(R u24 Z1210 24),Z5146,(R u24 Z1210 24),(R u24 Z1210 24)⟩,⟨Z2177,(R Z5630 u103 103),Z2177,Z2177⟩,⟨(R u113 Z2921 113),Z6414,(R u113 Z2921 113),(R u113 Z2921 113)⟩⟩,⟨⟨Z491,(R Z4481 u103 103),(R (R (R Z7485 u16 16) u64 64) u80 80),Z491⟩,⟨Z1396,(R (R Z5255 u60 60) u124 124),Z1396,Z1396⟩,⟨(R u109 Z2325 109),Z5748,(R u109 Z2325 109),(R u109 Z2325 109)⟩,⟨Z3306,(R Z6698 u64 64),Z3306,Z3306⟩⟩,⟨⟨(R Z718 u80 80),(R Z4772 u8 8),Z7719,(R Z718 u80 80)⟩,⟨(R u93 Z1534 93),(R Z5367 u84 84),(R u93 Z1534 93),(R u93 Z1534 93)⟩,⟨(R u113 Z2514 113),Z5988,(R u113 Z2514 113),(R u113 Z2514 113)⟩,⟨Z3563,Z6871,Z3563,Z3563⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3856,Z7258,(R u65 Z70 65)⟩,⟨(R u93 Z1077 93),(R Z5074 u84 84),(R u93 Z1077 93),(R u93 Z1077 93)⟩,⟨(R u102 Z1957 102),Z5536,(R u102 Z1957 102),(R u102 Z1957 102)⟩,⟨(R u102 Z2768 102),Z6258,(R u102 Z2768 102),(R u102 Z2768 102)⟩⟩,⟨⟨Z318,(R Z4188 u127 127),(R (R Z7434 u16 16) u80 80),Z318⟩,⟨(R u93 Z1293 93),(R (R Z5180 u60 60) u124 124),(R u93 Z1293 93),(R u93 Z1293 93)⟩,⟨Z2209,(R (R Z5650 u60 60) u124 124),Z2209,Z2209⟩,⟨Z2989,Z6500,Z2989,Z2989⟩⟩,⟨⟨(R u12 Z519 12),(R Z4633 u103 103),Z7518,(R u12 Z519 12)⟩,⟨Z1424,Z5292,Z1424,Z1424⟩,⟨(R u109 Z2362 109),(R (R (R Z5829 u60 60) u103 103) u124 124),(R u109 Z2362 109),(R u109 Z2362 109)⟩,⟨Z3333,(R (R Z6779 u16 16) u80 80),Z3333,Z3333⟩⟩,⟨⟨(R Z774 u80 80),(R (R (R Z4798 u8 8) u84 84) u127 127),Z7778,(R Z774 u80 80)⟩,⟨(R u93 Z1590 93),(R Z5406 u84 84),(R u93 Z1590 93),(R u93 Z1590 93)⟩,⟨(R u49 Z2530 49),(R Z6026 u64 64),(R u49 Z2530 49),(R u49 Z2530 49)⟩,⟨Z3637,(R Z7021 u64 64),Z3637,Z3637⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3886,(R (R (R Z7306 u16 16) u64 64) u80 80),(R u65 Z117 65)⟩,⟨Z1140,(R (R Z5099 u60 60) u124 124),Z1140,Z1140⟩,⟨Z1987,Z5570,Z1987,Z1987⟩,⟨Z2801,(R (R Z6316 u16 16) u80 80),Z2801,Z2801⟩⟩,⟨⟨(R Z350 u103 103),(R (R Z4284 u84 84) u103 103),(R (R Z7450 u16 16) u80 80),(R Z350 u103 103)⟩,⟨Z1344,(R Z5202 u84 84),Z1344,Z1344⟩,⟨Z2238,(R (R Z5686 u103 103) u127 127),Z2238,Z2238⟩,⟨Z3041,Z6576,Z3041,Z3041⟩⟩,⟨⟨(R u12 Z567 12),(R (R Z4684 u60 60) u124 124),(R Z7605 u104 104),(R u12 Z567 12)⟩,⟨(R u93 Z1486 93),(R (R (R Z5311 u60 60) u124 124) u127 127),(R u93 Z1486 93),(R u93 Z1486 93)⟩,⟨(R u109 Z2412 109),(R (R Z5850 u60 60) u124 124),(R u109 Z2412 109),(R u109 Z2412 109)⟩,⟨Z3403,Z6799,Z3403,Z3403⟩⟩,⟨⟨Z908,(R Z4831 u8 8),(R (R Z7807 u64 64) u104 104),Z908⟩,⟨(R u49 (R u1 Z1675 1) 49),Z5427,(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u49 Z2577 49),Z6078,(R u49 Z2577 49),(R u49 Z2577 49)⟩,⟨Z3699,(R (R Z7076 u16 16) u80 80),Z3699,Z3699⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3762,Z7143,(R u65 Z25 65)⟩,⟨(R Z985 u84 84),(R (R Z4881 u8 8) u103 103),(R Z985 u84 84),(R Z985 u84 84)⟩,⟨(R Z1787 u36 36),(R Z5481 u103 103),(R Z1787 u36 36),(R Z1787 u36 36)⟩,⟨Z2628,Z6144,Z2628,Z2628⟩⟩,⟨⟨(R u65 Z227 65),(R Z4036 u8 8),(R Z7374 u104 104),(R u65 Z227 65)⟩,⟨Z1194,Z5125,Z1194,Z1194⟩,⟨Z2136,(R Z5597 u127 127),Z2136,Z2136⟩,⟨(R u24 Z2856 24),Z6358,(R u24 Z2856 24),(R u24 Z2856 24)⟩⟩,⟨⟨Z459,Z4416,(R (R Z7471 u16 16) u80 80),Z459⟩,⟨Z1380,(R Z5239 u103 103),Z1380,Z1380⟩,⟨(R u109 Z2313 109),(R (R Z5735 u60 60) u124 124),(R u109 Z2313 109),(R u109 Z2313 109)⟩,⟨Z3195,Z6640,Z3195,Z3195⟩⟩,⟨⟨(R u109 (R u93 Z654 93) 109),(R Z4753 u8 8),(R Z7706 u104 104),(R u109 (R u93 Z654 93) 109)⟩,⟨(R u29 Z1506 29),(R Z5348 u84 84),(R u29 Z1506 29),(R u29 Z1506 29)⟩,⟨(R u49 Z2492 49),Z5960,(R u49 Z2492 49),(R u49 Z2492 49)⟩,⟨Z3495,Z6833,Z3495,Z3495⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3821,(R (R Z7197 u16 16) u80 80),(R u1 Z42 1)⟩,⟨Z1003,Z5060,Z1003,Z1003⟩,⟨(R u100 Z1860 100),Z5504,(R u100 Z1860 100),(R u100 Z1860 100)⟩,⟨Z2731,(R Z6202 u104 104),Z2731,Z2731⟩⟩,⟨⟨Z287,Z4148,(R (R (R Z7410 u16 16) u64 64) u80 80),Z287⟩,⟨(R u24 Z1219 24),(R Z5168 u103 103),(R u24 Z1219 24),(R u24 Z1219 24)⟩,⟨Z2184,(R (R Z5635 u60 60) u124 124),Z2184,Z2184⟩,⟨(R u113 Z2934 113),Z6424,(R u113 Z2934 113),(R u113 Z2934 113)⟩⟩,⟨⟨Z503,(R (R Z4504 u60 60) u124 124),Z7490,Z503⟩,⟨Z1407,Z5262,Z1407,Z1407⟩,⟨(R u45 Z2330 45),(R Z5752 u127 127),(R u45 Z2330 45),(R u45 Z2330 45)⟩,⟨(R (R Z3313 u124 124) u127 127),Z6734,(R (R Z3313 u124 124) u127 127),(R (R Z3313 u124 124) u127 127)⟩⟩,⟨⟨Z722,(R (R (R Z4781 u8 8) u60 60) u124 124),Z7734,Z722⟩,⟨(R u29 Z1554 29),(R (R Z5372 u84 84) u127 127),(R u29 Z1554 29),(R u29 Z1554 29)⟩,⟨(R u113 Z2518 113),(R Z5998 u104 104),(R u113 Z2518 113),(R u113 Z2518 113)⟩,⟨Z3589,(R (R Z6932 u16 16) u80 80),Z3589,Z3589⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3873,Z7284,(R u1 Z89 1)⟩,⟨Z1095,(R Z5083 u84 84),Z1095,Z1095⟩,⟨(R u102 Z1969 102),Z5540,(R u102 Z1969 102),(R u102 Z1969 102)⟩,⟨Z2773,Z6278,Z2773,Z2773⟩⟩,⟨⟨(R Z323 u8 8),Z4234,(R (R Z7438 u16 16) u80 80),(R Z323 u8 8)⟩,⟨Z1322,(R Z5186 u127 127),Z1322,Z1322⟩,⟨Z2219,Z5656,Z2219,Z2219⟩,⟨(R Z2993 u124 124),Z6516,(R Z2993 u124 124),(R Z2993 u124 124)⟩⟩,⟨⟨Z550,(R Z4644 u103 103),Z7546,Z550⟩,⟨Z1440,(R Z5297 u127 127),Z1440,Z1440⟩,⟨Z2382,(R (R Z5834 u103 103) u127 127),Z2382,Z2382⟩,⟨Z3351,(R (R Z6784 u16 16) u80 80),Z3351,Z3351⟩⟩,⟨⟨(R u49 (R u1 Z846 1) 49),(R Z4806 u8 8),Z7785,(R u49 (R u1 Z846 1) 49)⟩,⟨Z1606,(R Z5410 u84 84),Z1606,Z1606⟩,⟨(R u113 Z2550 113),Z6038,(R u113 Z2550 113),(R u113 Z2550 113)⟩,⟨Z3644,Z7057,Z3644,Z3644⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),(R Z3984 u8 8),(R Z7324 u104 104),(R u65 Z127 65)⟩,⟨(R Z1145 u88 88),Z5104,(R Z1145 u88 88),(R Z1145 u88 88)⟩,⟨Z1996,(R (R Z5574 u60 60) u124 124),Z1996,Z1996⟩,⟨Z2820,(R (R Z6322 u16 16) u80 80),Z2820,Z2820⟩⟩,⟨⟨(R (R Z400 u80 80) u88 88),(R Z4300 u84 84),(R (R Z7454 u16 16) u80 80),(R (R Z400 u80 80) u88 88)⟩,⟨Z1348,(R Z5206 u84 84),Z1348,Z1348⟩,⟨Z2242,(R (R Z5695 u60 60) u124 124),Z2242,Z2242⟩,⟨(R (R Z3048 u124 124) u127 127),Z6586,(R (R Z3048 u124 124) u127 127),(R (R Z3048 u124 124) u127 127)⟩⟩,⟨⟨(R u12 Z574 12),(R Z4706 u127 127),(R (R Z7611 u64 64) u104 104),(R u12 Z574 12)⟩,⟨(R u93 Z1490 93),(R Z5316 u84 84),(R u93 Z1490 93),(R u93 Z1490 93)⟩,⟨Z2446,(R (R Z5857 u60 60) u124 124),Z2446,Z2446⟩,⟨Z3437,Z6803,Z3437,Z3437⟩⟩,⟨⟨(R Z931 u84 84),(R (R Z4841 u8 8) u103 103),(R Z7813 u104 104),(R Z931 u84 84)⟩,⟨(R u113 (R u65 Z1701 65) 113),(R Z5435 u103 103),(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u49 Z2587 49),Z6090,(R u49 Z2587 49),(R u49 Z2587 49)⟩,⟨Z3708,(R (R (R Z7081 u16 16) u64 64) u80 80),Z3708,Z3708⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3722,(R Z7099 u104 104),(R u1 Z6 1)⟩,⟨Z941,(R (R Z4848 u8 8) u127 127),(R Z7831 u64 64),Z941⟩,⟨(R (R Z1734 u36 36) u38 38),(R (R Z5440 u60 60) u124 124),(R (R Z1734 u36 36) u38 38),(R (R Z1734 u36 36) u38 38)⟩,⟨(R u113 Z2602 113),Z6108,(R u113 Z2602 113),(R u113 Z2602 113)⟩⟩,⟨⟨Z141,(R Z3996 u8 8),Z7351,Z141⟩,⟨(R u24 Z1154 24),Z5111,(R u24 Z1154 24),(R u24 Z1154 24)⟩,⟨(R (R (R Z2053 u8 8) u36 36) u38 38),(R Z5580 u127 127),(R (R (R Z2053 u8 8) u36 36) u38 38),(R (R (R Z2053 u8 8) u36 36) u38 38)⟩,⟨(R (R Z2838 u103 103) u127 127),(R (R Z6332 u16 16) u80 80),(R (R Z2838 u103 103) u127 127),(R (R Z2838 u103 103) u127 127)⟩⟩,⟨⟨(R (R (R Z405 u80 80) u88 88) u104 104),Z4328,(R (R (R Z7460 u16 16) u64 64) u80 80),(R (R (R Z405 u80 80) u88 88) u104 104)⟩,⟨Z1354,(R Z5214 u103 103),Z1354,Z1354⟩,⟨Z2269,(R (R Z5705 u60 60) u124 124),Z2269,Z2269⟩,⟨(R u45 (R u29 Z3115 29) 45),(R Z6602 u104 104),(R u45 (R u29 Z3115 29) 45),(R u45 (R u29 Z3115 29) 45)⟩⟩,⟨⟨(R u12 Z585 12),Z4716,Z7618,(R u12 Z585 12)⟩,⟨(R u93 Z1495 93),(R Z5328 u84 84),(R u93 Z1495 93),(R u93 Z1495 93)⟩,⟨(R (R Z2461 u16 16) u64 64),(R Z5862 u127 127),(R (R Z2461 u16 16) u64 64),(R (R Z2461 u16 16) u64 64)⟩,⟨Z3456,(R Z6810 u104 104),Z3456,Z3456⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3773,Z7164,(R u65 Z30 65)⟩,⟨Z992,(R (R Z4888 u8 8) u127 127),Z992,Z992⟩,⟨(R u100 Z1801 100),(R Z5486 u103 103),(R u100 Z1801 100),(R u100 Z1801 100)⟩,⟨(R (R Z2653 u36 36) u60 60),Z6162,(R (R Z2653 u36 36) u60 60),(R (R Z2653 u36 36) u60 60)⟩⟩,⟨⟨(R (R Z269 u8 8) u38 38),(R Z4043 u8 8),(R (R Z7398 u16 16) u80 80),(R (R Z269 u8 8) u38 38)⟩,⟨(R Z1199 u88 88),Z5133,(R Z1199 u88 88),(R Z1199 u88 88)⟩,⟨Z2156,(R (R Z5605 u60 60) u124 124),Z2156,Z2156⟩,⟨Z2877,Z6380,Z2877,Z2877⟩⟩,⟨⟨(R u12 Z471 12),(R (R Z4458 u60 60) u124 124),(R (R Z7477 u16 16) u80 80),(R u12 Z471 12)⟩,⟨Z1389,(R (R Z5244 u60 60) u124 124),Z1389,Z1389⟩,⟨(R u109 Z2318 109),(R (R Z5740 u60 60) u124 124),(R u109 Z2318 109),(R u109 Z2318 109)⟩,⟨Z3209,Z6666,Z3209,Z3209⟩⟩,⟨⟨Z688,(R Z4764 u8 8),(R (R Z7711 u64 64) u104 104),Z688⟩,⟨(R u93 Z1527 93),(R Z5357 u84 84),(R u93 Z1527 93),(R u93 Z1527 93)⟩,⟨(R u113 Z2507 113),(R (R Z5970 u16 16) u80 80),(R u113 Z2507 113),(R u113 Z2507 113)⟩,⟨Z3505,(R Z6855 u64 64),Z3505,Z3505⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3845,Z7204,(R u65 Z63 65)⟩,⟨(R u24 Z1008 24),Z5067,(R u24 Z1008 24),(R u24 Z1008 24)⟩,⟨(R u100 Z1868 100),Z5527,(R u100 Z1868 100),(R u100 Z1868 100)⟩,⟨(R Z2755 u38 38),Z6228,(R Z2755 u38 38),(R Z2755 u38 38)⟩⟩,⟨⟨(R u102 Z292 102),Z4170,(R (R Z7416 u16 16) u80 80),(R u102 Z292 102)⟩,⟨(R u29 Z1255 29),Z5173,(R u29 Z1255 29),(R u29 Z1255 29)⟩,⟨Z2189,Z5641,Z2189,Z2189⟩,⟨(R Z2968 u60 60),Z6436,(R Z2968 u60 60),(R Z2968 u60 60)⟩⟩,⟨⟨(R Z508 u76 76),(R (R Z4543 u60 60) u124 124),Z7498,(R Z508 u76 76)⟩,⟨Z1412,(R Z5267 u127 127),Z1412,Z1412⟩,⟨(R u45 Z2339 45),(R Z5821 u103 103),(R u45 Z2339 45),(R u45 Z2339 45)⟩,⟨Z3319,Z6757,Z3319,Z3319⟩⟩,⟨⟨Z750,(R (R Z4788 u8 8) u84 84),Z7752,Z750⟩,⟨(R u29 Z1566 29),(R Z5397 u84 84),(R u29 Z1566 29),(R u29 Z1566 29)⟩,⟨(R u49 Z2523 49),Z6012,(R u49 Z2523 49),(R u49 Z2523 49)⟩,⟨Z3616,(R (R Z6941 u16 16) u80 80),Z3616,Z3616⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3879,(R (R Z7298 u16 16) u80 80),(R u1 Z100 1)⟩,⟨(R u24 Z1108 24),Z5088,(R u24 Z1108 24),(R u24 Z1108 24)⟩,⟨(R (R u102 Z1974 102) u104 104),(R Z5562 u103 103),(R (R u102 Z1974 102) u104 104),(R (R u102 Z1974 102) u104 104)⟩,⟨(R u102 Z2779 102),(R (R Z6300 u16 16) u80 80),(R u102 Z2779 102),(R u102 Z2779 102)⟩⟩,⟨⟨Z332,(R Z4250 u127 127),(R (R (R Z7443 u16 16) u64 64) u80 80),Z332⟩,⟨Z1333,(R (R (R Z5191 u60 60) u124 124) u127 127),Z1333,Z1333⟩,⟨Z2224,(R Z5662 u127 127),Z2224,Z2224⟩,⟨(R Z2998 u124 124),Z6542,(R Z2998 u124 124),(R Z2998 u124 124)⟩⟩,⟨⟨Z557,(R (R Z4663 u60 60) u124 124),(R Z7556 u64 64),Z557⟩,⟨(R (R (R Z1465 u76 76) u84 84) u124 124),(R (R Z5304 u60 60) u124 124),(R (R (R Z1465 u76 76) u84 84) u124 124),(R (R (R Z1465 u76 76) u84 84) u124 124)⟩,⟨(R u45 Z2393 45),(R (R Z5840 u60 60) u124 124),(R u45 Z2393 45),(R u45 Z2393 45)⟩,⟨Z3370,(R (R Z6789 u16 16) u80 80),Z3370,Z3370⟩⟩,⟨⟨(R u113 (R u65 Z875 65) 113),(R Z4814 u8 8),(R Z7799 u104 104),(R u113 (R u65 Z875 65) 113)⟩,⟨(R (R Z1653 u80 80) u88 88),(R (R (R Z5415 u60 60) u84 84) u124 124),(R (R Z1653 u80 80) u88 88),(R (R Z1653 u80 80) u88 88)⟩,⟨(R u113 Z2555 113),Z6058,(R u113 Z2555 113),(R u113 Z2555 113)⟩,⟨Z3684,(R (R Z7068 u16 16) u80 80),Z3684,Z3684⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3738,(R Z7120 u104 104),(R u1 Z18 1)⟩,⟨Z960,(R (R (R Z4856 u8 8) u60 60) u124 124),(R Z7836 u64 64),Z960⟩,⟨(R u102 (R u100 Z1750 100) 102),(R (R Z5451 u60 60) u124 124),(R u102 (R u100 Z1750 100) 102),(R u102 (R u100 Z1750 100) 102)⟩,⟨(R u113 Z2612 113),Z6118,(R u113 Z2612 113),(R u113 Z2612 113)⟩⟩,⟨⟨(R u100 Z180 100),(R Z4008 u8 8),Z7360,(R u100 Z180 100)⟩,⟨Z1174,Z5115,Z1174,Z1174⟩,⟨(R u109 Z2110 109),(R (R (R Z5585 u60 60) u124 124) u127 127),(R u109 Z2110 109),(R u109 Z2110 109)⟩,⟨Z2843,(R (R Z6342 u16 16) u80 80),Z2843,Z2843⟩⟩,⟨⟨(R u65 Z434 65),(R (R Z4359 u60 60) u124 124),(R (R (R Z7464 u16 16) u80 80) u104 104),(R u65 Z434 65)⟩,⟨Z1358,Z5224,Z1358,Z1358⟩,⟨(R (R Z2291 u76 76) u124 124),(R Z5728 u103 103),(R (R Z2291 u76 76) u124 124),(R (R Z2291 u76 76) u124 124)⟩,⟨(R u109 (R u93 Z3150 93) 109),(R Z6612 u104 104),(R u109 (R u93 Z3150 93) 109),(R u109 (R u93 Z3150 93) 109)⟩⟩,⟨⟨(R u12 Z589 12),(R (R (R Z4726 u60 60) u124 124) u127 127),Z7694,(R u12 Z589 12)⟩,⟨(R u93 Z1499 93),(R Z5336 u84 84),(R u93 Z1499 93),(R u93 Z1499 93)⟩,⟨(R (R Z2483 u80 80) u104 104),(R (R (R Z5867 u60 60) u124 124) u127 127),(R (R Z2483 u80 80) u104 104),(R (R Z2483 u80 80) u104 104)⟩,⟨Z3463,Z6814,Z3463,Z3463⟩⟩⟩,⟨⟨⟨Z35,Z3799,(R (R Z7189 u16 16) u80 80),Z35⟩,⟨(R u24 Z996 24),(R Z4899 u8 8),(R u24 Z996 24),(R u24 Z996 24)⟩,⟨(R u100 Z1847 100),Z5492,(R u100 Z1847 100),(R u100 Z1847 100)⟩,⟨(R (R Z2676 u84 84) u124 124),Z6178,(R (R Z2676 u84 84) u124 124),(R (R Z2676 u84 84) u124 124)⟩⟩,⟨⟨Z276,Z4124,(R (R (R Z7403 u16 16) u80 80) u104 104),Z276⟩,⟨(R u24 Z1205 24),Z5141,(R u24 Z1205 24),(R u24 Z1205 24)⟩,⟨Z2171,(R Z5626 u103 103),Z2171,Z2171⟩,⟨(R (R Z2892 u88 88) u104 104),(R Z6398 u64 64),(R (R Z2892 u88 88) u104 104),(R (R Z2892 u88 88) u104 104)⟩⟩,⟨⟨Z476,Z4463,(R (R Z7481 u16 16) u80 80),Z476⟩,⟨Z1393,(R Z5250 u103 103),Z1393,Z1393⟩,⟨(R u109 Z2322 109),(R (R Z5744 u60 60) u124 124),(R u109 Z2322 109),(R u109 Z2322 109)⟩,⟨Z3237,Z6690,Z3237,Z3237⟩⟩,⟨⟨(R Z695 u16 16),(R (R Z4768 u8 8) u84 84),Z7716,(R Z695 u16 16)⟩,⟨(R u93 Z1531 93),(R (R Z5362 u84 84) u127 127),(R u93 Z1531 93),(R u93 Z1531 93)⟩,⟨(R u113 Z2511 113),Z5978,(R u113 Z2511 113),(R u113 Z2511 113)⟩,⟨Z3546,(R (R Z6862 u64 64) u104 104),Z3546,Z3546⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3852,Z7245,(R u65 Z67 65)⟩,⟨(R u29 Z1056 29),Z5071,(R u29 Z1056 29),(R u29 Z1056 29)⟩,⟨(R u109 (R u102 Z1905 102) 109),(R Z5531 u127 127),(R u109 (R u102 Z1905 102) 109),(R u109 (R u102 Z1905 102) 109)⟩,⟨Z2762,Z6242,Z2762,Z2762⟩⟩,⟨⟨Z314,(R (R Z4180 u60 60) u124 124),(R (R Z7420 u16 16) u80 80),Z314⟩,⟨(R u93 Z1286 93),(R Z5177 u127 127),(R u93 Z1286 93),(R u93 Z1286 93)⟩,⟨Z2199,(R (R Z5647 u60 60) u124 124),Z2199,Z2199⟩,⟨Z2978,Z6444,Z2978,Z2978⟩⟩,⟨⟨Z512,(R Z4625 u103 103),Z7513,Z512⟩,⟨Z1418,(R (R (R Z5289 u60 60) u103 103) u124 124),Z1418,Z1418⟩,⟨(R u109 Z2359 109),(R Z5826 u103 103),(R u109 Z2359 109),(R u109 Z2359 109)⟩,⟨Z3327,Z6770,Z3327,Z3327⟩⟩,⟨⟨(R Z771 u80 80),(R (R Z4795 u8 8) u84 84),(R Z7769 u104 104),(R Z771 u80 80)⟩,⟨(R u93 Z1580 93),(R Z5403 u84 84),(R u93 Z1580 93),(R u93 Z1580 93)⟩,⟨(R u49 Z2527 49),Z6020,(R u49 Z2527 49),(R u49 Z2527 49)⟩,⟨Z3632,Z6989,Z3632,Z3632⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3883,(R (R Z7302 u16 16) u80 80),(R u1 Z104 1)⟩,⟨Z1131,Z5095,Z1131,Z1131⟩,⟨Z1980,Z5567,Z1980,Z1980⟩,⟨Z2795,(R (R Z6312 u16 16) u80 80),Z2795,Z2795⟩⟩,⟨⟨Z347,(R Z4260 u84 84),(R (R Z7447 u16 16) u80 80),Z347⟩,⟨Z1341,(R Z5196 u84 84),Z1341,Z1341⟩,⟨Z2235,(R Z5683 u103 103),Z2235,Z2235⟩,⟨Z3016,Z6562,Z3016,Z3016⟩⟩,⟨⟨(R Z561 u76 76),(R Z4670 u127 127),Z7591,(R Z561 u76 76)⟩,⟨(R u29 Z1483 29),Z5308,(R u29 Z1483 29),(R u29 Z1483 29)⟩,⟨(R u45 Z2397 45),(R Z5846 u127 127),(R u45 Z2397 45),(R u45 Z2397 45)⟩,⟨Z3382,Z6793,Z3382,Z3382⟩⟩,⟨⟨Z905,(R (R (R Z4823 u8 8) u60 60) u124 124),(R Z7803 u104 104),Z905⟩,⟨(R (R Z1657 u80 80) u88 88),Z5424,(R (R Z1657 u80 80) u88 88),(R (R Z1657 u80 80) u88 88)⟩,⟨Z2574,Z6068,Z2574,Z2574⟩,⟨Z3690,(R (R Z7073 u16 16) u80 80),Z3690,Z3690⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3758,Z7125,(R u65 Z22 65)⟩,⟨Z981,(R (R Z4877 u8 8) u103 103),Z981,Z981⟩,⟨(R u102 Z1756 102),Z5459,(R u102 Z1756 102),(R u102 Z1756 102)⟩,⟨(R u113 Z2616 113),Z6136,(R u113 Z2616 113),(R u113 Z2616 113)⟩⟩,⟨⟨Z218,(R Z4027 u8 8),Z7368,Z218⟩,⟨Z1191,Z5121,Z1191,Z1191⟩,⟨(R u109 Z2122 109),Z5594,(R u109 Z2122 109),(R u109 Z2122 109)⟩,⟨(R u24 Z2850 24),(R (R (R Z6348 u16 16) u64 64) u80 80),(R u24 Z2850 24),(R u24 Z2850 24)⟩⟩,⟨⟨(R u65 Z447 65),Z4402,(R (R Z7468 u16 16) u80 80),(R u65 Z447 65)⟩,⟨Z1369,(R (R Z5232 u60 60) u124 124),Z1369,Z1369⟩,⟨(R u45 Z2301 45),Z5732,(R u45 Z2301 45),(R u45 Z2301 45)⟩,⟨(R Z3181 u64 64),(R Z6622 u104 104),(R Z3181 u64 64),(R Z3181 u64 64)⟩⟩,⟨⟨(R u45 (R u29 Z634 29) 45),(R Z4731 u127 127),Z7702,(R u45 (R u29 Z634 29) 45)⟩,⟨(R u29 Z1503 29),(R (R Z5344 u84 84) u103 103),(R u29 Z1503 29),(R u29 Z1503 29)⟩,⟨(R (R Z2487 u80 80) u104 104),Z5874,(R (R Z2487 u80 80) u104 104),(R (R Z2487 u80 80) u104 104)⟩,⟨Z3488,Z6829,Z3488,Z3488⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3813,(R (R (R Z7194 u16 16) u80 80) u104 104),(R u1 Z39 1)⟩,⟨(R u24 Z1000 24),(R (R Z4903 u8 8) u127 127),(R u24 Z1000 24),(R u24 Z1000 24)⟩,⟨(R u100 Z1854 100),(R (R Z5500 u60 60) u124 124),(R u100 Z1854 100),(R u100 Z1854 100)⟩,⟨(R u113 Z2714 113),Z6194,(R u113 Z2714 113),(R u113 Z2714 113)⟩⟩,⟨⟨Z284,Z4136,(R (R Z7407 u16 16) u80 80),Z284⟩,⟨(R u24 Z1212 24),(R Z5147 u127 127),(R u24 Z1212 24),(R u24 Z1212 24)⟩,⟨Z2178,(R (R Z5631 u103 103) u127 127),Z2178,Z2178⟩,⟨(R u113 Z2927 113),Z6416,(R u113 Z2927 113),(R u113 Z2927 113)⟩⟩,⟨⟨Z492,Z4486,(R (R Z7486 u16 16) u80 80),Z492⟩,⟨Z1400,(R Z5257 u127 127),Z1400,Z1400⟩,⟨(R u109 Z2326 109),(R Z5749 u127 127),(R u109 Z2326 109),(R u109 Z2326 109)⟩,⟨Z3310,Z6704,Z3310,Z3310⟩⟩,⟨⟨(R Z719 u80 80),(R Z4773 u8 8),Z7720,(R Z719 u80 80)⟩,⟨(R u93 Z1535 93),(R Z5368 u84 84),(R u93 Z1535 93),(R u93 Z1535 93)⟩,⟨(R u113 Z2515 113),Z5990,(R u113 Z2515 113),(R u113 Z2515 113)⟩,⟨Z3564,(R Z6873 u64 64),Z3564,Z3564⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3861,(R Z7265 u104 104),(R u65 Z71 65)⟩,⟨(R u93 Z1082 93),(R Z5075 u84 84),(R u93 Z1082 93),(R u93 Z1082 93)⟩,⟨(R u102 Z1960 102),Z5537,(R u102 Z1960 102),(R u102 Z1960 102)⟩,⟨(R u102 Z2770 102),Z6260,(R u102 Z2770 102),(R u102 Z2770 102)⟩⟩,⟨⟨Z319,Z4211,(R (R Z7435 u16 16) u80 80),Z319⟩,⟨(R u93 Z1299 93),Z5181,(R u93 Z1299 93),(R u93 Z1299 93)⟩,⟨Z2211,(R (R (R Z5651 u60 60) u124 124) u127 127),Z2211,Z2211⟩,⟨Z2990,Z6506,Z2990,Z2990⟩⟩,⟨⟨(R u12 Z522 12),(R Z4636 u103 103),Z7519,(R u12 Z522 12)⟩,⟨(R u12 Z1425 12),Z5294,(R u12 Z1425 12),(R u12 Z1425 12)⟩,⟨(R u109 (R u102 Z2363 102) 109),(R (R Z5831 u103 103) u127 127),(R u109 (R u102 Z2363 102) 109),(R u109 (R u102 Z2363 102) 109)⟩,⟨Z3335,(R (R Z6780 u16 16) u80 80),Z3335,Z3335⟩⟩,⟨⟨Z776,(R Z4799 u8 8),Z7780,Z776⟩,⟨(R u93 Z1591 93),(R (R Z5407 u84 84) u127 127),(R u93 Z1591 93),(R u93 Z1591 93)⟩,⟨(R u49 Z2531 49),Z6030,(R u49 Z2531 49),(R u49 Z2531 49)⟩,⟨Z3639,(R (R Z7038 u16 16) u80 80),Z3639,Z3639⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),(R (R Z3963 u60 60) u124 124),Z7307,(R u65 Z118 65)⟩,⟨(R Z1142 u88 88),Z5100,(R Z1142 u88 88),(R Z1142 u88 88)⟩,⟨Z1989,(R Z5571 u127 127),Z1989,Z1989⟩,⟨Z2807,(R (R (R Z6318 u16 16) u80 80) u104 104),Z2807,Z2807⟩⟩,⟨⟨(R Z351 u103 103),(R Z4289 u84 84),(R (R Z7451 u16 16) u80 80),(R Z351 u103 103)⟩,⟨Z1345,(R Z5203 u84 84),Z1345,Z1345⟩,⟨Z2239,(R (R Z5690 u60 60) u124 124),Z2239,Z2239⟩,⟨Z3045,Z6578,Z3045,Z3045⟩⟩,⟨⟨(R u12 Z568 12),(R (R Z4699 u60 60) u124 124),(R Z7606 u104 104),(R u12 Z568 12)⟩,⟨(R u93 Z1487 93),(R Z5312 u127 127),(R u93 Z1487 93),(R u93 Z1487 93)⟩,⟨(R u109 Z2421 109),(R (R (R Z5851 u60 60) u124 124) u127 127),(R u109 Z2421 109),(R u109 Z2421 109)⟩,⟨Z3412,Z6800,Z3412,Z3412⟩⟩,⟨⟨Z926,(R (R (R Z4835 u8 8) u60 60) u124 124),(R Z7808 u104 104),Z926⟩,⟨(R u49 (R u1 Z1678 1) 49),Z5429,(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u49 Z2578 49),Z6080,(R u49 Z2578 49),(R u49 Z2578 49)⟩,⟨Z3704,(R (R Z7077 u16 16) u80 80),Z3704,Z3704⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3763,Z7154,(R u65 Z26 65)⟩,⟨(R Z986 u84 84),(R (R (R Z4882 u8 8) u103 103) u127 127),(R Z986 u84 84),(R Z986 u84 84)⟩,⟨(R Z1788 u36 36),(R Z5482 u103 103),(R Z1788 u36 36),(R Z1788 u36 36)⟩,⟨(R (R Z2649 u36 36) u60 60),Z6146,(R (R Z2649 u36 36) u60 60),(R (R Z2649 u36 36) u60 60)⟩⟩,⟨⟨(R u65 Z232 65),(R (R (R Z4038 u8 8) u60 60) u124 124),(R Z7375 u104 104),(R u65 Z232 65)⟩,⟨(R Z1195 u88 88),(R Z5126 u127 127),(R Z1195 u88 88),(R Z1195 u88 88)⟩,⟨Z2146,(R Z5600 u103 103),Z2146,Z2146⟩,⟨(R u24 Z2859 24),Z6362,(R u24 Z2859 24),(R u24 Z2859 24)⟩⟩,⟨⟨(R u12 Z460 12),Z4442,(R (R Z7472 u16 16) u80 80),(R u12 Z460 12)⟩,⟨Z1383,Z5240,Z1383,Z1383⟩,⟨(R u109 Z2314 109),Z5736,(R u109 Z2314 109),(R u109 Z2314 109)⟩,⟨Z3199,Z6656,Z3199,Z3199⟩⟩,⟨⟨(R u109 (R u93 Z660 93) 109),(R Z4754 u8 8),(R Z7707 u104 104),(R u109 (R u93 Z660 93) 109)⟩,⟨(R u29 Z1507 29),(R (R (R Z5349 u60 60) u84 84) u124 124),(R u29 Z1507 29),(R u29 Z1507 29)⟩,⟨(R u49 Z2497 49),Z5962,(R u49 Z2497 49),(R u49 Z2497 49)⟩,⟨Z3496,Z6834,Z3496,Z3496⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3823,(R (R Z7198 u16 16) u80 80),(R u1 Z43 1)⟩,⟨Z1004,Z5061,Z1004,Z1004⟩,⟨(R u100 Z1864 100),(R (R Z5506 u60 60) u124 124),(R u100 Z1864 100),(R u100 Z1864 100)⟩,⟨Z2734,Z6206,Z2734,Z2734⟩⟩,⟨⟨(R u102 Z288 102),(R Z4160 u103 103),(R (R Z7412 u16 16) u80 80),(R u102 Z288 102)⟩,⟨(R u24 (R Z1224 u8 8) 24),(R (R (R Z5169 u60 60) u103 103) u124 124),(R u24 (R Z1224 u8 8) 24),(R u24 (R Z1224 u8 8) 24)⟩,⟨Z2185,Z5636,Z2185,Z2185⟩,⟨Z2942,Z6426,Z2942,Z2942⟩⟩,⟨⟨Z504,(R Z4511 u127 127),Z7492,Z504⟩,⟨Z1408,Z5263,Z1408,Z1408⟩,⟨(R u45 Z2332 45),(R Z5817 u103 103),(R u45 Z2332 45),(R u45 Z2332 45)⟩,⟨(R Z3314 u127 127),Z6735,(R Z3314 u127 127),(R Z3314 u127 127)⟩⟩,⟨⟨Z724,(R (R Z4783 u8 8) u127 127),Z7739,Z724⟩,⟨(R u29 Z1555 29),(R (R Z5391 u84 84) u103 103),(R u29 Z1555 29),(R u29 Z1555 29)⟩,⟨(R u113 Z2519 113),(R Z6000 u104 104),(R u113 Z2519 113),(R u113 Z2519 113)⟩,⟨Z3591,(R (R Z6935 u16 16) u80 80),Z3591,Z3591⟩⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3874,(R (R Z7293 u16 16) u80 80),(R u1 Z90 1)⟩,⟨(R u24 Z1096 24),(R Z5084 u84 84),(R u24 Z1096 24),(R u24 Z1096 24)⟩,⟨(R u102 Z1970 102),(R Z5541 u127 127),(R u102 Z1970 102),(R u102 Z1970 102)⟩,⟨(R u102 Z2774 102),Z6282,(R u102 Z2774 102),(R u102 Z2774 102)⟩⟩,⟨⟨(R Z325 u8 8),(R (R Z4241 u60 60) u124 124),(R (R Z7439 u16 16) u80 80),(R Z325 u8 8)⟩,⟨Z1327,(R (R Z5187 u60 60) u124 124),Z1327,Z1327⟩,⟨Z2220,Z5657,Z2220,Z2220⟩,⟨(R Z2994 u124 124),Z6518,(R Z2994 u124 124),(R Z2994 u124 124)⟩⟩,⟨⟨Z551,(R (R Z4647 u103 103) u127 127),(R Z7551 u64 64),Z551⟩,⟨(R (R Z1460 u76 76) u84 84),Z5299,(R (R Z1460 u76 76) u84 84),(R (R Z1460 u76 76) u84 84)⟩,⟨(R u45 Z2383 45),(R (R (R Z5835 u60 60) u103 103) u124 124),(R u45 Z2383 45),(R u45 Z2383 45)⟩,⟨Z3352,(R (R (R Z6785 u16 16) u80 80) u104 104),Z3352,Z3352⟩⟩,⟨⟨(R u49 (R u1 Z849 1) 49),(R Z4809 u8 8),Z7788,(R u49 (R u1 Z849 1) 49)⟩,⟨(R u24 Z1611 24),(R (R Z5411 u84 84) u127 127),(R u24 Z1611 24),(R u24 Z1611 24)⟩,⟨(R u113 Z2551 113),(R (R Z6042 u16 16) u80 80),(R u113 Z2551 113),(R u113 Z2551 113)⟩,⟨Z3645,Z7059,Z3645,Z3645⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),(R (R Z3988 u8 8) u84 84),Z7344,(R u65 Z128 65)⟩,⟨Z1146,(R Z5107 u103 103),Z1146,Z1146⟩,⟨Z2001,Z5575,Z2001,Z2001⟩,⟨(R (R Z2834 u103 103) u127 127),(R (R Z6324 u16 16) u80 80),(R (R Z2834 u103 103) u127 127),(R (R Z2834 u103 103) u127 127)⟩⟩,⟨⟨(R (R Z401 u80 80) u104 104),(R (R (R Z4302 u60 60) u84 84) u124 124),(R (R Z7455 u16 16) u80 80),(R (R Z401 u80 80) u104 104)⟩,⟨Z1349,(R (R Z5207 u84 84) u127 127),Z1349,Z1349⟩,⟨Z2243,(R (R Z5699 u60 60) u124 124),Z2243,Z2243⟩,⟨(R Z3049 u124 124),Z6588,(R Z3049 u124 124),(R Z3049 u124 124)⟩⟩,⟨⟨(R u12 Z575 12),(R (R Z4710 u60 60) u124 124),Z7612,(R u12 Z575 12)⟩,⟨(R u93 Z1491 93),(R (R Z5319 u84 84) u103 103),(R u93 Z1491 93),(R u93 Z1491 93)⟩,⟨(R Z2456 u64 64),Z5858,(R Z2456 u64 64),(R Z2456 u64 64)⟩,⟨Z3439,Z6804,Z3439,Z3439⟩⟩,⟨⟨(R Z932 u84 84),(R Z4842 u8 8),(R (R Z7814 u64 64) u104 104),(R Z932 u84 84)⟩,⟨(R u113 (R u65 Z1704 65) 113),Z5436,(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u49 Z2588 49),Z6092,(R u49 Z2588 49),(R u49 Z2588 49)⟩,⟨Z3710,Z7082,Z3710,Z3710⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3724,Z7101,(R u1 Z7 1)⟩,⟨Z957,(R (R Z4851 u8 8) u103 103),(R Z7832 u64 64),Z957⟩,⟨(R (R Z1735 u36 36) u38 38),Z5441,(R (R Z1735 u36 36) u38 38),(R (R Z1735 u36 36) u38 38)⟩,⟨(R u113 Z2603 113),(R (R Z6110 u16 16) u80 80),(R u113 Z2603 113),(R u113 Z2603 113)⟩⟩,⟨⟨(R u12 Z149 12),(R Z3999 u8 8),Z7353,(R u12 Z149 12)⟩,⟨(R u24 Z1155 24),(R (R Z5112 u60 60) u124 124),(R u24 Z1155 24),(R u24 Z1155 24)⟩,⟨(R (R (R Z2056 u8 8) u36 36) u38 38),(R (R Z5581 u60 60) u124 124),(R (R (R Z2056 u8 8) u36 36) u38 38),(R (R (R Z2056 u8 8) u36 36) u38 38)⟩,⟨(R (R Z2839 u103 103) u127 127),(R (R Z6334 u16 16) u80 80),(R (R Z2839 u103 103) u127 127),(R (R Z2839 u103 103) u127 127)⟩⟩,⟨⟨Z406,Z4342,(R (R (R Z7461 u16 16) u80 80) u104 104),Z406⟩,⟨Z1355,Z5218,Z1355,Z1355⟩,⟨(R u100 Z2270 100),(R (R (R Z5706 u60 60) u124 124) u127 127),(R u100 Z2270 100),(R u100 Z2270 100)⟩,⟨(R u45 (R u29 Z3121 29) 45),(R Z6604 u104 104),(R u45 (R u29 Z3121 29) 45),(R u45 (R u29 Z3121 29) 45)⟩⟩,⟨⟨(R (R u12 Z586 12) u16 16),(R (R Z4722 u60 60) u124 124),(R Z7622 u64 64),(R (R u12 Z586 12) u16 16)⟩,⟨(R u93 Z1496 93),(R Z5329 u84 84),(R u93 Z1496 93),(R u93 Z1496 93)⟩,⟨Z2467,(R (R Z5863 u60 60) u124 124),Z2467,Z2467⟩,⟨Z3458,Z6811,Z3458,Z3458⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3793,(R Z7169 u64 64),(R u65 Z31 65)⟩,⟨Z993,(R (R (R Z4891 u8 8) u60 60) u124 124),Z993,Z993⟩,⟨Z1811,(R (R Z5487 u103 103) u127 127),Z1811,Z1811⟩,⟨(R (R Z2654 u36 36) u60 60),Z6164,(R (R Z2654 u36 36) u60 60),(R (R Z2654 u36 36) u60 60)⟩⟩,⟨⟨(R (R Z270 u8 8) u38 38),(R Z4044 u8 8),(R (R Z7400 u16 16) u80 80),(R (R Z270 u8 8) u38 38)⟩,⟨Z1200,(R (R Z5135 u60 60) u124 124),Z1200,Z1200⟩,⟨Z2158,Z5606,Z2158,Z2158⟩,⟨(R (R Z2889 u88 88) u104 104),Z6386,(R (R Z2889 u88 88) u104 104),(R (R Z2889 u88 88) u104 104)⟩⟩,⟨⟨(R u12 Z472 12),(R (R Z4459 u60 60) u124 124),(R (R (R Z7478 u16 16) u64 64) u80 80),(R u12 Z472 12)⟩,⟨Z1390,Z5245,Z1390,Z1390⟩,⟨(R u109 Z2319 109),Z5741,(R u109 Z2319 109),(R u109 Z2319 109)⟩,⟨(R Z3232 u64 64),Z6668,(R Z3232 u64 64),(R Z3232 u64 64)⟩⟩,⟨⟨Z689,(R (R (R Z4765 u8 8) u60 60) u124 124),Z7712,Z689⟩,⟨(R u93 Z1528 93),(R Z5358 u84 84),(R u93 Z1528 93),(R u93 Z1528 93)⟩,⟨(R u113 Z2508 113),(R (R Z5972 u16 16) u80 80),(R u113 Z2508 113),(R u113 Z2508 113)⟩,⟨Z3506,(R Z6856 u104 104),Z3506,Z3506⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3847,Z7210,(R u65 Z64 65)⟩,⟨Z1009,Z5068,Z1009,Z1009⟩,⟨(R (R u100 Z1869 100) u104 104),Z5528,(R (R u100 Z1869 100) u104 104),(R (R u100 Z1869 100) u104 104)⟩,⟨(R Z2757 u38 38),(R (R Z6234 u16 16) u80 80),(R Z2757 u38 38),(R Z2757 u38 38)⟩⟩,⟨⟨(R u102 Z293 102),Z4176,(R (R Z7417 u16 16) u80 80),(R u102 Z293 102)⟩,⟨(R u29 Z1260 29),Z5174,(R u29 Z1260 29),(R u29 Z1260 29)⟩,⟨Z2191,(R Z5642 u127 127),Z2191,Z2191⟩,⟨(R Z2969 u60 60),Z6438,(R Z2969 u60 60),(R Z2969 u60 60)⟩⟩,⟨⟨(R Z509 u76 76),Z4547,Z7499,(R Z509 u76 76)⟩,⟨Z1413,(R Z5285 u103 103),Z1413,Z1413⟩,⟨(R u109 Z2356 109),(R (R Z5822 u103 103) u127 127),(R u109 Z2356 109),(R u109 Z2356 109)⟩,⟨Z3320,Z6761,Z3320,Z3320⟩⟩,⟨⟨Z767,(R (R (R Z4791 u8 8) u84 84) u103 103),(R Z7753 u64 64),Z767⟩,⟨(R u29 Z1567 29),(R Z5398 u84 84),(R u29 Z1567 29),(R u29 Z1567 29)⟩,⟨(R u49 Z2524 49),Z6014,(R u49 Z2524 49),(R u49 Z2524 49)⟩,⟨Z3618,(R (R Z6942 u16 16) u80 80),Z3618,Z3618⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3880,(R (R (R Z7299 u16 16) u80 80) u104 104),(R u1 Z101 1)⟩,⟨(R u24 Z1111 24),Z5089,(R u24 Z1111 24),(R u24 Z1111 24)⟩,⟨(R u102 Z1975 102),(R (R (R Z5563 u60 60) u103 103) u124 124),(R u102 Z1975 102),(R u102 Z1975 102)⟩,⟨(R u102 Z2780 102),(R (R Z6306 u16 16) u80 80),(R u102 Z2780 102),(R u102 Z2780 102)⟩⟩,⟨⟨Z334,(R Z4254 u84 84),(R (R Z7444 u16 16) u80 80),Z334⟩,⟨Z1335,(R Z5192 u127 127),Z1335,Z1335⟩,⟨Z2225,(R Z5680 u103 103),Z2225,Z2225⟩,⟨Z2999,Z6546,Z2999,Z2999⟩⟩,⟨⟨Z558,(R (R Z4664 u60 60) u124 124),Z7579,Z558⟩,⟨(R u29 Z1468 29),Z5305,(R u29 Z1468 29),(R u29 Z1468 29)⟩,⟨(R u45 Z2394 45),Z5841,(R u45 Z2394 45),(R u45 Z2394 45)⟩,⟨Z3372,(R (R Z6790 u16 16) u80 80),Z3372,Z3372⟩⟩,⟨⟨(R u113 (R u65 Z876 65) 113),(R Z4815 u8 8),(R Z7800 u104 104),(R u113 (R u65 Z876 65) 113)⟩,⟨(R Z1654 u88 88),(R (R (R (R Z5416 u60 60) u84 84) u124 124) u127 127),(R Z1654 u88 88),(R Z1654 u88 88)⟩,⟨(R u113 Z2556 113),Z6060,(R u113 Z2556 113),(R u113 Z2556 113)⟩,⟨Z3686,(R (R Z7069 u16 16) u80 80),Z3686,Z3686⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3739,Z7121,(R u65 Z19 65)⟩,⟨Z962,(R Z4857 u8 8),Z7843,Z962⟩,⟨(R u102 (R u100 Z1751 100) 102),Z5452,(R u102 (R u100 Z1751 100) 102),(R u102 (R u100 Z1751 100) 102)⟩,⟨(R u113 Z2613 113),Z6120,(R u113 Z2613 113),(R u113 Z2613 113)⟩⟩,⟨⟨(R (R Z188 u76 76) u84 84),(R (R Z4019 u8 8) u103 103),(R Z7362 u104 104),(R (R Z188 u76 76) u84 84)⟩,⟨Z1186,Z5116,Z1186,Z1186⟩,⟨(R u109 Z2115 109),(R Z5586 u127 127),(R u109 Z2115 109),(R u109 Z2115 109)⟩,⟨(R u24 Z2844 24),(R (R Z6343 u16 16) u80 80),(R u24 Z2844 24),(R u24 Z2844 24)⟩⟩,⟨⟨(R u65 Z440 65),(R (R Z4360 u60 60) u124 124),(R (R (R Z7465 u16 16) u80 80) u104 104),(R u65 Z440 65)⟩,⟨Z1359,(R Z5227 u103 103),Z1359,Z1359⟩,⟨(R u45 Z2297 45),(R (R (R Z5729 u60 60) u103 103) u124 124),(R u45 Z2297 45),(R u45 Z2297 45)⟩,⟨(R u109 (R u93 Z3151 93) 109),(R Z6614 u104 104),(R u109 (R u93 Z3151 93) 109),(R u109 (R u93 Z3151 93) 109)⟩⟩,⟨⟨(R (R u12 Z590 12) u16 16),(R (R (R Z4727 u60 60) u124 124) u127 127),Z7698,(R (R u12 Z590 12) u16 16)⟩,⟨Z1500,(R (R (R Z5337 u60 60) u84 84) u124 124),Z1500,Z1500⟩,⟨(R Z2484 u80 80),(R (R Z5869 u60 60) u124 124),(R Z2484 u80 80),(R Z2484 u80 80)⟩,⟨Z3464,Z6815,Z3464,Z3464⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3800,(R (R Z7191 u16 16) u80 80),(R u1 Z36 1)⟩,⟨Z997,(R (R Z4900 u8 8) u127 127),Z997,Z997⟩,⟨(R u100 Z1848 100),(R Z5493 u127 127),(R u100 Z1848 100),(R u100 Z1848 100)⟩,⟨(R u49 Z2682 49),Z6182,(R u49 Z2682 49),(R u49 Z2682 49)⟩⟩,⟨⟨(R u102 Z277 102),(R Z4126 u84 84),(R (R Z7404 u16 16) u80 80),(R u102 Z277 102)⟩,⟨(R u24 Z1206 24),Z5142,(R u24 Z1206 24),(R u24 Z1206 24)⟩,⟨Z2175,(R Z5628 u103 103),Z2175,Z2175⟩,⟨(R u49 Z2895 49),Z6408,(R u49 Z2895 49),(R u49 Z2895 49)⟩⟩,⟨⟨Z478,(R Z4467 u127 127),(R (R (R Z7482 u16 16) u64 64) u80 80),Z478⟩,⟨Z1394,Z5253,Z1394,Z1394⟩,⟨(R u109 Z2323 109),(R Z5746 u127 127),(R u109 Z2323 109),(R u109 Z2323 109)⟩,⟨Z3304,Z6694,Z3304,Z3304⟩⟩,⟨⟨Z696,(R Z4769 u8 8),(R Z7717 u64 64),Z696⟩,⟨(R u93 Z1532 93),(R (R Z5365 u84 84) u103 103),(R u93 Z1532 93),(R u93 Z1532 93)⟩,⟨(R u113 Z2512 113),Z5980,(R u113 Z2512 113),(R u113 Z2512 113)⟩,⟨Z3547,Z6863,Z3547,Z3547⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3854,Z7250,(R u65 Z68 65)⟩,⟨(R u93 Z1070 93),(R Z5072 u127 127),(R u93 Z1070 93),(R u93 Z1070 93)⟩,⟨(R u109 (R u102 Z1906 102) 109),(R Z5534 u103 103),(R u109 (R u102 Z1906 102) 109),(R u109 (R u102 Z1906 102) 109)⟩,⟨(R u102 Z2763 102),Z6244,(R u102 Z2763 102),(R u102 Z2763 102)⟩⟩,⟨⟨Z315,Z4182,(R (R Z7421 u16 16) u80 80),Z315⟩,⟨(R u93 Z1287 93),Z5178,(R u93 Z1287 93),(R u93 Z1287 93)⟩,⟨Z2205,Z5648,Z2205,Z2205⟩,⟨Z2979,Z6494,Z2979,Z2979⟩⟩,⟨⟨(R u12 Z513 12),(R Z4628 u103 103),Z7516,(R u12 Z513 12)⟩,⟨(R u12 Z1419 12),(R Z5290 u103 103),(R u12 Z1419 12),(R u12 Z1419 12)⟩,⟨(R u109 (R u102 Z2360 102) 109),(R (R Z5827 u103 103) u127 127),(R u109 (R u102 Z2360 102) 109),(R u109 (R u102 Z2360 102) 109)⟩,⟨Z3328,(R Z6771 u104 104),Z3328,Z3328⟩⟩,⟨⟨(R Z772 u80 80),(R (R (R (R Z4796 u8 8) u60 60) u84 84) u124 124),(R Z7774 u104 104),(R Z772 u80 80)⟩,⟨(R u93 Z1581 93),(R Z5404 u84 84),(R u93 Z1581 93),(R u93 Z1581 93)⟩,⟨(R u49 Z2528 49),Z6022,(R u49 Z2528 49),(R u49 Z2528 49)⟩,⟨Z3633,(R Z7009 u104 104),Z3633,Z3633⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3884,(R (R Z7303 u16 16) u80 80),(R u65 Z115 65)⟩,⟨Z1138,Z5096,Z1138,Z1138⟩,⟨Z1983,Z5568,Z1983,Z1983⟩,⟨Z2796,(R (R Z6313 u16 16) u80 80),Z2796,Z2796⟩⟩,⟨⟨(R Z348 u103 103),(R Z4262 u84 84),(R (R Z7448 u16 16) u80 80),(R Z348 u103 103)⟩,⟨Z1342,(R Z5197 u84 84),Z1342,Z1342⟩,⟨Z2236,(R (R (R Z5684 u60 60) u103 103) u124 124),Z2236,Z2236⟩,⟨Z3018,(R Z6570 u104 104),Z3018,Z3018⟩⟩,⟨⟨(R Z562 u76 76),(R (R Z4682 u60 60) u124 124),Z7601,(R Z562 u76 76)⟩,⟨(R u93 Z1484 93),(R Z5309 u127 127),(R u93 Z1484 93),(R u93 Z1484 93)⟩,⟨(R u45 Z2398 45),(R (R Z5847 u60 60) u124 124),(R u45 Z2398 45),(R u45 Z2398 45)⟩,⟨Z3384,Z6795,Z3384,Z3384⟩⟩,⟨⟨Z906,(R Z4824 u8 8),(R Z7804 u104 104),Z906⟩,⟨(R (R Z1658 u80 80) u88 88),Z5425,(R (R Z1658 u80 80) u88 88),(R (R Z1658 u80 80) u88 88)⟩,⟨Z2575,(R Z6070 u104 104),Z2575,Z2575⟩,⟨Z3691,(R (R (R Z7074 u16 16) u80 80) u104 104),Z3691,Z3691⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3759,(R Z7136 u64 64),(R u65 Z23 65)⟩,⟨(R Z983 u84 84),(R (R Z4879 u8 8) u103 103),(R Z983 u84 84),(R Z983 u84 84)⟩,⟨Z1765,(R (R Z5461 u60 60) u124 124),Z1765,Z1765⟩,⟨(R u113 Z2617 113),(R Z6138 u104 104),(R u113 Z2617 113),(R u113 Z2617 113)⟩⟩,⟨⟨(R u65 Z221 65),(R Z4034 u8 8),(R Z7370 u104 104),(R u65 Z221 65)⟩,⟨Z1192,Z5122,Z1192,Z1192⟩,⟨(R u109 Z2128 109),(R (R Z5595 u60 60) u124 124),(R u109 Z2128 109),(R u109 Z2128 109)⟩,⟨Z2852,Z6350,Z2852,Z2852⟩⟩,⟨⟨(R u65 Z452 65),(R (R Z4410 u60 60) u124 124),(R (R Z7469 u16 16) u80 80),(R u65 Z452 65)⟩,⟨Z1370,(R Z5234 u127 127),Z1370,Z1370⟩,⟨(R u45 Z2302 45),Z5733,(R u45 Z2302 45),(R u45 Z2302 45)⟩,⟨(R Z3182 u64 64),Z6636,(R Z3182 u64 64),(R Z3182 u64 64)⟩⟩,⟨⟨(R u45 (R u29 Z637 29) 45),(R Z4732 u127 127),Z7703,(R u45 (R u29 Z637 29) 45)⟩,⟨(R u29 Z1504 29),(R Z5345 u84 84),(R u29 Z1504 29),(R u29 Z1504 29)⟩,⟨(R u49 Z2490 49),Z5954,(R u49 Z2490 49),(R u49 Z2490 49)⟩,⟨Z3489,Z6830,Z3489,Z3489⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3816,(R (R Z7195 u16 16) u80 80),(R u1 Z40 1)⟩,⟨(R u24 Z1001 24),(R Z5057 u84 84),(R u24 Z1001 24),(R u24 Z1001 24)⟩,⟨(R u100 Z1858 100),(R Z5502 u127 127),(R u100 Z1858 100),(R u100 Z1858 100)⟩,⟨(R u113 Z2719 113),Z6198,(R u113 Z2719 113),(R u113 Z2719 113)⟩⟩,⟨⟨Z285,Z4138,(R (R Z7408 u16 16) u80 80),Z285⟩,⟨(R u24 Z1214 24),(R Z5165 u103 103),(R u24 Z1214 24),(R u24 Z1214 24)⟩,⟨Z2182,Z5632,Z2182,Z2182⟩,⟨(R u113 Z2928 113),(R Z6418 u104 104),(R u113 Z2928 113),(R u113 Z2928 113)⟩⟩,⟨⟨Z495,(R (R Z4502 u60 60) u124 124),(R (R (R Z7487 u16 16) u64 64) u80 80),Z495⟩,⟨Z1403,(R Z5260 u103 103),Z1403,Z1403⟩,⟨(R u109 Z2328 109),(R (R Z5750 u60 60) u124 124),(R u109 Z2328 109),(R u109 Z2328 109)⟩,⟨(R (R Z3311 u124 124) u127 127),(R Z6723 u104 104),(R (R Z3311 u124 124) u127 127),(R (R Z3311 u124 124) u127 127)⟩⟩,⟨⟨(R Z720 u80 80),(R (R Z4776 u8 8) u103 103),(R Z7726 u64 64),(R Z720 u80 80)⟩,⟨(R u93 Z1536 93),(R Z5369 u84 84),(R u93 Z1536 93),(R u93 Z1536 93)⟩,⟨(R u113 Z2516 113),Z5994,(R u113 Z2516 113),(R u113 Z2516 113)⟩,⟨Z3566,(R Z6880 u64 64),Z3566,Z3566⟩⟩⟩,⟨⟨⟨Z87,Z3866,(R Z7269 u104 104),Z87⟩,⟨(R u93 Z1083 93),(R Z5081 u84 84),(R u93 Z1083 93),(R u93 Z1083 93)⟩,⟨(R u102 Z1967 102),Z5538,(R u102 Z1967 102),(R u102 Z1967 102)⟩,⟨Z2771,(R Z6262 u104 104),Z2771,Z2771⟩⟩,⟨⟨Z320,(R Z4224 u103 103),(R (R (R Z7436 u16 16) u80 80) u104 104),Z320⟩,⟨Z1307,(R Z5182 u127 127),Z1307,Z1307⟩,⟨Z2212,(R Z5652 u127 127),Z2212,Z2212⟩,⟨Z2991,Z6510,Z2991,Z2991⟩⟩,⟨⟨Z524,(R (R (R Z4639 u60 60) u103 103) u124 124),Z7525,Z524⟩,⟨(R u12 Z1427 12),(R (R Z5295 u60 60) u124 124),(R u12 Z1427 12),(R u12 Z1427 12)⟩,⟨(R u109 (R u102 Z2364 102) 109),(R (R (R Z5832 u60 60) u103 103) u124 124),(R u109 (R u102 Z2364 102) 109),(R u109 (R u102 Z2364 102) 109)⟩,⟨Z3337,(R (R Z6782 u16 16) u80 80),Z3337,Z3337⟩⟩,⟨⟨Z830,(R Z4801 u8 8),(R Z7781 u64 64),Z830⟩,⟨(R u93 Z1593 93),(R Z5408 u84 84),(R u93 Z1593 93),(R u93 Z1593 93)⟩,⟨(R u49 Z2532 49),Z6034,(R u49 Z2532 49),(R u49 Z2532 49)⟩,⟨Z3641,(R Z7052 u64 64),Z3641,Z3641⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),(R Z3980 u8 8),Z7314,(R u65 Z125 65)⟩,⟨(R Z1143 u88 88),(R Z5101 u127 127),(R Z1143 u88 88),(R Z1143 u88 88)⟩,⟨Z1990,Z5572,Z1990,Z1990⟩,⟨Z2810,(R (R (R Z6320 u16 16) u80 80) u104 104),Z2810,Z2810⟩⟩,⟨⟨(R Z352 u103 103),(R Z4293 u84 84),(R (R (R Z7452 u16 16) u64 64) u80 80),(R Z352 u103 103)⟩,⟨Z1346,(R Z5204 u84 84),Z1346,Z1346⟩,⟨Z2240,Z5691,Z2240,Z2240⟩,⟨(R (R Z3046 u124 124) u127 127),Z6580,(R (R Z3046 u124 124) u127 127),(R (R Z3046 u124 124) u127 127)⟩⟩,⟨⟨(R u12 Z569 12),(R (R Z4700 u60 60) u124 124),(R Z7608 u104 104),(R u12 Z569 12)⟩,⟨(R u93 Z1488 93),(R Z5313 u84 84),(R u93 Z1488 93),(R u93 Z1488 93)⟩,⟨(R (R Z2433 u103 103) u127 127),(R Z5852 u127 127),(R (R Z2433 u103 103) u127 127),(R (R Z2433 u103 103) u127 127)⟩,⟨Z3433,Z6801,Z3433,Z3433⟩⟩,⟨⟨Z927,(R (R Z4837 u8 8) u127 127),(R Z7809 u104 104),Z927⟩,⟨(R u49 (R u1 Z1679 1) 49),Z5431,(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u49 Z2579 49),Z6086,(R u49 Z2579 49),(R u49 Z2579 49)⟩,⟨Z3706,(R (R Z7078 u16 16) u80 80),Z3706,Z3706⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3764,Z7156,(R u65 Z27 65)⟩,⟨Z988,(R Z4885 u8 8),Z988,Z988⟩,⟨(R Z1789 u36 36),(R Z5483 u103 103),(R Z1789 u36 36),(R Z1789 u36 36)⟩,⟨(R Z2650 u60 60),Z6148,(R Z2650 u60 60),(R Z2650 u60 60)⟩⟩,⟨⟨(R u65 Z233 65),(R (R (R Z4039 u8 8) u60 60) u124 124),Z7377,(R u65 Z233 65)⟩,⟨(R Z1196 u88 88),Z5127,(R Z1196 u88 88),(R Z1196 u88 88)⟩,⟨Z2150,Z5601,Z2150,Z2150⟩,⟨Z2867,Z6366,Z2867,Z2867⟩⟩,⟨⟨(R u12 Z462 12),Z4443,(R (R (R Z7473 u16 16) u64 64) u80 80),(R u12 Z462 12)⟩,⟨Z1384,Z5241,Z1384,Z1384⟩,⟨(R u109 Z2315 109),(R Z5737 u127 127),(R u109 Z2315 109),(R u109 Z2315 109)⟩,⟨Z3206,Z6658,Z3206,Z3206⟩⟩,⟨⟨(R u109 (R u93 Z663 93) 109),(R Z4755 u8 8),(R Z7708 u104 104),(R u109 (R u93 Z663 93) 109)⟩,⟨(R u29 Z1508 29),(R Z5350 u84 84),(R u29 Z1508 29),(R u29 Z1508 29)⟩,⟨(R u49 Z2502 49),Z5964,(R u49 Z2502 49),(R u49 Z2502 49)⟩,⟨Z3498,Z6835,Z3498,Z3498⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3824,(R (R Z7199 u16 16) u80 80),(R u1 Z44 1)⟩,⟨Z1005,Z5062,Z1005,Z1005⟩,⟨(R (R u100 Z1865 100) u104 104),(R (R (R Z5507 u60 60) u124 124) u127 127),(R (R u100 Z1865 100) u104 104),(R (R u100 Z1865 100) u104 104)⟩,⟨Z2743,Z6210,Z2743,Z2743⟩⟩,⟨⟨(R u102 Z289 102),Z4162,(R (R Z7413 u16 16) u80 80),(R u102 Z289 102)⟩,⟨(R u24 (R Z1226 u8 8) 24),(R Z5170 u103 103),(R u24 (R Z1226 u8 8) 24),(R u24 (R Z1226 u8 8) 24)⟩,⟨Z2186,(R Z5637 u127 127),Z2186,Z2186⟩,⟨Z2946,Z6428,Z2946,Z2946⟩⟩,⟨⟨Z505,Z4527,Z7494,Z505⟩,⟨Z1409,Z5264,Z1409,Z1409⟩,⟨(R u45 Z2333 45),(R Z5818 u103 103),(R u45 Z2333 45),(R u45 Z2333 45)⟩,⟨(R (R Z3315 u124 124) u127 127),Z6737,(R (R Z3315 u124 124) u127 127),(R (R Z3315 u124 124) u127 127)⟩⟩,⟨⟨(R Z746 u16 16),(R (R Z4784 u8 8) u84 84),(R Z7741 u104 104),(R Z746 u16 16)⟩,⟨(R u29 Z1556 29),(R (R Z5393 u84 84) u103 103),(R u29 Z1556 29),(R u29 Z1556 29)⟩,⟨(R u113 Z2520 113),Z6002,(R u113 Z2520 113),(R u113 Z2520 113)⟩,⟨Z3613,(R (R Z6937 u16 16) u80 80),Z3613,Z3613⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3875,(R (R Z7294 u16 16) u80 80),(R u1 Z91 1)⟩,⟨(R u24 Z1099 24),(R (R (R Z5085 u60 60) u84 84) u124 124),(R u24 Z1099 24),(R u24 Z1099 24)⟩,⟨(R (R u102 Z1971 102) u104 104),(R Z5559 u103 103),(R (R u102 Z1971 102) u104 104),(R (R u102 Z1971 102) u104 104)⟩,⟨Z2775,(R (R Z6294 u16 16) u80 80),Z2775,Z2775⟩⟩,⟨⟨Z328,(R (R Z4243 u60 60) u124 124),(R (R Z7440 u16 16) u80 80),Z328⟩,⟨Z1328,Z5188,Z1328,Z1328⟩,⟨Z2221,Z5659,Z2221,Z2221⟩,⟨(R Z2995 u124 124),Z6520,(R Z2995 u124 124),(R Z2995 u124 124)⟩⟩,⟨⟨Z554,Z4651,Z7552,Z554⟩,⟨(R (R Z1462 u76 76) u124 124),(R (R Z5300 u60 60) u124 124),(R (R Z1462 u76 76) u124 124),(R (R Z1462 u76 76) u124 124)⟩,⟨(R u45 Z2384 45),(R (R (R (R Z5836 u60 60) u103 103) u124 124) u127 127),(R u45 Z2384 45),(R u45 Z2384 45)⟩,⟨Z3353,(R (R Z6786 u16 16) u80 80),Z3353,Z3353⟩⟩,⟨⟨(R u49 (R u1 Z850 1) 49),(R (R (R Z4810 u8 8) u60 60) u124 124),(R Z7793 u64 64),(R u49 (R u1 Z850 1) 49)⟩,⟨(R (R Z1629 u16 16) u64 64),(R (R (R Z5412 u60 60) u84 84) u124 124),(R (R Z1629 u16 16) u64 64),(R (R Z1629 u16 16) u64 64)⟩,⟨(R u113 Z2552 113),Z6046,(R u113 Z2552 113),(R u113 Z2552 113)⟩,⟨Z3647,Z7061,Z3647,Z3647⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),(R Z3990 u8 8),(R Z7345 u104 104),(R u65 Z129 65)⟩,⟨(R Z1147 u88 88),Z5108,(R Z1147 u88 88),(R Z1147 u88 88)⟩,⟨Z2038,(R Z5576 u127 127),Z2038,Z2038⟩,⟨(R Z2835 u127 127),(R (R Z6326 u16 16) u80 80),(R Z2835 u127 127),(R Z2835 u127 127)⟩⟩,⟨⟨(R (R Z402 u88 88) u104 104),(R (R (R Z4303 u60 60) u84 84) u124 124),(R (R Z7456 u16 16) u80 80),(R (R Z402 u88 88) u104 104)⟩,⟨Z1350,Z5208,Z1350,Z1350⟩,⟨(R u12 Z2246 12),(R Z5701 u127 127),(R u12 Z2246 12),(R u12 Z2246 12)⟩,⟨(R (R Z3050 u124 124) u127 127),Z6592,(R (R Z3050 u124 124) u127 127),(R (R Z3050 u124 124) u127 127)⟩⟩,⟨⟨(R u12 Z579 12),(R (R Z4711 u60 60) u124 124),Z7615,(R u12 Z579 12)⟩,⟨(R u93 Z1492 93),(R Z5322 u84 84),(R u93 Z1492 93),(R u93 Z1492 93)⟩,⟨(R (R Z2458 u16 16) u64 64),(R Z5859 u127 127),(R (R Z2458 u16 16) u64 64),(R (R Z2458 u16 16) u64 64)⟩,⟨Z3451,(R Z6805 u64 64),Z3451,Z3451⟩⟩,⟨⟨(R Z933 u84 84),(R Z4845 u8 8),Z7821,(R Z933 u84 84)⟩,⟨(R u113 (R u65 Z1705 65) 113),Z5437,(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u49 Z2589 49),Z6094,(R u49 Z2589 49),(R u49 Z2589 49)⟩,⟨Z3715,Z7086,Z3715,Z3715⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p38406 ok38406)
